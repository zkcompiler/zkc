//! The run of a body: `Demonstrandum.Semantics.Spec.Eval` in Lean, form by form.

use crate::core_functions;
use crate::end::{End, Refused, Run};
use crate::ground::{Family, Ground, Scope};
use crate::natural::{at_place, count, natural, size, sizes};
use crate::operation::{Operation, World};
use crate::unit::{Call, Use};
use crate::value::{Label, Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
use core::cell::Cell;
use erat_code::{
    Body, BranchForm, Exit, Expression, Key, KindOperation, OperationKey, Package, Resolved,
    ResolvedPackage, Size, Statement, StaticArgs, Ty, Vocabulary,
};
use num_bigint::BigUint;

/// How deep bodies are run in each other: an arm in the body around it, the round of a loop, the
/// code in a slot, and the body of a package's operation. Code that was read is of bounded depth,
/// but an operation of a package may perform one of the package around it, so the depth of a run
/// is not bounded by that of the code. A deeper run is refused, which bounds the stack: a
/// thread's usual 2 MiB hold it in a build without optimisation too.
pub const DEPTH: usize = 192;

/// What linking binds, at the naturals of an instance.
struct Environment<'c> {
    /// The naturals of the instance.
    own: Vec<BigUint>,
    /// The naturals that the body reads.
    naturals: Rc<Vec<BigUint>>,
    families: Rc<Vec<Family>>,
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    vocabulary: &'c Vocabulary,
}

impl Environment<'_> {
    fn scope(&self, indices: &[BigUint]) -> Scope {
        Scope {
            naturals: self.naturals.clone(),
            families: self.families.clone(),
            indices: indices.to_vec(),
        }
    }
}

/// A package while a body runs under it.
pub(crate) struct Frame<'f, 'c> {
    /// The package around it. What its own bodies perform is performed there.
    outside: Option<&'f Frame<'f, 'c>>,
    package: &'c Package,
    environment: Environment<'c>,
    arguments: Vec<Value>,
    /// The state; nothing while an operation of the package runs, which holds it.
    state: Cell<Option<Value>>,
    /// What is held of each handle that the package made. A handle is named by its place.
    held: Cell<Vec<(Rc<Label>, Value)>>,
}

/// The place where a body runs: the environment, the indices in scope and the package around it.
#[derive(Clone, Copy)]
struct Site<'s, 'c> {
    environment: &'s Environment<'c>,
    indices: &'s [BigUint],
    under: Option<&'s Frame<'s, 'c>>,
}

pub(crate) struct Machine<'w> {
    world: &'w mut dyn World,
    uses: &'w [Use],
    limit: usize,
    depth: usize,
}

/// A value by its position: from the nearest one, which is the last.
fn at<'v>(values: &'v [Value], position: &BigUint) -> Run<&'v Value> {
    let place = usize::try_from(position).ok();
    let found = place.and_then(|place| values.iter().rev().nth(place));
    found.ok_or(End::SCOPE)
}

fn all(values: &[Value], positions: &[BigUint]) -> Run<Vec<Value>> {
    positions
        .iter()
        .map(|position| at(values, position).cloned())
        .collect()
}

fn pair(value: Value) -> Run<(Value, Value)> {
    match value {
        Value::Tuple(items) => match items.as_slice() {
            [first, second] => Ok((first.clone(), second.clone())),
            _ => Err(End::Fault("a tuple that is no pair")),
        },
        _ => Err(End::Fault("a value that is no pair")),
    }
}

/// The environment of an instance at the naturals that it is given: its own first.
fn environment<'c>(
    own: &BigUint,
    families: &[Ty],
    given: &[BigUint],
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    vocabulary: &'c Vocabulary,
) -> Run<Environment<'c>> {
    let (own, rest) = given
        .split_at_checked(count(own)?)
        .ok_or(End::Fault("the naturals of an instance"))?;
    Ok(Environment {
        own: own.to_vec(),
        naturals: Rc::new(rest.to_vec()),
        families: Family::bound(families, own),
        slots,
        packages,
        vocabulary,
    })
}

impl<'s, 'c> Site<'s, 'c> {
    fn sizes(&self, all: &[Size]) -> Run<Vec<BigUint>> {
        sizes(all, &self.environment.naturals, self.indices)
    }

    fn types(&self, all: &[Ty]) -> Run<Vec<Ground>> {
        Ground::all(all, &self.environment.scope(self.indices))
    }

    /// The naturals of a filler: its leading ones, at the instance, and those of the use.
    fn naturals(&self, leading: &[Size], given: &[Size]) -> Run<Vec<BigUint>> {
        let mut naturals = sizes(leading, &self.environment.own, &[])?;
        naturals.extend(self.sizes(given)?);
        Ok(naturals)
    }

    fn label(&self, kind: &Key, statics: &StaticArgs) -> Run<Rc<Label>> {
        Ok(Rc::new(Label {
            kind: kind.clone(),
            naturals: self.sizes(&statics.naturals)?,
            types: self.types(&statics.families)?,
        }))
    }
}

/// The rounds of a loop or a search.
struct Rounds<'v> {
    count: usize,
    over: Vec<Rc<Vec<Value>>>,
    initial: Value,
    body: &'v Body,
}

impl<'w> Machine<'w> {
    pub(crate) fn new(world: &'w mut dyn World, uses: &'w [Use], limit: usize) -> Self {
        Self {
            world,
            uses,
            limit,
            depth: 0,
        }
    }

    /// Run a definition in hand at naturals on arguments.
    pub(crate) fn definition(
        &mut self,
        code: &Resolved,
        given: &[BigUint],
        mut arguments: Vec<Value>,
        under: Option<&Frame<'_, '_>>,
    ) -> Run<Value> {
        let definition = &code.code;
        let environment = environment(
            &code.naturals,
            &code.families,
            given,
            &code.slots,
            &code.packages,
            &definition.header.vocabulary,
        )?;
        if definition.signature.naturals != environment.naturals.len().into()
            || definition.signature.parameters.len() != arguments.len()
        {
            return Err(End::Fault("the arguments of a definition"));
        }
        let site = Site {
            environment: &environment,
            indices: &[],
            under,
        };
        self.body(&definition.body, site, &mut arguments)
    }

    /// Run a body and take away what it bound. After an end the values are of no more use.
    fn body(&mut self, body: &Body, site: Site<'_, '_>, values: &mut Vec<Value>) -> Run<Value> {
        if self.depth >= DEPTH {
            return Err(Refused::Depth.into());
        }
        self.depth = self.depth.saturating_add(1);
        let before = values.len();
        for statement in &body.statements {
            let value = self.statement(statement, site, values)?;
            values.push(value);
        }
        let result = at(values, &body.result)?.clone();
        values.truncate(before);
        self.depth = self.depth.saturating_sub(1);
        Ok(result)
    }

    fn statement(
        &mut self,
        statement: &Statement,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        match statement {
            Statement::Compute { value, .. } => self.expression(value, site, values),
            Statement::Call {
                slot,
                naturals,
                arguments,
                ..
            } => {
                let (callee, leading) = at_place(site.environment.slots, slot)
                    .ok_or(End::Fault("a slot out of scope"))?;
                let naturals = site.naturals(leading, naturals)?;
                self.definition(callee, &naturals, all(values, arguments)?, site.under)
            }
            Statement::Op {
                key,
                statics,
                arguments,
                ..
            } => {
                let operation = Operation {
                    key,
                    naturals: site.sizes(&statics.naturals)?,
                    types: site.types(&statics.families)?,
                    arguments: all(values, arguments)?,
                    vocabulary: site.environment.vocabulary,
                };
                self.perform(operation, site.under)
            }
            Statement::Exit { which } => Err(match which {
                Exit::Reject => End::Reject,
                Exit::Stop => End::Stop,
            }),
            Statement::Branch {
                form,
                subject,
                arms,
                ..
            } => self.branch(form, subject, arms, site, values),
            Statement::Loop {
                bound,
                initial,
                over,
                body,
                ..
            } => {
                let rounds = rounds(bound, initial, over, body, site, values)?;
                self.repeat(rounds, site, values)
            }
            Statement::Search {
                bound,
                initial,
                over,
                body,
                ..
            } => {
                let rounds = rounds(bound, initial, over, body, site, values)?;
                self.search(rounds, site, values)
            }
            Statement::Run {
                body,
                package,
                naturals,
                arguments,
                state,
                ..
            } => {
                let (filler, leading) = at_place(site.environment.packages, package)
                    .ok_or(End::Fault("a package out of scope"))?;
                let frame = Frame {
                    outside: site.under,
                    package: &filler.code,
                    environment: environment(
                        &filler.naturals,
                        &filler.families,
                        &site.naturals(leading, naturals)?,
                        &filler.slots,
                        &filler.packages,
                        &filler.code.header.vocabulary,
                    )?,
                    arguments: all(values, arguments)?,
                    state: Cell::new(Some(at(values, state)?.clone())),
                    held: Cell::new(vec![]),
                };
                if frame.package.naturals != frame.environment.naturals.len().into()
                    || frame.package.parameters.len() != frame.arguments.len()
                {
                    return Err(End::Fault("the arguments of a package"));
                }
                let under = Some(&frame);
                let result = self.body(body, Site { under, ..site }, values)?;
                Ok(Value::tuple(vec![result, frame.take_state()?]))
            }
        }
    }

    fn branch(
        &mut self,
        form: &BranchForm,
        subject: &BigUint,
        arms: &[Body],
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let (arm, payload) = match (form, at(values, subject)?) {
            (BranchForm::Boolean, Value::Bool(chosen)) => (arms.get(usize::from(*chosen)), None),
            // The last arm is for its number and all above it.
            (BranchForm::Natural, Value::Nat(chosen)) => {
                (at_place(arms, chosen).or(arms.last()), None)
            }
            (BranchForm::Variant, Value::Inject(position, payload)) => {
                (arms.get(*position), Some((**payload).clone()))
            }
            _ => return Err(End::Fault("a branch on a value of another type")),
        };
        let arm = arm.ok_or(End::Fault("an arm that is not there"))?;
        let before = values.len();
        values.extend(payload);
        let result = self.body(arm, site, values)?;
        values.truncate(before);
        Ok(result)
    }

    fn repeat(
        &mut self,
        rounds: Rounds<'_>,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let mut carried = rounds.initial.clone();
        let mut items = vec![];
        for round in 0..rounds.count {
            let (next, item) = pair(self.round(&rounds, round, carried, site, values)?)?;
            carried = next;
            items.push(item);
        }
        Ok(Value::tuple(vec![carried, Value::sequence(items)]))
    }

    fn search(
        &mut self,
        rounds: Rounds<'_>,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let mut carried = rounds.initial.clone();
        for round in 0..rounds.count {
            match self.round(&rounds, round, carried, site, values)? {
                Value::Inject(0, next) => carried = (*next).clone(),
                found @ Value::Inject(1, _) => return Ok(found),
                _ => return Err(End::Fault("a round of a search")),
            }
        }
        Ok(Value::Inject(0, Rc::new(carried)))
    }

    /// One round. Its nearest index is the number of the rounds before it, and the next one that
    /// of the rounds after it. Its nearest value is what is carried, and then come the items of
    /// the sequences, those of the last one first.
    fn round(
        &mut self,
        rounds: &Rounds<'_>,
        round: usize,
        carried: Value,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let after = rounds.count.saturating_sub(round).saturating_sub(1);
        let mut indices = vec![round.into(), after.into()];
        indices.extend_from_slice(site.indices);
        let before = values.len();
        for items in &rounds.over {
            let item = items.get(round);
            values.push(
                item.ok_or(End::Fault("a loop over a short sequence"))?
                    .clone(),
            );
        }
        values.push(carried);
        let indices = &indices;
        let result = self.body(rounds.body, Site { indices, ..site }, values)?;
        values.truncate(before);
        Ok(result)
    }

    fn expression(
        &mut self,
        value: &Expression,
        site: Site<'_, '_>,
        values: &[Value],
    ) -> Run<Value> {
        Ok(match value {
            Expression::Function {
                key,
                statics,
                arguments,
            } => {
                let scope = site.environment.scope(site.indices);
                let family = |ty: &Ty| Family::Written(Rc::new(ty.clone()), scope.clone());
                let families: Vec<_> = statics.families.iter().map(family).collect();
                self.apply(
                    key,
                    Call {
                        naturals: &site.sizes(&statics.naturals)?,
                        families: &families,
                        arguments: all(values, arguments)?,
                        limit: self.limit,
                    },
                )?
            }
            Expression::Natural { value } => {
                Value::Nat(natural(value, &site.environment.naturals, site.indices)?)
            }
            Expression::Boolean { value } => Value::Bool(*value),
            Expression::Bytes { value } => Value::Bytes(Text::new(value.0.clone())),
            Expression::Tuple { items } => Value::tuple(all(values, items)?),
            Expression::Sequence { items } => Value::sequence(all(values, items)?),
            Expression::Project { tuple, position } => match at(values, tuple)? {
                Value::Tuple(items) => at_place(items, position).cloned().ok_or(End::SCOPE)?,
                _ => return Err(End::Fault("an item of no tuple")),
            },
            Expression::Inject { position, payload } => {
                Value::Inject(count(position)?, Rc::new(at(values, payload)?.clone()))
            }
            Expression::HandleName { handle } => match at(values, handle)? {
                Value::Handle(_, name) => Value::Nat(name.clone()),
                _ => return Err(End::Fault("the name of no handle")),
            },
            Expression::NamedHandle {
                kind,
                statics,
                name,
            } => match at(values, name)? {
                Value::Nat(name) => Value::Handle(site.label(kind, statics)?, name.clone()),
                _ => return Err(End::Fault("a handle that no natural names")),
            },
        })
    }

    /// A function is of the unit in use that declares it, and else of the core.
    fn apply(&self, key: &Key, call: Call<'_>) -> Run<Value> {
        let name = &key.0.0;
        let declares = |one: &&Use| one.declared.functions.iter().any(|own| own.key == *key);
        if let Some(one) = self.uses.iter().find(declares) {
            return (one.unit.apply)(name, call);
        }
        core_functions::apply(name, call)
            .unwrap_or(Err(End::Fault("a function that is not declared")))
    }

    /// Perform an operation: by the nearest package around it that provides it, or by the world.
    fn perform(&mut self, operation: Operation<'_>, under: Option<&Frame<'_, '_>>) -> Run<Value> {
        let mut next = under;
        while let Some(frame) = next {
            let mut provided = frame.package.operations.iter();
            if let Some((_, body)) = provided.find(|(key, _)| key == operation.key) {
                return self.provided(body, operation, frame);
            }
            next = frame.outside;
        }
        self.world.answer(&operation)
    }

    /// Perform an operation that a package provides. Of a kind that the package holds, it makes
    /// the handle itself, and what is held of a handle stands where a provider has the handle.
    fn provided(
        &mut self,
        body: &Body,
        operation: Operation<'_>,
        frame: &Frame<'_, '_>,
    ) -> Run<Value> {
        let state = frame.take_state()?;
        let held = match operation.key {
            OperationKey::OfKind {
                kind,
                operation: action,
            } if frame.package.holds.iter().any(|(held, _)| held == kind) => Some((kind, action)),
            _ => None,
        };
        let Some((kind, action)) = held else {
            let given = [vec![state], operation.arguments].concat();
            return self.operate(body, (operation.naturals, operation.types), frame, given);
        };
        let label = Rc::new(Label {
            kind: kind.clone(),
            naturals: operation.naturals.clone(),
            types: operation.types.clone(),
        });
        let statics = (operation.naturals, operation.types);
        if matches!(action, KindOperation::Query) {
            let [Value::Handle(_, name), index] = operation.arguments.as_slice() else {
                return Err(End::Fault("the arguments of a query"));
            };
            let table = frame.held.take();
            let found = match at_place(&table, name) {
                Some((of, value)) if *of == label => value.clone(),
                _ => return Err(End::Reject),
            };
            frame.held.set(table);
            return self.operate(body, statics, frame, vec![state, found, index.clone()]);
        }
        let given = [vec![state], operation.arguments].concat();
        let value = self.operate(body, statics, frame, given)?;
        let mut table = frame.held.take();
        let name = table.len();
        table.push((label.clone(), value));
        frame.held.set(table);
        Ok(Value::Handle(label, name.into()))
    }

    /// Run the body of a package's operation and keep the next state. The body reads the
    /// package's naturals and then the operation's, and the types alike, and runs outside the
    /// package.
    fn operate(
        &mut self,
        body: &Body,
        (naturals, types): (Vec<BigUint>, Vec<Ground>),
        frame: &Frame<'_, '_>,
        given: Vec<Value>,
    ) -> Run<Value> {
        let around = &frame.environment;
        let types = types.into_iter().map(Family::Constant);
        let environment = Environment {
            own: around.own.clone(),
            naturals: Rc::new([around.naturals.as_slice(), naturals.as_slice()].concat()),
            families: Rc::new(around.families.iter().cloned().chain(types).collect()),
            slots: around.slots,
            packages: around.packages,
            vocabulary: around.vocabulary,
        };
        let site = Site {
            environment: &environment,
            indices: &[],
            under: frame.outside,
        };
        let mut values = [frame.arguments.clone(), given].concat();
        let (next, reply) = pair(self.body(body, site, &mut values)?)?;
        frame.state.set(Some(next));
        Ok(reply)
    }
}

impl Frame<'_, '_> {
    fn take_state(&self) -> Run<Value> {
        self.state
            .take()
            .ok_or(End::Fault("a package inside its own operation"))
    }
}

fn rounds<'v>(
    bound: &Size,
    initial: &BigUint,
    over: &[BigUint],
    body: &'v Body,
    site: Site<'_, '_>,
    values: &[Value],
) -> Run<Rounds<'v>> {
    let items = |value: Value| match value {
        Value::Sequence(items) => Ok(items),
        _ => Err(End::Fault("a loop over no sequence")),
    };
    Ok(Rounds {
        count: count(&size(bound, &site.environment.naturals, site.indices)?)?,
        over: all(values, over)?
            .into_iter()
            .map(items)
            .collect::<Run<_>>()?,
        initial: at(values, initial)?.clone(),
        body,
    })
}
