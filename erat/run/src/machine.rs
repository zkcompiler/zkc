//! The run of a body: `Demonstrandum.Semantics.Spec.Eval` in Lean, form by form.

use crate::core_functions;
use crate::end::{End, Refused, Run};
use crate::ground::{Family, Ground, Scope};
use crate::natural::{Limit, Natural, Numbers, at_place, rounds};
use crate::operation::{Operation, World};
use crate::primitive::Basis;
use crate::unit::{Call, Units};
use crate::value::{Label, Row, Value};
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
/// is not bounded by that of the code. A deeper run is refused.
///
/// This and [`TYPE_DEPTH`] bound the stack of a run: a thread's usual 2 MiB hold it, in a build
/// without optimisation too. There a body takes up to 6 KB, a level of a type up to 3.2 KB and one
/// of a size in it up to 1.4 KB. A type has the levels of one that an operation is asked at and
/// those that code writes around it, of which there are fewer than `erat_code::DEPTH`. All of it at
/// its most is about 1.7 MB.
pub const DEPTH: usize = 128;

/// How many levels a type has that an operation is asked at. The body of a package's operation may
/// ask the package around it at a type that holds the one that it was asked at, so such a type
/// grows with the run as well. Any other type is one that code writes around one of these, so this
/// bounds the levels of each type of a run of code that was read.
pub const TYPE_DEPTH: usize = 128;

/// What linking binds, at the naturals of an instance.
struct Environment<'c> {
    /// The naturals of the instance.
    own: Vec<Natural>,
    /// The naturals that the body reads.
    naturals: Rc<Vec<Natural>>,
    families: Rc<Vec<Family>>,
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    vocabulary: &'c Vocabulary,
    /// What the types and the values of the run are made with.
    basis: Basis,
}

impl Environment<'_> {
    fn scope(&self, indices: &[Natural]) -> Scope {
        Scope {
            naturals: self.naturals.clone(),
            families: self.families.clone(),
            indices: indices.to_vec(),
            basis: self.basis.clone(),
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
    indices: &'s [Natural],
    under: Option<&'s Frame<'s, 'c>>,
}

pub(crate) struct Machine<'w> {
    world: &'w mut dyn World,
    units: &'w Units,
    basis: Basis,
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
    given: &[Natural],
    slots: &'c [(Resolved, Vec<Size>)],
    packages: &'c [(ResolvedPackage, Vec<Size>)],
    vocabulary: &'c Vocabulary,
    basis: &Basis,
) -> Run<Environment<'c>> {
    let own = usize::try_from(own).ok();
    let (own, rest) = own
        .and_then(|own| given.split_at_checked(own))
        .ok_or(End::Fault("the naturals of an instance"))?;
    Ok(Environment {
        own: own.to_vec(),
        naturals: Rc::new(rest.to_vec()),
        families: Family::bound(families, own, basis),
        slots,
        packages,
        vocabulary,
        basis: basis.clone(),
    })
}

impl<'s, 'c> Site<'s, 'c> {
    fn numbers(&self) -> Numbers<'_> {
        Numbers {
            naturals: &self.environment.naturals,
            indices: self.indices,
            limit: self.environment.basis.limit,
        }
    }

    fn types(&self, all: &[Ty]) -> Run<Vec<Ground>> {
        Ground::all(all, &self.environment.scope(self.indices))
    }

    /// The naturals of a filler: its leading ones, at the instance, and those of the use.
    fn naturals(&self, leading: &[Size], given: &[Size]) -> Run<Vec<Natural>> {
        let instance = Numbers {
            naturals: &self.environment.own,
            indices: &[],
            limit: self.environment.basis.limit,
        };
        let mut naturals = instance.sizes(leading)?;
        naturals.extend(self.numbers().sizes(given)?);
        Ok(naturals)
    }

    fn label(&self, kind: &Key, statics: &StaticArgs) -> Run<Rc<Label>> {
        let scope = self.environment.scope(self.indices);
        Label::of(kind, &statics.naturals, &statics.families, &scope).map(Rc::new)
    }
}

/// A loop or a search as it is written: its bound, the positions of the first state and of the
/// sequences, and the body.
type Written<'c> = (&'c Size, &'c BigUint, &'c [BigUint], &'c Body);

/// The rounds of a loop or a search.
struct Rounds<'c> {
    count: usize,
    over: Vec<Row>,
    initial: Value,
    body: &'c Body,
}

impl<'w> Machine<'w> {
    pub(crate) fn new(world: &'w mut dyn World, units: &'w Units, basis: Basis) -> Self {
        Self {
            world,
            units,
            basis,
            depth: 0,
        }
    }

    fn limit(&self) -> Limit {
        self.basis.limit
    }

    /// Run a definition in hand at naturals on arguments.
    pub(crate) fn definition(
        &mut self,
        code: &Resolved,
        given: &[Natural],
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
            &self.basis,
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

    /// The value of a statement. Each form that runs a body does it in a function of its own, so
    /// the stack of a body in another holds what the one form needs.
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
            } => self.call(slot, naturals, arguments, site, values),
            Statement::Op {
                key,
                statics,
                arguments,
                ..
            } => self.operation(key, statics, arguments, site, values),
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
            } => self.repeat((bound, initial, over, body), site, values),
            Statement::Search {
                bound,
                initial,
                over,
                body,
                ..
            } => self.search((bound, initial, over, body), site, values),
            Statement::Run {
                body,
                package,
                naturals,
                arguments,
                state,
                ..
            } => self.within(body, package, (naturals, arguments, state), site, values),
        }
    }

    /// Call what fills a slot.
    fn call(
        &mut self,
        slot: &BigUint,
        naturals: &[Size],
        arguments: &[BigUint],
        site: Site<'_, '_>,
        values: &[Value],
    ) -> Run<Value> {
        let (callee, leading) =
            at_place(site.environment.slots, slot).ok_or(End::Fault("a slot out of scope"))?;
        let naturals = site.naturals(leading, naturals)?;
        self.definition(callee, &naturals, all(values, arguments)?, site.under)
    }

    /// Perform an operation.
    fn operation(
        &mut self,
        key: &OperationKey,
        statics: &StaticArgs,
        arguments: &[BigUint],
        site: Site<'_, '_>,
        values: &[Value],
    ) -> Run<Value> {
        let types = site.types(&statics.families)?;
        if types.iter().any(|ty| ty.levels() > TYPE_DEPTH) {
            return Err(Refused::Depth.into());
        }
        let operation = Operation {
            key,
            naturals: site.numbers().sizes(&statics.naturals)?,
            types,
            arguments: all(values, arguments)?,
            basis: self.basis.clone(),
            vocabulary: site.environment.vocabulary,
        };
        self.perform(operation, site.under)
    }

    /// Run a body under a package: its result with the package's last state.
    fn within(
        &mut self,
        body: &Body,
        package: &BigUint,
        given: (&[Size], &[BigUint], &BigUint),
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let frame = frame(package, given, site, values)?;
        let under = Some(&frame);
        let result = self.body(body, Site { under, ..site }, values)?;
        Ok(Value::tuple(vec![result, frame.take_state()?]))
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
        written: Written<'_>,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        // The items are a sequence, so the limit is one of the rounds too.
        let count = self.limit().count(&site.numbers().size(written.0)?)?;
        let rounds = &over(count, written, values)?;
        let mut carried = rounds.initial.clone();
        let mut items = vec![];
        for round in 0..rounds.count {
            let (next, item) = pair(self.round(rounds, round, carried, site, values)?)?;
            carried = next;
            items.push(item);
        }
        let items = Value::sequence(items, self.limit())?;
        Ok(Value::tuple(vec![carried, items]))
    }

    fn search(
        &mut self,
        written: Written<'_>,
        site: Site<'_, '_>,
        values: &mut Vec<Value>,
    ) -> Run<Value> {
        let count = rounds(&site.numbers().size(written.0)?)?;
        let rounds = &over(count, written, values)?;
        let mut carried = rounds.initial.clone();
        for round in 0..rounds.count {
            match self.round(rounds, round, carried, site, values)? {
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
        let index = |count: usize| Natural::new(count, self.limit());
        let mut indices = vec![index(round)?, index(after)?];
        indices.extend_from_slice(site.indices);
        let before = values.len();
        for items in &rounds.over {
            let item = items.get(round);
            values.push(item.ok_or(End::Fault("a loop over a short sequence"))?);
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
                let of_core =
                    core_functions::function(&key.0.0).map(|function| (function, &[][..]));
                let (function, types) = of_core
                    .or_else(|| self.units.function(key))
                    .ok_or(End::Fault("a function that is not declared"))?;
                function(Call {
                    naturals: &site.numbers().sizes(&statics.naturals)?,
                    families: &families,
                    arguments: all(values, arguments)?,
                    types,
                    limit: self.limit(),
                })?
            }
            Expression::Natural { value } => Value::Nat(site.numbers().natural(value)?),
            Expression::Boolean { value } => Value::Bool(*value),
            Expression::Bytes { value } => Value::bytes(value.0.clone(), self.limit())?,
            Expression::Tuple { items } => Value::tuple(all(values, items)?),
            Expression::Sequence { items } => Value::sequence(all(values, items)?, self.limit())?,
            Expression::Project { tuple, position } => match at(values, tuple)? {
                Value::Tuple(items) => at_place(items, position).cloned().ok_or(End::SCOPE)?,
                _ => return Err(End::Fault("an item of no tuple")),
            },
            Expression::Inject { position, payload } => {
                let position = usize::try_from(position);
                let position = position.map_err(|_| End::Fault("a case that is not there"))?;
                Value::Inject(position, Rc::new(at(values, payload)?.clone()))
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

    /// Perform an operation that a package provides, by its body there. Of a kind that the package
    /// holds, the package makes the handles and knows what is held of each.
    fn provided(
        &mut self,
        body: &Body,
        operation: Operation<'_>,
        frame: &Frame<'_, '_>,
    ) -> Run<Value> {
        let holds = |kind| frame.package.holds.iter().any(|(held, _)| held == kind);
        match operation.key {
            OperationKey::OfKind {
                kind,
                operation: action,
            } if holds(kind) => {
                let label = Label {
                    kind: kind.clone(),
                    naturals: operation.naturals.clone(),
                    types: operation.types.clone(),
                };
                if matches!(action, KindOperation::Query) {
                    self.queried(&label, body, operation, frame)
                } else {
                    self.made(label, body, operation, frame)
                }
            }
            _ => self.operate(body, operation, frame),
        }
    }

    /// Answer a query of a kind that a package holds: what is held of the handle stands in the
    /// body where a provider has the handle. One that the package did not make is a rejection.
    fn queried(
        &mut self,
        label: &Label,
        body: &Body,
        mut operation: Operation<'_>,
        frame: &Frame<'_, '_>,
    ) -> Run<Value> {
        let [Value::Handle(_, name), index] = operation.arguments.as_slice() else {
            return Err(End::Fault("the arguments of a query"));
        };
        let table = frame.held.take();
        let found = match at_place(&table, name) {
            Some((of, value)) if of.same(label)? => value.clone(),
            _ => return Err(End::Reject),
        };
        frame.held.set(table);
        operation.arguments = vec![found, index.clone()];
        self.operate(body, operation, frame)
    }

    /// Make a handle of a kind that a package holds. The body gives what is held of it.
    fn made(
        &mut self,
        label: Label,
        body: &Body,
        operation: Operation<'_>,
        frame: &Frame<'_, '_>,
    ) -> Run<Value> {
        let value = self.operate(body, operation, frame)?;
        let label = Rc::new(label);
        let mut table = frame.held.take();
        let name = Natural::new(table.len(), self.limit())?;
        table.push((label.clone(), value));
        frame.held.set(table);
        Ok(Value::Handle(label, name))
    }

    /// Run the body of a package's operation and keep the next state. The body reads the
    /// package's naturals and then the operation's, and the types alike; its values are the
    /// package's arguments, the state and the operation's arguments. It runs outside the package.
    fn operate(
        &mut self,
        body: &Body,
        operation: Operation<'_>,
        frame: &Frame<'_, '_>,
    ) -> Run<Value> {
        let around = &frame.environment;
        let types = operation.types.into_iter().map(Family::Constant);
        let environment = Environment {
            own: around.own.clone(),
            naturals: Rc::new([around.naturals.as_slice(), &operation.naturals].concat()),
            families: Rc::new(around.families.iter().cloned().chain(types).collect()),
            slots: around.slots,
            packages: around.packages,
            vocabulary: around.vocabulary,
            basis: self.basis.clone(),
        };
        let site = Site {
            environment: &environment,
            indices: &[],
            under: frame.outside,
        };
        let state = vec![frame.take_state()?];
        let mut values = [frame.arguments.clone(), state, operation.arguments].concat();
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

/// The package at a position while a body runs under it. It is given naturals, arguments and the
/// position of its first state.
fn frame<'f, 'c>(
    package: &BigUint,
    (naturals, arguments, state): (&[Size], &[BigUint], &BigUint),
    site: Site<'f, 'c>,
    values: &[Value],
) -> Run<Frame<'f, 'c>> {
    let (filler, leading) =
        at_place(site.environment.packages, package).ok_or(End::Fault("a package out of scope"))?;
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
            &site.environment.basis,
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
    Ok(frame)
}

/// The rounds of a loop or a search, which are so many.
fn over<'c>(
    count: usize,
    (_, initial, over, body): Written<'c>,
    values: &[Value],
) -> Run<Rounds<'c>> {
    let items = |value: Value| match value {
        Value::Sequence(items) => Ok(items),
        _ => Err(End::Fault("a loop over no sequence")),
    };
    Ok(Rounds {
        count,
        over: all(values, over)?
            .into_iter()
            .map(items)
            .collect::<Run<_>>()?,
        initial: at(values, initial)?.clone(),
        body,
    })
}
