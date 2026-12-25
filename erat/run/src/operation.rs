//! The operations that a run performs, and what answers them.

use crate::end::{End, Refused, Run};
use crate::format::{Written, write_value};
use crate::ground::{Family, Ground, Scope};
use crate::natural::{Limit, Natural};
use crate::primitive::Basis;
use crate::value::Value;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{OperationKey, Ty, Vocabulary};

/// An operation with its static values and its arguments.
#[derive(Debug)]
pub struct Operation<'a> {
    /// Its name.
    pub key: &'a OperationKey,
    /// Its naturals.
    pub naturals: Vec<Natural>,
    /// Its types.
    pub types: Vec<Ground>,
    /// Its arguments.
    pub arguments: Vec<Value>,
    /// What the types and the reply are made with.
    pub(crate) basis: Basis,
    /// The vocabulary of the code that performs it.
    pub(crate) vocabulary: &'a Vocabulary,
}

/// What answers the operations that no package of a program does.
pub trait World {
    /// The reply to an operation, which is to be a value of the type of its reply.
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value>;
}

/// The arguments and the reply of an operation of the core, which no vocabulary declares, over
/// its one type.
fn core_operation(key: &OperationKey) -> Option<(Vec<Ty>, Ty)> {
    let OperationKey::Declared { key } = key else {
        return None;
    };
    let one = || Ty::Parameter {
        position: 0_u8.into(),
        arguments: vec![],
    };
    match key.0.0.as_slice() {
        b"send" | b"sendTo" => Some((vec![one()], Ty::Tuple { items: vec![] })),
        b"receive" | b"coin" | b"getCoin" | b"receiveFrom" | b"sample" => Some((vec![], one())),
        _ => None,
    }
}

impl Operation<'_> {
    fn scope(&self) -> Scope {
        Scope {
            naturals: Rc::new(self.naturals.clone()),
            families: Rc::new(self.types.iter().cloned().map(Family::Constant).collect()),
            indices: vec![],
            basis: self.basis.clone(),
        }
    }

    /// The limit of the run, which the reply is made with.
    pub fn limit(&self) -> Limit {
        self.basis.limit
    }

    /// The types of the arguments and of the reply. A message of a kind is refused: what a kind's
    /// operations take and give is known to the packages that provide them.
    fn types(&self) -> Run<(Vec<Ground>, Ground)> {
        if let OperationKey::OfKind { .. } = self.key {
            return Err(Refused::Operation(self.key.clone()).into());
        }
        let scope = self.scope();
        if let Some((parameters, reply)) = core_operation(self.key) {
            return Ok((
                Ground::all(&parameters, &scope)?,
                Ground::of(&reply, &scope)?,
            ));
        }
        let mut declared = self.vocabulary.operations.iter();
        let found = declared
            .find(|declared| declared.key == *self.key)
            .ok_or(End::Fault("an operation that is not declared"))?;
        Ok((
            Ground::all(&found.parameters, &scope)?,
            Ground::of(&found.reply, &scope)?,
        ))
    }

    /// The type of the reply.
    pub fn reply(&self) -> Run<Ground> {
        self.types().map(|(_, reply)| reply)
    }

    /// The canonical bytes of the naturals and of the types.
    pub fn static_bytes(&self) -> Run<Vec<u8>> {
        let mut out = Written::new(self.limit());
        out.naturals(&self.naturals)?;
        Ground::write_all(&self.types, &mut out)?;
        Ok(out.finish())
    }

    /// The arguments, each as the length of its format and the format. An operation that takes
    /// what may hold a handle is refused, since a handle has no bytes.
    pub fn argument_bytes(&self) -> Run<Vec<u8>> {
        let mut out = Written::new(self.limit());
        let (parameters, _) = self.types()?;
        if parameters.len() != self.arguments.len() {
            return Err(End::Fault("another number of arguments of an operation"));
        }
        for (ty, value) in parameters.iter().zip(&self.arguments) {
            if ty.holds_handle()? {
                return Err(Refused::NotBytes(self.key.clone()).into());
            }
            out.string(&write_value(ty, value, self.limit())?)?;
        }
        Ok(out.finish())
    }
}
