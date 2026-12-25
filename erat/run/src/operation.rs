//! The operations that a run performs, and what answers them.

use crate::end::{End, Refused, Run};
use crate::format::write_value;
use crate::ground::{Family, Ground, Scope};
use crate::value::Value;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{Canonical, OperationKey, Ty, Vocabulary};
use num_bigint::BigUint;

/// An operation with its static values and its arguments.
#[derive(Debug)]
pub struct Operation<'a> {
    /// Its name.
    pub key: &'a OperationKey,
    /// Its naturals.
    pub naturals: Vec<BigUint>,
    /// Its types.
    pub types: Vec<Ground>,
    /// Its arguments.
    pub arguments: Vec<Value>,
    /// The limit of the run: a reply is to be of no more bytes, and no more items.
    pub limit: usize,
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
        }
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

    /// Add the canonical bytes of the naturals and of the types to what is in `out`.
    pub fn write_statics(&self, out: &mut Vec<u8>) -> Run<()> {
        self.naturals.write(out);
        BigUint::from(self.types.len()).write(out);
        self.types.iter().try_for_each(|ty| ty.write(out))
    }

    /// Add the arguments to what is in `out`, each as the length of its format and the format.
    /// An operation that takes what may hold a handle is refused, since a handle has no bytes.
    pub fn write_arguments(&self, out: &mut Vec<u8>) -> Run<()> {
        let (parameters, _) = self.types()?;
        if parameters.len() != self.arguments.len() {
            return Err(End::Fault("another number of arguments of an operation"));
        }
        for (ty, value) in parameters.iter().zip(&self.arguments) {
            if ty.holds_handle()? {
                return Err(Refused::NotBytes(self.key.clone()).into());
            }
            let mut format = vec![];
            write_value(ty, value, &mut format)?;
            BigUint::from(format.len()).write(out);
            out.extend_from_slice(&format);
        }
        Ok(())
    }
}
