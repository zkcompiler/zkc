//! The operations that a run performs, and what answers them.

use crate::end::{End, Refused, Run};
use crate::format::{Written, write_value};
use crate::ground::{Family, Ground, Scope};
use crate::natural::{Limit, Natural};
use crate::primitive::Basis;
use crate::value::{Text, Value};
use alloc::{rc::Rc, vec, vec::Vec};
use core::cell::OnceCell;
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
    /// The types of its arguments and of its reply, once one of them was asked for.
    pub(crate) known: OnceCell<(Vec<Ground>, Ground)>,
}

/// What answers the operations that no package of a program does.
pub trait World {
    /// The reply to an operation, which is to be a value of the type of its reply.
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value>;
}

/// The arguments and the reply of the operation of the core with a name, which no vocabulary
/// declares, over its one type; nothing where the core has none.
pub(crate) fn core_operation(name: &[u8]) -> Option<(Vec<Ty>, Ty)> {
    let one = || Ty::Parameter {
        position: 0_u8.into(),
        arguments: vec![],
    };
    match name {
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

    /// The types of the arguments and of the reply.
    fn types(&self) -> Run<&(Vec<Ground>, Ground)> {
        match self.known.get() {
            Some(known) => Ok(known),
            None => self
                .declared()
                .map(|types| self.known.get_or_init(|| types)),
        }
    }

    /// The same, as they are declared. A message of a kind is refused: what a kind's operations
    /// take and give is known to the packages that provide them.
    fn declared(&self) -> Run<(Vec<Ground>, Ground)> {
        let OperationKey::Declared { key } = self.key else {
            return Err(Refused::Operation(self.key.clone()).into());
        };
        let scope = self.scope();
        if let Some((parameters, reply)) = core_operation(&key.0.0) {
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
    pub fn reply(&self) -> Run<&Ground> {
        self.types().map(|(_, reply)| reply)
    }

    /// The canonical bytes of the naturals and of the types.
    pub fn static_bytes(&self) -> Run<Vec<u8>> {
        let mut out = Written::new(self.limit());
        out.naturals(&self.naturals)?;
        Ground::write_all(&self.types, &mut out)?;
        Ok(out.finish())
    }

    /// The bytes of each argument: of a string the string, and of another value its format. A
    /// string is not copied: a line has a whole claim in it, and is asked at each block of coins.
    /// An operation that takes what may hold a handle is refused, since a handle has no bytes.
    pub fn argument_strings(&self) -> Run<Vec<Text>> {
        let limit = self.limit();
        let (parameters, _) = self.types()?;
        if parameters.len() != self.arguments.len() {
            return Err(End::Fault("another number of arguments of an operation"));
        }
        let mut strings = vec![];
        let mut length = 0_usize;
        for (ty, value) in parameters.iter().zip(&self.arguments) {
            if ty.holds_handle()? {
                return Err(Refused::NotBytes(self.key.clone()).into());
            }
            let string = match (ty, value) {
                (Ground::Bytes, Value::Bytes(text)) => text.clone(),
                _ => Text::new(write_value(ty, value, limit)?, limit)?,
            };
            length = length.saturating_add(string.bytes().len());
            limit.admit(length)?;
            strings.push(string);
        }
        Ok(strings)
    }
}
