//! Types at the naturals and the families of a run.

use crate::end::{End, Run};
use crate::natural::{at_place, count, size, sizes};
use crate::value::Label;
use alloc::{rc::Rc, vec, vec::Vec};
use erat_code::{Canonical, Key, Size, Ty};
use num_bigint::BigUint;

/// What a written type is read in.
#[derive(Debug, Clone)]
pub struct Scope {
    /// The naturals of the instance.
    pub naturals: Rc<Vec<BigUint>>,
    /// Its families of types.
    pub families: Rc<Vec<Family>>,
    /// The public naturals, the innermost first.
    pub indices: Vec<BigUint>,
}

impl Scope {
    fn size(&self, value: &Size) -> Run<BigUint> {
        size(value, &self.naturals, &self.indices)
    }

    fn sizes(&self, all: &[Size]) -> Run<Vec<BigUint>> {
        sizes(all, &self.naturals, &self.indices)
    }

    /// The type of the family at a position at arguments.
    fn parameter(&self, position: &BigUint, arguments: &[Size]) -> Run<Ground> {
        let family = at_place(&self.families, position);
        let family = family.ok_or(End::Fault("a family out of scope"))?;
        family.at(&self.sizes(arguments)?)
    }
}

impl Label {
    /// The kind at written static values in a scope.
    pub(crate) fn of(kind: &Key, naturals: &[Size], types: &[Ty], scope: &Scope) -> Run<Self> {
        Ok(Self {
            kind: kind.clone(),
            naturals: scope.sizes(naturals)?,
            types: Ground::all(types, scope)?,
        })
    }
}

/// A family of types.
#[derive(Debug, Clone)]
pub enum Family {
    /// A written type over the arguments of the family and what is in scope where it is bound.
    Written(Rc<Ty>, Scope),
    /// One type at every argument.
    Constant(Ground),
}

impl Family {
    /// The type at arguments, which are the innermost indices of the written type, the last
    /// argument the nearest.
    pub fn at(&self, arguments: &[BigUint]) -> Run<Ground> {
        match self {
            Self::Constant(ground) => Ok(ground.clone()),
            Self::Written(body, scope) => {
                let indices = arguments.iter().rev().chain(&scope.indices).cloned();
                Ground::of(
                    body,
                    &Scope {
                        indices: indices.collect(),
                        ..scope.clone()
                    },
                )
            }
        }
    }
}

/// A type at the naturals of a run. The type of an item of a sequence may differ by the position,
/// so it is read where the position is known.
#[derive(Debug, Clone)]
pub enum Ground {
    /// The Booleans.
    Bool,
    /// The naturals.
    Nat,
    /// The naturals below a bound.
    Bounded(BigUint),
    /// Strings of bytes.
    Bytes,
    /// A type that a vocabulary declares.
    Primitive(Key),
    /// Sequences of a length, with the written type of an item and what it is read in.
    Sequence(usize, Rc<Ty>, Rc<Scope>),
    /// Tuples.
    Tuple(Vec<Self>),
    /// Variants.
    Variant(Vec<Self>),
    /// Handles of a kind at static values.
    Handle(Rc<Label>),
}

/// Two types are one where their parts are, and two types of sequences where their items are one
/// at each position, however they are written.
impl PartialEq for Ground {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool, Self::Bool) | (Self::Nat, Self::Nat) | (Self::Bytes, Self::Bytes) => true,
            (Self::Bounded(left), Self::Bounded(right)) => left == right,
            (Self::Primitive(left), Self::Primitive(right)) => left == right,
            (Self::Tuple(left), Self::Tuple(right))
            | (Self::Variant(left), Self::Variant(right)) => left == right,
            (Self::Handle(left), Self::Handle(right)) => left == right,
            (Self::Sequence(left, ..), Self::Sequence(right, ..)) => {
                left == right
                    && (0..*left).all(|place| {
                        matches!((self.item(place), other.item(place)),
                            (Ok(left), Ok(right)) if left == right)
                    })
            }
            _ => false,
        }
    }
}

impl Ground {
    /// The type that a written type is in a scope.
    pub fn of(ty: &Ty, scope: &Scope) -> Run<Self> {
        match ty {
            Ty::Bool => Ok(Self::Bool),
            Ty::Nat => Ok(Self::Nat),
            Ty::Bytes => Ok(Self::Bytes),
            Ty::Primitive { key } => Ok(Self::Primitive(key.clone())),
            Ty::Bounded { bound } => scope.size(bound).map(Self::Bounded),
            Ty::Sequence { item, length } => {
                let length = scope.size(length).and_then(|length| count(&length));
                let (item, scope) = (Rc::new((**item).clone()), Rc::new(scope.clone()));
                length.map(|length| Self::Sequence(length, item, scope))
            }
            Ty::Tuple { items } => Self::all(items, scope).map(Self::Tuple),
            Ty::Variant { cases } => Self::all(cases, scope).map(Self::Variant),
            Ty::Parameter {
                position,
                arguments,
            } => scope.parameter(position, arguments),
            Ty::Handle {
                kind,
                naturals,
                types,
            } => {
                let label = Label::of(kind, naturals, types, scope);
                label.map(|label| Self::Handle(Rc::new(label)))
            }
        }
    }

    /// The types that written types are in a scope.
    pub(crate) fn all(types: &[Ty], scope: &Scope) -> Run<Vec<Self>> {
        types.iter().map(|ty| Self::of(ty, scope)).collect()
    }

    /// The type of the item of a sequence at a position. The nearest index is the number of the
    /// items before it, and the next one that of the items after it.
    pub fn item(&self, place: usize) -> Run<Self> {
        let Self::Sequence(length, item, scope) = self else {
            return Err(End::Fault("an item of no sequence"));
        };
        let after = length
            .checked_sub(place)
            .and_then(|left| left.checked_sub(1))
            .ok_or(End::Fault("an item past the end"))?;
        let mut indices = vec![place.into(), after.into()];
        indices.extend_from_slice(&scope.indices);
        Self::of(
            item,
            &Scope {
                indices,
                ..(**scope).clone()
            },
        )
    }

    /// How many levels the type has, itself among them. Of a sequence it is counted in the written
    /// type of an item, so it may be more than any item has.
    pub(crate) fn levels(&self) -> usize {
        let inside = match self {
            Self::Sequence(_, item, scope) => written_levels(item, &scope.families),
            Self::Tuple(types) | Self::Variant(types) => most(types.iter().map(Self::levels)),
            Self::Handle(label) => most(label.types.iter().map(Self::levels)),
            _ => 0,
        };
        inside.saturating_add(1)
    }

    /// Add the canonical bytes of the type to what is in `out`: the tag that a written type has,
    /// and its parts. The items of a sequence are written position by position, since two types
    /// that agree at each position are one.
    pub fn write(&self, out: &mut Vec<u8>) -> Run<()> {
        let all = |types: &[Self], out: &mut Vec<u8>| {
            BigUint::from(types.len()).write(out);
            types.iter().try_for_each(|ty| ty.write(out))
        };
        match self {
            Self::Bool => out.push(0),
            Self::Nat => out.push(1),
            Self::Bounded(bound) => {
                out.push(2);
                bound.write(out);
            }
            Self::Bytes => out.push(3),
            Self::Primitive(key) => {
                out.push(4);
                key.write(out);
            }
            Self::Sequence(length, ..) => {
                out.push(5);
                BigUint::from(*length).write(out);
                for place in 0..*length {
                    self.item(place)?.write(out)?;
                }
            }
            Self::Tuple(items) => {
                out.push(6);
                all(items, out)?;
            }
            Self::Variant(cases) => {
                out.push(7);
                all(cases, out)?;
            }
            Self::Handle(label) => {
                out.push(9);
                label.kind.write(out);
                label.naturals.write(out);
                all(&label.types, out)?;
            }
        }
        Ok(())
    }

    /// Whether a value of the type may hold a handle, which has no bytes.
    pub fn holds_handle(&self) -> Run<bool> {
        match self {
            Self::Handle(_) => Ok(true),
            Self::Sequence(length, ..) => {
                for place in 0..*length {
                    if self.item(place)?.holds_handle()? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::Tuple(types) | Self::Variant(types) => {
                for ty in types {
                    if ty.holds_handle()? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }
}

/// The levels of a written type at families.
fn written_levels(ty: &Ty, families: &[Family]) -> usize {
    let inside = match ty {
        Ty::Parameter { position, .. } => {
            return match at_place(families, position) {
                Some(Family::Written(body, scope)) => written_levels(body, &scope.families),
                Some(Family::Constant(ground)) => ground.levels(),
                None => 0,
            };
        }
        Ty::Sequence { item, .. } => written_levels(item, families),
        Ty::Tuple { items: types } | Ty::Variant { cases: types } | Ty::Handle { types, .. } => {
            most(types.iter().map(|ty| written_levels(ty, families)))
        }
        _ => 0,
    };
    inside.saturating_add(1)
}

fn most(levels: impl Iterator<Item = usize>) -> usize {
    levels.max().unwrap_or(0)
}
