//! Types at the naturals and the families of a run.

use crate::end::{End, Refused, Run};
use crate::format::Written;
use crate::natural::{Natural, Numbers, at_place};
use crate::primitive::{Basis, Primitive};
use crate::value::{Label, all_same};
use alloc::{rc::Rc, vec, vec::Vec};
use core::ops::Range;
use erat_code::{Atom, Key, Size, Term, Ty};
use num_bigint::BigUint;

/// What a written type is read in.
#[derive(Debug, Clone)]
pub struct Scope {
    /// The naturals of the instance.
    pub naturals: Rc<Vec<Natural>>,
    /// Its families of types.
    pub families: Rc<Vec<Family>>,
    /// The public naturals, the innermost first.
    pub indices: Vec<Natural>,
    /// What the types of the run are made with.
    pub basis: Basis,
}

impl Scope {
    /// What an instance is read in at some naturals, of which its own come first, with these. There
    /// is none where they are fewer.
    pub(crate) fn of_instance<'n>(
        own: &BigUint,
        families: &[Ty],
        given: &'n [Natural],
        basis: &Basis,
    ) -> Option<(&'n [Natural], Self)> {
        let (own, rest) = given.split_at_checked(usize::try_from(own).ok()?)?;
        let at = |naturals: &[Natural], families| Self {
            naturals: Rc::new(naturals.to_vec()),
            families,
            indices: vec![],
            basis: basis.clone(),
        };
        // The families that the instance binds are read at its own naturals.
        let bound = at(own, Rc::default());
        let families = families.iter().cloned().map(Rc::new);
        let families = families.map(|ty| Family::Written(ty, bound.clone()));
        Some((own, at(rest, Rc::new(families.collect()))))
    }

    /// The same under some indices more, the innermost first.
    fn under(&self, nearest: impl IntoIterator<Item = Natural>) -> Self {
        let around = self.indices.iter().cloned();
        Self {
            naturals: self.naturals.clone(),
            families: self.families.clone(),
            indices: nearest.into_iter().chain(around).collect(),
            basis: self.basis.clone(),
        }
    }

    /// The scope of the item of a sequence or of the round of a loop at a place among so many. The
    /// nearest index is the number of those before it, and the next one that of those after it.
    pub(crate) fn among(&self, place: usize, count: usize) -> Run<Self> {
        let after = count.saturating_sub(place).saturating_sub(1);
        let index = |count: usize| Natural::new(count, self.basis.limit);
        Ok(self.under([index(place)?, index(after)?]))
    }

    /// What the naturals in it are read at.
    pub(crate) fn numbers(&self) -> Numbers<'_> {
        Numbers {
            naturals: &self.naturals,
            indices: &self.indices,
            limit: self.basis.limit,
        }
    }

    /// The type of the family at a position at arguments.
    fn parameter(&self, position: &BigUint, arguments: &[Size]) -> Run<Ground> {
        let family = at_place(&self.families, position);
        let family = family.ok_or(End::Fault("a family out of scope"))?;
        family.at(&self.numbers().sizes(arguments)?)
    }
}

impl Label {
    /// The kind at written static values in a scope.
    pub(crate) fn of(kind: &Key, naturals: &[Size], types: &[Ty], scope: &Scope) -> Run<Self> {
        Ok(Self {
            kind: kind.clone(),
            naturals: scope.numbers().sizes(naturals)?,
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
    pub fn at(&self, arguments: &[Natural]) -> Run<Ground> {
        match self {
            Self::Constant(ground) => Ok(ground.clone()),
            Self::Written(body, scope) => {
                Ground::of(body, &scope.under(arguments.iter().rev().cloned()))
            }
        }
    }
}

/// A type at the naturals of a run. The type of an item of a sequence may differ by the position,
/// so it is read where the position is known. Then a size in it may be above the limit of the run,
/// which is why nothing here is known of all items without a [`Run`].
#[derive(Debug, Clone)]
pub enum Ground {
    /// The Booleans.
    Bool,
    /// The naturals.
    Nat,
    /// The naturals below a bound.
    Bounded(Natural),
    /// Strings of bytes.
    Bytes,
    /// A type that a unit declares.
    Primitive(Rc<Primitive>),
    /// Sequences of a length, with the written type of an item and what it is read in.
    Sequence(Natural, Rc<Ty>, Rc<Scope>),
    /// Tuples.
    Tuple(Vec<Self>),
    /// Variants.
    Variant(Vec<Self>),
    /// Handles of a kind at static values.
    Handle(Rc<Label>),
}

impl Ground {
    /// The type that a written type is in a scope.
    pub fn of(ty: &Ty, scope: &Scope) -> Run<Self> {
        match ty {
            Ty::Bool => Ok(Self::Bool),
            Ty::Nat => Ok(Self::Nat),
            Ty::Bytes => Ok(Self::Bytes),
            Ty::Primitive { key } => scope.basis.primitive(key).map(Self::Primitive),
            Ty::Bounded { bound } => scope.numbers().size(bound).map(Self::Bounded),
            Ty::Sequence { item, length } => {
                let length = scope.numbers().size(length);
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

    /// Whether the type is that of the naturals below 256, of which each is a byte.
    pub fn is_byte(&self) -> bool {
        matches!(self, Self::Bounded(bound) if **bound == 256_u16.into())
    }

    /// The types of the items of a sequence, one after the other. A sequence of more items than
    /// the limit of the run is refused, since no value of the run is of its type.
    pub fn items(&self) -> Run<Items<'_>> {
        let Self::Sequence(length, item, scope) = self else {
            return Err(End::Fault("the items of no sequence"));
        };
        let length = scope.basis.limit.count(length)?;
        let alike = length > 0 && !speaks_of_place(item, 0);
        let alike = alike.then(|| Self::item(item, scope, 0, length).ok());
        Ok(Items {
            places: 0..length,
            length,
            item,
            scope,
            alike: alike.flatten(),
        })
    }

    /// The same where the sequence stands in a value that is made in one step: its items are taken
    /// from how many are `left` for all the sequences of that value, and more are refused. An item
    /// may be of no bytes, so no bytes bound them.
    pub fn items_within(&self, left: &mut usize) -> Run<Items<'_>> {
        let items = self.items()?;
        *left = left.checked_sub(items.len()).ok_or(Refused::Limit)?;
        Ok(items)
    }

    /// The type of the item of a sequence at a position.
    fn item(item: &Ty, scope: &Scope, place: usize, length: usize) -> Run<Self> {
        Self::of(item, &scope.among(place, length)?)
    }

    /// Whether two types are one: where their parts are, and two types of sequences where their
    /// items are one at each position, however they are written. It is not known, and the run is
    /// refused, where the type of an item cannot be computed within the limit.
    pub fn same(&self, other: &Self) -> Run<bool> {
        match (self, other) {
            (Self::Bool, Self::Bool) | (Self::Nat, Self::Nat) | (Self::Bytes, Self::Bytes) => {
                Ok(true)
            }
            (Self::Bounded(left), Self::Bounded(right)) => Ok(left == right),
            (Self::Primitive(left), Self::Primitive(right)) => Ok(left == right),
            (Self::Tuple(left), Self::Tuple(right))
            | (Self::Variant(left), Self::Variant(right)) => all_same(left, right, Self::same),
            (Self::Handle(left), Self::Handle(right)) => left.same(right),
            (Self::Sequence(left, ..), Self::Sequence(right, ..)) if left == right => {
                for (left, right) in self.items()?.zip(other.items()?) {
                    if !left?.same(&right?)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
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
    pub(crate) fn write(&self, out: &mut Written) -> Run<()> {
        match self {
            Self::Bool => out.byte(0),
            Self::Nat => out.byte(1),
            Self::Bounded(bound) => {
                out.byte(2)?;
                out.natural(bound)
            }
            Self::Bytes => out.byte(3),
            Self::Primitive(ty) => {
                out.byte(4)?;
                out.string(&ty.key.0.0)
            }
            Self::Sequence(length, ..) => {
                out.byte(5)?;
                out.natural(length)?;
                self.items()?.try_for_each(|item| item?.write(out))
            }
            Self::Tuple(items) => {
                out.byte(6)?;
                Self::write_all(items, out)
            }
            Self::Variant(cases) => {
                out.byte(7)?;
                Self::write_all(cases, out)
            }
            Self::Handle(label) => {
                out.byte(9)?;
                out.string(&label.kind.0.0)?;
                out.naturals(&label.naturals)?;
                Self::write_all(&label.types, out)
            }
        }
    }

    /// Add the number of some types and then their canonical bytes.
    pub(crate) fn write_all(types: &[Self], out: &mut Written) -> Run<()> {
        out.count(types.len())?;
        types.iter().try_for_each(|ty| ty.write(out))
    }

    /// Whether a value of the type may hold a handle, which has no bytes.
    pub fn holds_handle(&self) -> Run<bool> {
        match self {
            Self::Handle(_) => Ok(true),
            Self::Sequence(..) => {
                let items = self.items()?;
                if let Some(ty) = &items.alike {
                    return ty.holds_handle();
                }
                for item in items {
                    if item?.holds_handle()? {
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

/// The types of the items of a sequence, one after the other: see [`Ground::items`].
#[derive(Debug)]
pub struct Items<'a> {
    /// The positions that are left.
    places: Range<usize>,
    /// How many items the sequence has.
    length: usize,
    /// The written type of an item, and what it is read in.
    item: &'a Ty,
    scope: &'a Scope,
    /// The type of each item, where the written type says one for all of them. Where it cannot be
    /// computed there is none here, and the first item says why.
    alike: Option<Ground>,
}

impl Items<'_> {
    /// Whether each item is a byte, as in a digest and in a slot. This is not said of a sequence of
    /// no item, nor of one whose written type speaks of the position.
    pub fn are_bytes(&self) -> bool {
        self.alike.as_ref().is_some_and(Ground::is_byte)
    }
}

impl Iterator for Items<'_> {
    type Item = Run<Ground>;

    fn next(&mut self) -> Option<Run<Ground>> {
        let place = self.places.next()?;
        Some(match &self.alike {
            Some(ty) => Ok(ty.clone()),
            None => Ground::item(self.item, self.scope, place, self.length),
        })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.places.size_hint()
    }
}

impl ExactSizeIterator for Items<'_> {}

/// Whether the written type of an item speaks of the position of the item, and so may be another
/// type at each. The position is said by the two nearest indices ([`Scope::among`]), which are so
/// many further out where the type stands `under` more.
fn speaks_of_place(ty: &Ty, under: usize) -> bool {
    let size = |size| size_speaks_of_place(size, under);
    let any = |types: &[Ty]| types.iter().any(|ty| speaks_of_place(ty, under));
    match ty {
        Ty::Bool | Ty::Nat | Ty::Bytes | Ty::Primitive { .. } => false,
        Ty::Bounded { bound } => size(bound),
        Ty::Sequence { item, length } => {
            size(length) || speaks_of_place(item, under.saturating_add(2))
        }
        Ty::Tuple { items: types } | Ty::Variant { cases: types } => any(types),
        Ty::Parameter { arguments, .. } => arguments.iter().any(size),
        Ty::Handle {
            naturals, types, ..
        } => naturals.iter().any(size) || any(types),
    }
}

/// The same of a size in such a type. The body of a sum stands under one index more.
fn size_speaks_of_place(size: &Size, under: usize) -> bool {
    let place = [under, under.saturating_add(1)].map(BigUint::from);
    let atom = |atom: &Atom| match atom {
        Atom::Parameter { .. } => false,
        Atom::Index { depth } => place.contains(depth),
        Atom::Select { position, .. } => size_speaks_of_place(position, under),
        Atom::Sum { body, count } => {
            size_speaks_of_place(count, under)
                || size_speaks_of_place(body, under.saturating_add(1))
        }
    };
    let term =
        |term: &Term| term.atoms.iter().any(atom) || size_speaks_of_place(&term.exponent, under);
    size.terms.iter().any(term)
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
