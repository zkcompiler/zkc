//! An instance as text.

use crate::instance::Instance;
use crate::refusal::Refusal;
use crate::release::{Goal, Theorem};
use erat_code::{Carrier, Digest, Implementation, UnitUse};
use erat_run::{Ground, Run};
use num_bigint::BigUint;
use std::collections::BTreeSet;
use std::fmt;

/// The most items of a type of sequences that are shown one by one.
const ITEMS: usize = 8;

/// The most types that are shown of one type, those inside each other among them. A type of
/// sequences in sequences has more than any text.
const TYPES: usize = 64;

impl fmt::Display for Theorem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            name,
            instance,
            goal,
        } = self;
        match goal {
            Goal::Sound => write!(f, "sound {name} {instance}"),
            Goal::Complete(prover) => write!(f, "complete {name} {instance} {prover}"),
        }
    }
}

/// Texts with a comma between two.
fn listed(texts: impl IntoIterator<Item = String>) -> String {
    texts.into_iter().collect::<Vec<_>>().join(", ")
}

/// A use of a unit: its key, the unit with its version and arguments, and what answers what the
/// unit leaves open.
fn used(one: &UnitUse) -> String {
    let named = |answer: &Implementation| match answer {
        Implementation::Named { function } => function.to_string(),
    };
    format!(
        "{}: {} {} at ({}) with ({})",
        one.key,
        one.unit.key,
        number(&one.unit.version),
        listed(one.arguments.iter().map(number)),
        listed(one.implementations.iter().map(named)),
    )
}

/// A type at the naturals of an instance, with as many types inside it as may be shown yet.
fn typed(ty: &Ground, left: &mut usize) -> Run<String> {
    Ok(match ty {
        Ground::Bool => "bool".into(),
        Ground::Nat => "nat".into(),
        Ground::Bounded(bound) => format!("below {}", number(bound)),
        Ground::Bytes => "bytes".into(),
        Ground::Primitive(ty) => ty.key.to_string(),
        Ground::Sequence(length, ..) => {
            let items = ty.items()?;
            let all = items.len();
            let mut texts = texts(items.take(ITEMS), left)?;
            if texts.len() < all {
                texts.push(format!("… {} in all", number(length)));
            }
            format!("[{}]", listed(texts))
        }
        Ground::Tuple(items) => format!("({})", beside(items, left)?),
        Ground::Variant(cases) => format!("one of ({})", beside(cases, left)?),
        Ground::Handle(label) => format!("handle of {}", label.kind),
    })
}

/// The texts of types, for as long as one may be shown.
fn texts(types: impl Iterator<Item = Run<Ground>>, left: &mut usize) -> Run<Vec<String>> {
    let mut texts = vec![];
    for ty in types {
        let Some(rest) = left.checked_sub(1) else {
            break;
        };
        *left = rest;
        texts.push(typed(&ty?, left)?);
    }
    Ok(texts)
}

/// Types beside each other, with a mark where they are not all shown.
fn beside(types: &[Ground], left: &mut usize) -> Run<String> {
    let mut texts = texts(types.iter().cloned().map(Ok), left)?;
    if texts.len() < types.len() {
        texts.push("…".into());
    }
    Ok(listed(texts))
}

/// A natural, or how long it is where it is too long for a line.
fn number(value: &BigUint) -> String {
    match value.bits() {
        0..=4096 => value.to_string(),
        bits => format!("(a natural of {bits} bits)"),
    }
}

/// Some theorems that a release names, under a line that says what their names are worth. Before
/// it stands each of some instances of which no theorem among them is one of soundness.
pub(crate) fn named<'a>(
    instances: impl IntoIterator<Item = Digest>,
    theorems: impl IntoIterator<Item = &'a Theorem>,
) -> String {
    let theorems: Vec<_> = theorems.into_iter().collect();
    let sound = theorems.iter().filter(|one| one.goal == Goal::Sound);
    let sound: BTreeSet<_> = sound.map(|one| one.instance).collect();
    let instances: BTreeSet<_> = instances.into_iter().collect();
    let missing = instances.difference(&sound);
    let mut lines: Vec<_> = missing
        .map(|instance| format!("no theorem of soundness is named for {instance}"))
        .collect();
    if !theorems.is_empty() {
        lines.push("theorems that the release names, not looked up in Lean:".into());
    }
    lines.extend(theorems.iter().map(ToString::to_string));
    lines.join("\n")
}

/// What an instance is, and the names of theorems that speak of it.
pub fn instance(of: &Instance, theorems: &[Theorem]) -> Result<String, Refusal> {
    let record = of.record();
    let choices = &record.deployment.choices;
    let mut lines = vec![
        format!("instance {}", of.digest()),
        format!("language {}", record.language),
        format!("format {}", choices.format),
    ];
    if let Carrier::Line { purpose, transport } = &choices.carrier {
        let purpose: String = purpose.0.iter().map(|byte| format!("{byte:02x}")).collect();
        lines.push(format!(
            "line {purpose}, not compared with the purpose that the verifier hashes"
        ));
        lines.push(format!("transport {}", used(transport)));
    }
    let commitments = choices.commitments.iter();
    let commitments = commitments.map(|one| used(&one.unit_use()));
    lines.extend(commitments.map(|one| format!("commitment {one}, its kind not told")));
    lines.extend(choices.uses.iter().map(|one| format!("unit {}", used(one))));
    let capacity = number(&record.deployment.capacity);
    lines.push(format!(
        "coins {capacity}, not compared with what the units declare, nor are their arguments"
    ));
    let naturals = record.naturals.iter().map(number);
    lines.push(format!("naturals {}", listed(naturals)));
    lines.push(format!("verifier {}", record.verifier));
    lines.push(format!("claim {}", typed(&of.claim()?, &mut { TYPES })?));
    let own = theorems.iter().filter(|one| one.instance == of.digest());
    lines.push(named([of.digest()], own));
    Ok(lines.join("\n"))
}
