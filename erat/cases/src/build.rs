//! Code in hand made part by part, for the tests of what the cases do not hold.

use crate::runs::key;
use erat_code::{
    Atom, Body, Def, Expression, Header, Interface, NatExpr, OperationKey, Package, Resolved,
    Signature, Size, Statement, StaticArgs, Term, Ty, Vocabulary,
};
use erat_run::{Limit, Operation, Program, Run, Units, Value, World};
use num_bigint::BigUint;

/// The size of some terms: each a coefficient, its atoms and the exponent of two.
pub fn size(terms: Vec<(u64, Vec<Atom>, Size)>) -> Size {
    let term = |(coefficient, atoms, exponent): (u64, _, _)| Term {
        coefficient: coefficient.into(),
        atoms,
        exponent,
    };
    Size {
        terms: terms.into_iter().map(term).collect(),
    }
}

/// The size that is a number.
pub fn literal(value: u64) -> Size {
    size(vec![(value, vec![], size(vec![]))])
}

/// The natural at a position, as an atom of a size.
pub fn parameter(position: u8) -> Atom {
    Atom::Parameter {
        position: position.into(),
    }
}

/// The index of so many scopes further out, as an atom of a size.
pub fn index(depth: u8) -> Atom {
    Atom::Index {
        depth: depth.into(),
    }
}

/// Some positions.
pub fn positions(values: &[u8]) -> Vec<BigUint> {
    values.iter().map(|value| (*value).into()).collect()
}

/// The static values of what has none.
pub fn no_statics() -> StaticArgs {
    StaticArgs {
        naturals: vec![],
        families: vec![],
    }
}

/// A header that declares and binds nothing.
pub fn header() -> Header {
    Header {
        vocabulary: Vocabulary {
            types: vec![],
            functions: vec![],
            operations: vec![],
            kinds: vec![],
        },
        families: vec![],
        interfaces: vec![],
        slots: vec![],
        packages: vec![],
    }
}

/// The interface of what performs nothing.
pub fn interface() -> Interface {
    Interface {
        keys: vec![],
        parameters: vec![],
    }
}

/// The type of the empty tuple.
pub fn empty() -> Ty {
    Ty::Tuple { items: vec![] }
}

/// The statement that computes a value.
pub fn compute(r#type: Ty, value: Expression) -> Statement {
    Statement::Compute { r#type, value }
}

/// The tuple of the values at positions.
pub fn tuple(items: &[u8]) -> Expression {
    Expression::Tuple {
        items: positions(items),
    }
}

/// A program of one parameter whose result is of the same type.
pub fn program(ty: Ty, naturals: u8, statements: Vec<Statement>) -> Resolved {
    Resolved {
        code: Def {
            header: header(),
            signature: Signature {
                naturals: naturals.into(),
                parameters: vec![ty.clone()],
                result: ty,
                interface: interface(),
            },
            body: Body {
                statements,
                result: 0_u8.into(),
            },
        },
        naturals: 0_u8.into(),
        families: vec![],
        interfaces: vec![],
        slots: vec![],
        packages: vec![],
    }
}

/// A program of one parameter that does something and gives the empty tuple.
pub fn doing(ty: Ty, naturals: u8, mut statements: Vec<Statement>) -> Resolved {
    statements.push(compute(empty(), tuple(&[])));
    let mut code = program(ty, naturals, statements);
    code.code.signature.result = empty();
    code
}

/// A function at static values, on the values at positions.
pub fn called(name: &str, naturals: Vec<Size>, families: Vec<Ty>, arguments: &[u8]) -> Expression {
    Expression::Function {
        key: key(name),
        statics: StaticArgs { naturals, families },
        arguments: positions(arguments),
    }
}

/// The statement that computes a natural.
pub fn natural(value: NatExpr) -> Statement {
    compute(Ty::Nat, Expression::Natural { value })
}

/// The static expression that is a number.
pub fn constant(value: impl Into<BigUint>) -> Box<NatExpr> {
    let value = value.into();
    Box::new(NatExpr::Literal { value })
}

/// The sequences of a type, of a length.
pub fn rows(item: Ty, length: u64) -> Ty {
    Ty::Sequence {
        item: Box::new(item),
        length: literal(length),
    }
}

/// The type of so many bytes.
pub fn byte_string(length: Size) -> Ty {
    let bound = literal(256);
    let item = Box::new(Ty::Bounded { bound });
    Ty::Sequence { item, length }
}

/// The type of the sequences of one item.
pub fn row(ty: Ty) -> Ty {
    rows(ty, 1)
}

/// A package with the empty tuple as its state that provides `send`.
pub fn package(statements: Vec<Statement>) -> Package {
    let reply = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    let last = [compute(empty(), tuple(&[])), compute(reply, tuple(&[0, 0]))];
    Package {
        header: header(),
        naturals: 0_u8.into(),
        parameters: vec![],
        state: empty(),
        uses: interface(),
        operations: vec![(
            send(),
            Body {
                statements: statements.into_iter().chain(last).collect(),
                result: 0_u8.into(),
            },
        )],
        holds: vec![],
    }
}

/// The key of `send`.
pub fn send() -> OperationKey {
    OperationKey::Declared { key: key("send") }
}

/// The nearest value sent at a type.
pub fn sending(ty: Ty) -> Statement {
    Statement::Op {
        r#type: empty(),
        key: send(),
        statics: StaticArgs {
            naturals: vec![],
            families: vec![ty],
        },
        arguments: positions(&[0]),
    }
}

/// The body whose result is what its last statement gives.
pub fn body(statements: Vec<Statement>) -> Body {
    Body {
        statements,
        result: 0_u8.into(),
    }
}

/// Some statements in the one round of a loop.
pub fn looped(mut inner: Vec<Statement>) -> Vec<Statement> {
    let pair = Ty::Tuple {
        items: vec![empty(), empty()],
    };
    inner.extend([compute(empty(), tuple(&[])), compute(pair, tuple(&[0, 0]))]);
    let rounds = Statement::Loop {
        r#type: empty(),
        bound: literal(1),
        state: empty(),
        initial: 0_u8.into(),
        over: vec![],
        item: empty(),
        body: body(inner),
    };
    vec![compute(empty(), tuple(&[])), rounds]
}

/// Some statements in the one round of a search, which finds something.
pub fn searched(mut inner: Vec<Statement>) -> Vec<Statement> {
    let found = Expression::Inject {
        position: 1_u8.into(),
        payload: 0_u8.into(),
    };
    let result = Ty::Variant {
        cases: vec![empty(), empty()],
    };
    inner.push(compute(result.clone(), found));
    let rounds = Statement::Search {
        r#type: result,
        bound: literal(1),
        state: empty(),
        initial: 0_u8.into(),
        over: vec![],
        result: empty(),
        body: body(inner),
    };
    vec![compute(empty(), tuple(&[])), rounds]
}

/// A world that is asked nothing.
struct Silent;

impl World for Silent {
    fn answer(&mut self, operation: &Operation<'_>) -> Run<Value> {
        panic!("an operation is asked: {operation:?}")
    }
}

/// The end of a run of a program of the core that performs no operation.
pub fn run(
    code: &Resolved,
    naturals: &[BigUint],
    arguments: &[&[u8]],
    limit: Limit,
) -> Run<Vec<u8>> {
    let units = Units::new(vec![], vec![]).expect("no unit");
    run_with(&units, code, naturals, arguments, limit)
}

/// The end of a run of a program that takes some units and performs no operation.
pub fn run_with(
    units: &Units,
    code: &Resolved,
    naturals: &[BigUint],
    arguments: &[&[u8]],
    limit: Limit,
) -> Run<Vec<u8>> {
    let program = Program::new(code, units).expect("a program of the units");
    program.run(&mut Silent, naturals, arguments, limit)
}
