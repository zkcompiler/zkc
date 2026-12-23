//! The form in which a type with canonical bytes is written down: one table for each type.
//!
//! A record is its fields in the order of its bytes, and a choice is its cases, each with its
//! tag and its fields in the order of its bytes. A table gives the type, its reader, its writer
//! and, with the feature `words`, its names, so an order or a tag stands in one place.
//!
//! A `struct` is a structure of Lean, whose words name each field. A `struct … mk` is a type of
//! Lean with the one constructor `mk`, whose words name the constructor and no field. Names are
//! Lean's in the case that Rust has for them.

macro_rules! canonical {
    ($(#[$note:meta])* struct $name:ident {
        $($(#[$of:meta])* $field:ident: $type:ty),+ $(,)?
    }) => {
        canonical!(@record
            [$(#[$note])*] $name [$($(#[$of])* $field: $type),+] [stringify!($name)]);

        #[cfg(feature = "words")]
        impl $name {
            fn put_words(&self, out: &mut String) {
                let mut first = true;
                $crate::words::word(out, "{");
                $(
                    $crate::words::field(out, &mut first, stringify!($field));
                    $crate::words::Words::words(&self.$field, out);
                )+
                $crate::words::word(out, "}");
            }
        }
    };

    ($(#[$note:meta])* struct $name:ident mk {
        $($(#[$of:meta])* $field:ident: $type:ty),+ $(,)?
    }) => {
        canonical!(@record [$(#[$note])*] $name [$($(#[$of])* $field: $type),+]
            [concat!(stringify!($name), ".mk")]);

        #[cfg(feature = "words")]
        impl $name {
            fn put_words(&self, out: &mut String) {
                $crate::words::word(out, concat!(stringify!($name), ".mk"));
                $($crate::words::Words::words(&self.$field, out);)+
            }
        }
    };

    (@record [$(#[$note:meta])*] $name:ident [$($(#[$of:meta])* $field:ident: $type:ty),+]
        [$form:expr]) => {
        $(#[$note])*
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct $name { $($(#[$of])* pub $field: $type),+ }

        #[cfg(feature = "words")]
        impl $name {
            /// The form of the type: its name in Lean, then the names of its parts in order.
            pub fn forms() -> Vec<String> {
                $crate::words::forms(&[($form, &[$(stringify!($field)),+])])
            }
        }

        impl $crate::bytes::Canonical for $name {
            fn read(from: &mut $crate::bytes::Reader<'_>) -> $crate::bytes::Result<Self> {
                from.enter()?;
                let value = Self { $($field: <$type>::read(from)?),+ };
                from.leave();
                Ok(value)
            }
            fn write(&self, out: &mut Vec<u8>) {
                $(self.$field.write(out);)+
            }
        }

        #[cfg(feature = "words")]
        impl $crate::words::Words for $name {
            fn words(&self, out: &mut String) {
                self.put_words(out);
            }
        }
    };

    ($(#[$note:meta])* enum $name:ident: $kind:literal {
        $(
            $(#[$of:meta])* $tag:literal $case:ident
                $({ $($field:ident: $type:ty),+ $(,)? })?
        ),+ $(,)?
    }) => {
        $(#[$note])*
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub enum $name {
            $($(#[$of])* $case $({ $(#[allow(missing_docs)] $field: $type),+ })?),+
        }

        #[cfg(feature = "words")]
        impl $name {
            /// The forms of the type, each its name in Lean, then the names of its parts in order.
            pub fn forms() -> Vec<String> {
                $crate::words::forms(&[$(
                    (concat!(stringify!($name), ".", stringify!($case)),
                        &[$($(stringify!($field)),+)?])
                ),+])
            }
        }

        impl $crate::bytes::Canonical for $name {
            fn read(from: &mut $crate::bytes::Reader<'_>) -> $crate::bytes::Result<Self> {
                from.enter()?;
                let value = match from.tag()? {
                    $(Ok($tag) => Self::$case $({ $($field: <$type>::read(from)?),+ })?,)+
                    Ok(tag) => return Err($crate::bytes::ReadError::UnknownTag {
                        kind: $kind, tag: tag.into() }),
                    Err(tag) => return Err($crate::bytes::ReadError::UnknownTag {
                        kind: $kind, tag }),
                };
                from.leave();
                Ok(value)
            }
            fn write(&self, out: &mut Vec<u8>) {
                match self {
                    $(Self::$case $({ $($field),+ })? => {
                        const { assert!($tag < 128, "a tag is written as one byte") };
                        out.push($tag);
                        $($($field.write(out);)+)?
                    })+
                }
            }
        }

        #[cfg(feature = "words")]
        impl $crate::words::Words for $name {
            fn words(&self, out: &mut String) {
                match self {
                    $(Self::$case $({ $($field),+ })? => {
                        let case = $crate::words::lean_name(stringify!($case));
                        $crate::words::word(out, &format!("{}.{case}", stringify!($name)));
                        $($($field.words(out);)+)?
                    })+
                }
            }
        }
    };
}
pub(crate) use canonical;
