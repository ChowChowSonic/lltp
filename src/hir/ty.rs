use inkwell::{
    types::{AnyTypeEnum, BasicType, BasicTypeEnum},
    values::BasicValueEnum,
};
use tracing::warn;
/// Boxed inside `Ty::Struct` so a struct does not make every `Ty` bigger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructTy {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
}

const UNRESOLVED_POINTEE: &str = "unresolved pointee";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Void,
    Bool,
    Int(usize /*# of bits*/, bool /*is_signed*/),
    Float(usize /*bits*/),
    Ptr(Box<Ty>),
    Array(Box<Ty>, usize),
    /// A named struct and its fields. LLVM keeps no field names, so they are `f0`, `f1`, ...
    Struct(Box<StructTy>),
    Opaque(String),
}
impl Ty {
    /// A pointer whose pointee is not known yet (LLVM pointers are opaque).
    pub fn unresolved_ptr() -> Ty {
        Ty::Ptr(Box::new(Ty::Opaque(UNRESOLVED_POINTEE.to_string())))
    }

    /// Whether a pointee placeholder is still left anywhere inside this type.
    pub fn has_unresolved_pointee(&self) -> bool {
        match self {
            Ty::Opaque(s) => s == UNRESOLVED_POINTEE,
            Ty::Ptr(inner) | Ty::Array(inner, _) => inner.has_unresolved_pointee(),
            _ => false,
        }
    }
}

impl<'c> From<BasicTypeEnum<'c>> for Ty {
    fn from(ty: BasicTypeEnum) -> Self {
        match ty {
            BasicTypeEnum::IntType(i) => {
                let bits = i.get_bit_width() as usize;
                if bits == 1 {
                    Ty::Bool
                } else {
                    Ty::Int(bits, true)
                }
            }
            BasicTypeEnum::FloatType(f) => Ty::Float(f.get_bit_width() as usize),
            BasicTypeEnum::PointerType(_p) => Ty::unresolved_ptr(),
            BasicTypeEnum::ArrayType(a) => {
                Ty::Array(Box::new(Ty::from(a.get_element_type())), a.len() as usize)
            }
            BasicTypeEnum::VectorType(v) => {
                // A vector whose element size is not a constant (an opaque-sized
                // struct element) or is zero has no recoverable element count:
                // report it the way the other unsupported shapes are, rather than
                // panicking on the unpack.
                let size_res = v
                    .get_element_type()
                    .size_of()
                    .and_then(|x| x.get_zero_extended_constant());
                match size_res {
                    Some(0) | None => {
                        warn!("unsupported type: vector element size unavailable");
                        Ty::Opaque("Unsupported type".to_string())
                    }
                    Some(y) => {
                        let array_size = v.get_size();
                        Ty::Array(
                            Box::new(Ty::from(v.get_element_type())),
                            (array_size as u64 / y) as usize,
                        )
                    }
                }
            }
            BasicTypeEnum::StructType(s) => match s.get_name().and_then(|n| n.to_str().ok()) {
                Some(name) if !s.is_opaque() && !s.is_packed() => Ty::Struct(Box::new(StructTy {
                    name: name
                        .chars()
                        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                        .collect(),
                    fields: s
                        .get_field_types()
                        .into_iter()
                        .enumerate()
                        .map(|(i, t)| (format!("f{i}"), Ty::from(t)))
                        .collect(),
                })),
                _ => {
                    warn!("unsupported type: unnamed, packed or opaque struct");
                    Ty::Opaque("Unsupported type".to_string())
                }
            },
            BasicTypeEnum::ScalableVectorType(_) => {
                warn!("unsupported type: scalable vector coerced to `Ty::Void`");
                Ty::Opaque("Unsupported type".to_string())
            }
        }
    }
}

impl<'c> From<BasicValueEnum<'c>> for Ty {
    fn from(ty: BasicValueEnum) -> Self {
        Ty::from(ty.get_type())
    }
}
impl<'c> TryFrom<AnyTypeEnum<'c>> for Ty {
    type Error = ();
    fn try_from(any: AnyTypeEnum<'c>) -> Result<Self, ()> {
        match any {
            AnyTypeEnum::IntType(t) => Ok(Ty::from(BasicTypeEnum::IntType(t))),
            AnyTypeEnum::FloatType(t) => Ok(Ty::from(BasicTypeEnum::FloatType(t))),
            AnyTypeEnum::PointerType(t) => Ok(Ty::from(BasicTypeEnum::PointerType(t))),
            AnyTypeEnum::ArrayType(t) => Ok(Ty::from(BasicTypeEnum::ArrayType(t))),
            AnyTypeEnum::VectorType(t) => Ok(Ty::from(BasicTypeEnum::VectorType(t))),
            AnyTypeEnum::StructType(t) => Ok(Ty::from(BasicTypeEnum::StructType(t))),
            AnyTypeEnum::ScalableVectorType(t) => {
                Ok(Ty::from(BasicTypeEnum::ScalableVectorType(t)))
            }
            // Void/Function: no value-producing SSA result to bind via `Let`.
            AnyTypeEnum::FunctionType(_) | AnyTypeEnum::VoidType(_) => Err(()),
        }
    }
}
