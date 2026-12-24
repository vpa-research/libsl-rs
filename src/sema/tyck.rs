//! Type checking and inference for LibSL.

use std::collections::HashMap;
use std::fmt::{self, Display};
use std::ops::RangeInclusive;
use std::{iter, mem};

use slotmap::{SecondaryMap, SlotMap, SparseSecondaryMap};

use crate::ast::Variance;
use crate::diag::{Diag, DiagCtx, Label};
use crate::export::{Prec, define_prec, display_parens};
use crate::loc::Loc;
use crate::sema::def::{
    Def, DefAction, DefAnnotation, DefAutomaton, DefEnum, DefFunction, DefId, DefKind,
    DefKindProject, DefStruct, DefTyAlias, DefTyVariable, DefVariable, LocalKind, TyVariableKind,
    VariableKind,
};
use crate::sema::resolve::{AnnotatedEntity, ExprCtxKind, NameRes, Ns, ScopeId, ScopeKind};
use crate::sema::ty::{
    BuiltinTyCtor, ConstructedTy, FloatCtor, IntCtor, IntWidth, Ty, TyId, TyUnion,
};
use crate::sema::tyck::constraints::{ConstrProvenance, ConstrSet, VarProvenance};
use crate::sema::tyck::operators::{Op, OpFnSigProvider, OpOverload, OpOverloadDiagProvider};
use crate::sema::tyck::overload::Receiver;
use crate::sema::{Result, Sema, SemaError};
use crate::util::{format_list, format_sep_list};
use crate::{AnnotationId, DeclId, ExprId, PredId, StmtId, TyExprId, ast, trace_enabled};

use self::constraints::{Constr, ConstrKind, SubtypeBoundKind};
use self::operators::BinOpFnSigProvider;
use self::overload::ApplicabilityCriteria;

use super::def::FunctionKind;

pub mod constraints;
pub mod operators;
pub mod overload;

pub type TyMap = SparseSecondaryMap<TyId, TyId>;

#[derive(Debug, Default)]
pub struct BuiltinTys {
    pub error: TyId,
    pub null: TyId,
    pub int8: TyId,
    pub int16: TyId,
    pub int32: TyId,
    pub int64: TyId,
    pub unsigned8: TyId,
    pub unsigned16: TyId,
    pub unsigned32: TyId,
    pub unsigned64: TyId,
    pub float32: TyId,
    pub float64: TyId,
    pub bool: TyId,
    pub char: TyId,
    pub string: TyId,
    pub void: TyId,
    pub any: TyId,
    pub nothing: TyId,
}

impl BuiltinTys {
    pub fn int_tys(&self) -> [(IntCtor, TyId); 8] {
        [
            (IntCtor::I8, self.int8),
            (IntCtor::I16, self.int16),
            (IntCtor::I32, self.int32),
            (IntCtor::I64, self.int64),
            (IntCtor::U8, self.unsigned8),
            (IntCtor::U16, self.unsigned16),
            (IntCtor::U32, self.unsigned32),
            (IntCtor::U64, self.unsigned64),
        ]
    }
}

#[derive(Debug, Clone)]
pub struct FnSig {
    pub recv: Option<DefId>,
    pub generics: Vec<TyId>,
    pub params: Vec<TyId>,
    pub ret: Option<TyId>,
}

#[derive(Debug, Clone)]
pub struct TyParam {
    pub def_id: Option<DefId>,
    pub name: String,
}

#[derive(Debug, Clone)]
pub struct ResolvedName {
    pub kind: ResolvedNameKind,
    pub def_id: DefId,
}

#[derive(Debug, Clone)]
pub enum ResolvedNameKind {
    Var,
    ImplicitField,
    MemberScope(ScopeId),
}

#[derive(Debug, Clone)]
pub enum AssignmentKind {
    Var(DefId),
    Field { implicit: bool, def_id: DefId },
    Index,
}

#[derive(Debug, Clone, Copy)]
pub enum ReplaceTyArgs<'a> {
    Yes(&'a Loc),
    No,
}

#[derive(Debug)]
struct ExprCkCtx {
    expected: Option<TyId>,
    allow_scope_expr: bool,
    is_predicate_top_level: bool,
}

impl ExprCkCtx {
    fn empty() -> Self {
        Self {
            expected: None,
            allow_scope_expr: false,
            is_predicate_top_level: false,
        }
    }

    fn expecting(ty: TyId) -> Self {
        Self {
            expected: Some(ty),
            allow_scope_expr: false,
            is_predicate_top_level: false,
        }
    }

    fn predicate_top_level(expected: TyId) -> Self {
        Self {
            expected: Some(expected),
            allow_scope_expr: false,
            is_predicate_top_level: true,
        }
    }

    fn field_base(&self) -> Self {
        Self {
            expected: None,
            allow_scope_expr: true,
            is_predicate_top_level: false,
        }
    }

    fn nested(&self, expected: Option<TyId>) -> Self {
        Self {
            expected,
            allow_scope_expr: false,
            is_predicate_top_level: false,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedFieldExpr {
    pub target: FieldExprTarget,
    pub base_scope_id: ScopeId,
    pub base: FieldExprBase,
}

#[derive(Debug, Clone)]
pub enum FieldExprTarget {
    Field(DefId),
    Scope(ScopeId),
}

#[derive(Debug, Clone)]
pub enum FieldExprBase {
    MemberScopeOf(DefId),
    InstanceScopeOf(DefId),
}

#[derive(Debug, Default, Clone)]
pub struct CallSig {
    pub recv: Receiver,
    pub ty_args: Vec<TyId>,
    pub args: Vec<TyId>,
    pub ret: TyId,
}

#[derive(Debug, Clone)]
pub struct CallInfo {
    pub target: DefId,
    pub recv: Receiver,
    pub kind: CallKind,
}

#[derive(Debug, Clone)]
pub enum CallKind {
    /// An unqualified non-method call.
    Plain,

    /// An implicit method call (via an unqualified call expression).
    ImplicitMethod,

    /// An explicit method call (via a receiver-qualified call expression).
    ExplicitMethod,

    /// A non-method call via a scope-qualified call expression.
    ScopeQualified(ScopeId),
}

#[derive(Debug, Default)]
pub struct TyCk {
    pub tys: SlotMap<TyId, Ty>,
    ty_dedup: HashMap<Ty, TyId>,
    pub builtin: BuiltinTys,
    pub exprs: SecondaryMap<ExprId, TyId>,
    pub ty_exprs: SecondaryMap<TyExprId, TyId>,

    /// Maps variables and generics to their types.
    pub def_tys: SecondaryMap<DefId, TyId>,

    pub sigs: SparseSecondaryMap<DefId, FnSig>,
    pub ty_params: Vec<TyParam>,
    pub operators: SparseSecondaryMap<ExprId, OpOverload>,
    pub assignments: SparseSecondaryMap<StmtId, AssignmentKind>,

    /// Maps call expressions to their resolved call targets.
    pub call_info: SparseSecondaryMap<ExprId, CallInfo>,

    /// Maps calls and operator expressions to resolved signatures.
    pub call_sigs: SparseSecondaryMap<ExprId, CallSig>,

    /// Maps scope expressions to their resolved scopes.
    ///
    /// Scope expressions are sequences of `.`-separated identifiers that resolve to a member scope
    /// instead of being interpreted as actual value-producing expressions. It's always a base
    /// expression of a field/call expression.
    pub scope_exprs: SparseSecondaryMap<ExprId, ScopeId>,

    /// Maps name expressions to resolved entities.
    pub name_exprs: SparseSecondaryMap<ExprId, ResolvedName>,

    /// Maps field expressions to resolved fields.
    pub field_exprs: SparseSecondaryMap<ExprId, ResolvedFieldExpr>,

    /// Stores the underlying type of an entity. Applicable to enums, automata, and type aliases.
    pub underlying_tys: SparseSecondaryMap<DefId, TyId>,

    /// The determined arity of annotations. Actual annotation uses may provide any number of
    /// arguments within the range.
    pub annotation_arities: SparseSecondaryMap<DefId, RangeInclusive<usize>>,

    /// [`DefId`]s of required parameters of annotations (those without a default value).
    pub required_annotation_params: SparseSecondaryMap<DefId, Vec<DefId>>,

    // for each type stores a vec of inference variable occurring in it.
    var_occurrences: SecondaryMap<TyId, Vec<TyId>>,

    // for each variable stores where it came from.
    var_provenances: Vec<VarProvenance>,

    // for each type stores other types that refer to it.
    ty_preds: SecondaryMap<TyId, Vec<TyId>>,

    // an append-only sequence of all registered types.
    ty_vec: Vec<TyId>,
}

fn occurring_vars(
    var_occurrences: &SecondaryMap<TyId, Vec<TyId>>,
    ty_id: TyId,
    ty: &Ty,
) -> Vec<TyId> {
    let mut occurrences = vec![];

    match ty {
        Ty::Error => {}

        Ty::Param(_) => {}

        Ty::Ctor(t) => {
            for &arg in &t.args {
                occurrences.extend(&var_occurrences[arg])
            }
        }

        Ty::Var(_) => {
            occurrences.push(ty_id);
        }

        Ty::Null => {}

        Ty::Union(t) => {
            for &elem in &t.elems {
                occurrences.extend(&var_occurrences[elem]);
            }
        }
    }

    occurrences
}

fn add_preds(preds: &mut SecondaryMap<TyId, Vec<TyId>>, ty: &Ty, ty_id: TyId) {
    match ty {
        Ty::Error => {}

        Ty::Param(_) => {}

        Ty::Ctor(t) => {
            for &arg in &t.args {
                let p = preds.entry(arg).unwrap().or_default();

                if !p.contains(&ty_id) {
                    p.push(ty_id);
                }
            }
        }

        Ty::Var(_) => {}

        Ty::Null => {}

        Ty::Union(t) => {
            for &elem in &t.elems {
                let p = preds.entry(elem).unwrap().or_default();

                if !p.contains(&ty_id) {
                    p.push(ty_id);
                }
            }
        }
    }
}

impl TyCk {
    pub fn add_ty(&mut self, ty: Ty) -> TyId {
        *self.ty_dedup.entry(ty).or_insert_with_key(|ty| {
            let ty_id = self.tys.insert(ty.clone());
            self.var_occurrences
                .insert(ty_id, occurring_vars(&self.var_occurrences, ty_id, ty));
            self.ty_vec.push(ty_id);
            self.ty_preds.insert(ty_id, Default::default());
            add_preds(&mut self.ty_preds, ty, ty_id);

            ty_id
        })
    }

    pub fn add_ctor_ty(&mut self, ctor: DefId, args: Vec<TyId>) -> TyId {
        self.add_ty(Ty::Ctor(ConstructedTy { ctor, args }))
    }

    pub fn ty_union(&mut self, tys: &[TyId]) -> TyId {
        let mut elems = vec![];

        for &ty_id in tys {
            if let Ty::Union(t) = &self.tys[ty_id] {
                elems.extend_from_slice(&t.elems);
            } else {
                elems.push(ty_id);
            }
        }

        elems.sort();
        elems.dedup();

        assert!(!elems.is_empty());

        if elems.len() == 1 {
            elems[0]
        } else {
            self.add_ty(Ty::Union(TyUnion { elems }))
        }
    }

    pub fn subst(&mut self, ty_id: TyId, map: &SparseSecondaryMap<TyId, TyId>) -> TyId {
        if let Some(&replacement) = map.get(ty_id) {
            return replacement;
        }

        let ty = match &self.tys[ty_id] {
            Ty::Error => return ty_id,

            Ty::Param(_) => return ty_id,

            Ty::Ctor(t) => {
                let mut t = t.clone();

                for arg in &mut t.args {
                    *arg = self.subst(*arg, map);
                }

                Ty::Ctor(t)
            }

            Ty::Var(_) => return ty_id,
            Ty::Null => return ty_id,

            Ty::Union(t) => {
                let mut elems = t.elems.clone();

                for elem in &mut elems {
                    *elem = self.subst(*elem, map);
                }

                return self.ty_union(&elems);
            }
        };

        self.add_ty(ty)
    }

    fn make_param_for(&mut self, name_res: &NameRes, def_id: DefId) -> TyId {
        let idx = self.ty_params.len();
        self.ty_params.push(TyParam {
            def_id: Some(def_id),
            name: name_res.defs[def_id].name.clone(),
        });

        self.add_ty(Ty::Param(idx))
    }

    pub fn fresh_param(&mut self, name: String) -> TyId {
        let idx = self.ty_params.len();
        self.ty_params.push(TyParam { def_id: None, name });

        self.add_ty(Ty::Param(idx))
    }

    pub fn clone_param(&mut self, ty_id: TyId) -> TyId {
        let idx = self.tys[ty_id].as_param().unwrap();
        let new_idx = self.ty_params.len();
        self.ty_params.push(self.ty_params[idx].clone());

        self.add_ty(Ty::Param(new_idx))
    }

    pub fn is_subty(
        &self,
        name_res: &NameRes,
        lhs_ty_id: TyId,
        rhs_ty_id: TyId,
        constrs: Option<&ConstrSet>,
    ) -> bool {
        let lhs_ty_id = constrs.map(|set| set.repr(lhs_ty_id)).unwrap_or(lhs_ty_id);
        let rhs_ty_id = constrs.map(|set| set.repr(rhs_ty_id)).unwrap_or(rhs_ty_id);

        if lhs_ty_id == rhs_ty_id {
            return true;
        }

        if rhs_ty_id == self.builtin.any {
            return true;
        }

        match (&self.tys[lhs_ty_id], &self.tys[rhs_ty_id]) {
            (Ty::Error, _) | (_, Ty::Error) => true,

            (Ty::Var(l), _) => {
                if let Some(constrs) = constrs {
                    constrs.has_var_bound(name_res, self, *l, SubtypeBoundKind::Upper, rhs_ty_id)
                } else {
                    false
                }
            }

            (_, Ty::Var(r)) => {
                if let Some(constrs) = constrs {
                    constrs.has_var_bound(name_res, self, *r, SubtypeBoundKind::Lower, rhs_ty_id)
                } else {
                    false
                }
            }

            (Ty::Ctor(l), Ty::Ctor(r)) if l.ctor == r.ctor => name_res.generics[l.ctor]
                .iter()
                .map(|&def_id| {
                    name_res.defs[def_id]
                        .kind
                        .as_ty_variable()
                        .unwrap()
                        .variance
                        .clone()
                })
                .zip(iter::zip(&l.args, &r.args))
                .all(|(variance, (&l, &r))| match variance {
                    Variance::Covariant => self.is_subty(name_res, l, r, constrs),
                    Variance::Contravariant => self.is_subty(name_res, r, l, constrs),

                    Variance::Invariant => {
                        let l = constrs.map(|set| set.repr(l)).unwrap_or(l);
                        let r = constrs.map(|set| set.repr(r)).unwrap_or(r);

                        l == r
                    }
                }),

            // type unions are not related by subtyping.
            (Ty::Union(_), _) | (_, Ty::Union(_)) => false,

            (Ty::Ctor(_) | Ty::Param(_) | Ty::Null, _) => false,
        }
    }

    pub fn lub(
        &mut self,
        name_res: &NameRes,
        lhs_ty_id: TyId,
        rhs_ty_id: TyId,
        constrs: Option<&ConstrSet>,
    ) -> TyId {
        let lhs_ty_id = constrs.map(|set| set.repr(lhs_ty_id)).unwrap_or(lhs_ty_id);
        let rhs_ty_id = constrs.map(|set| set.repr(rhs_ty_id)).unwrap_or(rhs_ty_id);

        if lhs_ty_id == rhs_ty_id {
            return lhs_ty_id;
        }

        if lhs_ty_id == self.builtin.error || rhs_ty_id == self.builtin.error {
            return self.builtin.error;
        }

        if self.is_subty(name_res, lhs_ty_id, rhs_ty_id, constrs) {
            return lhs_ty_id;
        }

        if self.is_subty(name_res, rhs_ty_id, lhs_ty_id, constrs) {
            return rhs_ty_id;
        }

        match (&self.tys[lhs_ty_id], &self.tys[rhs_ty_id]) {
            (Ty::Ctor(l), Ty::Ctor(r)) if l.ctor == r.ctor => {
                let ctor = l.ctor;

                let Some(args) = name_res.generics[l.ctor]
                    .iter()
                    .map(|&def_id| {
                        name_res.defs[def_id]
                            .kind
                            .as_ty_variable()
                            .unwrap()
                            .variance
                            .clone()
                    })
                    .zip(iter::zip(l.args.clone(), r.args.clone()))
                    .map(|(variance, (l, r))| match variance {
                        Variance::Covariant => Some(self.lub(name_res, l, r, constrs)),
                        Variance::Contravariant => self.glb(name_res, l, r, constrs),

                        Variance::Invariant => {
                            let l = constrs.map(|set| set.repr(l)).unwrap_or(l);
                            let r = constrs.map(|set| set.repr(r)).unwrap_or(r);

                            (l == r).then_some(l)
                        }
                    })
                    .collect::<Option<Vec<_>>>()
                else {
                    return self.builtin.any;
                };

                self.add_ctor_ty(ctor, args)
            }

            (Ty::Error | Ty::Ctor(_) | Ty::Param(_) | Ty::Var(_) | Ty::Null | Ty::Union(_), _) => {
                self.builtin.any
            }
        }
    }

    pub fn glb(
        &mut self,
        name_res: &NameRes,
        lhs_ty_id: TyId,
        rhs_ty_id: TyId,
        constrs: Option<&ConstrSet>,
    ) -> Option<TyId> {
        let lhs_ty_id = constrs.map(|set| set.repr(lhs_ty_id)).unwrap_or(lhs_ty_id);
        let rhs_ty_id = constrs.map(|set| set.repr(rhs_ty_id)).unwrap_or(rhs_ty_id);

        if lhs_ty_id == rhs_ty_id {
            return Some(lhs_ty_id);
        }

        if lhs_ty_id == self.builtin.error || rhs_ty_id == self.builtin.error {
            return Some(self.builtin.error);
        }

        if self.is_subty(name_res, lhs_ty_id, rhs_ty_id, constrs) {
            return Some(rhs_ty_id);
        }

        if self.is_subty(name_res, rhs_ty_id, lhs_ty_id, constrs) {
            return Some(lhs_ty_id);
        }

        match (&self.tys[lhs_ty_id], &self.tys[rhs_ty_id]) {
            (Ty::Ctor(l), Ty::Ctor(r)) if l.ctor == r.ctor => {
                let ctor = l.ctor;

                let args = name_res.generics[l.ctor]
                    .iter()
                    .map(|&def_id| {
                        name_res.defs[def_id]
                            .kind
                            .as_ty_variable()
                            .unwrap()
                            .variance
                            .clone()
                    })
                    .zip(iter::zip(l.args.clone(), r.args.clone()))
                    .map(|(variance, (l, r))| match variance {
                        Variance::Covariant => self.glb(name_res, l, r, constrs),
                        Variance::Contravariant => Some(self.lub(name_res, l, r, constrs)),

                        Variance::Invariant => {
                            let l = constrs.map(|set| set.repr(l)).unwrap_or(l);
                            let r = constrs.map(|set| set.repr(r)).unwrap_or(r);

                            (l == r).then_some(l)
                        }
                    })
                    .collect::<Option<Vec<_>>>()?;

                Some(self.add_ctor_ty(ctor, args))
            }

            (Ty::Error | Ty::Ctor(_) | Ty::Param(_) | Ty::Var(_) | Ty::Null | Ty::Union(_), _) => {
                None
            }
        }
    }

    pub fn var_provenances(&self) -> &[VarProvenance] {
        &self.var_provenances
    }
}

define_prec! {
    /// A precedence level of types when formatted with [`Sema::format_ty_prec`].
    pub enum TyPrec {
        /// Union types.
        Union,

        /// Pointer types.
        Pointer,

        /// Base types.
        Base,
    }
}

impl Sema<'_> {
    /// Performs type checking and inference.
    pub fn tyck(&mut self, diag: &mut impl DiagCtx) -> Result {
        Pass::new(self, diag).run()
    }

    /// Formats a type at a given precedence level.
    pub fn format_ty_prec(&self, prec: TyPrec, ty_id: TyId) -> impl Display {
        let ty = &self.tyck.tys[ty_id];

        fmt::from_fn(move |f| {
            match ty {
                Ty::Error => display_parens(f, TyPrec::Base, prec, |f| write!(f, "[error]")),

                &Ty::Param(n) => display_parens(f, TyPrec::Base, prec, |f| {
                    write!(f, "{}", self.tyck.ty_params[n].name)
                }),

                Ty::Ctor(t) if t.ctor == self.name_res.prelude_defs.pointer => {
                    display_parens(f, TyPrec::Pointer, prec, |f| {
                        write!(f, "*{}", self.format_ty_prec(TyPrec::Pointer, t.args[0]))
                    })
                }

                Ty::Ctor(t) => display_parens(f, TyPrec::Base, prec, |f| {
                    write!(f, "{}", self.name_res.defs[t.ctor].name)?;

                    if !t.args.is_empty() {
                        write!(f, "<")?;

                        for (idx, &arg) in t.args.iter().enumerate() {
                            if idx > 0 {
                                write!(f, ", ")?;
                            }

                            write!(f, "{}", self.format_ty_prec(TyPrec::Base, arg))?;
                        }

                        write!(f, ">")?;
                    }

                    Ok(())
                }),

                // TODO: store a readable name for inference variables.
                Ty::Var(n) => display_parens(f, TyPrec::Base, prec, |f| write!(f, "?T{n}")),

                Ty::Null => display_parens(f, TyPrec::Base, prec, |f| write!(f, "null")),

                Ty::Union(t) => display_parens(f, TyPrec::Union, prec, |f| {
                    for (idx, &ty_id) in t.elems.iter().enumerate() {
                        if idx > 0 {
                            write!(f, " | ")?;
                        }

                        write!(f, "{}", self.format_ty_prec(TyPrec::Union.higher(), ty_id))?;
                    }

                    Ok(())
                }),
            }
        })
    }

    /// Formats a type.
    pub fn format_ty(&self, ty_id: TyId) -> impl Display {
        self.format_ty_prec(TyPrec::MIN, ty_id)
    }

    /// Formats the function signature of a [`DefFunction`].
    pub fn format_def_signature(&self, def_id: DefId) -> impl Display {
        let sig = &self.tyck.sigs[def_id];

        self.format_signature(Some(&self.name_res.defs[def_id].name), sig)
    }

    /// Formats a function signature.
    pub fn format_signature(&self, name: Option<&str>, sig: &FnSig) -> impl Display {
        fmt::from_fn(move |f| {
            if let Some(recv) = sig.recv {
                write!(f, "{}", self.name_res.defs[recv].name)?;
                let generics = &self.name_res.generics[recv];

                if !generics.is_empty() {
                    write!(
                        f,
                        "<{}>",
                        format_sep_list(generics, |f, &def_id| write!(
                            f,
                            "{}",
                            self.name_res.defs[def_id].name
                        ))
                    )?;
                }

                write!(f, ".")?;
            }

            if let Some(name) = name {
                write!(f, "{name}")?;
            }

            if !sig.generics.is_empty() {
                write!(f, "<")?;

                for (idx, &generic) in sig.generics.iter().enumerate() {
                    if idx > 0 {
                        write!(f, ", ")?;
                    }

                    let param = self.tyck.tys[generic].as_param().unwrap();

                    write!(f, "{}", self.tyck.ty_params[param].name)?;
                }

                write!(f, ">")?;
            }

            write!(f, "(")?;

            for (idx, &param_ty_id) in sig.params.iter().enumerate() {
                if idx > 0 {
                    write!(f, ", ")?;
                }

                write!(f, "{}", self.format_ty(param_ty_id))?;
            }

            write!(f, ")")?;

            if let Some(ret) = sig.ret {
                write!(f, ": {}", self.format_ty(ret))?;
            }

            Ok(())
        })
    }
}

#[allow(missing_debug_implementations)]
pub struct TyCkCtx<'ast, 's> {
    pub sema: &'s mut Sema<'ast>,
    pub constrs: ConstrSet,
}

impl TyCkCtx<'_, '_> {
    pub fn repr(&self, ty_id: TyId) -> TyId {
        self.constrs.repr(ty_id)
    }

    pub fn make_fresh_vars_for_ty_params(
        &mut self,
        generics: &[TyId],
        loc: &Loc,
    ) -> SparseSecondaryMap<TyId, TyId> {
        generics
            .iter()
            .map(|&generic| {
                (
                    generic,
                    self.fresh_var(VarProvenance::Generic(generic, loc.clone())),
                )
            })
            .collect::<SparseSecondaryMap<_, _>>()
    }

    pub fn make_recv_ty_with_map(
        &mut self,
        def_id: DefId,
        replace_ty_args: ReplaceTyArgs,
    ) -> (TyId, TyMap) {
        let generics = self.def_generic_tys(def_id).collect::<Vec<_>>();

        let (ty_args, param_map) = match replace_ty_args {
            ReplaceTyArgs::Yes(loc) => {
                let param_map = self.make_fresh_vars_for_ty_params(&generics, loc);

                (
                    generics.into_iter().map(|ty_id| param_map[ty_id]).collect(),
                    param_map,
                )
            }

            ReplaceTyArgs::No => (generics, Default::default()),
        };

        (self.sema.tyck.add_ctor_ty(def_id, ty_args), param_map)
    }

    pub fn make_recv_ty(&mut self, def_id: DefId, replace_ty_args: ReplaceTyArgs) -> TyId {
        self.make_recv_ty_with_map(def_id, replace_ty_args).0
    }

    pub fn def_generic_tys(&mut self, def_id: DefId) -> impl Iterator<Item = TyId> {
        self.sema.name_res.generics[def_id]
            .iter()
            .map(|&def_id| self.sema.tyck.def_tys[def_id])
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_call_constraints(
        &mut self,
        diag: &mut impl DiagCtx,
        loc: &Loc,
        provenance: ConstrProvenance,
        sig: &FnSig,
        recv: Receiver,
        ty_args: &[TyId],
        args: &[TyId],
    ) -> (CallSig, TyMap, Result) {
        let mut ty_param_map = self.make_fresh_vars_for_ty_params(&sig.generics, loc);
        let mut call_sig = CallSig::default();
        let mut result = Ok(());

        call_sig.recv = match (recv, sig.recv) {
            (Receiver::None, None) => Receiver::None,
            (Receiver::Implicit(_), None) => Receiver::None,

            (recv @ (Receiver::Implicit(ty_id) | Receiver::Explicit(ty_id)), Some(def_id)) => {
                let (expected, map) = self.make_recv_ty_with_map(def_id, ReplaceTyArgs::Yes(loc));
                result = result.and(self.constrs.add(
                    self.sema,
                    diag,
                    Constr {
                        provenance: provenance.clone(),
                        kind: ConstrKind::Eq(ty_id, expected),
                    },
                ));
                ty_param_map.extend(map);

                match recv {
                    Receiver::Implicit(_) => Receiver::Implicit(expected),
                    Receiver::Explicit(_) => Receiver::Explicit(expected),
                    Receiver::None => unreachable!(),
                }
            }

            (Receiver::None | Receiver::Explicit(_), _) => panic!(),
        };

        for (&param, &arg) in iter::zip(&sig.generics, ty_args) {
            result = result.and(self.constrs.add(
                self.sema,
                diag,
                Constr {
                    provenance: provenance.clone(),
                    kind: ConstrKind::Eq(arg, ty_param_map[param]),
                },
            ));
        }

        call_sig.ty_args = sig
            .generics
            .iter()
            .map(|&param| ty_param_map[param])
            .collect();
        call_sig.args.reserve(args.len());

        for (&param, &arg) in iter::zip(&sig.params, args) {
            let param = self.sema.tyck.subst(param, &ty_param_map);
            call_sig.args.push(param);
            result = result.and(self.constrs.add(
                self.sema,
                diag,
                Constr {
                    provenance: provenance.clone(),
                    kind: ConstrKind::Coerce(arg, param),
                },
            ));
        }

        call_sig.ret = self.sema.tyck.subst(sig.ret.unwrap(), &ty_param_map);

        (call_sig, ty_param_map, result)
    }
}

struct Pass<'ast, 's, D> {
    ctx: TyCkCtx<'ast, 's>,
    diag: &'s mut D,
    result: Result,

    // type alias decls we're in the middle of tycking (to detect cycles).
    aliases_in_progress: Vec<DefId>,

    // memoized overloads of `==` and `!=` for enum values.
    enum_eq_overloads: Option<Vec<BinOpFnSigProvider>>,
    enum_ne_overloads: Option<Vec<BinOpFnSigProvider>>,
}

impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn new(sema: &'s mut Sema<'ast>, diag: &'s mut D) -> Self {
        Self {
            ctx: TyCkCtx {
                sema,
                constrs: Default::default(),
            },
            diag,
            result: Ok(()),

            aliases_in_progress: vec![],

            enum_eq_overloads: None,
            enum_ne_overloads: None,
        }
    }

    fn run(mut self) -> Result {
        self.init_builtin_tys();
        self.early_tyck_decls();

        let mut ty_aliases = vec![];
        self.tyck_decls(&mut ty_aliases);
        self.tyck_ty_aliases(&ty_aliases);

        self.tyck_decl_bodies();
        self.replace_with_reprs();

        self.result
    }

    fn init_builtin_tys(&mut self) {
        let defs = &self.ctx.sema.name_res.prelude_defs;
        let prelude_scope_id = self.ctx.sema.name_res.prelude_scope_id;

        #[allow(
            clippy::type_complexity,
            reason = "it's here for illustrative purposes"
        )]
        let builtins: &[(fn(&mut BuiltinTys) -> &mut TyId, DefId, BuiltinTyCtor)] = &[
            (
                |t| &mut t.int8,
                defs.int8,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I8,
                    signed: true,
                }),
            ),
            (
                |t| &mut t.int16,
                defs.int16,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I16,
                    signed: true,
                }),
            ),
            (
                |t| &mut t.int32,
                defs.int32,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I32,
                    signed: true,
                }),
            ),
            (
                |t| &mut t.int64,
                defs.int64,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I64,
                    signed: true,
                }),
            ),
            (
                |t| &mut t.unsigned8,
                defs.unsigned8,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I8,
                    signed: false,
                }),
            ),
            (
                |t| &mut t.unsigned16,
                defs.unsigned16,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I16,
                    signed: false,
                }),
            ),
            (
                |t| &mut t.unsigned32,
                defs.unsigned32,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I32,
                    signed: false,
                }),
            ),
            (
                |t| &mut t.unsigned64,
                defs.unsigned64,
                BuiltinTyCtor::Int(IntCtor {
                    width: IntWidth::I64,
                    signed: false,
                }),
            ),
            (
                |t| &mut t.float32,
                defs.float32,
                BuiltinTyCtor::Float(FloatCtor::F32),
            ),
            (
                |t| &mut t.float64,
                defs.float64,
                BuiltinTyCtor::Float(FloatCtor::F64),
            ),
            (|t| &mut t.bool, defs.bool, BuiltinTyCtor::Bool),
            (|t| &mut t.char, defs.char, BuiltinTyCtor::Char),
            (|t| &mut t.string, defs.string, BuiltinTyCtor::String),
            (|t| &mut t.void, defs.void, BuiltinTyCtor::Void),
            (|t| &mut t.any, defs.any, BuiltinTyCtor::Any),
            (|t| &mut t.nothing, defs.nothing, BuiltinTyCtor::Nothing),
        ];

        for &(prelude, def_id, ref ctor) in builtins {
            self.ctx
                .sema
                .name_res
                .defs
                .update_def_kind(def_id, |_| ctor.clone().into());
            let ty_id = self.ctx.sema.tyck.add_ty(Ty::Ctor(ConstructedTy {
                ctor: def_id,
                args: vec![],
            }));

            self.ctx.sema.name_res.generics.insert(def_id, vec![]);
            debug_assert!(ctor.ty_params().is_empty());

            *prelude(&mut self.ctx.sema.tyck.builtin) = ty_id;
        }

        self.ctx.sema.tyck.builtin.error = self.ctx.sema.tyck.add_ty(Ty::Error);
        self.ctx.sema.tyck.builtin.null = self.ctx.sema.tyck.add_ty(Ty::Null);

        let ctors = &[
            (
                self.ctx.sema.name_res.prelude_defs.array,
                BuiltinTyCtor::Array,
            ),
            (self.ctx.sema.name_res.prelude_defs.set, BuiltinTyCtor::Set),
            (
                self.ctx.sema.name_res.prelude_defs.pointer,
                BuiltinTyCtor::Pointer,
            ),
        ];

        for (def_id, ctor) in ctors {
            let def_id = *def_id;
            self.ctx
                .sema
                .name_res
                .defs
                .update_def_kind(def_id, |_| ctor.clone().into());

            let param_scope_id = self
                .ctx
                .sema
                .name_res
                .add_param_scope(def_id, prelude_scope_id);
            let generic_defs = ctor
                .ty_params()
                .iter()
                .enumerate()
                .map(|(idx, (name, variance))| {
                    self.ctx
                        .sema
                        .name_res
                        .add_def(
                            param_scope_id,
                            Ns::Ty,
                            name.to_string(),
                            Loc::Synthetic,
                            DefTyVariable::new(
                                TyVariableKind::TyParam { of: def_id, idx },
                                variance.clone(),
                            )
                            .into(),
                        )
                        .0
                })
                .collect();

            for &generic in &generic_defs {
                let ty_id = self
                    .ctx
                    .sema
                    .tyck
                    .make_param_for(&self.ctx.sema.name_res, generic);
                self.ctx.sema.tyck.def_tys.insert(generic, ty_id);
            }

            self.ctx.sema.name_res.generics.insert(def_id, generic_defs);
        }

        self.register_intrinsic_annotation();
        self.register_builtin_methods();
    }

    fn register_intrinsic_annotation(&mut self) {
        let def_id = self.ctx.sema.name_res.prelude_defs.intrinsic;
        self.ctx
            .sema
            .tyck
            .required_annotation_params
            .insert(def_id, vec![]);
        self.ctx.sema.tyck.annotation_arities.insert(def_id, 0..=0);
        self.register_fn_sig::<DefAnnotation>(def_id, None, |def| &def.params, None);
    }

    fn register_builtin_methods(&mut self) {
        self.register_builtin_array_methods();
    }

    fn register_builtin_function<const GENERICS: usize>(
        &mut self,
        def_id: DefId,
        sig: impl FnOnce(&mut Sema<'_>, [TyId; GENERICS]) -> (Vec<TyId>, TyId),
    ) {
        debug_assert_eq!(GENERICS, self.ctx.sema.name_res.generics[def_id].len());

        for &generic in &self.ctx.sema.name_res.generics[def_id] {
            let ty_id = self
                .ctx
                .sema
                .tyck
                .make_param_for(&self.ctx.sema.name_res, generic);
            self.ctx.sema.tyck.def_tys.insert(generic, ty_id);
        }

        let recv = self.ctx.sema.name_res.def::<DefFunction>(def_id).kind.of();
        let param_defs = self
            .ctx
            .sema
            .name_res
            .def::<DefFunction>(def_id)
            .params
            .clone();
        let generics = self.ctx.def_generic_tys(def_id).collect::<Vec<TyId>>();
        let (param_tys, ret) = sig(self.ctx.sema, generics.clone().try_into().unwrap());

        for (&param_def, &param_ty) in iter::zip(&param_defs, &param_tys) {
            self.ctx.sema.tyck.def_tys.insert(param_def, param_ty);
        }

        self.register_fn_sig::<DefFunction>(def_id, recv, |def| &def.params, Some(ret));
        self.tyck_special_fn_params(def_id);
    }

    fn register_builtin_array_methods(&mut self) {
        let def_id = self.ctx.sema.name_res.prelude_defs.array;
        let elem_ty = self.ctx.sema.tyck.def_tys[self.ctx.sema.name_res.generics[def_id][0]];
        let unsigned64 = self.ctx.sema.tyck.builtin.unsigned64;

        self.register_builtin_function(
            self.ctx.sema.name_res.prelude_defs.array_methods.length,
            |_, []| (vec![], unsigned64),
        );

        self.register_builtin_function(
            self.ctx.sema.name_res.prelude_defs.array_methods.slice,
            |sema, []| {
                (
                    vec![unsigned64, unsigned64],
                    sema.tyck.add_ctor_ty(def_id, vec![elem_ty]),
                )
            },
        );
    }

    fn int_ctor_ty(&self, ctor: &IntCtor) -> TyId {
        let builtin = &self.ctx.sema.tyck.builtin;

        match ctor {
            IntCtor {
                width: IntWidth::I8,
                signed: false,
            } => builtin.int8,

            IntCtor {
                width: IntWidth::I16,
                signed: false,
            } => builtin.int16,

            IntCtor {
                width: IntWidth::I32,
                signed: false,
            } => builtin.int32,

            IntCtor {
                width: IntWidth::I64,
                signed: false,
            } => builtin.int64,

            IntCtor {
                width: IntWidth::I8,
                signed: true,
            } => builtin.unsigned8,

            IntCtor {
                width: IntWidth::I16,
                signed: true,
            } => builtin.unsigned16,

            IntCtor {
                width: IntWidth::I32,
                signed: true,
            } => builtin.unsigned32,

            IntCtor {
                width: IntWidth::I64,
                signed: true,
            } => builtin.unsigned64,
        }
    }

    fn int_lit_ty(&self, lit: &ast::IntLit) -> TyId {
        let builtin = &self.ctx.sema.tyck.builtin;

        match lit {
            ast::IntLit::I8(_) => builtin.int8,
            ast::IntLit::U8(_) => builtin.unsigned8,
            ast::IntLit::I16(_) => builtin.int16,
            ast::IntLit::U16(_) => builtin.unsigned16,
            ast::IntLit::I32(_) => builtin.int32,
            ast::IntLit::U32(_) => builtin.unsigned32,
            ast::IntLit::I64(_) => builtin.int64,
            ast::IntLit::U64(_) => builtin.unsigned64,
        }
    }

    fn lit_ty(&self, lit: &ast::PrimitiveLit) -> TyId {
        let builtin = &self.ctx.sema.tyck.builtin;

        match lit {
            ast::PrimitiveLit::Int(lit) => self.int_lit_ty(lit),

            ast::PrimitiveLit::Float(lit) => match lit {
                ast::FloatLit::F32(_) => builtin.float32,
                ast::FloatLit::F64(_) => builtin.float64,
            },

            ast::PrimitiveLit::String(_) => builtin.string,
            ast::PrimitiveLit::Char(_) => builtin.char,
            ast::PrimitiveLit::Bool(_) => builtin.bool,
            ast::PrimitiveLit::Null => builtin.null,
        }
    }

    fn check_lit_ty(
        &mut self,
        provenance: ConstrProvenance,
        lit: &ast::PrimitiveLit,
        expected: Option<TyId>,
    ) -> TyId {
        let ty_id = self.lit_ty(lit);

        self.check_ty(provenance, expected, ty_id)
    }

    fn repr(&self, ty_id: TyId) -> TyId {
        self.ctx.repr(ty_id)
    }

    fn solve_ty(&mut self, ty_id: TyId) -> Result<TyId> {
        if trace_enabled() {
            eprintln!("solve_ty(`{}`)", self.ctx.sema.format_ty(ty_id));
        }

        let vars = self.ctx.sema.tyck.var_occurrences[ty_id]
            .iter()
            .map(|&ty_id| self.ctx.sema.tyck.tys[ty_id].as_var().unwrap())
            .collect();
        let result = self.ctx.constrs.solve(self.ctx.sema, self.diag, vars);
        self.result = self.result.and(result);

        result.map(|()| self.repr(ty_id))
    }

    fn fn_sig(&self, def_id: DefId) -> &FnSig {
        &self.ctx.sema.tyck.sigs[def_id]
    }

    fn check_ty_arg_arity(&mut self, loc: &Loc, expected: usize, actual: usize) -> bool {
        if expected > actual {
            self.result = Err(SemaError);
            self.diag.emit(
                Diag::err()
                    .at(loc.clone())
                    .with_msg(format!(
                        "too many type arguments were provided: expected {expected}, got {actual}",
                    ))
                    .with_label(Label::primary(loc.clone()))
                    .build(),
            );

            false
        } else {
            true
        }
    }

    fn check_arg_arity(&mut self, loc: &Loc, expected: usize, actual: usize) {
        if expected != actual {
            self.result = Err(SemaError);
            self.diag.emit(
                Diag::err()
                    .at(loc.clone())
                    .with_msg(format!(
                        "foo {quantifier} arguments were provided: expected {expected}, got {actual}",
                        quantifier = if expected < actual { "many" } else { "few" },
                    ))
                    .with_label(Label::primary(loc.clone()))
                    .build()
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_enum_value_ty(
        &mut self,
        error_reported: &mut bool,
        enum_loc: &Loc,
        prev: &IntCtor,
        prev_variant: &'ast ast::EnumVariant,
        ctor: &IntCtor,
        ty_id: TyId,
        variant: &'ast ast::EnumVariant,
    ) -> (IntCtor, &'ast ast::EnumVariant) {
        if !*error_reported && prev.signed != ctor.signed {
            let prev_ty_id = self.int_ctor_ty(prev);

            *error_reported = true;
            self.result = Err(SemaError);
            self.diag.emit(
                Diag::err()
                    .at(enum_loc.clone())
                    .with_msg(format!(
                        "could not infer an underlying type for this enum: `{}` and `{}` are incompatible",
                        self.ctx.sema.format_ty(prev_ty_id),
                        self.ctx.sema.format_ty(ty_id),
                    ))
                    .with_label(Label::primary(variant.value_loc.clone()).with_msg(format!(
                        "this expression has type `{}`",
                        self.ctx.sema.format_ty(ty_id),
                    )))
                    .with_label(Label::secondary(prev_variant.value_loc.clone()).with_msg(
                        format!(
                            "this expression has type `{}`",
                            self.ctx.sema.format_ty(prev_ty_id)
                        ),
                    ))
                    .build(),
            );

            (prev.clone(), prev_variant)
        } else {
            let signed = ctor.signed;
            let (width, variant) = if prev.width < ctor.width {
                (ctor.width, variant)
            } else {
                (prev.width, prev_variant)
            };

            (IntCtor { signed, width }, variant)
        }
    }

    fn replace_with_reprs(&mut self) {
        fn recv_ty_id(recv: &mut Receiver) -> Option<&mut TyId> {
            match recv {
                Receiver::None => None,
                Receiver::Implicit(ty_id) | Receiver::Explicit(ty_id) => Some(ty_id),
            }
        }

        let mut exprs = mem::take(&mut self.ctx.sema.tyck.exprs);
        let mut ty_exprs = mem::take(&mut self.ctx.sema.tyck.ty_exprs);
        let mut def_tys = mem::take(&mut self.ctx.sema.tyck.def_tys);
        let mut call_info = mem::take(&mut self.ctx.sema.tyck.call_info);
        let mut call_sigs = mem::take(&mut self.ctx.sema.tyck.call_sigs);

        let ty_ids = exprs
            .values_mut()
            .chain(ty_exprs.values_mut())
            .chain(def_tys.values_mut())
            .chain(
                call_info
                    .values_mut()
                    .flat_map(|info| recv_ty_id(&mut info.recv)),
            )
            .chain(call_sigs.values_mut().flat_map(|sig| {
                recv_ty_id(&mut sig.recv)
                    .into_iter()
                    .chain(&mut sig.ty_args)
                    .chain(&mut sig.args)
                    .chain(iter::once(&mut sig.ret))
            }));

        for ty_id in ty_ids {
            *ty_id = self.repr(*ty_id);

            debug_assert!(
                !self.ctx.sema.tyck.tys[*ty_id].is_var(),
                "inference variable {} remained unsolved",
                self.ctx.sema.format_ty(*ty_id),
            );
        }

        self.ctx.sema.tyck.exprs = exprs;
        self.ctx.sema.tyck.ty_exprs = ty_exprs;
        self.ctx.sema.tyck.def_tys = def_tys;
        self.ctx.sema.tyck.call_info = call_info;
        self.ctx.sema.tyck.call_sigs = call_sigs;
    }
}

// The early type-checking phase: initializes type constructors to allow type-checking type
// expressions.
impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn early_tyck_decls(&mut self) {
        for file in self.ctx.sema.libsl.files.values() {
            for &decl_id in &file.decls {
                self.early_tyck_decl(decl_id);
            }
        }
    }

    fn early_tyck_decl(&mut self, decl_id: DeclId) {
        let decl = &self.ctx.sema.libsl.decls[decl_id];

        match &decl.kind {
            ast::DeclKind::Dummy => unreachable!(),
            ast::DeclKind::Import(_) => {}
            ast::DeclKind::Include(_) => {}
            ast::DeclKind::SemanticTy(d) => self.early_tyck_decl_semantic_ty(decl, d),
            ast::DeclKind::TyAlias(d) => self.early_tyck_decl_ty_alias(decl, d),
            ast::DeclKind::Struct(d) => self.early_tyck_decl_struct(decl, d),
            ast::DeclKind::Enum(d) => self.early_tyck_decl_enum(decl, d),
            ast::DeclKind::Annotation(d) => self.early_tyck_decl_annotation(decl, d),
            ast::DeclKind::Action(d) => self.early_tyck_decl_action(decl, d),
            ast::DeclKind::Automaton(d) => self.early_tyck_decl_automaton(decl, d),
            ast::DeclKind::Function(d) => self.early_tyck_decl_function(decl, d),
            ast::DeclKind::Variable(d) => self.early_tyck_decl_variable(decl, d),
            ast::DeclKind::State(d) => self.early_tyck_decl_state(decl, d),
            ast::DeclKind::Shift(d) => self.early_tyck_decl_shift(decl, d),
            ast::DeclKind::Constructor(d) => self.early_tyck_decl_constructor(decl, d),
            ast::DeclKind::Destructor(d) => self.early_tyck_decl_destructor(decl, d),
            ast::DeclKind::Proc(d) => self.early_tyck_decl_proc(decl, d),
            ast::DeclKind::Pred(d) => self.early_tyck_decl_pred(decl, d),
        }
    }

    fn early_tyck_decl_semantic_ty(
        &mut self,
        _decl: &'ast ast::Decl,
        _d: &'ast ast::DeclSemanticTy,
    ) {
        unimplemented!()
    }

    fn early_tyck_decl_ty_alias(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclTyAlias) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.ty_name.generics);
    }

    fn early_tyck_decl_struct(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclStruct) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.ty_name.generics);

        for &decl_id in &d.decls {
            self.early_tyck_decl(decl_id);
        }
    }

    fn early_tyck_decl_enum(&mut self, decl: &'ast ast::Decl, _d: &'ast ast::DeclEnum) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &[]);
    }

    fn early_tyck_decl_annotation(
        &mut self,
        _decl: &'ast ast::Decl,
        _d: &'ast ast::DeclAnnotation,
    ) {
        // do nothing.
    }

    fn early_tyck_decl_action(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAction) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.generics);
    }

    fn early_tyck_decl_automaton(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAutomaton) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.name.generics);

        for &decl_id in iter::chain(&d.constructor_variables, &d.decls) {
            self.early_tyck_decl(decl_id);
        }
    }

    fn early_tyck_decl_function(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclFunction) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.generics);
    }

    fn early_tyck_decl_variable(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclVariable) {
        // do nothing.
    }

    fn early_tyck_decl_state(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclState) {
        // do nothing.
    }

    fn early_tyck_decl_shift(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclShift) {
        // do nothing.
    }

    fn early_tyck_decl_constructor(
        &mut self,
        _decl: &'ast ast::Decl,
        _d: &'ast ast::DeclConstructor,
    ) {
        // do nothing.
    }

    fn early_tyck_decl_destructor(
        &mut self,
        _decl: &'ast ast::Decl,
        _d: &'ast ast::DeclDestructor,
    ) {
        // do nothing.
    }

    fn early_tyck_decl_proc(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclProc) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.generics);
    }

    fn early_tyck_decl_pred(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclPred) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        self.register_parametrized_entity(def_id, &d.generics);
    }

    fn register_parametrized_entity(&mut self, def_id: DefId, generic_decls: &[ast::Generic]) {
        let generics = &self.ctx.sema.name_res.generics[def_id];
        debug_assert_eq!(generics.len(), generic_decls.len());

        for &generic in generics {
            let ty_id = self
                .ctx
                .sema
                .tyck
                .make_param_for(&self.ctx.sema.name_res, generic);
            self.ctx.sema.tyck.def_tys.insert(generic, ty_id);
        }
    }

    fn check_elided_variable_ty(&mut self, decl_id: DeclId) -> Result {
        let def_id = self.ctx.sema.name_res.decl_defs[decl_id];
        let def = self.ctx.sema.name_res.def::<DefVariable>(def_id);

        let what = match def.kind {
            VariableKind::Global => "global variable",
            VariableKind::Local { .. } => return Ok(()),
            VariableKind::Field { .. } => "field",
            VariableKind::ConstructorVar { .. } => unreachable!(),
            VariableKind::Param { .. } => unreachable!(),
            VariableKind::EnumVariant { .. } => return Ok(()),
        };

        let Def { name, loc, .. } = &self.ctx.sema.name_res.defs[def_id];

        self.result = Err(SemaError);
        self.diag.emit(
            Diag::err()
                .at(loc.clone())
                .with_msg(format!("{what} `{name}` must have an explicit type"))
                .with_label(Label::primary(loc.clone()))
                .build(),
        );

        Err(SemaError)
    }
}

// The declaration type-checking phase: assigns types to globally visible entities, such as
// variables and functions.
impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn tyck_decls(&mut self, ty_aliases: &mut Vec<DeclId>) {
        for file in self.ctx.sema.libsl.files.values() {
            for &decl_id in &file.decls {
                self.tyck_decl(decl_id);

                if matches!(
                    self.ctx.sema.libsl.decls[decl_id].kind,
                    ast::DeclKind::TyAlias(_)
                ) {
                    ty_aliases.push(decl_id);
                }
            }
        }
    }

    fn tyck_decl(&mut self, decl_id: DeclId) {
        let decl = &self.ctx.sema.libsl.decls[decl_id];

        match &decl.kind {
            ast::DeclKind::Dummy => unreachable!(),
            ast::DeclKind::Import(_) => {}
            ast::DeclKind::Include(_) => {}
            ast::DeclKind::SemanticTy(d) => self.tyck_decl_semantic_ty(decl, d),
            ast::DeclKind::TyAlias(d) => self.tyck_decl_ty_alias(decl, d),
            ast::DeclKind::Struct(d) => self.tyck_decl_struct(decl, d),
            ast::DeclKind::Enum(d) => self.tyck_decl_enum(decl, d),
            ast::DeclKind::Annotation(d) => self.tyck_decl_annotation(decl, d),
            ast::DeclKind::Action(d) => self.tyck_decl_action(decl, d),
            ast::DeclKind::Automaton(d) => self.tyck_decl_automaton(decl, d),
            ast::DeclKind::Function(d) => self.tyck_decl_function(decl, d),
            ast::DeclKind::Variable(d) => self.tyck_decl_variable(decl, d),
            ast::DeclKind::State(d) => self.tyck_decl_state(decl, d),
            ast::DeclKind::Shift(d) => self.tyck_decl_shift(decl, d),
            ast::DeclKind::Constructor(d) => self.tyck_decl_constructor(decl, d),
            ast::DeclKind::Destructor(d) => self.tyck_decl_destructor(decl, d),
            ast::DeclKind::Proc(d) => self.tyck_decl_proc(decl, d),
            ast::DeclKind::Pred(d) => self.tyck_decl_pred(decl, d),
        }
    }

    fn tyck_decl_semantic_ty(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclSemanticTy) {
        unimplemented!()
    }

    fn tyck_decl_ty_alias(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclTyAlias) {
        // do nothing.
    }

    fn tyck_decl_struct(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclStruct) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ctor_def_id = self.ctx.sema.name_res.def::<DefStruct>(def_id).ctor_def_id;

        for &decl_id in &d.decls {
            self.tyck_decl(decl_id);
        }

        let fields = self
            .ctx
            .sema
            .name_res
            .def::<DefStruct>(def_id)
            .fields
            .clone();
        let ctor_params = self
            .ctx
            .sema
            .name_res
            .def::<DefFunction>(ctor_def_id)
            .params
            .clone();

        for (field, param) in iter::zip(fields, ctor_params) {
            let ty_id = self.ctx.sema.tyck.def_tys[field];
            self.ctx.sema.tyck.def_tys.insert(param, ty_id);
        }

        let generics = self.ctx.def_generic_tys(def_id).collect();
        let ret_ty_id = self.ctx.sema.tyck.add_ctor_ty(def_id, generics);
        self.register_fn_sig::<DefFunction>(ctor_def_id, None, |def| &def.params, Some(ret_ty_id));
        self.tyck_special_fn_params(ctor_def_id);
    }

    fn tyck_decl_enum(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclEnum) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let mut common_ty: Option<(IntCtor, &ast::EnumVariant)> = None;
        let mut error_reported = false;

        for variant in &d.variants {
            let ty_id = self.int_lit_ty(&variant.value);
            let ctor = self.ctx.sema.tyck.tys[ty_id].as_constructed().unwrap().ctor;
            let ctor = self
                .ctx
                .sema
                .name_res
                .def::<BuiltinTyCtor>(ctor)
                .as_int()
                .unwrap()
                .clone();

            common_ty = Some(if let Some(common_ty) = common_ty {
                let (prev, prev_variant) = &common_ty;

                self.check_enum_value_ty(
                    &mut error_reported,
                    &d.ty_name.loc,
                    prev,
                    prev_variant,
                    &ctor,
                    ty_id,
                    variant,
                )
            } else {
                (ctor, variant)
            });
        }

        let common_ty = common_ty.map_or_else(
            || self.ctx.sema.tyck.builtin.int32,
            |(ctor, _)| self.int_ctor_ty(&ctor),
        );

        self.ctx.sema.tyck.underlying_tys.insert(def_id, common_ty);
        // FIXME: make enums non-generic!
        let ty_id = self.ctx.sema.tyck.add_ctor_ty(def_id, vec![]);

        for &variant in &self.ctx.sema.name_res.def::<DefEnum>(def_id).variants {
            self.ctx.sema.tyck.def_tys.insert(variant, ty_id);
        }
    }

    fn tyck_decl_annotation(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAnnotation) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];

        self.tyck_params(
            def_id,
            d.params.iter().map(|param| param.ty_expr),
            |def: &DefAnnotation| &def.params,
        );

        let mut min_arity: Option<usize> = None;
        let mut missing_default = None;
        let mut required_params = vec![];

        for (idx, param) in d.params.iter().enumerate() {
            min_arity = match (min_arity, param.default.is_some()) {
                (Some(_), true) => {
                    // a default is provided for a consecutive parameter — ok.
                    min_arity
                }

                (Some(min_arity), false) => {
                    // a parameter without a default value after optional parameters start — error.
                    self.result = Err(SemaError);

                    missing_default
                        .get_or_insert_with(|| {
                            Diag::err()
                                .at(param.name.loc.clone())
                                .with_msg("missing default parameter value")
                                .with_label(
                                    Label::secondary(d.params[min_arity].name.loc.clone())
                                        .with_msg("this parameter has a default value"),
                                )
                                .with_note("once a parameter is declared as optional, all consecutive parameters must provide a default as well")
                                .build()
                        })
                        .labels
                        .push(Label::primary(param.name.loc.clone()));

                    Some(min_arity)
                }

                (None, true) => {
                    // this is the first optional parameter we've found — record that.
                    Some(idx)
                }

                (None, false) => {
                    // no default values yet — ok.
                    required_params
                        .push(self.ctx.sema.name_res.def::<DefAnnotation>(def_id).params[idx]);

                    None
                }
            };
        }

        self.ctx
            .sema
            .tyck
            .required_annotation_params
            .insert(def_id, required_params);

        self.ctx
            .sema
            .tyck
            .annotation_arities
            .insert(def_id, min_arity.unwrap_or(d.params.len())..=d.params.len());

        self.register_fn_sig::<DefAnnotation>(def_id, None, |def| &def.params, None);
    }

    fn tyck_decl_action(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAction) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];

        self.tyck_params(
            def_id,
            d.params.iter().map(|param| param.ty_expr),
            |def: &DefAction| &def.params,
        );

        let ret = self.tyck_ret_ty_expr(d.ret_ty_expr);
        self.register_fn_sig::<DefAction>(def_id, None, |def| &def.params, Some(ret));
    }

    fn tyck_decl_automaton(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAutomaton) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];

        for &decl_id in &d.constructor_variables {
            self.tyck_decl(decl_id);
        }

        let underlying = self.tyck_ty_expr(d.ty_expr);
        self.ctx.sema.tyck.underlying_tys.insert(def_id, underlying);

        let ty_params = self.ctx.def_generic_tys(def_id).collect::<Vec<_>>();
        let ty_id = self.ctx.sema.tyck.add_ctor_ty(def_id, ty_params.clone());

        self.ctx.sema.tyck.sigs.insert(
            def_id,
            FnSig {
                recv: None,
                generics: ty_params,
                params: vec![underlying],
                ret: Some(ty_id),
            },
        );

        for &decl_id in &d.decls {
            self.tyck_decl(decl_id);
        }
    }

    fn tyck_decl_function(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclFunction) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ret = self.tyck_ret_ty_expr(d.ret_ty_expr);
        self.tyck_fn_decl(def_id, d.params.iter().map(|param| param.ty_expr), ret);
    }

    fn tyck_decl_variable(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclVariable) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];

        let ty_id = match d.ty_expr {
            Some(ty_expr) => self.tyck_ty_expr(ty_expr),

            None if self.check_elided_variable_ty(decl.id).is_ok() => {
                self.ctx.fresh_var(VarProvenance::Var(def_id))
            }

            None => self.ctx.sema.tyck.builtin.error,
        };

        self.ctx.sema.tyck.def_tys.insert(def_id, ty_id);
    }

    fn tyck_decl_state(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclState) {
        // do nothing.
    }

    fn tyck_decl_shift(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclShift) {
        // do nothing.
    }

    fn tyck_decl_constructor(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclConstructor) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ret = self.tyck_ret_ty_expr(d.ret_ty_expr);
        self.tyck_fn_decl(def_id, d.params.iter().map(|param| param.ty_expr), ret);
    }

    fn tyck_decl_destructor(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclDestructor) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ret = self.tyck_ret_ty_expr(d.ret_ty_expr);
        self.tyck_fn_decl(def_id, d.params.iter().map(|param| param.ty_expr), ret);
    }

    fn tyck_decl_proc(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclProc) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ret = self.tyck_ret_ty_expr(d.ret_ty_expr);
        self.tyck_fn_decl(def_id, d.params.iter().map(|param| param.ty_expr), ret);
    }

    fn tyck_decl_pred(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclPred) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let ret = self.ctx.sema.tyck.builtin.bool;
        self.tyck_fn_decl(def_id, d.params.iter().map(|param| param.ty_expr), ret);
    }

    fn tyck_ty_expr(&mut self, ty_expr_id: TyExprId) -> TyId {
        let ty_expr = &self.ctx.sema.libsl.ty_exprs[ty_expr_id];

        match &ty_expr.kind {
            ast::TyExprKind::Dummy => unreachable!(),
            ast::TyExprKind::PrimitiveLit(t) => self.tyck_ty_expr_primitive_lit(ty_expr, t),
            ast::TyExprKind::Name(t) => self.tyck_ty_expr_name(ty_expr, t),
            ast::TyExprKind::Pointer(t) => self.tyck_ty_expr_pointer(ty_expr, t),
            ast::TyExprKind::Intersection(t) => self.tyck_ty_expr_intersection(ty_expr, t),
            ast::TyExprKind::Union(t) => self.tyck_ty_expr_union(ty_expr, t),
        }

        self.ctx.sema.tyck.ty_exprs[ty_expr_id]
    }

    fn tyck_ty_expr_primitive_lit(
        &mut self,
        ty_expr: &'ast ast::TyExpr,
        t: &'ast ast::TyExprPrimitiveLit,
    ) {
        let ty_id = self.lit_ty(&t.lit);
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ty_expr_name(&mut self, ty_expr: &'ast ast::TyExpr, t: &'ast ast::TyExprName) {
        let ty_args = t
            .generics
            .as_deref()
            .unwrap_or_default()
            .iter()
            .map(|arg| self.tyck_ty_arg(arg))
            .collect::<Vec<_>>();

        let def_id = self.ctx.sema.name_res.ty_expr_names[ty_expr.id];
        let def_id = self.ctx.sema.name_res.resolve_import(def_id);

        match &self.ctx.sema.name_res.defs[def_id].kind {
            DefKind::Dummy => unreachable!(),
            DefKind::Import(_) => unreachable!(),
            DefKind::BuiltinCtor(_) => {}
            DefKind::SemanticTy(_) => {}
            DefKind::SemanticTyEnumValue { .. } => unreachable!(),
            DefKind::TyAlias(_) => {
                return self.tyck_ty_expr_name_alias(ty_expr, t, ty_args, def_id);
            }
            DefKind::Struct(_) => {}
            DefKind::Enum(_) => {}
            DefKind::Annotation(_) => unreachable!(),
            DefKind::Action(_) => unreachable!(),
            DefKind::Automaton(_) => {}
            DefKind::Function(_) => unreachable!(),
            DefKind::Variable(_) => unreachable!(),
            DefKind::State(_) => unreachable!(),
            DefKind::TyVariable(_) => {
                return self.tyck_ty_expr_name_ty_var(ty_expr, t, ty_args, def_id);
            }
            DefKind::Pred(_) => unreachable!(),
        }

        if !self.check_ty_arg_arity(
            &ty_expr.loc,
            self.ctx.sema.name_res.generics[def_id].len(),
            ty_args.len(),
        ) {
            self.ctx
                .sema
                .tyck
                .ty_exprs
                .insert(ty_expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        }

        // TODO: constraints.
        let ty_id = self.ctx.sema.tyck.add_ctor_ty(def_id, ty_args);
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ty_expr_name_alias(
        &mut self,
        ty_expr: &'ast ast::TyExpr,
        _t: &'ast ast::TyExprName,
        ty_args: Vec<TyId>,
        def_id: DefId,
    ) {
        let def = self.ctx.sema.name_res.def::<DefTyAlias>(def_id);

        if self.aliases_in_progress.contains(&def_id) {
            let decl = &self.ctx.sema.libsl.decls[def.decl_id];
            let ast::DeclKind::TyAlias(d) = &decl.kind else {
                unreachable!()
            };

            self.result = Err(SemaError);
            let loc = &self.ctx.sema.libsl.ty_exprs[d.ty_expr].loc;
            self.diag.emit(
                Diag::err()
                    .at(loc.clone())
                    .with_msg(format!(
                        "type alias `{}` refers to itself in its definition",
                        self.ctx.sema.name_res.defs[def_id].name,
                    ))
                    .with_label(Label::primary(loc.clone()))
                    .with_label(Label::secondary(ty_expr.loc.clone()).with_msg("used here"))
                    .build(),
            );

            self.ctx
                .sema
                .tyck
                .ty_exprs
                .insert(ty_expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        }

        // if this method is called during type alias type-checking, we recurse here.
        let ty_alias_ty_id = self.tyck_ty_alias(def.decl_id);

        if !self.check_ty_arg_arity(
            &ty_expr.loc,
            self.ctx.sema.name_res.generics[def_id].len(),
            ty_args.len(),
        ) {
            self.ctx
                .sema
                .tyck
                .ty_exprs
                .insert(ty_expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        }

        let ty_param_map =
            iter::zip(self.ctx.def_generic_tys(def_id), ty_args.iter().copied()).collect();
        let ty_id = self.ctx.sema.tyck.subst(ty_alias_ty_id, &ty_param_map);
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ty_expr_name_ty_var(
        &mut self,
        ty_expr: &'ast ast::TyExpr,
        _t: &'ast ast::TyExprName,
        ty_args: Vec<TyId>,
        def_id: DefId,
    ) {
        if !ty_args.is_empty() {
            self.result = Err(SemaError);
            self.diag.emit(
                Diag::err()
                    .at(ty_expr.loc.clone())
                    .with_msg("type parameter cannot have type arguments")
                    .with_label(
                        Label::primary(ty_expr.loc.clone()).with_msg("refers to a type parameter"),
                    )
                    .build(),
            );

            self.ctx
                .sema
                .tyck
                .ty_exprs
                .insert(ty_expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        }

        let ty_id = self.ctx.sema.tyck.def_tys[def_id];
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ty_expr_pointer(&mut self, ty_expr: &'ast ast::TyExpr, t: &'ast ast::TyExprPointer) {
        let base = self.tyck_ty_expr(t.base);
        let ty_id = self
            .ctx
            .sema
            .tyck
            .add_ctor_ty(self.ctx.sema.name_res.prelude_defs.pointer, vec![base]);
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ty_expr_intersection(
        &mut self,
        _ty_expr: &'ast ast::TyExpr,
        _t: &'ast ast::TyExprIntersection,
    ) {
        unimplemented!()
    }

    fn tyck_ty_expr_union(&mut self, ty_expr: &'ast ast::TyExpr, t: &'ast ast::TyExprUnion) {
        let elems = &[self.tyck_ty_expr(t.lhs), self.tyck_ty_expr(t.rhs)];
        let ty_id = self.ctx.sema.tyck.ty_union(elems);
        self.ctx.sema.tyck.ty_exprs.insert(ty_expr.id, ty_id);
    }

    fn tyck_ret_ty_expr(&mut self, ret_ty_expr: Option<TyExprId>) -> TyId {
        match ret_ty_expr {
            Some(ty_expr_id) => self.tyck_ty_expr(ty_expr_id),
            None => self.ctx.sema.tyck.builtin.void,
        }
    }

    fn tyck_params<T: DefKindProject>(
        &mut self,
        def_id: DefId,
        param_ty_exprs: impl Iterator<Item = TyExprId>,
        param_defs: impl FnOnce(&T) -> &[DefId],
    ) {
        let param_tys = param_ty_exprs
            .map(|ty_expr_id| self.tyck_ty_expr(ty_expr_id))
            .collect::<Vec<_>>();

        let def: &T = self.ctx.sema.name_res.def(def_id);

        for (&param_def_id, ty_id) in iter::zip(param_defs(def), param_tys) {
            self.ctx.sema.tyck.def_tys.insert(param_def_id, ty_id);
        }
    }

    fn register_fn_sig<T: DefKindProject>(
        &mut self,
        def_id: DefId,
        recv: Option<DefId>,
        params: impl FnOnce(&T) -> &[DefId],
        ret: Option<TyId>,
    ) {
        let def = self.ctx.sema.name_res.def(def_id);
        let params = params(def);

        let params = params
            .iter()
            .map(|&param| self.ctx.sema.tyck.def_tys[param])
            .collect();

        let generics = self.ctx.def_generic_tys(def_id).collect();

        self.ctx.sema.tyck.sigs.insert(
            def_id,
            FnSig {
                recv,
                generics,
                params,
                ret,
            },
        );
    }

    fn tyck_fn_decl(
        &mut self,
        def_id: DefId,
        param_ty_exprs: impl Iterator<Item = TyExprId>,
        ret: TyId,
    ) {
        let def = self.ctx.sema.name_res.def::<DefFunction>(def_id);
        let recv = if def.is_static { None } else { def.kind.of() };
        self.tyck_params(def_id, param_ty_exprs, |def: &DefFunction| &def.params);
        self.register_fn_sig::<DefFunction>(def_id, recv, |def| &def.params, Some(ret));
        self.tyck_special_fn_params(def_id);
    }

    fn tyck_special_fn_params(&mut self, def_id: DefId) {
        if let Some(this_def_id) = self
            .ctx
            .sema
            .name_res
            .def::<DefFunction>(def_id)
            .this_def_id
        {
            let this_ty_id = self.function_recv(def_id, ReplaceTyArgs::No).unwrap();
            self.ctx.sema.tyck.def_tys.insert(this_def_id, this_ty_id);
        }

        if let Some(result_def_id) = self
            .ctx
            .sema
            .name_res
            .def::<DefFunction>(def_id)
            .result_def_id
        {
            let ret_ty_id = self.ctx.sema.tyck.sigs[def_id].ret.unwrap();
            self.ctx.sema.tyck.def_tys.insert(result_def_id, ret_ty_id);
        }
    }
}

// The type alias type-checking phase.
impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn tyck_ty_aliases(&mut self, ty_aliases: &[DeclId]) {
        for &decl_id in ty_aliases {
            self.tyck_ty_alias(decl_id);
        }
    }

    fn tyck_ty_alias(&mut self, decl_id: DeclId) -> TyId {
        let def_id = self.ctx.sema.name_res.decl_defs[decl_id];

        if let Some(&ty_id) = self.ctx.sema.tyck.underlying_tys.get(def_id) {
            return ty_id;
        }

        self.aliases_in_progress.push(def_id);
        let decl = &self.ctx.sema.libsl.decls[decl_id];
        let ast::DeclKind::TyAlias(d) = &decl.kind else {
            unreachable!()
        };

        let ty_id = self.tyck_ty_expr(d.ty_expr);
        self.ctx.sema.tyck.underlying_tys.insert(def_id, ty_id);

        {
            let last_def_id = self.aliases_in_progress.pop().unwrap();
            debug_assert_eq!(def_id, last_def_id);
        }

        ty_id
    }
}

// The main type-checking phase.
impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn tyck_decl_bodies(&mut self) {
        for file in self.ctx.sema.libsl.files.values() {
            for &decl_id in &file.decls {
                self.tyck_decl_body(decl_id);
            }
        }
    }

    fn tyck_decl_body(&mut self, decl_id: DeclId) {
        let decl = &self.ctx.sema.libsl.decls[decl_id];

        match &decl.kind {
            ast::DeclKind::Dummy => unreachable!(),
            ast::DeclKind::Import(_) => {}
            ast::DeclKind::Include(_) => {}
            ast::DeclKind::SemanticTy(d) => self.tyck_decl_semantic_ty_body(decl, d),
            ast::DeclKind::TyAlias(d) => self.tyck_decl_ty_alias_body(decl, d),
            ast::DeclKind::Struct(d) => self.tyck_decl_struct_body(decl, d),
            ast::DeclKind::Enum(d) => self.tyck_decl_enum_body(decl, d),
            ast::DeclKind::Annotation(d) => self.tyck_decl_annotation_body(decl, d),
            ast::DeclKind::Action(d) => self.tyck_decl_action_body(decl, d),
            ast::DeclKind::Automaton(d) => self.tyck_decl_automaton_body(decl, d),
            ast::DeclKind::Function(d) => self.tyck_decl_function_body(decl, d),
            ast::DeclKind::Variable(d) => self.tyck_decl_variable_body(decl, d),
            ast::DeclKind::State(d) => self.tyck_decl_state_body(decl, d),
            ast::DeclKind::Shift(d) => self.tyck_decl_shift_body(decl, d),
            ast::DeclKind::Constructor(d) => self.tyck_decl_constructor_body(decl, d),
            ast::DeclKind::Destructor(d) => self.tyck_decl_destructor_body(decl, d),
            ast::DeclKind::Proc(d) => self.tyck_decl_proc_body(decl, d),
            ast::DeclKind::Pred(d) => self.tyck_decl_pred_body(decl, d),
        }
    }

    fn tyck_expr(&mut self, expr_id: ExprId, ctx: ExprCkCtx) -> TyId {
        let expr = &self.ctx.sema.libsl.exprs[expr_id];

        match &expr.kind {
            ast::ExprKind::Dummy => unreachable!(),
            ast::ExprKind::PrimitiveLit(e) => self.tyck_expr_primitive_lit(expr, e, ctx),
            ast::ExprKind::ArrayLit(e) => self.tyck_expr_array_lit(expr, e, ctx),
            ast::ExprKind::SetLit(e) => self.tyck_expr_set_lit(expr, e, ctx),
            ast::ExprKind::Call(e) => self.tyck_expr_call(expr, e, ctx),
            ast::ExprKind::ActionCall(e) => self.tyck_expr_action_call(expr, e, ctx),
            ast::ExprKind::Instantiate(e) => self.tyck_expr_instantiate(expr, e, ctx),
            ast::ExprKind::Name(e) => self.tyck_expr_name(expr, e, ctx),
            ast::ExprKind::Prev(e) => self.tyck_expr_prev(expr, e, ctx),
            ast::ExprKind::Field(e) => self.tyck_expr_field(expr, e, ctx),
            ast::ExprKind::Deref(e) => self.tyck_expr_deref(expr, e, ctx),
            ast::ExprKind::Index(e) => self.tyck_expr_index(expr, e, ctx),
            ast::ExprKind::HasConcept(e) => self.tyck_expr_has_concept(expr, e, ctx),
            ast::ExprKind::Cast(e) => self.tyck_expr_cast(expr, e, ctx),
            ast::ExprKind::TyCompare(e) => self.tyck_expr_ty_compare(expr, e, ctx),
            ast::ExprKind::Unary(e) => self.tyck_expr_unary(expr, e, ctx),
            ast::ExprKind::Binary(e) => self.tyck_expr_binary(expr, e, ctx),
        }

        self.ctx.sema.tyck.exprs[expr_id]
    }

    fn check_ty(
        &mut self,
        provenance: ConstrProvenance,
        expected: Option<TyId>,
        actual: TyId,
    ) -> TyId {
        if let Some(expected) = expected {
            if self.constr_coerce(actual, expected, provenance).is_ok() {
                self.repr(expected)
            } else {
                self.ctx.sema.tyck.builtin.error
            }
        } else {
            actual
        }
    }

    fn tyck_ty_arg(&mut self, ty_arg: &'ast ast::TyArg) -> TyId {
        match ty_arg {
            ast::TyArg::TyExpr(variance, ty_expr_id) => {
                let ty_id = self.tyck_ty_expr(*ty_expr_id);

                match variance {
                    Some(ast::Variance::Invariant) | None => ty_id,

                    Some(ast::Variance::Covariant) => unimplemented!(),
                    Some(ast::Variance::Contravariant) => unimplemented!(),
                }
            }

            ast::TyArg::Wildcard(_) => unimplemented!(),
        }
    }

    fn tyck_op_expr<O: Op>(
        &mut self,
        expr: &'ast ast::Expr,
        ctx: ExprCkCtx,
        op: O,
        args: &[TyId],
        arg_loc: impl Fn(&Sema<'_>, usize) -> Loc,
        mut candidates: Vec<OpFnSigProvider<O>>,
    ) {
        candidates.retain(|candidate| {
            self.ctx.is_function_applicable(
                candidate,
                &Default::default(),
                &Receiver::None,
                args,
                &[],
            )
        });

        let Ok(overload) = self.select_overload(
            &candidates,
            &OpOverloadDiagProvider::new(op, &expr.loc, args, arg_loc),
        ) else {
            self.ctx
                .sema
                .tyck
                .exprs
                .insert(expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        };

        self.ctx
            .sema
            .tyck
            .operators
            .insert(expr.id, overload.overload.clone());

        let sig = overload.fn_sig();

        let (call_sig, _, result) = self.ctx.add_call_constraints(
            self.diag,
            &expr.loc,
            ConstrProvenance::Expr(expr.id),
            sig,
            Receiver::None,
            &[],
            args,
        );

        self.result = self.result.and(result);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, call_sig.ret);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
        self.ctx.sema.tyck.call_sigs.insert(expr.id, call_sig);
    }

    fn make_missing_args_err(loc: Loc, missing_args: &[String]) -> Diag {
        Diag::err()
            .at(loc.clone())
            .with_msg(match missing_args {
                [] => unreachable!(),
                [name] => {
                    format!("no argument is provided for the parameter `{name}`")
                }

                _ => {
                    format!(
                        "no arguments are provided for the parameters {}",
                        format_list(missing_args, |f, name| write!(f, "`{name}`")),
                    )
                }
            })
            .with_label(Label::primary(loc))
            .build()
    }

    fn make_wrong_field_base_ty_err(&self, loc: Loc, base_expr: ExprId, base_ty: TyId) -> Diag {
        let base_loc = self.ctx.sema.libsl.exprs[base_expr].loc.clone();

        Diag::err()
            .at(loc)
            .with_msg(format_args!(
                "cannot access a field of `{}`",
                self.ctx.sema.format_ty(base_ty),
            ))
            .with_label(Label::primary(base_loc).with_msg(format_args!(
                "this expression has type `{}`, which has no fields",
                self.ctx.sema.format_ty(base_ty),
            )))
            .build()
    }

    fn try_resolve_expr_name(&self, mut scope_id: ScopeId, name: &str) -> Option<ResolvedName> {
        loop {
            let scope = &self.ctx.sema.name_res.scopes[scope_id];

            let kind = match scope.kind {
                ScopeKind::Instance(_) => ResolvedNameKind::ImplicitField,
                _ => ResolvedNameKind::Var,
            };

            if let Some(def_id) = self
                .ctx
                .sema
                .name_res
                .try_resolve_local(scope_id, Ns::Var, name)
            {
                return Some(ResolvedName {
                    kind,
                    def_id: self.ctx.sema.name_res.resolve_import(def_id),
                });
            }

            scope_id = scope.parent?;
        }
    }

    fn resolve_expr_name(
        &mut self,
        scope_id: ScopeId,
        name: &ast::Name,
        search_tys: bool,
    ) -> Result<ResolvedName> {
        let loc = &name.loc;
        let name = name.to_string();

        if let Some(res) = self.try_resolve_expr_name(scope_id, &name) {
            return Ok(res);
        }

        if search_tys
            && let Some(def_id) = self.ctx.sema.name_res.try_resolve(scope_id, Ns::Ty, &name)
            && let def_id = self.ctx.sema.name_res.resolve_import(def_id)
            && let Some(&scope_id) = self.ctx.sema.name_res.def_member_scopes.get(def_id)
        {
            return Ok(ResolvedName {
                kind: ResolvedNameKind::MemberScope(scope_id),
                def_id,
            });
        }

        self.result = Err(SemaError);
        self.diag
            .emit(NameRes::make_unresolved_name_error(&name, loc.clone()));

        Err(SemaError)
    }

    fn check_assignable(&mut self, stmt: &'ast ast::Stmt, lhs: ExprId) {
        let assignment = &self.ctx.sema.tyck.assignments[stmt.id];

        match *assignment {
            AssignmentKind::Var(def_id) | AssignmentKind::Field { def_id, .. } => {
                let def = self.ctx.sema.name_res.def::<DefVariable>(def_id);

                if !def.mutable {
                    let loc = &self.ctx.sema.libsl.exprs[lhs].loc;
                    let var_loc = self.ctx.sema.name_res.defs[def_id].loc.clone();
                    let var_kind = if matches!(assignment, AssignmentKind::Var(_)) {
                        "variable"
                    } else {
                        "field"
                    };

                    self.result = Err(SemaError);
                    self.diag.emit(
                        Diag::err()
                            .at(loc.clone())
                            .with_msg(format!("cannot assign to immutable {var_kind}"))
                            .with_label(Label::primary(loc.clone()))
                            .with_label(
                                Label::secondary(var_loc)
                                    .with_msg(format!("{var_kind} defined here")),
                            )
                            .build(),
                    );
                }
            }

            AssignmentKind::Index => {
                // always assignable.
            }
        }
    }

    fn ty_param_map_from_args(
        &self,
        generics: &[DefId],
        args: &[TyId],
    ) -> SparseSecondaryMap<TyId, TyId> {
        generics
            .iter()
            .map(|&def_id| self.ctx.sema.tyck.def_tys[def_id])
            .zip(args.iter().copied())
            .collect()
    }

    fn outer_recv_for_def(
        &mut self,
        def_id: DefId,
        replace_ty_args: ReplaceTyArgs,
    ) -> Option<TyId> {
        match &self.ctx.sema.name_res.defs[def_id].kind {
            DefKind::Dummy => unreachable!(),
            DefKind::Import(_) => None,
            DefKind::BuiltinCtor(_) => None,
            DefKind::SemanticTy(_) => None,
            DefKind::SemanticTyEnumValue { .. } => None,
            DefKind::TyAlias(_) => None,
            DefKind::Struct(_) => None,
            DefKind::Enum(_) => None,
            DefKind::Annotation(_) => None,
            DefKind::Action(_) => None,
            DefKind::Automaton(_) => None,
            DefKind::Function(_) => self.function_recv(def_id, replace_ty_args),
            DefKind::Variable(_) => self.variable_recv(def_id, replace_ty_args),
            DefKind::State(def) => {
                Some(self.ctx.make_recv_ty(def.automaton_def_id, replace_ty_args))
            }

            DefKind::TyVariable(def) => match def.kind {
                TyVariableKind::TyParam { of, .. } => self.recv_inside_def(of, replace_ty_args),
            },

            DefKind::Pred(def) => self.function_recv(def.func_def_id, replace_ty_args),
        }
    }

    fn recv_inside_def(&mut self, def_id: DefId, replace_ty_args: ReplaceTyArgs) -> Option<TyId> {
        match &self.ctx.sema.name_res.defs[def_id].kind {
            DefKind::Dummy => unreachable!(),
            DefKind::Import(_) => None,
            DefKind::BuiltinCtor(_) => None,
            DefKind::SemanticTy(_) => None,
            DefKind::SemanticTyEnumValue { .. } => None,
            DefKind::TyAlias(_) => None,
            DefKind::Struct(_) => Some(self.ctx.make_recv_ty(def_id, replace_ty_args)),
            DefKind::Enum(_) => None,
            DefKind::Annotation(_) => None,
            DefKind::Action(_) => None,
            DefKind::Automaton(_) => Some(self.ctx.make_recv_ty(def_id, replace_ty_args)),
            DefKind::Function(_) => self.outer_recv_for_def(def_id, replace_ty_args),
            DefKind::Variable(_) => self.outer_recv_for_def(def_id, replace_ty_args),
            DefKind::State(_) => self.outer_recv_for_def(def_id, replace_ty_args),
            DefKind::TyVariable(_) => self.outer_recv_for_def(def_id, replace_ty_args),
            DefKind::Pred(_) => self.outer_recv_for_def(def_id, replace_ty_args),
        }
    }

    fn function_recv(&mut self, def_id: DefId, replace_ty_args: ReplaceTyArgs) -> Option<TyId> {
        match self.ctx.sema.name_res.def::<DefFunction>(def_id).kind {
            FunctionKind::Fun { of }
            | FunctionKind::Proc { of, .. }
            | FunctionKind::Pred { of } => of.map(|of| self.ctx.make_recv_ty(of, replace_ty_args)),

            FunctionKind::Constructor { of } | FunctionKind::Destructor { of } => {
                Some(self.ctx.make_recv_ty(of, replace_ty_args))
            }
        }
    }

    fn variable_recv(&mut self, def_id: DefId, replace_ty_args: ReplaceTyArgs) -> Option<TyId> {
        match self.ctx.sema.name_res.def::<DefVariable>(def_id).kind {
            VariableKind::Global => None,
            VariableKind::Local { of, .. } => self.function_recv(of, replace_ty_args),
            VariableKind::Field { of, .. } => Some(self.ctx.make_recv_ty(of, replace_ty_args)),
            VariableKind::ConstructorVar { of, .. } => {
                Some(self.ctx.make_recv_ty(of, replace_ty_args))
            }
            VariableKind::Param { of, .. } => self.function_recv(of, replace_ty_args),
            VariableKind::EnumVariant { of, .. } => {
                Some(self.ctx.make_recv_ty(of, replace_ty_args))
            }
        }
    }

    fn annotation_recv(
        &mut self,
        annotation_id: AnnotationId,
        replace_ty_args: ReplaceTyArgs,
    ) -> Option<TyId> {
        match self.ctx.sema.name_res.annotations[annotation_id].entity {
            AnnotatedEntity::Def(def_id) => self.outer_recv_for_def(def_id, replace_ty_args),
        }
    }

    fn expr_recv(&mut self, expr_id: ExprId, replace_ty_args: ReplaceTyArgs) -> Option<TyId> {
        match self.ctx.sema.name_res.exprs[expr_id].kind {
            ExprCtxKind::EnumSemanticTyValue(_) => None,
            ExprCtxKind::AnnotationParam(_) => None,

            ExprCtxKind::AnnotationArg { annotation_id, .. } => {
                self.annotation_recv(annotation_id, replace_ty_args)
            }

            ExprCtxKind::VariableInit(def_id) => self.variable_recv(def_id, replace_ty_args),
            ExprCtxKind::FunctionBody(def_id) => self.function_recv(def_id, replace_ty_args),
        }
    }

    fn tyck_annotation(&mut self, annotation_id: AnnotationId) {
        let annotation = &self.ctx.sema.libsl.annotations[annotation_id];
        self.check_annotation_args(annotation);
    }

    fn tyck_annotations(&mut self, annotations: &[AnnotationId]) {
        for &annotation_id in annotations {
            self.tyck_annotation(annotation_id);
        }
    }

    fn check_annotation_args(&mut self, annotation: &'ast ast::Annotation) {
        enum UnnamedAfterNamed {
            Unnamed,
            Named(usize, Option<Diag>),
        }

        let def_id = self.ctx.sema.name_res.annotations[annotation.id].def_id;
        let mut args = SparseSecondaryMap::<DefId, usize>::new();
        let mut unnamed_after_named = UnnamedAfterNamed::Unnamed;
        let mut extraneous_args: Option<Diag> = None;
        let mut duplicate_args = SparseSecondaryMap::<DefId, Diag>::new();

        let arg_loc = |idx: usize| {
            let arg = &annotation.args[idx];

            match &arg.name {
                Some(name) => &name.loc,
                None => &self.ctx.sema.libsl.exprs[arg.expr].loc,
            }
        };

        for (idx, arg) in annotation.args.iter().enumerate() {
            let mut erroneous = false;

            // unnamed arguments must precede named ones.
            match unnamed_after_named {
                UnnamedAfterNamed::Unnamed if arg.name.is_none() => {}
                UnnamedAfterNamed::Named(..) if arg.name.is_some() => {}

                UnnamedAfterNamed::Unnamed => {
                    unnamed_after_named = UnnamedAfterNamed::Named(idx, None);
                }

                UnnamedAfterNamed::Named(first, ref mut diag) => {
                    erroneous = true;
                    diag.get_or_insert_with(|| {
                        Diag::err()
                            .at(arg_loc(idx).clone())
                            .with_msg("unnamed arguments cannot follow named arguments")
                            .with_label(
                                Label::secondary(arg_loc(first).clone())
                                    .with_msg("named argument provided here"),
                            )
                            .build()
                    })
                    .labels
                    .push(Label::primary(arg_loc(idx).clone()));
                }
            }

            if !erroneous {
                let params = &self.ctx.sema.name_res.def::<DefAnnotation>(def_id).params;

                // if the argument is unnamed, check that it's not extraneous.
                if arg.name.is_none() && idx >= params.len() {
                    let arity = self.ctx.sema.tyck.annotation_arities[def_id].clone();

                    erroneous = true;
                    extraneous_args
                        .get_or_insert_with(|| {
                            Diag::err()
                                .at(arg_loc(idx).clone())
                                .with_msg(format_args!(
                                    "too many arguments were provided: expected {}{}, got {}",
                                    if arity.start() == arity.end() {
                                        ""
                                    } else {
                                        "at most "
                                    },
                                    params.len(),
                                    args.len(),
                                ))
                                .build()
                        })
                        .labels
                        .push(Label::primary(arg_loc(idx).clone()));
                }
            }

            let param_def_id = self.ctx.sema.name_res.annotations[annotation.id].args[idx];

            if erroneous {
                self.tyck_expr(arg.expr, ExprCkCtx::empty());
            } else {
                self.tyck_expr(
                    arg.expr,
                    ExprCkCtx::expecting(self.ctx.sema.tyck.def_tys[param_def_id]),
                );
            }

            {
                // ensure the parameter was not provided previously.
                use slotmap::sparse_secondary::Entry;

                match args.entry(param_def_id).unwrap() {
                    Entry::Vacant(entry) => {
                        entry.insert(idx);
                    }

                    Entry::Occupied(entry) => {
                        let prev = *entry.get();

                        duplicate_args
                            .entry(param_def_id)
                            .unwrap()
                            .or_insert_with(|| {
                                Diag::err()
                                    .at(arg_loc(prev).clone())
                                    .with_msg(format_args!(
                                        "duplicate argument `{}`",
                                        self.ctx.sema.name_res.defs[param_def_id].name,
                                    ))
                                    .with_label(Label::primary(arg_loc(prev).clone()))
                                    .build()
                            })
                            .labels
                            .push(Label::primary(arg_loc(idx).clone()));
                    }
                }
            }
        }

        // check that each parameter without a default value is provided an argument.
        let missing_args = self.ctx.sema.tyck.required_annotation_params[def_id]
            .iter()
            .copied()
            .filter(|&param_def_id| !args.contains_key(param_def_id))
            .map(|param_def_id| self.ctx.sema.name_res.defs[param_def_id].name.clone())
            .collect::<Vec<_>>();

        // emit collected diagnostics.
        if !missing_args.is_empty() {
            self.result = Err(SemaError);
            self.diag.emit(Self::make_missing_args_err(
                annotation.loc.clone(),
                &missing_args,
            ));
        }

        if let UnnamedAfterNamed::Named(_, Some(diag)) = unnamed_after_named {
            self.result = Err(SemaError);
            self.diag.emit(diag);
        }

        if let Some(diag) = extraneous_args {
            self.result = Err(SemaError);
            self.diag.emit(diag);
        }

        for (_, diag) in duplicate_args {
            self.result = Err(SemaError);
            self.diag.emit(diag);
        }
    }

    fn check_var_initializer(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclVariable) {
        enum Requirement {
            MustHave(&'static str),
            MustNotHave(&'static str),
            None,
        }

        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let def = self.ctx.sema.name_res.def::<DefVariable>(def_id);

        let req = match def.kind {
            VariableKind::Global => Requirement::None,

            VariableKind::Local {
                kind: LocalKind::Stmt,
                ..
            } if def.mutable => Requirement::None,

            VariableKind::Local {
                kind: LocalKind::Stmt,
                ..
            } => Requirement::MustHave("an immutable local variable"),

            VariableKind::Local {
                kind: LocalKind::Contract,
                ..
            } => Requirement::MustHave("a contract variable"),

            VariableKind::Local {
                kind: LocalKind::Quantifier,
                ..
            } => unreachable!("quantifier variables have not decl_ids"),

            VariableKind::Field { of, .. }
                if self.ctx.sema.name_res.defs[of].kind.as_struct().is_some() =>
            {
                Requirement::MustNotHave("a struct field")
            }

            VariableKind::Field { .. } => Requirement::MustHave("a field"),

            VariableKind::ConstructorVar { .. } => Requirement::None,
            VariableKind::Param { .. } => Requirement::None,
            VariableKind::EnumVariant { .. } => unreachable!(),
        };

        match req {
            Requirement::MustHave(what) => {
                if d.init.is_none() {
                    self.result = Err(SemaError);
                    self.diag.emit(
                        Diag::err()
                            .at(decl.loc.clone())
                            .with_msg(format!("{what} must have an initializer"))
                            .with_label(Label::primary(decl.loc.clone()))
                            .build(),
                    );
                }
            }

            Requirement::MustNotHave(what) => {
                if let Some(init) = d.init {
                    let loc = &self.ctx.sema.libsl.exprs[init].loc;
                    self.result = Err(SemaError);
                    self.diag.emit(
                        Diag::err()
                            .at(loc.clone())
                            .with_msg(format!("{what} must not have an initializer"))
                            .with_label(Label::primary(loc.clone()))
                            .build(),
                    );
                }
            }

            Requirement::None => {}
        }
    }

    // Returns the element type.
    fn check_iterable_domain_ty(&mut self, what: impl Display, ty_id: TyId, loc: &Loc) -> TyId {
        match self.ctx.sema.tyck.tys[ty_id] {
            Ty::Error => self.ctx.sema.tyck.builtin.error,

            Ty::Ctor(ConstructedTy { ctor, ref args })
                if ctor == self.ctx.sema.name_res.prelude_defs.array =>
            {
                args[0]
            }

            Ty::Ctor(ConstructedTy { ctor, ref args })
                if ctor == self.ctx.sema.name_res.prelude_defs.set =>
            {
                args[0]
            }

            _ => {
                self.result = Err(SemaError);
                self.diag.emit(
                    Diag::err()
                        .at(loc.clone())
                        .with_msg(format!(
                            "{what} must be a set or an array, got `{}`",
                            self.ctx.sema.format_ty(ty_id),
                        ))
                        .with_label(Label::primary(loc.clone()).with_msg(format!(
                            "this expression has type `{}`",
                            self.ctx.sema.format_ty(ty_id),
                        )))
                        .build(),
                );

                self.ctx.sema.tyck.builtin.error
            }
        }
    }

    fn check_cancel(&mut self, what: &str, enclosing_fn_def_id: DefId, loc: &Loc) {
        let enclosing_fn = self
            .ctx
            .sema
            .name_res
            .def::<DefFunction>(enclosing_fn_def_id);

        if let FunctionKind::Fun { of } = enclosing_fn.kind
            && let Some(of) = of
            && let DefKind::Automaton(_) = self.ctx.sema.name_res.defs[of].kind
        {
            // allowed.
        } else {
            self.result = Err(SemaError);
            self.diag.emit(
                Diag::err()
                    .at(loc.clone())
                    .with_msg(format!("{what} is only allowed in automaton functions"))
                    .with_label(Label::primary(loc.clone()))
                    .build(),
            );
        }
    }

    fn check_quantifier_pred(
        &mut self,
        what: &str,
        pred: &'ast ast::Pred,
        domain: ExprId,
        body: PredId,
    ) {
        let domain_ty_id = self.tyck_expr(domain, ExprCkCtx::empty());
        let domain_ty_id = self
            .solve_ty(domain_ty_id)
            .unwrap_or(self.ctx.sema.tyck.builtin.error);

        let elem_ty_id = self.check_iterable_domain_ty(
            format_args!("{what} quantifier domain"),
            domain_ty_id,
            &self.ctx.sema.libsl.exprs[domain].loc,
        );

        let var_def_id = self.ctx.sema.name_res.quantifier_defs[pred.id];
        self.ctx.sema.tyck.def_tys.insert(var_def_id, elem_ty_id);

        self.tyck_pred(body);
    }
}

impl<'ast, 's, D: DiagCtx> Pass<'ast, 's, D> {
    fn tyck_decl_fully(&mut self, decl_id: DeclId) {
        self.early_tyck_decl(decl_id);
        self.tyck_decl(decl_id);
        self.tyck_decl_body(decl_id);
    }

    fn tyck_decl_semantic_ty_body(
        &mut self,
        _decl: &'ast ast::Decl,
        _d: &'ast ast::DeclSemanticTy,
    ) {
        unimplemented!()
    }

    fn tyck_decl_ty_alias_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclTyAlias) {
        // the type expression has already been checked in a previous phase,
        // leaving only annotations.
        self.tyck_annotations(&d.annotations);
    }

    fn tyck_decl_struct_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclStruct) {
        for &decl_id in &d.decls {
            self.tyck_decl_body(decl_id);
        }

        self.tyck_annotations(&d.annotations);
    }

    fn tyck_decl_enum_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclEnum) {
        self.tyck_annotations(&d.annotations);
    }

    fn tyck_decl_annotation_body(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclAnnotation) {
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];
        let param_tys = self
            .ctx
            .sema
            .name_res
            .def::<DefAnnotation>(def_id)
            .params
            .iter()
            .map(|&param| self.ctx.sema.tyck.def_tys[param])
            .collect::<Vec<_>>();

        for (param, ty_id) in iter::zip(&d.params, param_tys) {
            if let Some(expr_id) = param.default {
                self.tyck_expr(expr_id, ExprCkCtx::expecting(ty_id));
            }
        }
    }

    fn tyck_decl_action_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclAction) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }
    }

    fn tyck_decl_automaton_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclAutomaton) {
        self.tyck_annotations(&d.annotations);

        for &decl_id in iter::chain(&d.constructor_variables, &d.decls) {
            self.tyck_decl_body(decl_id);
        }
    }

    fn tyck_decl_function_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclFunction) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }

        if let Some(body) = &d.body {
            self.tyck_function_body(body);
        }
    }

    fn tyck_decl_variable_body(&mut self, decl: &'ast ast::Decl, d: &'ast ast::DeclVariable) {
        self.tyck_annotations(&d.annotations);
        let def_id = self.ctx.sema.name_res.decl_defs[decl.id];

        if let Some(expr_id) = d.init {
            let ty_id = self.ctx.sema.tyck.def_tys[def_id];
            self.tyck_expr(expr_id, ExprCkCtx::expecting(ty_id));
        }

        self.check_var_initializer(decl, d);
    }

    fn tyck_decl_state_body(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclState) {
        // do nothing.
    }

    fn tyck_decl_shift_body(&mut self, _decl: &'ast ast::Decl, _d: &'ast ast::DeclShift) {
        // TODO: resolve overloads.
    }

    fn tyck_decl_constructor_body(
        &mut self,
        _decl: &'ast ast::Decl,
        d: &'ast ast::DeclConstructor,
    ) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }

        if let Some(body) = &d.body {
            self.tyck_function_body(body);
        }
    }

    fn tyck_decl_destructor_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclDestructor) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }

        if let Some(body) = &d.body {
            self.tyck_function_body(body);
        }
    }

    fn tyck_decl_proc_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclProc) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }

        if let Some(body) = &d.body {
            self.tyck_function_body(body);
        }
    }

    fn tyck_decl_pred_body(&mut self, _decl: &'ast ast::Decl, d: &'ast ast::DeclPred) {
        self.tyck_annotations(&d.annotations);

        for param in &d.params {
            self.tyck_annotations(&param.annotations);
        }

        let first_var_idx = self.ctx.sema.tyck.var_provenances.len();

        if let Some(pred_id) = d.body {
            self.tyck_pred(pred_id);
        }

        let vars = (first_var_idx..self.ctx.sema.tyck.var_provenances.len()).collect::<Vec<_>>();
        self.result = self
            .result
            .and(self.ctx.constrs.solve(self.ctx.sema, self.diag, vars));
    }

    fn tyck_function_body(&mut self, body: &'ast ast::FunctionBody) {
        let first_var_idx = self.ctx.sema.tyck.var_provenances.len();

        for contract in &body.contracts {
            self.tyck_contract(contract);
        }

        for &stmt_id in &body.stmts {
            self.tyck_stmt(stmt_id);
        }

        let vars = (first_var_idx..self.ctx.sema.tyck.var_provenances.len()).collect::<Vec<_>>();
        self.result = self
            .result
            .and(self.ctx.constrs.solve(self.ctx.sema, self.diag, vars));
    }

    fn tyck_contract(&mut self, contract: &'ast ast::Contract) {
        match contract {
            ast::Contract::Requires(contract) => self.tyck_contract_requires(contract),
            ast::Contract::Ensures(contract) => self.tyck_contract_ensures(contract),
            ast::Contract::Assigns(contract) => self.tyck_contract_assigns(contract),
        }
    }

    fn tyck_contract_requires(&mut self, contract: &'ast ast::ContractRequires) {
        self.tyck_pred(contract.pred);
    }

    fn tyck_contract_ensures(&mut self, contract: &'ast ast::ContractEnsures) {
        self.tyck_pred(contract.pred);
    }

    fn tyck_contract_assigns(&mut self, _contract: &'ast ast::ContractAssigns) {
        unimplemented!()
    }

    fn tyck_stmt(&mut self, stmt_id: StmtId) {
        let stmt = &self.ctx.sema.libsl.stmts[stmt_id];

        match &stmt.kind {
            ast::StmtKind::Dummy => unreachable!(),
            ast::StmtKind::Decl(decl_id) => self.tyck_stmt_decl(stmt, *decl_id),
            ast::StmtKind::If(s) => self.tyck_stmt_if(stmt, s),
            ast::StmtKind::Assign(s) => self.tyck_stmt_assign(stmt, s),
            ast::StmtKind::Cancel(s) => self.tyck_stmt_cancel(stmt, s),
            ast::StmtKind::For(s) => self.tyck_stmt_for(stmt, s),
            ast::StmtKind::Expr(expr_id) => self.tyck_stmt_expr(stmt, *expr_id),
        }
    }

    fn tyck_stmt_decl(&mut self, _stmt: &'ast ast::Stmt, decl_id: DeclId) {
        self.tyck_decl_fully(decl_id);
    }

    fn tyck_stmt_if(&mut self, _stmt: &'ast ast::Stmt, s: &'ast ast::StmtIf) {
        self.tyck_expr(
            s.cond,
            ExprCkCtx::expecting(self.ctx.sema.tyck.builtin.bool),
        );

        for &stmt_id in iter::chain(&s.then_branch, &s.else_branch) {
            self.tyck_stmt(stmt_id);
        }
    }

    fn tyck_stmt_assign(&mut self, stmt: &'ast ast::Stmt, s: &'ast ast::StmtAssign) {
        // FIXME: handle in-place update assignments.
        let lhs = self.tyck_expr(s.lhs, ExprCkCtx::empty());
        self.tyck_expr(s.rhs, ExprCkCtx::expecting(lhs));

        let kind = match &self.ctx.sema.libsl.exprs[s.lhs].kind {
            ast::ExprKind::Name(_) => {
                let res = &self.ctx.sema.tyck.name_exprs[s.lhs];

                match res.kind {
                    ResolvedNameKind::Var => AssignmentKind::Var(res.def_id),

                    ResolvedNameKind::ImplicitField => AssignmentKind::Field {
                        implicit: true,
                        def_id: res.def_id,
                    },

                    ResolvedNameKind::MemberScope(_) => unreachable!(),
                }
            }

            ast::ExprKind::Field(_) => {
                let resolved = &self.ctx.sema.tyck.field_exprs[s.lhs];

                let def_id = match resolved.target {
                    FieldExprTarget::Field(def_id) => def_id,
                    FieldExprTarget::Scope(_) => {
                        unreachable!("assignee cannot be a scope expression")
                    }
                };

                match resolved.base {
                    FieldExprBase::MemberScopeOf(_) => AssignmentKind::Var(def_id),
                    FieldExprBase::InstanceScopeOf(_) => AssignmentKind::Field {
                        implicit: false,
                        def_id,
                    },
                }
            }

            ast::ExprKind::Index(_) => AssignmentKind::Index,

            _ => unreachable!(),
        };

        self.ctx.sema.tyck.assignments.insert(stmt.id, kind);
        self.check_assignable(stmt, s.lhs);
    }

    fn tyck_stmt_cancel(&mut self, stmt: &'ast ast::Stmt, _s: &'ast ast::StmtCancel) {
        let enclosing_fn_def_id = self.ctx.sema.name_res.stmts[stmt.id].enclosing_fn;
        self.check_cancel(
            "cancel statement",
            enclosing_fn_def_id,
            &self.ctx.sema.libsl.stmts[stmt.id].loc,
        );
    }

    fn tyck_stmt_for(&mut self, stmt: &'ast ast::Stmt, s: &'ast ast::StmtFor) {
        let domain_ty_id = self.tyck_expr(s.domain, ExprCkCtx::empty());
        let domain_ty_id = self
            .solve_ty(domain_ty_id)
            .unwrap_or(self.ctx.sema.tyck.builtin.error);

        let elem_ty_id = self.check_iterable_domain_ty(
            "for loop domain",
            domain_ty_id,
            &self.ctx.sema.libsl.exprs[s.domain].loc,
        );

        let var_def_id = self.ctx.sema.name_res.loop_var_defs[stmt.id];
        self.ctx.sema.tyck.def_tys.insert(var_def_id, elem_ty_id);

        for &stmt_id in &s.body {
            self.tyck_stmt(stmt_id);
        }
    }

    fn tyck_stmt_expr(&mut self, _stmt: &'ast ast::Stmt, expr_id: ExprId) {
        self.tyck_expr(expr_id, ExprCkCtx::empty());
    }

    fn tyck_pred(&mut self, pred_id: PredId) {
        let pred = &self.ctx.sema.libsl.preds[pred_id];

        match &pred.kind {
            ast::PredKind::Dummy => unreachable!(),
            ast::PredKind::Block(p) => self.tyck_pred_block(pred, p),
            ast::PredKind::Named(p) => self.tyck_pred_named(pred, p),
            &ast::PredKind::Decl(decl_id) => self.tyck_pred_decl(pred, decl_id),
            ast::PredKind::If(p) => self.tyck_pred_if(pred, p),
            ast::PredKind::Cancel(p) => self.tyck_pred_cancel(pred, p),
            ast::PredKind::For(p) => self.tyck_pred_for(pred, p),
            ast::PredKind::Exists(p) => self.tyck_pred_exists(pred, p),
            &ast::PredKind::Expr(expr_id) => self.tyck_pred_expr(pred, expr_id),
        }
    }

    fn tyck_pred_block(&mut self, _pred: &'ast ast::Pred, p: &'ast ast::PredBlock) {
        for &pred_id in &p.preds {
            self.tyck_pred(pred_id);
        }
    }

    fn tyck_pred_named(&mut self, _pred: &'ast ast::Pred, p: &'ast ast::PredNamed) {
        self.tyck_pred(p.pred);
    }

    fn tyck_pred_decl(&mut self, _pred: &'ast ast::Pred, decl_id: DeclId) {
        self.tyck_decl_fully(decl_id);
    }

    fn tyck_pred_if(&mut self, _pred: &'ast ast::Pred, p: &'ast ast::PredIf) {
        self.tyck_expr(
            p.cond,
            ExprCkCtx::expecting(self.ctx.sema.tyck.builtin.bool),
        );
        self.tyck_pred(p.then_branch);

        if let Some(else_branch) = p.else_branch {
            self.tyck_pred(else_branch);
        }
    }

    fn tyck_pred_cancel(&mut self, pred: &'ast ast::Pred, _p: &'ast ast::PredCancel) {
        let enclosing_fn_def_id = self.ctx.sema.name_res.preds[pred.id].enclosing_fn;
        self.check_cancel(
            "cancel predicate",
            enclosing_fn_def_id,
            &self.ctx.sema.libsl.preds[pred.id].loc,
        )
    }

    fn tyck_pred_for(&mut self, pred: &'ast ast::Pred, p: &'ast ast::PredFor) {
        self.check_quantifier_pred("for", pred, p.domain, p.body);
    }

    fn tyck_pred_exists(&mut self, pred: &'ast ast::Pred, p: &'ast ast::PredExists) {
        self.check_quantifier_pred("exists", pred, p.domain, p.body);
    }

    fn tyck_pred_expr(&mut self, _pred: &'ast ast::Pred, expr_id: ExprId) {
        self.tyck_expr(
            expr_id,
            ExprCkCtx::predicate_top_level(self.ctx.sema.tyck.builtin.bool),
        );
    }

    fn tyck_expr_primitive_lit(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprPrimitiveLit,
        ctx: ExprCkCtx,
    ) {
        let ty_id = self.check_lit_ty(ConstrProvenance::Expr(expr.id), &e.lit, ctx.expected);

        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_array_lit(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprArrayLit,
        ctx: ExprCkCtx,
    ) {
        let elem_ty_id = self.ctx.fresh_var(VarProvenance::Element { of: expr.id });

        for &elem in &e.elems {
            self.tyck_expr(elem, ctx.nested(Some(elem_ty_id)));
        }

        let ty_id = self
            .ctx
            .sema
            .tyck
            .add_ctor_ty(self.ctx.sema.name_res.prelude_defs.array, vec![elem_ty_id]);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);

        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_set_lit(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprSetLit,
        ctx: ExprCkCtx,
    ) {
        let elem_ty_id = self.ctx.fresh_var(VarProvenance::Element { of: expr.id });

        for &elem in &e.elems {
            self.tyck_expr(elem, ctx.nested(Some(elem_ty_id)));
        }

        let ty_id = self
            .ctx
            .sema
            .tyck
            .add_ctor_ty(self.ctx.sema.name_res.prelude_defs.set, vec![elem_ty_id]);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);

        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_call(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprCall, ctx: ExprCkCtx) {
        self.ctx
            .sema
            .tyck
            .exprs
            .insert(expr.id, self.ctx.sema.tyck.builtin.error);

        let recv = if let Some(recv_expr_id) = e.recv {
            let ty_id = self.tyck_expr(recv_expr_id, ctx.field_base());

            self.solve_ty(ty_id).map(Some)
        } else {
            Ok(None)
        };

        let ty_args = e
            .generics
            .as_deref()
            .unwrap_or_default()
            .iter()
            .map(|ty_arg| self.tyck_ty_arg(ty_arg))
            .collect::<Vec<_>>();

        let args = e
            .args
            .iter()
            .copied()
            .map(|arg| self.tyck_expr(arg, ctx.nested(None)))
            .collect::<Vec<_>>();

        let Ok(recv) = recv else {
            return;
        };

        if recv == Some(self.ctx.sema.tyck.builtin.error) {
            self.ctx
                .sema
                .tyck
                .exprs
                .insert(expr.id, self.ctx.sema.tyck.builtin.error);
            return;
        }

        let (recv, call_kind) = match recv {
            Some(recv) => match self.ctx.sema.tyck.scope_exprs.get(e.recv.unwrap()) {
                Some(&scope_id) => (Receiver::None, CallKind::ScopeQualified(scope_id)),
                None => (Receiver::Explicit(recv), CallKind::ExplicitMethod),
            },

            None => match self.expr_recv(expr.id, ReplaceTyArgs::No) {
                Some(recv) => (Receiver::Implicit(recv), CallKind::ImplicitMethod),
                None => (Receiver::None, CallKind::Plain),
            },
        };

        let Ok(def_id) = self.resolve_callee(
            &expr.loc,
            expr.id,
            &call_kind,
            &recv,
            &e.name.to_string(),
            &args,
            &ty_args,
            &ApplicabilityCriteria::for_call(ctx.is_predicate_top_level),
        ) else {
            self.ctx
                .sema
                .tyck
                .exprs
                .insert(expr.id, self.ctx.sema.tyck.builtin.error);
            return;
        };

        self.ctx.sema.tyck.call_info.insert(
            expr.id,
            CallInfo {
                target: def_id,
                recv: recv.clone(),
                kind: call_kind,
            },
        );

        self.check_ty_arg_arity(&expr.loc, ty_args.len(), self.fn_sig(def_id).generics.len());
        self.check_arg_arity(&expr.loc, args.len(), self.fn_sig(def_id).params.len());

        let sig = self.fn_sig(def_id).clone();

        let (call_sig, _, result) = self.ctx.add_call_constraints(
            self.diag,
            &expr.loc,
            ConstrProvenance::Expr(expr.id),
            &sig,
            recv,
            &ty_args,
            &args,
        );

        self.result = self.result.and(result);

        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, call_sig.ret);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
        self.ctx.sema.tyck.call_sigs.insert(expr.id, call_sig);
    }

    fn tyck_expr_action_call(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprActionCall,
        ctx: ExprCkCtx,
    ) {
        let ty_args = e
            .generics
            .as_deref()
            .unwrap_or_default()
            .iter()
            .map(|ty_arg| self.tyck_ty_arg(ty_arg))
            .collect::<Vec<_>>();

        let args = e
            .args
            .iter()
            .copied()
            .map(|arg| self.tyck_expr(arg, ctx.nested(None)))
            .collect::<Vec<_>>();

        let def_id = self.ctx.sema.name_res.expr_action_calls[expr.id];

        self.check_ty_arg_arity(&expr.loc, ty_args.len(), self.fn_sig(def_id).generics.len());
        self.check_arg_arity(&expr.loc, args.len(), self.fn_sig(def_id).params.len());

        let sig = self.fn_sig(def_id).clone();

        let (call_sig, _, result) = self.ctx.add_call_constraints(
            self.diag,
            &expr.loc,
            ConstrProvenance::Expr(expr.id),
            &sig,
            Receiver::None,
            &[],
            &args,
        );

        self.result = self.result.and(result);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, call_sig.ret);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
        self.ctx.sema.tyck.call_sigs.insert(expr.id, call_sig);
    }

    fn tyck_expr_instantiate(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprInstantiate,
        ctx: ExprCkCtx,
    ) {
        let automaton_def_id = self.ctx.sema.name_res.expr_instantiations[expr.id].automaton;

        let ty_args = e
            .generics
            .as_deref()
            .unwrap_or_default()
            .iter()
            .map(|ty_arg| self.tyck_ty_arg(ty_arg))
            .collect::<Vec<_>>();

        type ArgState<'a, T> = Result<(&'a ast::ConstructorArg, T), Diag>;

        let mut args: SparseSecondaryMap<DefId, ArgState<_>> = Default::default();
        let mut state: Option<ArgState<DefId>> = None;

        for (idx, arg) in e.args.iter().enumerate() {
            match arg {
                ast::ConstructorArg::State(loc, _) => {
                    let diag = match state {
                        Some(Ok((prev, _))) => {
                            self.result = Err(SemaError);
                            state
                                .insert(Err(Diag::err()
                                    .at(prev.loc().clone())
                                    .with_msg("too many state arguments were provided")
                                    .with_label(Label::primary(prev.loc().clone()))
                                    .build()))
                                .as_mut()
                                .unwrap_err()
                        }

                        Some(Err(ref mut diag)) => diag,

                        None => {
                            let info = &self.ctx.sema.name_res.expr_instantiations[expr.id];
                            state = Some(Ok((arg, info.args[idx])));

                            continue;
                        }
                    };

                    diag.labels.push(Label::primary(loc.clone()));
                }

                ast::ConstructorArg::Var(loc, _, expr_id) => {
                    use slotmap::sparse_secondary::Entry;

                    let var_def_id = self.ctx.sema.name_res.expr_instantiations[expr.id].args[idx];
                    let ty_id = self.tyck_expr(
                        *expr_id,
                        ctx.nested(Some(self.ctx.sema.tyck.def_tys[var_def_id])),
                    );

                    match args.entry(var_def_id).unwrap() {
                        Entry::Vacant(entry) => {
                            entry.insert(Ok((arg, ty_id)));
                        }

                        Entry::Occupied(mut entry) => {
                            let diag = match entry.get_mut() {
                                r @ &mut Ok((prev, _)) => {
                                    self.result = Err(SemaError);
                                    *r = Err(Diag::err()
                                        .at(prev.loc().clone())
                                        .with_msg(
                                            "constructor parameter is initialized more than once",
                                        )
                                        .with_label(Label::primary(prev.loc().clone()))
                                        .build());

                                    r.as_mut().unwrap_err()
                                }

                                Err(diag) => diag,
                            };

                            diag.labels.push(Label::primary(loc.clone()));
                        }
                    }
                }
            }
        }

        let def = self.ctx.sema.name_res.def::<DefAutomaton>(automaton_def_id);
        let mut missing_args = vec![];
        let args = def
            .constructor_params
            .iter()
            .map(|&def_id| match args.remove(def_id) {
                Some(Ok((_, ty_id))) => (def_id, ty_id),

                Some(Err(diag)) => {
                    self.diag.emit(diag);

                    Default::default()
                }

                None => {
                    missing_args.push(self.ctx.sema.name_res.defs[def_id].name.clone());

                    Default::default()
                }
            })
            .collect::<Vec<_>>();

        if !missing_args.is_empty() {
            self.result = Err(SemaError);
            self.diag
                .emit(Self::make_missing_args_err(expr.loc.clone(), &missing_args));
        }

        match state {
            Some(Ok((arg, def_id))) => {
                if def.final_states.contains(&def_id) {
                    self.result = Err(SemaError);
                    self.diag.emit(
                        Diag::err()
                            .at(arg.loc().clone())
                            .with_msg(format_args!(
                                "state `{}` is declared as final and cannot be initial",
                                self.ctx.sema.name_res.defs[def_id].name,
                            ))
                            .with_label(Label::primary(arg.loc().clone()))
                            .build(),
                    );
                }
            }

            Some(Err(diag)) => {
                self.diag.emit(diag);
            }

            None => {
                self.result = Err(SemaError);
                self.diag.emit(
                    Diag::err()
                        .at(expr.loc.clone())
                        .with_msg("no initial state was provided")
                        .with_label(Label::primary(expr.loc.clone()))
                        .build(),
                );
            }
        }

        let generics = self
            .ctx
            .def_generic_tys(automaton_def_id)
            .collect::<Vec<_>>();
        let ty_param_map = self.ctx.make_fresh_vars_for_ty_params(&generics, &expr.loc);

        for (&param, &arg) in iter::zip(&generics, &ty_args) {
            let _ = self.constr_eq(arg, ty_param_map[param], ConstrProvenance::Expr(expr.id));
        }

        for &(def_id, arg) in &args {
            let def_ty_id = self
                .ctx
                .sema
                .tyck
                .subst(self.ctx.sema.tyck.def_tys[def_id], &ty_param_map);
            let _ = self.constr_coerce(arg, def_ty_id, ConstrProvenance::Expr(expr.id));
        }

        let ty_args = generics.iter().map(|ty_arg| self.repr(*ty_arg)).collect();

        let ty_id = self.ctx.sema.tyck.add_ctor_ty(automaton_def_id, ty_args);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_name(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprName, ctx: ExprCkCtx) {
        let scope_id = self.ctx.sema.name_res.exprs[expr.id].scope_id;

        let Ok(res) = self.resolve_expr_name(scope_id, &e.name, ctx.allow_scope_expr) else {
            self.ctx
                .sema
                .tyck
                .exprs
                .insert(expr.id, self.ctx.sema.tyck.builtin.error);

            return;
        };

        let def_id = res.def_id;
        self.ctx.sema.tyck.name_exprs.insert(expr.id, res);

        if let ResolvedNameKind::MemberScope(scope_id) = self.ctx.sema.tyck.name_exprs[expr.id].kind
        {
            self.ctx
                .sema
                .tyck
                .exprs
                .insert(expr.id, self.ctx.sema.tyck.builtin.any);
            self.ctx.sema.tyck.scope_exprs.insert(expr.id, scope_id);

            return;
        }

        let ty_id = self.ctx.sema.tyck.def_tys[def_id];
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_prev(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprPrev, ctx: ExprCkCtx) {
        // TODO: ensure well-formedness.
        let ty_id = self.tyck_expr(e.base, ctx.nested(ctx.expected));

        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_field(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprField, ctx: ExprCkCtx) {
        enum Base {
            MemberScope(DefId),
            InstanceScope(DefId, TyId),
        }

        self.ctx
            .sema
            .tyck
            .exprs
            .insert(expr.id, self.ctx.sema.tyck.builtin.error);

        let base = self.tyck_expr(e.base, ctx.field_base());
        let Ok(base) = self.solve_ty(base) else {
            return;
        };

        let (base, scope_id, param_map) = match self.ctx.sema.tyck.scope_exprs.get(e.base) {
            Some(&scope_id) => {
                let ScopeKind::Member(def_id) = self.ctx.sema.name_res.scopes[scope_id].kind else {
                    unreachable!()
                };

                (Base::MemberScope(def_id), scope_id, Default::default())
            }

            None => match &self.ctx.sema.tyck.tys[base] {
                Ty::Error => return,

                Ty::Ctor(t) => match &self.ctx.sema.name_res.defs[t.ctor].kind {
                    DefKind::Dummy => unreachable!(),
                    DefKind::Import(_) => unreachable!(),

                    DefKind::Struct(_) | DefKind::Automaton(_) => (
                        Base::InstanceScope(t.ctor, base),
                        self.ctx.sema.name_res.def_instance_scopes[t.ctor],
                        self.ty_param_map_from_args(
                            &self.ctx.sema.name_res.generics[t.ctor],
                            &t.args,
                        ),
                    ),

                    _ => {
                        self.result = Err(SemaError);
                        self.diag.emit(self.make_wrong_field_base_ty_err(
                            expr.loc.clone(),
                            e.base,
                            base,
                        ));

                        return;
                    }
                },

                Ty::Var(_) => unreachable!(
                    ".solve_ty() returned a non-solution `{}`",
                    self.ctx.sema.format_ty(base),
                ),

                Ty::Param(_) | Ty::Null | Ty::Union(_) => {
                    self.result = Err(SemaError);
                    self.diag.emit(self.make_wrong_field_base_ty_err(
                        expr.loc.clone(),
                        e.base,
                        base,
                    ));

                    return;
                }
            },
        };

        let field = e.field.to_string();

        let ty_id = if let Some(def_id) =
            self.ctx
                .sema
                .name_res
                .try_resolve_local(scope_id, Ns::Var, &field)
        {
            let def_id = self.ctx.sema.name_res.resolve_import(def_id);
            let ty_id = self.ctx.sema.tyck.def_tys[def_id];
            let ty_id = self.ctx.sema.tyck.subst(ty_id, &param_map);
            let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);

            self.ctx.sema.tyck.field_exprs.insert(
                expr.id,
                ResolvedFieldExpr {
                    target: FieldExprTarget::Field(def_id),
                    base_scope_id: scope_id,
                    base: match base {
                        Base::MemberScope(base_def_id) => FieldExprBase::MemberScopeOf(base_def_id),
                        Base::InstanceScope(base_def_id, _) => {
                            FieldExprBase::InstanceScopeOf(base_def_id)
                        }
                    },
                },
            );

            ty_id
        } else if let Base::MemberScope(base_def_id) = base
            && ctx.allow_scope_expr
            && let Some(def_id) = self.ctx.sema.name_res.try_resolve_local(
                self.ctx.sema.name_res.def_member_scopes[base_def_id],
                Ns::Ty,
                &field,
            )
            && let def_id = self.ctx.sema.name_res.resolve_import(def_id)
            && let Some(&target_scope_id) = self.ctx.sema.name_res.def_member_scopes.get(def_id)
        {
            // this is a scope expression.
            self.ctx.sema.tyck.field_exprs.insert(
                expr.id,
                ResolvedFieldExpr {
                    target: FieldExprTarget::Scope(target_scope_id),
                    base_scope_id: scope_id,
                    base: match base {
                        Base::MemberScope(base_def_id) => FieldExprBase::MemberScopeOf(base_def_id),
                        Base::InstanceScope(base_def_id, _) => {
                            FieldExprBase::InstanceScopeOf(base_def_id)
                        }
                    },
                },
            );

            self.ctx
                .sema
                .tyck
                .scope_exprs
                .insert(expr.id, target_scope_id);

            self.ctx.sema.tyck.builtin.any
        } else {
            self.result = Err(SemaError);
            self.diag.emit(match base {
                Base::MemberScope(def_id) => Diag::err()
                    .at(e.field.loc.clone())
                    .with_msg(format_args!(
                        "no member `{field}` found in `{}`",
                        self.ctx.sema.name_res.defs[def_id].name
                    ))
                    .with_label(Label::primary(
                        self.ctx.sema.libsl.exprs[e.base].loc.clone(),
                    ))
                    .build(),

                Base::InstanceScope(_, base_ty_id) => Diag::err()
                    .at(e.field.loc.clone())
                    .with_msg(format_args!(
                        "type `{}` has no field named `{field}`",
                        self.ctx.sema.format_ty(base_ty_id),
                    ))
                    .with_label(
                        Label::primary(self.ctx.sema.libsl.exprs[e.base].loc.clone()).with_msg(
                            format_args!(
                                "this expression has type `{}`",
                                self.ctx.sema.format_ty(base_ty_id),
                            ),
                        ),
                    )
                    .build(),
            });

            return;
        };

        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_deref(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprDeref, ctx: ExprCkCtx) {
        let elem_ty = self.ctx.fresh_var(VarProvenance::Element { of: expr.id });
        let ptr_ty = self
            .ctx
            .sema
            .tyck
            .add_ctor_ty(self.ctx.sema.name_res.prelude_defs.pointer, vec![elem_ty]);
        self.tyck_expr(e.base, ctx.nested(Some(ptr_ty)));

        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, elem_ty);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_index(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprIndex, ctx: ExprCkCtx) {
        let elem_ty = self.ctx.fresh_var(VarProvenance::Element { of: expr.id });
        let array_ty = self
            .ctx
            .sema
            .tyck
            .add_ctor_ty(self.ctx.sema.name_res.prelude_defs.array, vec![elem_ty]);
        self.tyck_expr(e.base, ctx.nested(Some(array_ty)));
        self.tyck_expr(
            e.index,
            ctx.nested(Some(self.ctx.sema.tyck.builtin.unsigned64)),
        );

        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, elem_ty);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_has_concept(
        &mut self,
        _expr: &'ast ast::Expr,
        _e: &'ast ast::ExprHasConcept,
        _ctx: ExprCkCtx,
    ) {
        unimplemented!()
    }

    fn tyck_expr_cast(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprCast, ctx: ExprCkCtx) {
        self.tyck_expr(e.expr, ctx.nested(None));
        let ty_id = self.tyck_ty_expr(e.ty_expr);
        let ty_id = self.check_ty(ConstrProvenance::Expr(expr.id), ctx.expected, ty_id);
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_ty_compare(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprTyCompare,
        ctx: ExprCkCtx,
    ) {
        self.tyck_expr(e.expr, ctx.nested(None));
        self.tyck_ty_expr(e.ty_expr);
        let ty_id = self.check_ty(
            ConstrProvenance::Expr(expr.id),
            ctx.expected,
            self.ctx.sema.tyck.builtin.bool,
        );
        self.ctx.sema.tyck.exprs.insert(expr.id, ty_id);
    }

    fn tyck_expr_unary(&mut self, expr: &'ast ast::Expr, e: &'ast ast::ExprUnary, ctx: ExprCkCtx) {
        let args = vec![self.tyck_expr(e.expr, ctx.nested(None))];
        let candidates = self.overloads_for_unary(e.op, &expr.loc);

        self.tyck_op_expr(
            expr,
            ctx,
            e.op,
            &args,
            |sema, idx| {
                assert_eq!(idx, 0);
                sema.libsl.exprs[e.expr].loc.clone()
            },
            candidates,
        )
    }

    fn tyck_expr_binary(
        &mut self,
        expr: &'ast ast::Expr,
        e: &'ast ast::ExprBinary,
        ctx: ExprCkCtx,
    ) {
        let args = vec![
            self.tyck_expr(e.lhs, ctx.nested(None)),
            self.tyck_expr(e.rhs, ctx.nested(None)),
        ];
        let candidates = self.overloads_for_binary(e.op, &expr.loc);

        self.tyck_op_expr(
            expr,
            ctx,
            e.op,
            &args,
            |sema, idx| {
                let operand = match idx {
                    0 => e.lhs,
                    1 => e.rhs,
                    n => panic!("operand index out of range: {n}"),
                };

                sema.libsl.exprs[operand].loc.clone()
            },
            candidates,
        )
    }
}
