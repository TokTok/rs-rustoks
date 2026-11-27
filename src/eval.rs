//! Works out values in a function's MIR from constants and lengths, as far as
//! it can. The compiler's own overflow and bounds checks test these values, so
//! a check that can't fail isn't reported.

use std::cell::RefCell;
use std::collections::HashSet;

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, BinOp, Body, BorrowKind, CastKind, ConstOperand, Local, Location, Operand, Place,
    ProjectionElem, RawPtrKind, Rvalue, Statement, StatementKind, TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::Spanned;

pub(crate) fn assignment<'a, 'tcx>(
    local: Local,
    statement: &'a Statement<'tcx>,
) -> Option<&'a Rvalue<'tcx>> {
    match &statement.kind {
        StatementKind::Assign(assign) if assign.0.as_local() == Some(local) => Some(&assign.1),
        _ => None,
    }
}

/// A value worked out from constants.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Value {
    Int(i128),
    Bool(bool),
    /// An arithmetic result and whether it overflowed.
    Checked(i128, bool),
}

enum Def<'a, 'tcx> {
    /// An assignment, at its statement.
    Assign(Location, &'a Rvalue<'tcx>),
    /// The result of a call at the end of a block.
    Call(BasicBlock, &'a Operand<'tcx>, &'a [Spanned<Operand<'tcx>>]),
}

/// Works out values at the end of a block from constants, assignments in the
/// block, and locals with only one definition. A compiler check can't fail if
/// its condition is a constant that is true.
pub(crate) struct Eval<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    owner: DefId,
    body: &'a Body<'tcx>,
    /// Values are worked out at the end of this block.
    block: BasicBlock,
    /// Locals we are following to their only definition. A cycle of them stops
    /// the search.
    following: RefCell<HashSet<Local>>,
}

impl<'a, 'tcx> Eval<'a, 'tcx> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        owner: DefId,
        body: &'a Body<'tcx>,
        block: BasicBlock,
    ) -> Self {
        Eval {
            tcx,
            owner,
            body,
            block,
            following: RefCell::new(HashSet::new()),
        }
    }

    /// The block's terminator.
    fn end(&self) -> Location {
        self.body.terminator_loc(self.block)
    }

    pub(crate) fn range(&self, ty: Ty<'tcx>) -> Option<(i128, i128)> {
        let pointer = self.tcx.data_layout.pointer_size().bits();
        match ty.kind() {
            ty::Uint(u) => {
                let bits = u.bit_width().unwrap_or(pointer);
                (bits < 128).then(|| (0, (1i128 << bits) - 1))
            }
            ty::Int(i) => {
                let bits = i.bit_width().unwrap_or(pointer);
                Some((-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1))
            }
            _ => None,
        }
    }

    fn constant(&self, c: &ConstOperand<'tcx>) -> Option<Value> {
        // This also evaluates `const` items.
        let int = c
            .const_
            .try_eval_scalar_int(self.tcx, ty::TypingEnv::post_analysis(self.tcx, self.owner))?;
        if c.ty().is_bool() {
            return Some(Value::Bool(int.to_bits_unchecked() != 0));
        }
        let bits = int.size().bits();
        let raw = int.to_bits_unchecked();
        Some(Value::Int(match c.ty().kind() {
            // Sign-extend from the type's own width.
            ty::Int(_) => (raw << (128 - bits)).cast_signed() >> (128 - bits),
            _ => i128::try_from(raw).ok()?,
        }))
    }

    /// Returns true if a `&mut` or `*mut` is taken to the local or part of it.
    fn borrowed_mut(&self, local: Local) -> bool {
        self.body
            .basic_blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|statement| {
                matches!(&statement.kind, StatementKind::Assign(assign)
                if matches!(assign.1,
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, to) | Rvalue::RawPtr(RawPtrKind::Mut, to)
                        if to.local == local))
            })
    }

    /// Returns the only definition of a local that is set in one place.
    /// Arguments don't count, as the caller sets them, nor do locals that are
    /// borrowed mutably.
    fn only_def(&self, local: Local) -> Option<Def<'a, 'tcx>> {
        let body = self.body;
        if local.as_usize() <= body.arg_count || self.borrowed_mut(local) {
            return None;
        }
        let sets = |place: &Place<'_>| place.local == local && !place.is_indirect();
        let assigns = body
            .basic_blocks
            .iter_enumerated()
            .flat_map(|(block, data)| {
                data.statements.iter().enumerate().filter_map(
                    move |(statement_index, statement)| {
                        match &statement.kind {
                            // A part set on its own isn't a definition of the whole.
                            StatementKind::Assign(assign) if sets(&assign.0) => {
                                Some(assign.0.as_local().map(|_| {
                                    Def::Assign(
                                        Location {
                                            block,
                                            statement_index,
                                        },
                                        &assign.1,
                                    )
                                }))
                            }
                            _ => None,
                        }
                    },
                )
            });
        let calls = body
            .basic_blocks
            .iter_enumerated()
            .filter_map(|(block, data)| match &data.terminator().kind {
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } if sets(destination) => Some(
                    destination
                        .as_local()
                        .map(|_| Def::Call(block, func, &args[..])),
                ),
                _ => None,
            });
        let mut defs = assigns.chain(calls);
        let def = defs.next()??;
        defs.next().is_none().then_some(def)
    }

    /// Calls `work` on a local's only definition, unless that definition is
    /// already being followed.
    fn follow<T>(&self, local: Local, work: impl FnOnce(Def<'a, 'tcx>) -> Option<T>) -> Option<T> {
        let def = self.only_def(local)?;
        if !self.following.borrow_mut().insert(local) {
            return None;
        }
        let result = work(def);
        self.following.borrow_mut().remove(&local);
        result
    }

    pub(crate) fn operand(&self, operand: &Operand<'tcx>) -> Option<Value> {
        self.operand_at(operand, self.end())
    }

    fn operand_at(&self, operand: &Operand<'tcx>, at: Location) -> Option<Value> {
        let place = match operand {
            Operand::Constant(c) => return self.constant(c),
            Operand::Copy(place) | Operand::Move(place) => place,
            _ => return None,
        };
        let value = self.local(place.local, at)?;
        match (place.projection.as_slice(), value) {
            ([], value) => Some(value),
            ([ProjectionElem::Field(field, _)], Value::Checked(result, overflowed)) => {
                Some(if field.as_usize() == 0 {
                    Value::Int(result)
                } else {
                    Value::Bool(overflowed)
                })
            }
            _ => None,
        }
    }

    /// Returns the value of a local at a statement: the last value assigned to
    /// it earlier in the same block, or else the value from its only
    /// definition.
    fn local(&self, local: Local, at: Location) -> Option<Value> {
        if self.borrowed_mut(local) {
            return None;
        }
        let before = &self.body.basic_blocks[at.block].statements[..at.statement_index];
        let last = before
            .iter()
            .enumerate()
            .rev()
            .find_map(|(statement_index, statement)| {
                Some((statement_index, assignment(local, statement)?))
            });
        match last {
            Some((statement_index, rvalue)) => self.rvalue(
                rvalue,
                Location {
                    block: at.block,
                    statement_index,
                },
            ),
            None => self.follow(local, |def| match def {
                Def::Assign(at, rvalue) => self.rvalue(rvalue, at),
                Def::Call(..) => None,
            }),
        }
    }

    fn rvalue(&self, rvalue: &Rvalue<'tcx>, at: Location) -> Option<Value> {
        let operand = |operand| self.operand_at(operand, at);
        match rvalue {
            Rvalue::Use(o, _) => operand(o),
            Rvalue::UnaryOp(UnOp::Not, o) => match operand(o)? {
                Value::Bool(b) => Some(Value::Bool(!b)),
                _ => None,
            },
            Rvalue::Cast(CastKind::IntToInt, o, to) => match operand(o)? {
                Value::Int(v) => {
                    let (min, max) = self.range(*to)?;
                    (min..=max).contains(&v).then_some(Value::Int(v))
                }
                _ => None,
            },
            Rvalue::BinaryOp(op, operands) => {
                let (l, r) = &**operands;
                // `false & x` is `false` and `true | x` is `true`, whatever `x`
                // is.
                match (op, operand(l), operand(r)) {
                    (BinOp::BitAnd, Some(Value::Bool(false)), _)
                    | (BinOp::BitAnd, _, Some(Value::Bool(false))) => {
                        return Some(Value::Bool(false));
                    }
                    (BinOp::BitOr, Some(Value::Bool(true)), _)
                    | (BinOp::BitOr, _, Some(Value::Bool(true))) => {
                        return Some(Value::Bool(true));
                    }
                    _ => {}
                }
                if let (Some(Value::Bool(a)), Some(Value::Bool(b))) = (operand(l), operand(r)) {
                    return match op {
                        BinOp::BitAnd => Some(Value::Bool(a && b)),
                        BinOp::BitOr => Some(Value::Bool(a || b)),
                        BinOp::BitXor | BinOp::Ne => Some(Value::Bool(a != b)),
                        BinOp::Eq => Some(Value::Bool(a == b)),
                        _ => None,
                    };
                }
                let (Value::Int(a), Value::Int(b)) = (operand(l)?, operand(r)?) else {
                    return None;
                };
                let (min, max) = self.range(l.ty(&self.body.local_decls, self.tcx))?;
                let checked = |v: Option<i128>| v.map(|v| Value::Checked(v, v < min || v > max));
                match op {
                    BinOp::Eq => Some(Value::Bool(a == b)),
                    BinOp::Ne => Some(Value::Bool(a != b)),
                    BinOp::Lt => Some(Value::Bool(a < b)),
                    BinOp::Le => Some(Value::Bool(a <= b)),
                    BinOp::Gt => Some(Value::Bool(a > b)),
                    BinOp::Ge => Some(Value::Bool(a >= b)),
                    BinOp::AddWithOverflow => checked(a.checked_add(b)),
                    BinOp::SubWithOverflow => checked(a.checked_sub(b)),
                    BinOp::MulWithOverflow => checked(a.checked_mul(b)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Returns the largest value that an operand can have: a constant, a
    /// length (memory holds at most `isize::MAX` bytes), or a sum of those.
    pub(crate) fn upper(&self, operand: &Operand<'tcx>) -> Option<i128> {
        self.upper_at(operand, self.end())
    }

    fn upper_at(&self, operand: &Operand<'tcx>, at: Location) -> Option<i128> {
        if let Some(Value::Int(v)) = self.operand_at(operand, at) {
            return Some(v);
        }
        let place = operand.place()?;
        let (_, length) = self.range(self.tcx.types.isize)?;
        let field = match place.projection.as_slice() {
            [] => None,
            [ProjectionElem::Field(field, _)] => Some(field.as_usize()),
            _ => return None,
        };
        self.follow(place.local, |def| match (field, def) {
            (None, Def::Assign(at, Rvalue::Use(other, _))) => self.upper_at(other, at),
            // A slice's length.
            (None, Def::Assign(_, Rvalue::UnaryOp(UnOp::PtrMetadata, slice))) => {
                let elements = slice
                    .ty(&self.body.local_decls, self.tcx)
                    .builtin_deref(true)
                    .map(|t| t.kind());
                match elements {
                    Some(ty::Slice(t)) if self.takes_room(*t) => Some(length),
                    Some(ty::Str) => Some(length),
                    _ => None,
                }
            }
            // An inherent `len` of a slice, string, `Vec` or `VecDeque` of
            // elements that take up space (`ExactSizeIterator::len` and a
            // `Vec<()>` can be bigger).
            (None, Def::Call(_, func, _)) => {
                let (f, generics) = func.const_fn_def()?;
                let inherent = self
                    .tcx
                    .opt_item_name(f)
                    .is_some_and(|n| n.as_str() == "len")
                    && self.tcx.trait_of_assoc(f).is_none()
                    && matches!(
                        self.tcx.crate_name(f.krate).as_str(),
                        "core" | "alloc" | "std"
                    );
                let element = generics.types().next();
                (inherent && element.is_none_or(|t| self.takes_room(t))).then_some(length)
            }
            // The value of a checked sum or product.
            (
                Some(0),
                Def::Assign(
                    at,
                    Rvalue::BinaryOp(
                        op @ (BinOp::AddWithOverflow | BinOp::MulWithOverflow),
                        operands,
                    ),
                ),
            ) => {
                let (l, r) = &**operands;
                let (a, b) = (self.upper_at(l, at)?, self.upper_at(r, at)?);
                if *op == BinOp::AddWithOverflow {
                    a.checked_add(b)
                } else {
                    a.checked_mul(b)
                }
            }
            _ => None,
        })
    }

    /// Returns true if values of a type take at least a byte, so no more than
    /// `isize::MAX` of them fit in memory.
    fn takes_room(&self, ty: Ty<'tcx>) -> bool {
        let env = ty::TypingEnv::post_analysis(self.tcx, self.owner);
        self.tcx
            .layout_of(env.as_query_input(ty))
            .is_ok_and(|layout| layout.size.bytes() > 0)
    }

    /// Also behind references.
    fn array_len(&self, ty: Ty<'tcx>) -> Option<i128> {
        let ty::Array(_, len) = ty.peel_refs().kind() else {
            return None;
        };
        len.try_to_target_usize(self.tcx)
            .and_then(|n| i128::try_from(n).ok())
    }

    /// Returns the start and end of a constant range that indexes an array at
    /// the end of a block, if the range fits in the array.
    fn taken(
        &self,
        container: Ty<'tcx>,
        idx: Ty<'tcx>,
        index: &Operand<'tcx>,
        block: BasicBlock,
    ) -> Option<(i128, i128)> {
        let len = self.array_len(container)?;
        let is = |name: &str| matches!(idx.kind(), ty::Adt(def, _) if self.tcx.item_name(def.did()).as_str() == name);
        if is("RangeFull") {
            return Some((0, len));
        }
        // Find the range that the block made last, and work out its fields at
        // that statement.
        let local = index.place()?.as_local()?;
        let before = &self.body.basic_blocks[block].statements;
        let (statement_index, rvalue) = before
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, statement)| Some((i, assignment(local, statement)?)))?;
        let Rvalue::Aggregate(_, fields) = rvalue else {
            return None;
        };
        let at = Location {
            block,
            statement_index,
        };
        let fields = fields
            .iter()
            .map(|f| self.operand_at(f, at))
            .collect::<Option<Vec<_>>>()?;
        let (start, end) = match fields.as_slice() {
            [Value::Int(end)] if is("RangeTo") => (0, *end),
            [Value::Int(start)] if is("RangeFrom") => (*start, len),
            [Value::Int(start), Value::Int(end)] if is("Range") => (*start, *end),
            _ => return None,
        };
        (0 <= start && start <= end && end <= len).then_some((start, end))
    }

    /// Returns true if indexing `container` with `index` stays inside it. This
    /// is the case for a whole range, a constant range inside an array, and a
    /// prefix that is no longer than the container, e.g. `..buf.len().min(4)`.
    pub(crate) fn index_fits(
        &self,
        container: Ty<'tcx>,
        idx: Ty<'tcx>,
        indexed: &Operand<'tcx>,
        index: &Operand<'tcx>,
    ) -> bool {
        let is = |name: &str| matches!(idx.kind(), ty::Adt(def, _) if self.tcx.item_name(def.did()).as_str() == name);
        is("RangeFull")
            || self.taken(container, idx, index, self.block).is_some()
            || (is("RangeTo") && self.prefix(indexed, index))
    }

    /// Returns true if a `..end` range made at the end of the block is no
    /// longer than the indexed value, as `end` is the length of the value or
    /// the smaller of that length and something else.
    fn prefix(&self, indexed: &Operand<'tcx>, index: &Operand<'tcx>) -> bool {
        let Some(local) = index.place().and_then(|place| place.as_local()) else {
            return false;
        };
        let statements = &self.body.basic_blocks[self.block].statements;
        let Some(Rvalue::Aggregate(_, fields)) = statements
            .iter()
            .rev()
            .find_map(|statement| assignment(local, statement))
        else {
            return false;
        };
        let (Some(end), Some(indexed)) = (fields.iter().next(), self.root(indexed)) else {
            return false;
        };
        let length = |op: &Operand<'tcx>| self.length_of(op) == Some(indexed);
        if length(end) {
            return true;
        }
        let Some(end) = end.place().and_then(|place| place.as_local()) else {
            return false;
        };
        self.follow(end, |def| match def {
            Def::Call(_, func, args) => {
                let (f, _) = func.const_fn_def()?;
                let min = self
                    .tcx
                    .opt_item_name(f)
                    .is_some_and(|n| n.as_str() == "min")
                    && matches!(self.tcx.crate_name(f.krate).as_str(), "core" | "std");
                (min && args.iter().any(|arg| length(&arg.node))).then_some(())
            }
            _ => None,
        })
        .is_some()
    }

    /// Returns the local that a reference or copy comes from, through
    /// reborrows.
    fn root(&self, operand: &Operand<'tcx>) -> Option<Local> {
        let place = operand.place()?;
        if !matches!(place.projection.as_slice(), [] | [ProjectionElem::Deref]) {
            return None;
        }
        let local = place.local;
        Some(
            self.follow(local, |def| match def {
                Def::Assign(_, Rvalue::Use(op, _) | Rvalue::Cast(_, op, _)) => self.root(op),
                Def::Assign(_, Rvalue::Ref(_, _, to)) => self.root(&Operand::Copy(*to)),
                _ => None,
            })
            .unwrap_or(local),
        )
    }

    /// Returns the local that an operand holds the length of: a slice for a
    /// slice length, or the receiver of an inherent `len` call.
    fn length_of(&self, operand: &Operand<'tcx>) -> Option<Local> {
        let local = operand.place()?.as_local()?;
        self.follow(local, |def| match def {
            Def::Assign(_, Rvalue::Use(op, _)) => self.length_of(op),
            Def::Assign(_, Rvalue::UnaryOp(UnOp::PtrMetadata, slice)) => self.root(slice),
            Def::Call(_, func, args) => {
                let (f, _) = func.const_fn_def()?;
                let len = self
                    .tcx
                    .opt_item_name(f)
                    .is_some_and(|n| n.as_str() == "len")
                    && self.tcx.trait_of_assoc(f).is_none()
                    && matches!(
                        self.tcx.crate_name(f.krate).as_str(),
                        "core" | "alloc" | "std"
                    );
                if len {
                    self.root(&args.first()?.node)
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    /// Returns the length of the slice that an operand holds, if the length is
    /// fixed: an array's length, or a constant range of an array.
    pub(crate) fn length(&self, operand: &Operand<'tcx>) -> Option<i128> {
        if let Some(len) = self.array_len(operand.ty(&self.body.local_decls, self.tcx)) {
            return Some(len);
        }
        let local = operand.place()?.as_local()?;
        self.follow(local, |def| match def {
            Def::Assign(_, Rvalue::Use(op, _) | Rvalue::Cast(_, op, _)) => self.length(op),
            // A reborrow, `&*slice`.
            Def::Assign(_, Rvalue::Ref(_, _, to))
                if to.projection.as_slice() == [ProjectionElem::Deref] =>
            {
                self.length(&Operand::Copy(Place::from(to.local)))
            }
            Def::Call(block, func, args) => {
                let (f, generics) = func.const_fn_def()?;
                let lang = self.tcx.lang_items();
                let indexing = self.tcx.trait_of_assoc(f).is_some_and(|t| {
                    Some(t) == lang.index_trait() || Some(t) == lang.index_mut_trait()
                });
                if !indexing || generics.types().count() < 2 {
                    return None;
                }
                let (start, end) = self.taken(
                    generics.type_at(0),
                    generics.type_at(1),
                    &args.get(1)?.node,
                    block,
                )?;
                Some(end - start)
            }
            _ => None,
        })
    }
}
