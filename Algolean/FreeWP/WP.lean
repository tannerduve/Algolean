/-
Copyright (c) 2025 Tanner Duve (Logical Intelligence). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Algolean.Query.Prog
public import Cslib.Foundations.Control.Monad.Free
public import Std.Do.PredTrans
public import Std.Do.WP.Basic
public import Std.Do.WP.Monad
public import Std.Do.Triple

/-!
# Weakest preconditions for `FreeM` programs

Weakest-precondition interpretation of `FreeM F` programs through `Std.Do`'s
predicate-transformer monad `PredTrans ps`. The universal property of `FreeM` lifts any
effect handler `F ι → PredTrans ps ι` to a unique monad morphism `wpH H = liftM H`,
so weakest preconditions are compositional in `FreeM`'s monadic structure. A
`[HasHandler F ps]` instance plugs `FreeM F` into `Std.Do`'s `WP`/`WPMonad`/`Triple`
infrastructure.

The WP's structural rules (`wpH_pure`, `wpH_bind`, …) are immediate from `liftM` being a monad
morphism; the adequacy theorem `wpH_ofInterp_eq_wp_liftM` — that WP-via-handler agrees with
`Std.Do`'s WP of the `liftM` interpretation — is the same statement of uniqueness.

The design follows [Vistrup, Sammler, Jung. *Program Logics à la Carte.* POPL 2025], adapted
from coinductive ITrees to inductive `FreeM` and from Iris to `Std.Do`.
-/

@[expose] public section

namespace Cslib

open Std.Do

namespace FreeM

universe u v w

variable {F G : Type u → Type v} {ps : PostShape.{u}} {α β : Type u}

/-- A logical handler: an effect handler from `F` into the predicate-transformer monad
`PredTrans ps`. -/
abbrev LHandler (F : Type u → Type v) (ps : PostShape.{u}) : Type (max (u + 1) v) :=
  ∀ {ι : Type u}, F ι → PredTrans ps ι

namespace LHandler

/-- Sum of handlers; the counterpart of the paper's `H₁ ⊕ H₂`. -/
def sum (H₁ : LHandler F ps) (H₂ : LHandler G ps) :
    LHandler (fun α => F α ⊕ G α) ps :=
  fun op => Sum.elim H₁ H₂ op

@[simp] theorem sum_inl (H₁ : LHandler F ps) (H₂ : LHandler G ps)
    {ι : Type u} (x : F ι) :
    LHandler.sum H₁ H₂ (Sum.inl x : F ι ⊕ G ι) = H₁ x := rfl

@[simp] theorem sum_inr (H₁ : LHandler F ps) (H₂ : LHandler G ps)
    {ι : Type u} (y : G ι) :
    LHandler.sum H₁ H₂ (Sum.inr y : F ι ⊕ G ι) = H₂ y := rfl

/-- Derive a logical handler from an effect handler into any `[WP m ps]` monad, by composing
with `m`'s WP. -/
def ofInterp {m : Type u → Type w} [WP m ps]
    (interp : ∀ ι : Type u, F ι → m ι) : LHandler F ps :=
  fun {ι} op => wp (interp ι op)

@[simp] theorem ofInterp_apply {m : Type u → Type w} [WP m ps]
    (interp : ∀ ι : Type u, F ι → m ι) {ι : Type u} (op : F ι) :
    LHandler.ofInterp interp op = wp (interp ι op) := rfl

end LHandler

/-- Weakest-precondition interpretation of a `FreeM F α` program against a logical handler `H`.
Defined as `FreeM.liftM` instantiated at `PredTrans ps`, the unique monad morphism
`FreeM F → PredTrans ps` extending `H` per the universal property of `FreeM`. -/
def wpH (H : LHandler F ps) (x : FreeM F α) : PredTrans ps α :=
  x.liftM H

@[simp] theorem wpH_pure (H : LHandler F ps) (a : α) :
    wpH H (Pure.pure a : FreeM F α) = Pure.pure a := rfl

theorem wpH_liftBind (H : LHandler F ps) {ι : Type u}
    (op : F ι) (k : ι → FreeM F α) :
    wpH H (liftBind op k) = H op >>= fun x => wpH H (k x) := rfl

@[simp] theorem wpH_lift (H : LHandler F ps) {ι : Type u} (op : F ι) :
    wpH H (lift op : FreeM F ι) = H op :=
  liftM_lift _ op

@[simp] theorem wpH_bind (H : LHandler F ps) (x : FreeM F α) (f : α → FreeM F β) :
    wpH H (x >>= f) = wpH H x >>= fun a => wpH H (f a) :=
  liftM_bind _ x f

/-- Adequacy theorem: WP via `FreeM` against an `ofInterp`-derived handler agrees with
`Std.Do`'s WP of the `liftM` interpretation. Equivalently, two monad morphisms
`FreeM F → PredTrans ps` extending the same handler are equal. -/
theorem wpH_ofInterp_eq_wp_liftM
    {m : Type u → Type w} [Monad m] [WPMonad m ps]
    (interp : ∀ ι : Type u, F ι → m ι) (x : FreeM F α) :
    wpH (LHandler.ofInterp interp) x = wp (x.liftM (fun {_} => interp _)) := by
  induction x with
  | pure a => simp [wpH, WPMonad.wp_pure]
  | lift_bind op k ih =>
    simp only [wpH] at ih ⊢
    simp [WPMonad.wp_bind, ih]

/-- Records a default logical handler for `F` at shape `ps`, enabling the global
`WP (FreeM F) ps` instance and any `Triple`/`mvcgen` reasoning over `FreeM F`. -/
class HasHandler (F : Type u → Type v) (ps : outParam (PostShape.{u})) where
  /-- The default logical handler for `F`. -/
  handler {ι : Type u} : F ι → PredTrans ps ι

instance instWPFreeM [HasHandler F ps] : WP (FreeM F) ps where
  wp := wpH HasHandler.handler

instance instWPMonadFreeM [HasHandler F ps] : WPMonad (FreeM F) ps where
  wp_pure _ := rfl
  wp_bind x f := wpH_bind _ x f

end FreeM

end Cslib

/-! ## Transport to polynomial free monads

`Op P` indexes each shape by its response type. Translating a tree to this indexed
presentation lets us reuse the logical handlers and adequacy theorem above.
-/

namespace PFunctor.FreeM

open Algolean.Algorithms Cslib Std.Do

universe u v w

variable {P : PFunctor.{v, u}} {α β : Type u} {ps : PostShape.{u}}

/-- Extend a shape handler to indexed operations. -/
def onOp {m : Type u → Type w} (h : (a : P.A) → m (P.B a)) :
    {ι : Type u} → Op P ι → m ι
  | _, .call a => h a

/-- Relabel each shape by the corresponding indexed operation. -/
def equivFreeM (P : PFunctor.{v, u}) (α : Type u) : P.FreeM α ≃ Cslib.FreeM (Op P) α where
  toFun := PFunctor.FreeM.liftM (m := Cslib.FreeM (Op P)) (fun a => Cslib.FreeM.lift (.call a))
  invFun := Cslib.FreeM.liftM (m := P.FreeM) (onOp (P := P) (m := P.FreeM) lift)
  left_inv := by
    intro x
    induction x using PFunctor.FreeM.induction with
    | pure => rfl
    | lift_bind a k ih => simp [onOp, ih]
  right_inv := by
    intro x
    induction x using Cslib.FreeM.induction with
    | pure => rfl
    | lift_bind op k ih => cases op; simp [onOp, ih]

@[simp] theorem equivFreeM_pure (x : α) :
    equivFreeM P α (pure x) = pure x := rfl

@[simp] theorem equivFreeM_lift (a : P.A) :
    equivFreeM P (P.B a) (lift a) = Cslib.FreeM.lift (Op.call a) :=
  liftM_lift (m := Cslib.FreeM (Op P)) (fun b => Cslib.FreeM.lift (.call b)) a

@[simp] theorem equivFreeM_bind (x : P.FreeM α) (f : α → P.FreeM β) :
    equivFreeM P β (x >>= f) = equivFreeM P α x >>= fun a => equivFreeM P β (f a) :=
  liftM_bind _ x f

/-- Interpreting a program commutes with the change of presentation. -/
theorem liftM_equivFreeM {m : Type u → Type w} [Monad m] [LawfulMonad m]
    (h : (a : P.A) → m (P.B a)) (x : P.FreeM α) :
    (equivFreeM P α x).liftM (onOp (P := P) (m := m) h) = x.liftM h := by
  induction x using PFunctor.FreeM.induction with
  | pure => rfl
  | lift_bind a k ih => simp [equivFreeM, onOp] at ih ⊢; simp [ih]

/-- Pull back the indexed weakest precondition along the monad equivalence. -/
def wpH (h : (a : P.A) → PredTrans ps (P.B a)) (x : P.FreeM α) : PredTrans ps α :=
  Cslib.FreeM.wpH (onOp (P := P) (m := PredTrans ps) h) (equivFreeM P α x)

/-- The transported WP agrees with interpreting the polynomial tree directly. -/
theorem wpH_eq_liftM (h : (a : P.A) → PredTrans ps (P.B a)) (x : P.FreeM α) :
    wpH (P := P) h x = x.liftM (m := PredTrans ps) h :=
  liftM_equivFreeM (m := PredTrans ps) h x

/-- Adequacy follows from the corresponding theorem for indexed operations. -/
theorem wpH_ofInterp_eq_wp_liftM {m : Type u → Type w} [Monad m] [WPMonad m ps]
    (h : (a : P.A) → m (P.B a)) (x : P.FreeM α) :
    wpH (P := P) (fun a => wp (h a)) x = wp (x.liftM h) := by
  rw [← liftM_equivFreeM h x, ← Cslib.FreeM.wpH_ofInterp_eq_wp_liftM]
  unfold wpH
  congr 1
  funext ι op
  cases op
  rfl

/-- The default logical interpretation of each polynomial shape. -/
class HasHandler (P : PFunctor.{v, u}) (ps : outParam (PostShape.{u})) where
  /-- Predicate transformer of a single operation. -/
  handler (a : P.A) : PredTrans ps (P.B a)

instance [HasHandler P ps] : WP P.FreeM ps where
  wp := wpH (P := P) (HasHandler.handler (P := P))

instance [HasHandler P ps] : WPMonad P.FreeM ps where
  wp_pure _ := rfl
  wp_bind x f := by
    change wpH _ (x >>= f) = _
    rw [wpH, equivFreeM_bind, Cslib.FreeM.wpH_bind]
    rfl

end PFunctor.FreeM

namespace Algolean.Algorithms.Prog

open Cslib.FreeM Std.Do

universe u v w

variable {Q : Type u → Type v} [i : Query Q] {ps : PostShape.{u}} {α : Type u}

/-- Specialize the transported WP to an indexed query handler. -/
abbrev wpH (H : LHandler Q ps) (x : Prog Q α) : PredTrans ps α :=
  PFunctor.FreeM.wpH (P := Query.poly Q) (fun a => H (i.equiv a).2) x

instance [HasHandler Q ps] : PFunctor.FreeM.HasHandler (Query.poly Q) ps where
  handler a := HasHandler.handler (i.equiv a).2

theorem wpH_eq_interpret (H : LHandler Q ps) (x : Prog Q α) :
    wpH H x = x.liftM (m := PredTrans ps) H :=
  PFunctor.FreeM.wpH_eq_liftM (P := Query.poly Q)
    (fun a => H (i.equiv a).2) x

/-- Computing weakest preconditions commutes with interpreting the program. -/
theorem wpH_ofInterp_eq_wp_interpret {m : Type u → Type w} [Monad m] [WPMonad m ps]
    (h : ∀ ι : Type u, Q ι → m ι) (P : Prog Q α) :
    wpH (LHandler.ofInterp h) P = wp (P.liftM (m := m) (h _)) :=
  PFunctor.FreeM.wpH_ofInterp_eq_wp_liftM (P := Query.poly Q) (m := m)
    (fun a => h _ (i.equiv a).2) P

end Algolean.Algorithms.Prog
