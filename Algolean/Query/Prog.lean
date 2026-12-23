/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Algolean.Query.Basic
public import Cslib.Foundations.Data.PFunctor.Free.Fold

/-!
# Programs over indexed queries

`Prog Q` is the free monad on the polynomial presentation of `Q`. The interface below
lets programs, handlers and proofs use the original indexed operations throughout.
-/

@[expose] public section

namespace Algolean.Algorithms

universe u v w z

/-- The free monad on the polynomial presentation of a query family. -/
abbrev Prog (Q : Type u → Type v) [Query Q] (α : Type w) :=
  (Query.poly Q).FreeM α

namespace Prog

variable {Q : Type u → Type v} [i : Query Q] {ι : Type u} {α : Type w} {β : Type z}

/-- Issue a single query. Transport its result along the shape equivalence. -/
def lift (q : Q ι) : Prog Q ι :=
  Equiv.piCongrLeft (fun p : Σ ι, Q ι => Prog Q p.1) i.equiv
    (PFunctor.FreeM.lift (P := Query.poly Q)) ⟨ι, q⟩

instance : CoeOut (Q ι) (Prog Q ι) := ⟨lift⟩

private theorem lift_equiv (a : i.Shape) :
    lift (i.equiv a).2 = PFunctor.FreeM.lift (P := Query.poly Q) a :=
  Equiv.piCongrLeft_apply_apply (fun p : Σ ι, Q ι => Prog Q p.1) i.equiv
    (PFunctor.FreeM.lift (P := Query.poly Q)) a

/-- Induction over programs in terms of the original query constructors. -/
theorem inductionOn {motive : Prog Q α → Prop} (x : Prog Q α)
    (pure : ∀ a, motive (pure a))
    (liftBind : ∀ {ι : Type u} (q : Q ι) (k : ι → Prog Q α),
      (∀ b, motive (k b)) → motive ((Prog.lift q).bind k)) : motive x := by
  induction x using PFunctor.FreeM.induction with
  | pure a => exact pure a
  | lift_bind a k ih =>
    rw [← lift_equiv (Q := Q) a]
    exact liftBind _ k ih

/-- Fold a program using an algebra on indexed operations. -/
def fold (onValue : α → β) (onQuery : {ι : Type u} → Q ι → (ι → β) → β)
    (x : Prog Q α) : β :=
  PFunctor.FreeM.foldFreeM (P := Query.poly Q) onValue (fun a => onQuery (i.equiv a).2) x

@[simp] theorem fold_liftBind (onValue : α → β) (onQuery : {ι : Type u} → Q ι → (ι → β) → β)
    (q : Q ι) (k : ι → Prog Q α) :
    fold onValue onQuery ((lift q).bind k) =
      onQuery q (fun b => fold onValue onQuery (k b)) := by
  suffices ∀ p : Σ ι, Q ι, ∀ f : p.1 → Prog Q α, fold onValue onQuery ((lift p.2).bind f) =
      onQuery p.2 (fun b => fold onValue onQuery (f b)) from this ⟨ι, q⟩ k
  intro p
  obtain ⟨a, rfl⟩ := i.equiv.surjective p
  intro f
  rw [lift_equiv]
  rfl

variable {m : Type u → Type w} [Monad m] {α β : Type u}

/-- Interpret each query using the indexed handler `h`. -/
def liftM (x : Prog Q α) (h : {ι : Type u} → Q ι → m ι) : m α :=
  PFunctor.FreeM.liftM (P := Query.poly Q) (m := m) (fun a => h (i.equiv a).2) x

variable (h : {ι : Type u} → Q ι → m ι)

@[simp] theorem liftM_pure (x : α) : liftM (pure x) @h = pure x := rfl

@[simp] theorem liftM_lift_bind (q : Q ι) (k : ι → Prog Q α) :
    liftM (lift q >>= k) @h = h q >>= fun b => (k b).liftM @h := by
  unfold liftM
  rw [PFunctor.FreeM.liftM_eq_foldFreeM]
  exact fold_liftBind pure (fun op f => h op >>= f) q k

@[simp] theorem liftM_lift [LawfulMonad m] (q : Q ι) : liftM (lift q) @h = h q := by
  simpa using liftM_lift_bind (Q := Q) (m := m) h q (pure : ι → Prog Q ι)

@[simp] theorem liftM_bind [LawfulMonad m] (x : Prog Q α) (k : α → Prog Q β) :
    liftM (x >>= k) @h = x.liftM @h >>= fun a => (k a).liftM @h :=
  PFunctor.FreeM.liftM_bind _ x k

end Prog

end Algolean.Algorithms
