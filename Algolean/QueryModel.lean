/-
Copyright (c) 2025 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve, Shreyas Srinivas, Eric Wieser
-/

module

public import Cslib
public import Algolean.AddWriter.Basic
public import Algolean.FreeWP.WP
public import Algolean.Query.Derive

/-!
# Query model

This file defines a simple query language modeled as a free monad over a polynomial functor.
A query family `Q : Type u → Type v` describes operations indexed by their response types.
A `Query Q` instance presents these operations as the shapes of `Query.poly Q`, with the
possible responses to each operation as its positions.

## Main definitions

- `Model Q c`: A model type for a query type `Q : Type u → Type v` and cost type `c`
- `Prog Q α`: The type of programs of query type `Q` and return type `α`.
  This is a free monad under the hood
- `Prog.eval`, `Prog.time`: concrete execution semantics of a `Prog Q α` for a given model of `Q`

## How to set up an algorithm

This model is a lightweight framework for specifying and verifying both the correctness
and complexity of algorithms in lean. To specify an algorithm, one must:
1. Define an inductive type of queries. Use `deriving Query` and give it an index
   which determines the output type of the query. Additionally, it helps to have a parameter `α`
   on which the index type depends. This way, any instance parameters of `α` can be used easily
   for the output types. The signatures of `Model.evalQuery` and `Model.cost` are fixed.
   So you can't supply instances for the index type there.
2. Define a record of the `Model Q C` structure that specifies the evaluation and time (cost) of
   each query.
3. Write your algorithm as a monadic program in `Prog Q α`. With sufficient type annotations
   each query `q : Q ι` is automatically lifted into `Prog Q ι`.

If you already have a polynomial functor `P`, use `Op P` as the query family in step 1.
For each shape `a : P.A`, the query `Op.call a` requests a response of type `P.B a`.

## Tags
query model, free monad, time complexity, Prog
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib
/--
A model type for a query type `QType` and cost type `Cost`. It consists of
two fields, which respectively define the evaluation and cost of a query.
-/
structure Model (QType : Type u → Type v) (Cost : Type w) where
  /-- Evaluates a query `q : Q ι` to return a result of type `ι`. -/
  evalQuery : QType ι → ι
  /-- Counts the operational cost of a query `q : Q ι` to return a result of type `Cost`.
  The cost could represent any desired complexity measure,
  including but not limited to time complexity. -/
  cost : QType ι → Cost


/-- lift `Model.cost` to `AddWriter Cost ι` -/
abbrev Model.timeQuery
    (M : Model Q Cost) (x : Q ι) : AddWriter Cost ι :=
  AddWriter.mk (M.evalQuery x) (M.cost x)

section

variable {Q : Type u → Type v} {ι α β : Type u} {Cost : Type w}
variable [Query Q]

/-- Evaluate a program under a model by interpreting queries in `Id`. -/
def Prog.eval (P : Prog Q α) (M : Model Q Cost) : α :=
  Id.run <| P.liftM (fun q => pure (M.evalQuery q))

@[simp, grind =]
theorem Prog.eval_pure (a : α) (M : Model Q Cost) :
    Prog.eval (pure a) M = a := rfl

@[simp, grind =]
theorem Prog.eval_bind (x : Prog Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.eval (x >>= f) M = Prog.eval (f (x.eval M)) M := by
  simp [eval]

@[simp, grind =]
theorem Prog.eval_lift (x : Q α) (M : Model Q Cost) :
    Prog.eval (lift x) M = M.evalQuery x := by
  simp [eval]

@[grind =]
theorem Prog.eval_liftBind (x : Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.eval (lift x >>= f) M = Prog.eval (f (M.evalQuery x)) M := by
  rw [eval, liftM_lift_bind]
  rfl

/-- Accumulate the cost of a program by interpreting queries in `AddWriter Cost`. -/
def Prog.time [AddZero Cost] (P : Prog Q α) (M : Model Q Cost) : Cost :=
  (P.liftM M.timeQuery).tell

@[simp, grind =]
lemma Prog.time_pure [AddZero Cost] (a : α) (M : Model Q Cost) :
    Prog.time (pure a) M = 0 := rfl

@[simp, grind =]
theorem Prog.time_liftBind [AddZero Cost]
    (x : Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.time (lift x >>= f) M = M.cost x + Prog.time (f (M.evalQuery x)) M := by
  simp [time]

@[simp, grind =]
lemma Prog.time_lift [AddZero Cost] (x : Q α) (M : Model Q Cost) :
    Prog.time (lift x) M = M.cost x + 0 := by
  simpa using time_liftBind x (pure : α → Prog Q α) M

/-- Tracking costs does not affect the return value. -/
private lemma Prog.eval_eq_timeQuery_ret [AddZero Cost] (P : Prog Q α) (M : Model Q Cost) :
    P.eval M = (P.liftM M.timeQuery).ret := by
  induction P using Prog.inductionOn with
  | pure a => rfl
  | liftBind op k ih => simp [ih]

@[simp, grind =]
lemma Prog.time_bind [AddMonoid Cost] (M : Model Q Cost)
    (op : Prog Q ι) (cont : ι → Prog Q α) :
    Prog.time (op >>= cont) M =
      Prog.time op M + Prog.time (cont (Prog.eval op M)) M := by
  simp [time, eval_eq_timeQuery_ret]

@[simp]
lemma Prog.eval_map (f : α → β) (x : Prog Q α) (M : Model Q Cost) :
    Prog.eval (f <$> x) M = f (x.eval M) := by
  rw [← bind_pure_comp, eval_bind, eval_pure]

@[simp]
lemma Prog.time_map [AddMonoid Cost] (f : α → β) (x : Prog Q α) (M : Model Q Cost) :
    Prog.time (f <$> x) M = x.time M := by
  rw [← bind_pure_comp, time_bind, time_pure, add_zero]

section Reduction

/-- A reduction structure from query type `Q₁` to query type `Q₂`. -/
structure Reduction (Q₁ : Type u → Type v) (Q₂ : Type u → Type w) [Query Q₂] where
  /-- `reduce (q : Q₁ α)` is a program `P : Prog Q₂ α` that is intended to
  implement `q` in the query type `Q₂` -/
  reduce {α : Type u} : Q₁ α → Prog Q₂ α

variable {Q₁ : Type u → Type v} {Q₂ : Type u → Type z} [Query Q₁] [Query Q₂]

/--
`Prog.reduceProg` takes a reduction structure from a query `Q₁` to `Q₂` and extends its
`reduce` function to programs on the query type `Q₁`.
-/
abbrev Prog.reduceProg (P : Prog Q₁ α) (red : Reduction Q₁ Q₂) : Prog Q₂ α :=
  P.liftM red.reduce

/-- A reduction preserves evaluation when it correctly implements each query. -/
theorem Prog.reduceProg_eval
    (P : Prog Q₁ α) (red : Reduction Q₁ Q₂)
    (M₁ : Model Q₁ Cost₁) (M₂ : Model Q₂ Cost₂)
    (hCorrect : ∀ {ι} (q : Q₁ ι), (red.reduce q).eval M₂ = M₁.evalQuery q) :
    (P.reduceProg red).eval M₂ = P.eval M₁ := by
  induction P using Prog.inductionOn with
  | pure a => rfl
  | liftBind op k ih => simp [reduceProg, hCorrect, ih]

/-- The cost of a reduced program is the sum of per-query reduction costs. -/
theorem Prog.reduceProg_time [AddMonoid Cost]
    (P : Prog Q₁ α) (red : Reduction Q₁ Q₂)
    (M₁ : Model Q₁ Cost₁) (M₂ : Model Q₂ Cost)
    (hCorrect : ∀ {ι} (q : Q₁ ι), (red.reduce q).eval M₂ = M₁.evalQuery q) :
    (P.reduceProg red).time M₂ =
      (P.liftM (fun q => AddWriter.mk (M₁.evalQuery q) ((red.reduce q).time M₂))).tell := by
  induction P using Prog.inductionOn with
  | pure a => rfl
  | liftBind op k ih => simp [reduceProg, hCorrect, ih]

end Reduction

end

section WeakestPrecondition
/-!
## Weakest preconditions for query programs

`Algolean.FreeWP.WP` transports the weakest-precondition framework for `Cslib.FreeM`
to `PFunctor.FreeM`. The bridge is a *logical handler*
read off a model: a `Model Q Cost` already carries an interpreter `evalQuery : Q ι → ι`, and viewing
that as an interpreter into `Id` produces a handler at the pure post-shape `.pure`, against which
we can state Hoare triples about the *result value* a program computes under the model.

The cost field plays no role here — `.pure` tracks only the returned value — so the construction
works for a model over *any* cost type, with no algebraic structure required. To register a query
type's canonical model as the default for `mvcgen`/`Triple` reasoning, provide a `HasModel`
instance; the global `WP (Prog Q) .pure` instance then fires automatically.
-/

open Cslib Cslib.FreeM Std.Do

variable {Q : Type u → Type v} {Cost : Type w} {ι α : Type u}
variable [Query Q]

/-- The logical handler induced by a model `M : Model Q Cost`: interpret each query through
`M.evalQuery` into `Id` (where `pure` is the identity), then take its weakest precondition at the
pure post-shape. This is the bridge that turns a query model into a `Std.Do` effect, so
`mvcgen`/`Triple` reasoning works on any `Prog Q α`. -/
def Model.handler (M : Model Q Cost) : LHandler Q .pure :=
  LHandler.ofInterp (m := Id) (fun _ q => M.evalQuery q)

/-- A query type equipped with a designated default cost model. Registering an instance lets the
generic `HasHandler`/`WP (Prog Q) .pure` instances fire, so query programs plug into
`Std.Do`'s `Triple`/`mvcgen` infrastructure with no per-type boilerplate. -/
class HasModel (Q : Type u → Type v) (Cost : outParam (Type w)) where
  /-- The designated default model for `Q`. -/
  model : Model Q Cost

/-- Generic handler instance: every query type with a default `HasModel` gets the WP framework at
the pure post-shape, induced by that model. This is the single instance that "generates" a handler
for an arbitrary model. -/
instance instHasHandlerOfModel [HasModel Q Cost] : HasHandler Q .pure where
  handler := (HasModel.model (Cost := Cost)).handler

/-- Adequacy for the query model: the WP of a query program against a model's handler agrees with
`Std.Do`'s WP of its `Id`-interpretation under that model — i.e. with what the program
`eval`uates to. -/
theorem Model.wp_eq_wp_interp (M : Model Q Cost) (P : Prog Q α) :
    Prog.wpH M.handler P = wp (P.liftM (fun {_} q => (M.evalQuery q : Id _))) :=
  Prog.wpH_ofInterp_eq_wp_interpret (Q := Q) (m := Id) (fun _ q => M.evalQuery q) P

/-- The single-query Hoare spec, generic over any registered model: to establish postcondition `Q'`
after running a query `q`, it suffices that `Q'` holds of the value `HasModel.model.evalQuery q`
that the model returns. Tagged `@[spec]` so `mvcgen` discharges every lifted query automatically. -/
@[spec]
theorem Spec.query [HasModel Q Cost] (q : Q ι) {Q' : PostCond ι .pure} :
    Triple (Prog.lift q : Prog Q ι)
      (Q'.1 ((HasModel.model : Model Q Cost).evalQuery q)) Q' := by
  apply Triple.iff.mpr
  change _ ⊢ₛ (Prog.wpH (HasModel.model : Model Q Cost).handler (Prog.lift q)).apply Q'
  rw [Prog.wpH_eq_interpret, Prog.liftM_lift]
  exact SPred.entails.rfl

/-- Adequacy bridge: a pure-shape Hoare triple with trivial precondition yields a fact about the
value the program `eval`uates to under the registered model. This turns an `mvcgen` proof about a
`Prog Q` program directly into a statement about `Prog.eval`. -/
theorem eval_of_triple [HasModel Q Cost] {prog : Prog Q α} {φ : α → Prop}
    (h : ⦃⌜True⌝⦄ prog ⦃⇓r => ⌜φ r⌝⦄) :
    φ (prog.eval (HasModel.model : Model Q Cost)) :=
  Id.of_wp_run_eq
    (prog := prog.liftM (fun {_} q => ((HasModel.model : Model Q Cost).evalQuery q : Id _)))
    rfl φ (by rw [← (HasModel.model : Model Q Cost).wp_eq_wp_interp prog]; exact h)

end WeakestPrecondition

end Algorithms

end Algolean
