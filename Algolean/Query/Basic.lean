/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Logic.Equiv.Sum

/-!
# Polynomial presentations of indexed queries

A query family specifies the response type as an index. A polynomial presentation
stores the operations in a type of shapes without quantifying over all response types.
-/

@[expose] public section

namespace Algolean.Algorithms

universe u v w

/-- A small presentation of the operations of an indexed query family. -/
class Query (Q : Type u → Type v) where
  /-- The type of operations, including their inputs. -/
  Shape : Type v
  /-- Recover the response type and the corresponding indexed operation. -/
  equiv : Shape ≃ Σ ι : Type u, Q ι

/-- The polynomial functor with one direction for each possible response. -/
def Query.poly (Q : Type u → Type v) [i : Query Q] : PFunctor.{v, u} where
  A := i.Shape
  B := fun a => (i.equiv a).1

instance {Q : Type u → Type v} {R : Type u → Type w} [i : Query Q] [j : Query R] :
    Query (fun ι => Q ι ⊕ R ι) where
  Shape := i.Shape ⊕ j.Shape
  equiv := (i.equiv.sumCongr j.equiv).trans (Equiv.sigmaSumDistrib Q R).symm

/-- Use an arbitrary polynomial signature as an indexed query family. -/
inductive Op (P : PFunctor.{u, v}) : Type v → Type u where
  /-- Ask the operation at the given shape. -/
  | call (a : P.A) : Op P (P.B a)

instance (P : PFunctor.{u, v}) : Query (Op P) where
  Shape := P.A
  equiv := {
    toFun := fun a => ⟨P.B a, .call a⟩
    invFun := fun ⟨_, .call a⟩ => a
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨_, op⟩; cases op; rfl
  }

@[simp] theorem Query.poly_op (P : PFunctor) : Query.poly (Op P) = P := rfl

end Algolean.Algorithms
