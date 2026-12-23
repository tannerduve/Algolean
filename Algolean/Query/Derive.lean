/-
Copyright (c) 2026 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Algolean.Query.Basic
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
public meta import Lean.Meta.Constructions.CasesOn
public meta import Lean.Meta.Constructions.CtorElim
public meta import Lean.Meta.Constructions.CtorIdx
public meta import Lean.Meta.Constructions.NoConfusion
public meta import Lean.Meta.Constructions.RecOn

/-!
# Deriving query signatures

For a family `Q params indices R`, generate `Q.Shape params indices` by dropping only the
response index from each constructor's result. Constructor arguments, including implicit
arguments and occurrences of `Q` itself, remain unchanged. If a constructor accepts an
arbitrary response type as an input, the shape must be large enough to store it.
-/

namespace Algolean.Algorithms.Query

open Lean Meta Elab Command Lean.Parser.Term

meta section

private def mkShape (q : InductiveVal) : TermElabM InductiveVal := do
  let name := q.name ++ `Shape
  let (type, numParams) ← forallTelescope q.type fun args result => do
    let some arg := args.back? | throwError "expected a response type index for {q.name}"
    let ty ← inferType arg
    unless ty.isSort && ty.sortLevel!.isNeverZero && result.isSort do
      throwError "the last argument of {q.name} must be a type"
    -- Lean promotes an index shared by all constructors to a parameter. Dropping
    -- this parameter from the family makes it an ordinary field in each shape.
    if q.numIndices == 0 && !q.ctors.isEmpty && !result.sortLevel!.geq ty.sortLevel!.succ then
      throwError "the response type of {q.name} is an input too large for its shape universe"
    return (← mkForallFVars args.pop result, min q.numParams args.pop.size)
  let shape := mkConst name (q.levelParams.map mkLevelParam)
  let ctors ← q.ctors.mapM fun ctor => do
    let c ← getConstInfoCtor ctor
    let type ← forallTelescope c.type fun fields result =>
      mkForallFVars fields (mkAppN shape result.getAppArgs.pop)
    return { name := ctor.updatePrefix name, type : Constructor }
  addDecl <| .inductDecl q.levelParams numParams [{ name, type, ctors }] false
  addDocStringCore name s!"Operations of `{q.name}` with the response type index erased."
  Lean.compileDecls #[name]
  mkCasesOn name
  mkRecOn name
  mkCtorIdx name
  mkCtorElim name
  Lean.mkNoConfusion name
  getConstInfoInduct name

private def mkQueryInstance (q : InductiveVal) (shape : InductiveVal) : TermElabM Command := do
  let args ← Deriving.mkInductArgNames shape
  let binders := (← Deriving.mkImplicitBinders args).map (⟨·.raw⟩)
  -- A universe may only occur in the response index that was removed.
  let levels := q.levelParams.toArray.map mkIdent
  let params := args.map mkIdent
  let family ← `(@$(mkCIdent q.name):ident.{$levels,*} $params*)
  let shapes ← `(@$(mkCIdent shape.name):ident.{$levels,*} $params*)
  -- Matching on preceding indices lets each branch refine the result, e.g. a register
  -- size `m + n` in a parallel circuit.
  let indices := params.extract shape.numParams params.size
  let wilds : Array Term := Array.replicate indices.size (← `(_))
  let arg := mkIdent (← mkFreshUserName `a)
  let discrs := indices.push arg
  let mut toOps := #[]
  let mut toShapes := #[]
  for ctor in q.ctors, requestCtor in shape.ctors do
    let c ← getConstInfoCtor requestCtor
    -- Match explicitly so implicit constructor arguments survive the round trip.
    let mut xs : Array Term := (params.take shape.numParams).map (⟨·.raw⟩)
    for _ in [:c.numFields] do
      xs := xs.push (mkIdent (← mkFreshUserName `x))
    let op ← `(@$(mkCIdent ctor):ident $xs:term*)
    let request ← `(@$(mkCIdent requestCtor):ident $xs:term*)
    let ty ← if q.numIndices == 0 then pure xs[shape.numParams]! else `(_)
    let input ← `(⟨$ty, $op⟩)
    let pats := wilds.push request
    toOps := toOps.push (← `(matchAltExpr| | $[$pats:term],* => $input:term))
    let pats := wilds.push input
    toShapes := toShapes.push (← `(matchAltExpr| | $[$pats:term],* => $request:term))
  `(command| instance $binders:bracketedBinder* : Query $family where
      Shape := $shapes
      equiv := {
        toFun := fun $arg => match $[$discrs:ident],* with $toOps:matchAlt*
        invFun := fun $arg => match $[$discrs:ident],* with $toShapes:matchAlt*
        left_inv := by intro a; cases a <;> rfl
        right_inv := by intro p; cases p with | mk _ op => cases op <;> rfl
      })

initialize registerDerivingHandler ``Query fun decls => do
  for name in decls do
    let q ← getConstInfoInduct name
    let cmd ← liftTermElabM do
      mkQueryInstance q (← mkShape q)
    -- The level names may have been local to the inductive declaration.
    withScope (fun sc => { sc with opts := autoImplicit.set sc.opts true }) do
      elabCommand cmd
  return true

end

end Algolean.Algorithms.Query
