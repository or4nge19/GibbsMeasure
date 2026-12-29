/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restricting scalars in second derivatives

`ContDiffAt.restrictScalars_fderiv_fderiv_apply`: for `f` of class `C²` over `𝕜'` at `x` and a
subfield `𝕜`, the second derivative over `𝕜'` is the second derivative over `𝕜`,
`D²_{𝕜'} f(x)[v][w] = D²_𝕜 f(x)[v][w]` (over `ℂ ⊇ ℝ`: the complex Hessian of a holomorphic
function is its real Hessian). It is the case `n = 2` of Mathlib's
`ContDiffAt.restrictScalars_iteratedFDeriv`, in the `fderiv (fderiv ·)` form.

`ContDiff.fderiv_fderiv_apply_eq_of_comp_eq`: if `f` is `C²` over `𝕜'` and `f ∘ ι = o ∘ g` for a
`C²` map `g` over `𝕜` and `𝕜`-linear `ι`, `o`, then `D²_{𝕜'} f(ι x)[ι u][ι v] = o (D²_𝕜 g(x)[u][v])`
(over `ℂ ⊇ ℝ`: the complex Hessian of a holomorphic extension `f` of a real function `g` along a
real form `ι`, read on the real form; `ContinuousLinearMap.iteratedFDeriv_comp_left`, `_right`).

Searched (pin `d13f23b7`): `Mathlib.Analysis.Calculus.ContDiff.RestrictScalars` and
`Mathlib.Analysis.Calculus.FDeriv.RestrictScalars` state the iterated and first derivatives
only; the carrier and the sibling worktrees have no `fderiv (fderiv ·)` form.
-/

@[expose] public section

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜' E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜' F] {x : E} {f : E → F}

/-- **The second derivative over a larger field is the second derivative over a subfield**: for
`f` of class `C²` over `𝕜'` at `x`, `D²_{𝕜'} f(x)[v][w] = D²_𝕜 f(x)[v][w]`
(`ContDiffAt.restrictScalars_iteratedFDeriv` at `n = 2`). -/
theorem ContDiffAt.restrictScalars_fderiv_fderiv_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 𝕜' E] [NormedSpace 𝕜 F]
    [IsScalarTower 𝕜 𝕜' F] (h : ContDiffAt 𝕜' 2 f x) (v w : E) :
    fderiv 𝕜' (fderiv 𝕜' f) x v w = fderiv 𝕜 (fderiv 𝕜 f) x v w := by
  have e := ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := 𝕜) (n := 2) h
  have e' := congrArg (fun T ↦ T ![v, w]) e
  simpa only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using e'

/-- **The second derivative of an extension, read on the real form**: if `f` is `C²` over `𝕜'`,
`g` is `C²` over a subfield `𝕜` and `f (ι y) = o (g y)` for `𝕜`-linear `ι`, `o`, then
`D²_{𝕜'} f(ι x)[ι u][ι v] = o (D²_𝕜 g(x)[u][v])` (`restrictScalars_fderiv_fderiv_apply`, then the
chain rule for linear maps, `ContinuousLinearMap.iteratedFDeriv_comp_left`, `_right`). -/
theorem ContDiff.fderiv_fderiv_apply_eq_of_comp_eq (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 𝕜' E] [NormedSpace 𝕜 F]
    [IsScalarTower 𝕜 𝕜' F] {G H : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (hf : ContDiff 𝕜' 2 f) {g : G → H}
    (hg : ContDiff 𝕜 2 g) (ι : G →L[𝕜] E) (o : H →L[𝕜] F) (h : ∀ y, f (ι y) = o (g y))
    (x u v : G) : fderiv 𝕜' (fderiv 𝕜' f) (ι x) (ι u) (ι v) = o (fderiv 𝕜 (fderiv 𝕜 g) x u v) := by
  rw [hf.contDiffAt.restrictScalars_fderiv_fderiv_apply 𝕜]
  have hfun : f ∘ ι = o ∘ g := funext h
  have e1 := ι.iteratedFDeriv_comp_right (hf.restrict_scalars 𝕜) x (i := 2) (by norm_num)
  have e2 := o.iteratedFDeriv_comp_left (hg.contDiffAt (x := x)) (i := 2) (by norm_num)
  rw [hfun] at e1
  have e := congrArg (fun T ↦ T ![u, v]) (e1.symm.trans e2)
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using e
