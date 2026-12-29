/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Second derivatives of a composite with linear maps over a subfield, at one point

`ContDiffAt.fderiv_fderiv_clm_comp_comp_apply`: for `f` of class `C²` over `𝕜'` at the point
`ι x` only, a subfield `𝕜` and `𝕜`-linear maps `ι`, `o`,
`D²_𝕜 (o ∘ f ∘ ι)(x)[u][v] = o (D²_{𝕜'} f(ι x)[ι u][ι v])`. Over `ℂ ⊇ ℝ`: the real Hessian of a
real function that agrees near `x` with `o ∘ f ∘ ι`, `f` holomorphic near `ι x` only, read through
the complex Hessian of `f`. It is the local form of `ContDiff.fderiv_fderiv_apply_eq_of_comp_eq`
(which asks `f` to be `C²` everywhere).
-/

@[expose] public section

open Filter Topology

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜' E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜' F] {f : E → F}

/-- **The second derivative of a composite with linear maps, over a subfield, at one point**:
for `f` of class `C²` over `𝕜'` at `ι x` and `𝕜`-linear `ι`, `o`,
`D²_𝕜 (o ∘ f ∘ ι)(x)[u][v] = o (D²_{𝕜'} f(ι x)[ι u][ι v])`
(`restrictScalars_fderiv_fderiv_apply`, then `ContinuousLinearMap.iteratedFDeriv_comp_left` and,
on an open neighbourhood of `ι x` where `f` is `C²`,
`ContinuousLinearMap.iteratedFDeriv_comp_right_of_isOpen`). -/
theorem ContDiffAt.fderiv_fderiv_clm_comp_comp_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 𝕜' E] [NormedSpace 𝕜 F]
    [IsScalarTower 𝕜 𝕜' F] {G H : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (ι : G →L[𝕜] E) (o : F →L[𝕜] H) {x : G}
    (hf : ContDiffAt 𝕜' 2 f (ι x)) (u v : G) :
    fderiv 𝕜 (fderiv 𝕜 (fun y ↦ o (f (ι y)))) x u v =
      o (fderiv 𝕜' (fderiv 𝕜' f) (ι x) (ι u) (ι v)) := by
  rw [hf.restrictScalars_fderiv_fderiv_apply 𝕜]
  have hf' : ContDiffAt 𝕜 2 f (ι x) := hf.restrict_scalars 𝕜
  obtain ⟨s, hs, hfs⟩ := hf'.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.1 hs
  have e1 := ι.iteratedFDeriv_comp_right_of_isOpen hto (hfs.mono hts) hxt (i := 2) le_rfl
  have e2 := o.iteratedFDeriv_comp_left (hf'.comp x ι.contDiff.contDiffAt) (i := 2) le_rfl
  have e := congrArg (fun T ↦ T ![u, v]) (e2.trans (congrArg o.compContinuousMultilinearMap e1))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_def]
    using e

/-! ### Axiom guards -/

/-- info:
'ContDiffAt.fderiv_fderiv_clm_comp_comp_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContDiffAt.fderiv_fderiv_clm_comp_comp_apply
