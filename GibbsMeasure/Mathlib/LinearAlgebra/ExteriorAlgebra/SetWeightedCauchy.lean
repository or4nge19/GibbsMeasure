/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNorm
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Cauchy's estimate in a set-weighted coefficient norm

Let `z ↦ F z` be a Grassmann-valued function whose coefficients in the ordered-monomial basis are
holomorphic on a closed disc `closedBall c r`, and let `x` be the element whose coefficients are
the derivatives of those of `F` at `c`. For a weight `W ≥ 0` on the sets of generators, the
set-weighted coefficient norm of `x` is at most `K / r` when that of `F` is at most `K` on the
circle `sphere c r`. The weighted sum is the norm of the finite `L¹` space of weighted
coefficients, so Cauchy's integral is taken before the weighted sum, and no factor counting the
monomials appears. The weighted coefficient norm `weightedCoeffNorm b w` is the product weight
(`weightedCoeffNorm_eq_setWeightedCoeffNorm`).

* `ExteriorAlgebra.setWeightedCoeffNorm_le_div_of_hasDerivAt`.
-/

@[expose] public section

noncomputable section

open Module Metric Finset

namespace ExteriorAlgebra

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]

/-- **Cauchy's estimate in a set-weighted coefficient norm.** If the coefficients of `F` are
holomorphic on the closed disc `closedBall c r`, `r > 0`, the coefficients of `x` are their
derivatives at `c`, and `∑ₛ ‖F(z)ₛ‖ W(s) ≤ K` on the circle `sphere c r` for a weight `W ≥ 0`,
then `∑ₛ ‖xₛ‖ W(s) ≤ K / r`. -/
theorem setWeightedCoeffNorm_le_div_of_hasDerivAt (b : Basis I ℂ M) {W : Finset I → ℝ}
    (hW : 0 ≤ W) {F : ℂ → ExteriorAlgebra ℂ M} {x : ExteriorAlgebra ℂ M} {c : ℂ} {r K : ℝ}
    (hr : 0 < r)
    (hF : ∀ S, DifferentiableOn ℂ (fun z ↦ b.ExteriorAlgebra.repr (F z) S) (closedBall c r))
    (hx : ∀ S, HasDerivAt (fun z ↦ b.ExteriorAlgebra.repr (F z) S)
      (b.ExteriorAlgebra.repr x S) c)
    (hK : ∀ z ∈ sphere c r, setWeightedCoeffNorm b W (F z) ≤ K) :
    setWeightedCoeffNorm b W x ≤ K / r := by
  let T (y : ExteriorAlgebra ℂ M) : PiLp 1 (fun _ : Finset I ↦ ℂ) :=
    WithLp.toLp 1 fun S ↦ (W S : ℝ) • b.ExteriorAlgebra.repr y S
  have hW' : ∀ S, ‖W S‖ = W S := fun S ↦ Real.norm_of_nonneg (hW S)
  have hnorm (y : ExteriorAlgebra ℂ M) : ‖T y‖ = setWeightedCoeffNorm b W y := by
    simp only [T, PiLp.norm_eq_of_L1, norm_smul, hW', setWeightedCoeffNorm, mul_comm]
  have hd : DifferentiableOn ℂ (fun z ↦ T (F z)) (closedBall c r) := by
    apply (PiLp.continuousLinearEquiv 1 ℂ
      (fun _ : Finset I ↦ ℂ)).symm.differentiable.comp_differentiableOn
    exact differentiableOn_pi.2 fun S ↦ (hF S).const_smul (W S)
  have hderiv : HasDerivAt (fun z ↦ T (F z)) (T x) c := by
    have h := (PiLp.continuousLinearEquiv 1 ℂ
      (fun _ : Finset I ↦ ℂ)).symm.hasFDerivAt.comp_hasDerivAt c
        (hasDerivAt_pi.2 fun S ↦ (hx S).const_smul (W S))
    exact h
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball subset_rfl) fun z hz ↦ (hnorm (F z)).trans_le (hK z hz)
  rwa [hderiv.deriv, hnorm] at h

end ExteriorAlgebra
