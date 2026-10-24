/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CouplingIncrement
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Connected walks give Hessian decay

A localized family of two-bond kernels `Q X z x y` (`LatticeGauge.LocalHessian`) obeys
`LatticeGauge.HessianDecay` as soon as it is dominated by `C₀ e^{-a L(X, z)}` for a **walk
length** `L` that dominates the linear size of the domain and, where the kernel does not vanish,
half the distance of the two bonds to the base point up to a constant `r₀`
(`LatticeGauge.HessianDecay.of_walkLength`, the research note RS10 (9.2)–(9.6)):

  `HessianDecay Q (C₀ e^{a r₀ / 2}) (a / 2) (a / 4)`.

For second derivatives at `0` of local terms `F X z`, analytic on the ball of radius `ρ` and
bounded there by `A e^{-a L(X, z)}`, Cauchy's estimate on two circles of radius `ρ / 2`
(`norm_fderiv_fderiv_zero_apply_apply_le`) gives `C₀ = 4 A ρ⁻²`
(`LatticeGauge.HessianDecay.of_analytic_walkLength`): the scalar components of the Hessians
of the connected-walk summands (RS10 (9.6a)), with unit fibre directions.

**Not in this file:** the walk decomposition of the actual half-trace and remainder terms with
constants independent of the scale, the volume and the background (`RW2-WALK`, CMP 99b
Theorems 3.10, 3.12, 3.14–3.15).
-/

@[expose] public section

open Real Metric

namespace LatticeGauge

variable {ι : Type*} [Fintype ι]

/-- **A walk length gives Hessian decay** (RS10 (9.2)–(9.6)): if `|Q X z x y| ≤ C₀ e^{-a L(X, z)}`,
`L(X, z) ≥ latticeLinearSize X`, and `L(X, z) ≥ (|x - z|₁ + |y - z|₁) / 2 - r₀` wherever
`Q X z x y ≠ 0`, then `Q` has `HessianDecay` with constant `C₀ e^{a r₀ / 2}` and rates `a / 2`,
`a / 4`. -/
theorem HessianDecay.of_walkLength {Q : LocalHessian ι} {L : Finset (ι → ℤ) → (ι → ℤ) → ℝ}
    {C₀ a r₀ : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a)
    (hQ : ∀ X z x y, |Q X z x y| ≤ C₀ * exp (-(a * L X z)))
    (hL : ∀ X z, latticeLinearSize X ≤ L X z)
    (hLxy : ∀ X z x y, Q X z x y ≠ 0 →
      (oneNorm (x.site - z) + oneNorm (y.site - z)) / 2 - r₀ ≤ L X z) :
    HessianDecay Q (C₀ * exp (a * r₀ / 2)) (a / 2) (a / 4) := by
  intro X z x y
  by_cases hq : Q X z x y = 0
  · rw [hq, abs_zero]
    positivity
  set S := oneNorm (x.site - z) + oneNorm (y.site - z)
  have h₁ : exp (-(a * L X z)) = exp (-(a / 2 * L X z)) * exp (-(a / 2 * L X z)) := by
    rw [← exp_add]
    ring_nf
  have h₂ : exp (-(a / 2 * L X z)) ≤ exp (-(a / 2) * latticeLinearSize X) :=
    exp_le_exp.2 (by nlinarith [hL X z])
  have h₃ : exp (-(a / 2 * L X z)) ≤ exp (a * r₀ / 2) * exp (-(a / 4) * S) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := hLxy X z x y hq
    nlinarith
  calc |Q X z x y| ≤ C₀ * exp (-(a * L X z)) := hQ X z x y
    _ = C₀ * (exp (-(a / 2 * L X z)) * exp (-(a / 2 * L X z))) := by rw [h₁]
    _ ≤ C₀ * (exp (-(a / 2) * latticeLinearSize X) * (exp (a * r₀ / 2) * exp (-(a / 4) * S))) :=
        by gcongr
    _ = C₀ * exp (a * r₀ / 2) * exp (-(a / 2) * latticeLinearSize X) * exp (-(a / 4) * S) := by
        ring

/-- **Analytic walk summands give Hessian decay** (RS10 (9.1)–(9.6)): let `F X z` be analytic on
the ball of radius `ρ` of a complex normed space and bounded there by `A e^{-a L(X, z)}`, with
`L` as in `LatticeGauge.HessianDecay.of_walkLength` wherever the second derivative at `0` in the
unit directions `δ₁ x`, `δ₂ y` does not vanish. A kernel dominated by those second derivatives
has `HessianDecay Q (4 A ρ⁻² e^{a r₀ / 2}) (a / 2) (a / 4)`. -/
theorem HessianDecay.of_analytic_walkLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Finset (ι → ℤ) → (ι → ℤ) → E → ℂ} {L : Finset (ι → ℤ) → (ι → ℤ) → ℝ}
    (δ₁ δ₂ : LatticeLink (ι → ℤ) ι → E) (hδ₁ : ∀ x, ‖δ₁ x‖ ≤ 1) (hδ₂ : ∀ y, ‖δ₂ y‖ ≤ 1)
    {ρ A a r₀ : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hF : ∀ X z, AnalyticOnNhd ℂ (F X z) (ball 0 ρ))
    (hFb : ∀ X z, ∀ Z ∈ ball (0 : E) ρ, ‖F X z Z‖ ≤ A * exp (-(a * L X z)))
    (hL : ∀ X z, latticeLinearSize X ≤ L X z)
    (hLxy : ∀ X z x y, fderiv ℂ (fderiv ℂ (F X z)) 0 (δ₁ x) (δ₂ y) ≠ 0 →
      (oneNorm (x.site - z) + oneNorm (y.site - z)) / 2 - r₀ ≤ L X z)
    {Q : LocalHessian ι} (hQ : ∀ X z x y, |Q X z x y| ≤
      ‖fderiv ℂ (fderiv ℂ (F X z)) 0 (δ₁ x) (δ₂ y)‖) :
    HessianDecay Q (4 * A / ρ ^ 2 * exp (a * r₀ / 2)) (a / 2) (a / 4) := by
  refine HessianDecay.of_walkLength (L := L) (by positivity) ha (fun X z x y ↦ ?_) hL
    (fun X z x y hq ↦ hLxy X z x y fun h ↦ hq ?_)
  · refine (hQ X z x y).trans ?_
    have h := norm_fderiv_fderiv_zero_apply_apply_le hρ (hF X z) (hFb X z) (hδ₁ x) (hδ₂ y)
    calc _ ≤ 4 * (A * exp (-(a * L X z))) / ρ ^ 2 := h
      _ = 4 * A / ρ ^ 2 * exp (-(a * L X z)) := by ring
  · have := hQ X z x y
    rw [h, norm_zero] at this
    exact abs_nonpos_iff.1 this

end LatticeGauge
