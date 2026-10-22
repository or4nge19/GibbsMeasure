/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.InvNormSq
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The curvature covariance of the free Maxwell field on `ℝ⁴`

For the free Maxwell field on `ℝ⁴` with covariance `δ_{μν} G`, `G(x) = (4π² ‖x‖²)⁻¹` the Green
function of `-Δ`, [Y] Remark 5.7 writes the curvature two-point function as
`⟨F_{μν}(x) F_{ρσ}(0)⟩ = -(δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ})`,
`H = ∇² G` (`maxwellCurvatureCovariance`), and evaluates the sum of its squares over the planes,
(5.3). Here that expression is the definition (its identification with the Gaussian field is not
formalised), and:

* `greenHessian_eq`: `H_{μρ}(x) = (8 x_μ x_ρ / ‖x‖⁶ - 2 δ_{μρ} / ‖x‖⁴) / (4π²)`;
* `sum_sq_kulkarniNomizu`: for any `H` on `ℝ⁴`, the sum over `μ < ν`, `ρ < σ` of the squares of
  `δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}` is `2 ∑ H² + (tr H)²`;
* `sum_sq_maxwellCurvatureCovariance`: **[Y] (5.3)**, `∑_{μ<ν, ρ<σ} ⟨F_{μν}(x) F_{ρσ}(0)⟩² =
  6 / (π⁴ ‖x‖⁸)` (`tr H = 0`: `G` is harmonic off `0`; `∑ H² = 3 / (π⁴ ‖x‖⁸)`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §5.1, Remark 5.7, (5.3).
-/

@[expose] public section

noncomputable section

open Real Finset

namespace LatticeGauge

/-- **The Green function** `G(x) = (4π² ‖x‖²)⁻¹` of `-Δ` on `ℝ⁴`. -/
def greenFour (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (4 * π ^ 2 * ‖x‖ ^ 2)⁻¹

/-- **Its Hessian** `H_{μρ}(x) = ∂_μ ∂_ρ G(x)`. -/
def greenHessian (x : EuclideanSpace ℝ (Fin 4)) (μ ρ : Fin 4) : ℝ :=
  iteratedFDeriv ℝ 2 greenFour x ![EuclideanSpace.single μ 1, EuclideanSpace.single ρ 1]

theorem greenHessian_eq {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) (μ ρ : Fin 4) :
    greenHessian x μ ρ = (4 * π ^ 2)⁻¹ *
      (8 * x μ * x ρ / ‖x‖ ^ 6 - 2 * (if μ = ρ then 1 else 0) / ‖x‖ ^ 4) := by
  have hG : greenFour = fun y ↦ (4 * π ^ 2)⁻¹ • (‖y‖ ^ 2)⁻¹ := by
    funext y
    rw [greenFour, mul_inv, smul_eq_mul]
  have hd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 2)⁻¹) x :=
    (contDiff_norm_sq ℝ).contDiffAt.inv (by positivity)
  rw [greenHessian, hG, iteratedFDeriv_const_smul_apply' hd, smul_apply,
    iteratedFDeriv_two_inv_norm_sq hx, smul_eq_mul, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  rcases eq_or_ne μ ρ with rfl | h
  · simp
  · simp [h, h.symm]

/-- **The Kulkarni–Nomizu product of `δ` and `H`**:
`δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}`. -/
def deltaKulkarniNomizu (H : Fin 4 → Fin 4 → ℝ) (μ ν ρ σ : Fin 4) : ℝ :=
  (if ν = σ then H μ ρ else 0) - (if ν = ρ then H μ σ else 0) -
    (if μ = σ then H ν ρ else 0) + (if μ = ρ then H ν σ else 0)

/-- **The squared norm of `δ ⊙ H` over the planes**: for any `H` on `ℝ⁴`,
`∑_{μ<ν, ρ<σ} (δ ⊙ H)² = 2 ∑_{μ,ρ} H_{μρ}² + (∑_μ H_{μμ})²`. -/
theorem sum_sq_kulkarniNomizu (H : Fin 4 → Fin 4 → ℝ) :
    ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
      ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2),
        deltaKulkarniNomizu H p.1 p.2 q.1 q.2 ^ 2 =
      2 * ∑ μ, ∑ ρ, H μ ρ ^ 2 + (∑ μ, H μ μ) ^ 2 := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four, deltaKulkarniNomizu]
  simp
  ring

/-- **The curvature two-point function of the free Maxwell field** in the form of [Y] Remark 5.7:
`-(δ ⊙ H)_{μνρσ}(x)`, `H = ∇² G`. -/
def maxwellCurvatureCovariance (x : EuclideanSpace ℝ (Fin 4)) (μ ν ρ σ : Fin 4) : ℝ :=
  -deltaKulkarniNomizu (greenHessian x) μ ν ρ σ

/-- **[Y] (5.3)**: `∑_{μ<ν, ρ<σ} ⟨F_{μν}(x) F_{ρσ}(0)⟩² = 6 / (π⁴ ‖x‖⁸)` for `x ≠ 0`. -/
theorem sum_sq_maxwellCurvatureCovariance {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
      ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2),
        maxwellCurvatureCovariance x p.1 p.2 q.1 q.2 ^ 2 = 6 / (π ^ 4 * ‖x‖ ^ 8) := by
  simp only [maxwellCurvatureCovariance, neg_sq]
  rw [sum_sq_kulkarniNomizu]
  have hH : ∀ μ ρ, greenHessian x μ ρ = (4 * π ^ 2)⁻¹ *
      (8 * x μ * x ρ / (‖x‖ ^ 2) ^ 3 - 2 * (if μ = ρ then 1 else 0) / (‖x‖ ^ 2) ^ 2) :=
    fun μ ρ ↦ by rw [greenHessian_eq hx, ← pow_mul, ← pow_mul]
  have hr : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hr0 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h8 : ‖x‖ ^ 8 = (‖x‖ ^ 2) ^ 4 := by rw [← pow_mul]
  simp only [hH, Fin.sum_univ_four]
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  rw [h8]
  rw [hr] at hr0 ⊢
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end LatticeGauge
