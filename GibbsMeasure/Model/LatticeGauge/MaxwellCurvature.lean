/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.InvNormSq
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.KulkarniNomizu
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.LaplacianRadial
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
* `Matrix.sum_sq_deltaKulkarniNomizu`: for any `H` on `ℝ⁴`, the sum over `μ < ν`, `ρ < σ` of the
  squares of `δ_{νσ} H_{μρ} - δ_{νρ} H_{μσ} - δ_{μσ} H_{νρ} + δ_{μρ} H_{νσ}` is
  `2 ∑ H² + (tr H)²`;
* `sum_sq_maxwellCurvatureCovariance`: **[Y] (5.3)**, `∑_{μ<ν, ρ<σ} ⟨F_{μν}(x) F_{ρσ}(0)⟩² =
  6 / (π⁴ ‖x‖⁸)` (`tr H = 0`: `G` is harmonic off `0`; `∑ H² = 3 / (π⁴ ‖x‖⁸)`).

[Y] Remark 6.20 shows that a bound in more derivatives than `‖·‖_♯` would allow a scale-invariant,
volume-dependent form, `D⋆(F₁, F₂) = (1/384) ∬ ∇ΔF₁(x) · ∇ΔF₂(y) |x - y|⁻² log |x - y|`, equal to
`∬ F₁(x) F₂(y) |x - y|⁻⁸` on disjoint supports, through the Laplacians on `ℝ⁴ ∖ {0}`
(`laplacian_inv_norm_sq_mul_log_norm_four`, `laplacian_inv_norm_pow_four`,
`laplacian_inv_norm_pow_six`): `Δ(r⁻² log r) = -2 r⁻⁴`, `Δ r⁻⁴ = 8 r⁻⁶`, `Δ r⁻⁶ = 24 r⁻⁸`, hence
`Δ³(r⁻² log r) = -384 r⁻⁸` (`laplacian_laplacian_laplacian_inv_norm_sq_mul_log_norm`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §5.1, Remark 5.7, (5.3); §6.5, Remark 6.20.
-/

@[expose] public section

noncomputable section

open Real Finset InnerProductSpace Filter Topology
open scoped Laplacian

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

/-- **The curvature two-point function of the free Maxwell field** in the form of [Y] Remark 5.7:
`-(δ ⊙ H)_{μνρσ}(x)`, `H = ∇² G`. -/
def maxwellCurvatureCovariance (x : EuclideanSpace ℝ (Fin 4)) (μ ν ρ σ : Fin 4) : ℝ :=
  -Matrix.deltaKulkarniNomizu (greenHessian x) μ ν ρ σ

/-- **[Y] (5.3)**: `∑_{μ<ν, ρ<σ} ⟨F_{μν}(x) F_{ρσ}(0)⟩² = 6 / (π⁴ ‖x‖⁸)` for `x ≠ 0`. -/
theorem sum_sq_maxwellCurvatureCovariance {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
      ∑ q ∈ univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2),
        maxwellCurvatureCovariance x p.1 p.2 q.1 q.2 ^ 2 = 6 / (π ^ 4 * ‖x‖ ^ 8) := by
  simp only [maxwellCurvatureCovariance, neg_sq]
  rw [Matrix.sum_sq_deltaKulkarniNomizu]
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

/-! ### [Y] Remark 6.20: the Laplacians behind the scale-invariant form `D⋆` -/

theorem finrank_euclideanFour : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 :=
  finrank_euclideanSpace_fin

/-- `Δ(r⁻² log r) = -2 r⁻⁴` on `ℝ⁴ ∖ {0}`. -/
theorem laplacian_inv_norm_sq_mul_log_norm_four {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 2)⁻¹ * Real.log ‖y‖) x = -2 * (‖x‖ ^ 4)⁻¹ := by
  rw [laplacian_inv_norm_sq_mul_log_norm hx, finrank_euclideanFour]
  push_cast
  ring

theorem inv_norm_pow_eq_zpow (y : EuclideanSpace ℝ (Fin 4)) (m : ℕ) :
    (‖y‖ ^ (2 * m))⁻¹ = (‖y‖ ^ 2) ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← pow_mul]

/-- `Δ r⁻⁴ = 8 r⁻⁶` on `ℝ⁴ ∖ {0}`. -/
theorem laplacian_inv_norm_pow_four {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 4)⁻¹) x = 8 * (‖x‖ ^ 6)⁻¹ := by
  have h : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 4)⁻¹) =
      fun y ↦ (‖y‖ ^ 2) ^ (-(2 : ℕ) : ℤ) := funext fun y ↦ inv_norm_pow_eq_zpow y 2
  rw [h, laplacian_norm_sq_zpow _ hx, finrank_euclideanFour,
    show (-((2 : ℕ) : ℤ)) - 1 = -((3 : ℕ) : ℤ) by norm_num, ← inv_norm_pow_eq_zpow x 3]
  push_cast
  ring

/-- `Δ r⁻⁶ = 24 r⁻⁸` on `ℝ⁴ ∖ {0}`. -/
theorem laplacian_inv_norm_pow_six {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 6)⁻¹) x = 24 * (‖x‖ ^ 8)⁻¹ := by
  have h : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 6)⁻¹) =
      fun y ↦ (‖y‖ ^ 2) ^ (-(3 : ℕ) : ℤ) := funext fun y ↦ inv_norm_pow_eq_zpow y 3
  rw [h, laplacian_norm_sq_zpow _ hx, finrank_euclideanFour,
    show (-((3 : ℕ) : ℤ)) - 1 = -((4 : ℕ) : ℤ) by norm_num, ← inv_norm_pow_eq_zpow x 4]
  push_cast
  ring

theorem contDiffAt_inv_norm_pow {n : WithTop ℕ∞} (m : ℕ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ≠ 0) : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ (2 * m))⁻¹) x := by
  have h : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ (2 * m))⁻¹) =
      (fun s : ℝ ↦ s ^ (-(m : ℤ))) ∘ fun y ↦ ‖y‖ ^ 2 :=
    funext fun y ↦ inv_norm_pow_eq_zpow y m
  rw [h]
  exact (contDiffAt_zpow_of_ne_zero _ (by positivity)).comp x (contDiff_norm_sq ℝ).contDiffAt

/-- **`Δ³(r⁻² log r) = -384 r⁻⁸` on `ℝ⁴ ∖ {0}`** ([Y] Remark 6.20: `|x - y|⁻⁸` is
`-Δ³(r⁻² log r) / 384`, which is why `D⋆` is normalised by `1/384`). -/
theorem laplacian_laplacian_laplacian_inv_norm_sq_mul_log_norm {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ≠ 0) :
    Δ (Δ (Δ fun y : EuclideanSpace ℝ (Fin 4) ↦ (‖y‖ ^ 2)⁻¹ * Real.log ‖y‖)) x =
      -384 * (‖x‖ ^ 8)⁻¹ := by
  set φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (‖y‖ ^ 2)⁻¹ * Real.log ‖y‖
  set ψ₄ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (‖y‖ ^ 4)⁻¹
  set ψ₆ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (‖y‖ ^ 6)⁻¹
  have hψ₄ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → ContDiffAt ℝ 2 ψ₄ y := fun hy ↦ by
    simpa using contDiffAt_inv_norm_pow (n := 2) 2 hy
  have hψ₆ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → ContDiffAt ℝ 2 ψ₆ y := fun hy ↦ by
    simpa using contDiffAt_inv_norm_pow (n := 2) 3 hy
  have hΔφ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → Δ φ y = -2 * ψ₄ y := fun hy ↦
    laplacian_inv_norm_sq_mul_log_norm_four hy
  have hΔψ₄ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → Δ ψ₄ y = 8 * ψ₆ y := fun hy ↦
    laplacian_inv_norm_pow_four hy
  have hΔψ₆ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → Δ ψ₆ y = 24 * (‖y‖ ^ 8)⁻¹ := fun hy ↦
    laplacian_inv_norm_pow_six hy
  have e₁ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → Δ φ =ᶠ[𝓝 y] (-2 : ℝ) • ψ₄ := fun hy ↦
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ by
      rw [hΔφ hz]
      rfl
  have e₂ : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → Δ (Δ φ) y = -16 * ψ₆ y := fun hy ↦ by
    rw [(laplacian_congr_nhds (e₁ hy)).eq_of_nhds, laplacian_smul _ (hψ₄ hy), smul_eq_mul, hΔψ₄ hy]
    ring
  have e₃ : Δ (Δ φ) =ᶠ[𝓝 x] (-16 : ℝ) • ψ₆ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun z hz ↦ by
    rw [e₂ hz]
    rfl
  rw [(laplacian_congr_nhds e₃).eq_of_nhds, laplacian_smul _ (hψ₆ hx), smul_eq_mul, hΔψ₆ hx]
  ring

end LatticeGauge
