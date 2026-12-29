/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifference
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpointBackground

/-!
# The second covariant differences of a `1`-form solution at a background

Toward entries 4 and 6 of T. Bałaban, CMP 99 (1985), 389, (3.46), p. 398 (Theorem 3.3, p. 399), the
`L²` bounds of `h ∇_U ∇_U G(U) λ` and `h G(U) ∇_U⋆ ∇_U⋆ λ` by `B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (no
power of `L^j η`). For a solution of `T u = f` with `T = Δ₁(U) + M` on the bonds,
`Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ` and `M` any matrix, the Weitzenböck formula
(`half_curl_add_diff_mulVec_apply`) gives, for each component, `Δ_c u_ν = f_ν - (M u)_ν - (𝒦 u)_ν`,
`Δ_c = ∑_μ ∇_μᴴ ∇_μ` the covariant Laplacian and `𝒦` the curvature term. Weighted by `e^{2a}`
(generic lattice `X`, unit steps `e`, scale `s`, the hypotheses of the scale form
`sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le`):

* `sum_sum_exp_mul_norm_curvatureTerm_sq_le`:
  `∑ e^{2a} ‖(𝒦 A)_ν‖² ≤ d² κ₀² θ² L⁴ ∑ e^{2a} s⁻⁴ ‖A_μ‖²`
  (the curvature term of order zero, `norm_euclideanField_curvatureTerm_le`, its plaquettes at the
  base `x - e μ`, the neighbours `x - e μ + e ν` compared with `x`).
* `euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq` (the Weitzenböck step pointwise),
  `sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq` (in a weighted norm) and
  `sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq`: `∑ e^{2a} ‖Δ_c u_ν‖² ≤
  3 (∑ e^{2a} ‖f_ν‖² + ∑ e^{2a} ‖(M u)_ν‖² + d² κ₀² θ² L⁴ ∑ e^{2a} s⁻⁴ ‖u_ν‖²)`.
* `sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq`: the scale form for each
  component plus the Weitzenböck step bound `∑ e^{2a} ‖∇_μ ∇_ρ u_ν‖²` by the weighted norms of `f`,
  `M u`, `s⁻¹ ∇ u` and `s⁻² u` (entries 1 and 2 of (3.46) in their printed target scales).
* `Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt`: the pairing,
  `‖⟨J, y⟩‖ ≤ e^{-D₀} ‖J‖ (∑ e^{2b} ‖y‖²)^{1/2}` for `b ≥ D₀` on the support of `J`.
* `sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq`,
  `sum_mul_norm_componentwise_covariantDiffMatrix_mulVec_sq_eq`,
  `sum_mul_norm_componentwise_covariantStep_mul_mulVec_sq_eq`: weighted sums over the bonds, over
  the rows `(ν, ((x, μ), i))` of the componentwise gradient and over the rows
  `(ν, ((μ, ρ), (x, i)))` of the componentwise second differences `(∇_μ ∇_ρ u_ν)(x, i)`, read
  through the components.
* Entries 4 and 6 (REDUCTIONS on the target splits, generic lattice):
  `norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le`,
  `norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le` (by the adjoint).
* The target splits from a weighted lower bound (abstract):
  `Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale` (mass term),
  `Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le`,
  `Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted`,
  `Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted` (weight `φ` with
  `e^{a} σ⁻¹ ≤ e^{φ} ≤ c σ⁻¹ e^{a}`).
* At a background on the torus (REDUCTIONS BY SETTING on the frame's premises):
  `abs_sub_logScaleWeight_sub_le_and_exp_le` (Lemma 2.1 of [4] as the Lipschitz weight `a - ψ`),
  `norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm`,
  `target_splits_of_oneFormLaplacian_add_mulVec_eq`, `weight_scale_bounds_of_plaquette`,
  `norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette` (entry 4) and
  `norm_star_dotProduct_inv_conjTranspose_covariantStep_le_of_plaquette` (entry 6), every source,
  the conjugation budget at the rate `t₀ + log L / (ϱ - 1)`. The frame and leaf forms are not
  stated here.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} {X : Type*} [AddCommGroup X] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

section WeightScale

variable [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The curvature term at an exponential weight and the plaquette scale**: if the square
holonomies at `x` are within `κ₀ s(x)⁻²` of `1`, the weight `e^{2a}` changes across a step by at
most the factor `θ` and `s(x)⁻¹ ≤ L s(x + e μ)⁻¹`, then
`∑_{ν x} e^{2a(x)} ‖(𝒦 A)_ν(x)‖² ≤ d² κ₀² θ² L⁴ ∑_{μ x} e^{2a(x)} s(x)⁻⁴ ‖A_μ(x)‖²`
(`‖(𝒦 A)_ν(x)‖ ≤ ∑_μ κ₀ s(x - e μ)⁻² ‖A_μ(x + e ν - e μ)‖`, Cauchy–Schwarz over `μ`, the weight and
the scale of `x - e μ` compared with those of `x - e μ + e ν`, each sum reindexed). -/
theorem sum_sum_exp_mul_norm_curvatureTerm_sq_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {κ₀ θ L : ℝ} (hθ : 0 ≤ θ)
    (hs : ∀ x, 0 < s x) (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    (A : ι → X × κ → ℂ) :
    ∑ ν, ∑ x, Real.exp (2 * a x) * ‖euclideanField (curvatureTerm e U A ν) x‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) *
        ∑ μ, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField (A μ) x‖ ^ 2 := by
  set G : ι → X → ℝ := fun μ y ↦
    Real.exp (2 * a y) * (s y)⁻¹ ^ 4 * ‖euclideanField (A μ) y‖ ^ 2 with hG
  set K : ℝ := κ₀ ^ 2 * θ ^ 2 * L ^ 4 with hK
  have hpt (ν μ : ι) (x : X) : Real.exp (2 * a x) * (κ₀ * (s (x - e μ))⁻¹ ^ 2 *
      ‖euclideanField (A μ) (x + e ν - e μ)‖) ^ 2 ≤ K * G μ (x + (e ν - e μ)) := by
    have hy : x + e ν - e μ = x - e μ + e ν := by abel
    have hy' : x + (e ν - e μ) = x - e μ + e ν := by abel
    have h1 := (hE (x - e μ) μ).2
    rw [sub_add_cancel] at h1
    have h2 := (hE (x - e μ) ν).1
    have hexp : Real.exp (2 * a x) ≤ θ ^ 2 * Real.exp (2 * a (x - e μ + e ν)) := by
      calc Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x - e μ)) := h1
        _ ≤ θ * (θ * Real.exp (2 * a (x - e μ + e ν))) := mul_le_mul_of_nonneg_left h2 hθ
        _ = θ ^ 2 * Real.exp (2 * a (x - e μ + e ν)) := by ring
    have hsc : (s (x - e μ))⁻¹ ^ 4 ≤ L ^ 4 * (s (x - e μ + e ν))⁻¹ ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 (hs _).le) (hsL (x - e μ) ν) 4
    rw [hy, hy', hG, hK]
    have hA := sq_nonneg ‖euclideanField (A μ) (x - e μ + e ν)‖
    calc Real.exp (2 * a x) * (κ₀ * (s (x - e μ))⁻¹ ^ 2 *
          ‖euclideanField (A μ) (x - e μ + e ν)‖) ^ 2
        = κ₀ ^ 2 * (Real.exp (2 * a x) * ((s (x - e μ))⁻¹ ^ 4 *
          ‖euclideanField (A μ) (x - e μ + e ν)‖ ^ 2)) := by ring
      _ ≤ κ₀ ^ 2 * ((θ ^ 2 * Real.exp (2 * a (x - e μ + e ν))) *
          ((L ^ 4 * (s (x - e μ + e ν))⁻¹ ^ 4) * ‖euclideanField (A μ) (x - e μ + e ν)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp (mul_le_mul_of_nonneg_right hsc hA)
            (mul_nonneg (pow_nonneg (inv_nonneg.2 (hs _).le) 4) hA) (by positivity))
            (sq_nonneg κ₀)
      _ = κ₀ ^ 2 * θ ^ 2 * L ^ 4 * (Real.exp (2 * a (x - e μ + e ν)) *
          (s (x - e μ + e ν))⁻¹ ^ 4 * ‖euclideanField (A μ) (x - e μ + e ν)‖ ^ 2) := by ring
  have hsq (ν : ι) (x : X) :
      Real.exp (2 * a x) * ‖euclideanField (curvatureTerm e U A ν) x‖ ^ 2 ≤
        Fintype.card ι * K * ∑ μ, G μ (x + (e ν - e μ)) := by
    have hn : ‖euclideanField (curvatureTerm e U A ν) x‖ ≤
        ∑ μ, κ₀ * (s (x - e μ))⁻¹ ^ 2 * ‖euclideanField (A μ) (x + e ν - e μ)‖ :=
      (norm_euclideanField_curvatureTerm_le e U A ν x).trans (sum_le_sum fun μ _ ↦
        mul_le_mul_of_nonneg_right (hU (x - e μ) μ ν) (norm_nonneg _))
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun μ ↦ κ₀ * (s (x - e μ))⁻¹ ^ 2 * ‖euclideanField (A μ) (x + e ν - e μ)‖)
    rw [card_univ] at hcs
    have h1 : ‖euclideanField (curvatureTerm e U A ν) x‖ ^ 2 ≤ Fintype.card ι *
        ∑ μ, (κ₀ * (s (x - e μ))⁻¹ ^ 2 * ‖euclideanField (A μ) (x + e ν - e μ)‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
    calc Real.exp (2 * a x) * ‖euclideanField (curvatureTerm e U A ν) x‖ ^ 2
        ≤ Real.exp (2 * a x) * (Fintype.card ι *
          ∑ μ, (κ₀ * (s (x - e μ))⁻¹ ^ 2 * ‖euclideanField (A μ) (x + e ν - e μ)‖) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Fintype.card ι * ∑ μ, Real.exp (2 * a x) *
          (κ₀ * (s (x - e μ))⁻¹ ^ 2 * ‖euclideanField (A μ) (x + e ν - e μ)‖) ^ 2 := by
          rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun μ _ ↦ by ring
      _ ≤ Fintype.card ι * ∑ μ, K * G μ (x + (e ν - e μ)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun μ _ ↦ hpt ν μ x) (Nat.cast_nonneg _)
      _ = Fintype.card ι * K * ∑ μ, G μ (x + (e ν - e μ)) := by rw [← mul_sum, ← mul_assoc]
  have hre (ν μ : ι) : ∑ x, G μ (x + (e ν - e μ)) = ∑ x, G μ x :=
    Fintype.sum_equiv (Equiv.addRight (e ν - e μ)) _ _ fun _ ↦ rfl
  calc ∑ ν, ∑ x, Real.exp (2 * a x) * ‖euclideanField (curvatureTerm e U A ν) x‖ ^ 2
      ≤ ∑ ν, ∑ x, Fintype.card ι * K * ∑ μ, G μ (x + (e ν - e μ)) :=
        sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ hsq ν x
    _ = ∑ _ν : ι, Fintype.card ι * K * ∑ μ, ∑ x, G μ x := by
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [← mul_sum, sum_comm]
        exact congrArg _ (sum_congr rfl fun μ _ ↦ hre ν μ)
    _ = (Fintype.card ι : ℝ) ^ 2 * K * ∑ μ, ∑ x, G μ x := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end WeightScale

section Weitzenbock

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The Weitzenböck step for a solution**: if `(½ Cᴴ C + D Dᴴ + M) u = f` on the bonds, then each
component satisfies `Δ_c u_ν = f_ν - (M u)_ν - (𝒦 u)_ν`, `u_ν(x, i) = u((x, ν), i)`,
`Δ_c = ∑_μ ∇_μᴴ ∇_μ` the covariant Laplacian and `𝒦` the curvature term
(`half_curl_add_diff_mulVec_apply`, `conjTranspose_covariantDiffMatrix_mul_self`). -/
theorem euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ}
    {u f : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = f) (ν : ι) (x : X) :
    euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ
        fun r ↦ u ((r.1, ν), r.2)) x =
      euclideanField (fun r ↦ f ((r.1, ν), r.2)) x -
        euclideanField (fun r ↦ (M *ᵥ u) ((r.1, ν), r.2)) x -
        euclideanField (curvatureTerm e U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x := by
  ext i
  have h := congrFun hTu ((x, ν), i)
  rw [add_mulVec, Pi.add_apply, half_curl_add_diff_mulVec_apply,
    conjTranspose_covariantDiffMatrix_mul_self] at h
  simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply]
  linear_combination h

/-- **The Weitzenböck step in a weighted norm**: for a solution of `(½ Cᴴ C + D Dᴴ + M) u = f` and a
site weight `w ≥ 0`, `∑_{ν x} w(x) ‖Δ_c u_ν(x)‖² ≤ 3 (∑ w ‖f_ν‖² + ∑ w ‖(M u)_ν‖² + ∑ w ‖(𝒦 u)_ν‖²)`
(`euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq` and `(p + q + r)² ≤ 3 (p² + q² + r²)`
at each site). -/
theorem sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ}
    {u f : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = f) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ ν, ∑ x, w x * ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ
        fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 ≤
      3 * (∑ ν, ∑ x, w x * ‖euclideanField (fun r ↦ f ((r.1, ν), r.2)) x‖ ^ 2 +
        ∑ ν, ∑ x, w x * ‖euclideanField (fun r ↦ (M *ᵥ u) ((r.1, ν), r.2)) x‖ ^ 2 +
        ∑ ν, ∑ x, w x *
          ‖euclideanField (curvatureTerm e U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x‖ ^ 2) := by
  have key (A B C : 𝔼) : ‖A - B - C‖ ^ 2 ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := by
    have h := (norm_sub_le (A - B) C).trans (add_le_add (norm_sub_le A B) le_rfl)
    nlinarith [norm_nonneg (A - B - C), norm_nonneg A, norm_nonneg B, norm_nonneg C,
      sq_nonneg (‖A‖ - ‖B‖), sq_nonneg (‖B‖ - ‖C‖), sq_nonneg (‖A‖ - ‖C‖)]
  have hpt (ν : ι) (x : X) : w x * ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ *
        covariantStep e U μ) *ᵥ fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 ≤
      3 * (w x * ‖euclideanField (fun r ↦ f ((r.1, ν), r.2)) x‖ ^ 2 +
        w x * ‖euclideanField (fun r ↦ (M *ᵥ u) ((r.1, ν), r.2)) x‖ ^ 2 +
        w x * ‖euclideanField (curvatureTerm e U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x‖ ^ 2) := by
    rw [euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq e U hTu ν x]
    refine (mul_le_mul_of_nonneg_left (key _ _ _) (hw x)).trans_eq ?_
    ring
  refine (sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ hpt ν x).trans_eq ?_
  simp only [mul_sum, sum_add_distrib, mul_add]

/-- **The Weitzenböck step at an exponential weight and the plaquette scale**: under the hypotheses
of `sum_sum_exp_mul_norm_curvatureTerm_sq_le`, a solution of `(½ Cᴴ C + D Dᴴ + M) u = f` has
`∑_{ν x} e^{2a} ‖Δ_c u_ν‖² ≤ 3 (∑ e^{2a} ‖f_ν‖² + ∑ e^{2a} ‖(M u)_ν‖² +
d² κ₀² θ² L⁴ ∑ e^{2a} s⁻⁴ ‖u_ν‖²)` (`sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq` at
`w = e^{2a}` with the curvature bound). -/
theorem sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {κ₀ θ L : ℝ} (hθ : 0 ≤ θ)
    (hs : ∀ x, 0 < s x) (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ} {u f : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = f) :
    ∑ ν, ∑ x, Real.exp (2 * a x) * ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ *
        covariantStep e U μ) *ᵥ fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 ≤
      3 * (∑ ν, ∑ x, Real.exp (2 * a x) * ‖euclideanField (fun r ↦ f ((r.1, ν), r.2)) x‖ ^ 2 +
        ∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (fun r ↦ (M *ᵥ u) ((r.1, ν), r.2)) x‖ ^ 2 +
        (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 *
            ‖euclideanField (fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2) := by
  have h1 := sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq e U hTu
    (w := fun x ↦ Real.exp (2 * a x)) (fun x ↦ (Real.exp_pos _).le)
  have h2 := sum_sum_exp_mul_norm_curvatureTerm_sq_le e U hθ hs hsL hE hU
    (fun μ r ↦ u ((r.1, μ), r.2))
  beta_reduce at h1 h2
  linarith

end Weitzenbock

section Pairing

/-- **Pairing against a weighted vector**: if the weight `b` is at least `D₀` on the support of `J`,
then `‖⟨J, y⟩‖ ≤ e^{-D₀} ‖J‖ (∑ e^{2b} ‖y‖²)^{1/2}`. -/
theorem _root_.Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt {R : Type*} [Fintype R]
    {b : R → ℝ} {D₀ : ℝ} {J y : R → ℂ} (hJ : ∀ r, J r ≠ 0 → D₀ ≤ b r) :
    ‖star J ⬝ᵥ y‖ ≤ Real.exp (-D₀) *
      (√(∑ r, ‖J r‖ ^ 2) * √(∑ r, Real.exp (2 * b r) * ‖y r‖ ^ 2)) := by
  have hpt (r : R) : ‖J r‖ * ‖y r‖ ≤ Real.exp (-D₀) * (‖J r‖ * (Real.exp (b r) * ‖y r‖)) := by
    by_cases h0 : J r = 0
    · rw [h0, norm_zero, zero_mul, zero_mul, mul_zero]
    · have h1 : 1 ≤ Real.exp (-D₀) * Real.exp (b r) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hJ r h0])
      calc ‖J r‖ * ‖y r‖ = 1 * (‖J r‖ * ‖y r‖) := (one_mul _).symm
        _ ≤ Real.exp (-D₀) * Real.exp (b r) * (‖J r‖ * ‖y r‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.exp (-D₀) * (‖J r‖ * (Real.exp (b r) * ‖y r‖)) := by ring
  have hyn : ∑ r, (Real.exp (b r) * ‖y r‖) ^ 2 = ∑ r, Real.exp (2 * b r) * ‖y r‖ ^ 2 :=
    sum_congr rfl fun r _ ↦ by rw [mul_pow, sq (Real.exp (b r)), ← Real.exp_add, ← two_mul]
  calc ‖star J ⬝ᵥ y‖ ≤ ∑ r, ‖J r‖ * ‖y r‖ := Matrix.norm_star_dotProduct_le_sum J y
    _ ≤ ∑ r, Real.exp (-D₀) * (‖J r‖ * (Real.exp (b r) * ‖y r‖)) := sum_le_sum fun r _ ↦ hpt r
    _ = Real.exp (-D₀) * ∑ r, ‖J r‖ * (Real.exp (b r) * ‖y r‖) := by rw [mul_sum]
    _ ≤ Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ r, (Real.exp (b r) * ‖y r‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.exp_pos _).le
    _ = Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ r, Real.exp (2 * b r) * ‖y r‖ ^ 2)) := by
        rw [hyn]

end Pairing

section Components

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

omit [AddCommGroup X] [DecidableEq ι] [DecidableEq X] [DecidableEq κ] in
/-- **A weighted norm on the bonds read through the components**:
`∑_b w(b) ‖u b‖² = ∑_{ν x} w(x) ‖u_ν(x)‖²`, `u_ν(x, i) = u((x, ν), i)`. -/
theorem sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq (w : X → ℝ)
    (u : (X × ι) × κ → ℂ) :
    ∑ b, w b.1.1 * ‖u b‖ ^ 2 =
      ∑ ν, ∑ x, w x * ‖euclideanField (fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, mul_sum]
  rfl

/-- **The componentwise second covariant differences on the bonds**: for the matrix
`N((ν, ((μ, ρ), (x, i))), ((y, ν'), j)) = [ν = ν'] (∇_μ ∇_ρ)((x, i), (y, j))`,
`(N u)(ν, ((μ, ρ), (x, i))) = (∇_μ ∇_ρ u_ν)(x, i)` and
`∑_r w(x_r) ‖(N u) r‖² = ∑_{ν μ ρ x} w(x) ‖∇_μ ∇_ρ u_ν(x)‖²` (`componentwise_mulVec`). -/
theorem sum_mul_norm_componentwise_covariantStep_mul_mulVec_sq_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X → ℝ) (u : (X × ι) × κ → ℂ) :
    ∑ r, w r.2.2.1 * ‖((of fun (r : ι × ((ι × ι) × (X × κ))) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep e U r.2.1.1 * covariantStep e U r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × (X × κ))) ((X × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 =
      ∑ ν, ∑ μ, ∑ ρ, ∑ x, w x * ‖euclideanField (covariantStep e U μ *ᵥ
        (covariantStep e U ρ *ᵥ fun r ↦ u ((r.1, ν), r.2))) x‖ ^ 2 := by
  have hN := componentwise_mulVec (of fun (q : (ι × ι) × (X × κ)) (y : X × κ) ↦
    (covariantStep e U q.1.1 * covariantStep e U q.1.2) q.2 y) u
  simp only [of_apply] at hN
  rw [hN]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ρ _ ↦
    sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, mul_sum, mulVec_mulVec]
  rfl

/-- **The componentwise covariant gradient on the bonds read through the components**: for
`D_c((ν, ((x, μ), i)), ((y, ν'), j)) = [ν = ν'] D((x, μ), i; (y, j))` (`D` the covariant differences
on all bonds), `∑_r w(x_r) ‖(D_c u) r‖² = ∑_{ν μ x} w(x) ‖∇_μ u_ν(x)‖²` (`componentwise_mulVec`,
`covariantDiffMatrix_mulVec_eq`). -/
theorem sum_mul_norm_componentwise_covariantDiffMatrix_mulVec_sq_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X → ℝ) (u : (X × ι) × κ → ℂ) :
    ∑ r, w r.2.1.1 * ‖((of fun (r : ι × ((X × ι) × κ)) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then covariantDiffMatrix e (fun _ _ ↦ True) U r.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((X × ι) × κ)) ((X × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 =
      ∑ ν, ∑ μ, ∑ x, w x *
        ‖euclideanField (covariantStep e U μ *ᵥ fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 := by
  rw [componentwise_mulVec]
  beta_reduce
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [covariantDiffMatrix_mulVec_eq]
  rfl

end Components

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The weighted second covariant differences of a `1`-form solution** (generic lattice): under
the hypotheses of the scale form `sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le` (step
bound `η`, ratio `θ`, scale ratio `L`, plaquette constant `κ₀`), a solution of
`(½ Cᴴ C + D Dᴴ + M) u = f` has
`∑_{ν μ ρ x} e^{2a} ‖∇_μ ∇_ρ u_ν‖² ≤ C₀ · 3 (∑ e^{2a} ‖f_ν‖² + ∑ e^{2a} ‖(M u)_ν‖² +
d² κ₀² θ² L⁴ ∑ e^{2a} s⁻⁴ ‖u_ν‖²) + C₁ ∑ e^{2a} s⁻² ‖∇_ρ u_ν‖² + C₂ ∑ e^{2a} s⁻⁴ ‖u_ν‖²`, with the
constants `C₀, C₁, C₂` of the scale form (that form for each component `u_ν`, summed, and the
Weitzenböck step `sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq`). -/
theorem sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η κ₀ θ L : ℝ} (hη : 0 ≤ η)
    (hκ₀ : 0 ≤ κ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hs : ∀ x, 0 < s x)
    (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ} {u f : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = f) :
    ∑ ν, ∑ μ, ∑ ρ, ∑ x, Real.exp (2 * a x) * ‖euclideanField (covariantStep e U μ *ᵥ
        (covariantStep e U ρ *ᵥ fun r ↦ u ((r.1, ν), r.2))) x‖ ^ 2 ≤
      2 * (1 + η / 2 * Fintype.card ι) * (3 * (∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (fun r ↦ f ((r.1, ν), r.2)) x‖ ^ 2 +
        ∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (fun r ↦ (M *ᵥ u) ((r.1, ν), r.2)) x‖ ^ 2 +
        (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 *
            ‖euclideanField (fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2)) +
        2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) *
          ∑ ν, ∑ ρ, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U ρ *ᵥ fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 +
        2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 *
            ‖euclideanField (fun r ↦ u ((r.1, ν), r.2)) x‖ ^ 2 := by
  have hsum := sum_le_sum fun ν (_ : ν ∈ univ) ↦
    sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le e U hη hκ₀ hθ hL hs hsL hE hdw hU
      (fun r ↦ u ((r.1, ν), r.2))
  have hW := sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq e U hθ hs hsL hE hU hTu
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hC₀ : 0 ≤ 2 * (1 + η / 2 * Fintype.card ι) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hW hC₀
  linarith
/-- **Entry 4 of (3.46) from entries 1 and 2 in their target scales** (generic lattice;
REDUCTION of CMP 99b (3.46), entry 4, `‖h ∇_U ∇_U G(U) λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖`
(Theorem 3.3, p. 399), on the bounds of entries 1 and 2 in the print's target splits, named
first): under the hypotheses of the scale form
`sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le`, let
`(½ Cᴴ C + D Dᴴ + M) u = f`, `a = 0` on the support of `f` (at the base sites), and
`∑ e^{2a} s⁻⁴ ‖u‖² ≤ A₁² ‖f‖²`, `∑ e^{2a} s⁻² ‖∇ u‖² ≤ A₂² ‖f‖²` (componentwise gradient `D_c`),
`∑ e^{2a} ‖M u‖² ≤ A₃² ‖f‖²`. Then for `J` on the rows `(ν, ((μ, ρ), (x, i)))` of the componentwise
second differences `N`, supported where `a ≥ D₀`, `‖⟨J, N u⟩‖ ≤ √B e^{-D₀} ‖J‖ ‖f‖` with
`B = 3 C₀ (1 + A₃² + d² κ₀² θ² L⁴ A₁²) + C₁ A₂² + C₂ A₁²`, `C₀, C₁, C₂` the constants of the scale
form (`sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq` and the pairing
`Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt`). No power of the scale appears: the
print's `(L^j η)⁰`. -/
theorem norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η κ₀ θ L : ℝ} (hη : 0 ≤ η)
    (hκ₀ : 0 ≤ κ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hs : ∀ x, 0 < s x)
    (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ} {u f : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = f)
    (hf : ∀ b, f b ≠ 0 → a b.1.1 = 0) {A₁ A₂ A₃ : ℝ}
    (h1 : ∑ b, Real.exp (2 * a b.1.1) * (s b.1.1)⁻¹ ^ 4 * ‖u b‖ ^ 2 ≤ A₁ ^ 2 * ∑ b, ‖f b‖ ^ 2)
    (h2 : ∑ r, Real.exp (2 * a r.2.1.1) * (s r.2.1.1)⁻¹ ^ 2 *
      ‖((of fun (r : ι × ((X × ι) × κ)) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then covariantDiffMatrix e (fun _ _ ↦ True) U r.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((X × ι) × κ)) ((X × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 ≤ A₂ ^ 2 * ∑ b, ‖f b‖ ^ 2)
    (h3 : ∑ b, Real.exp (2 * a b.1.1) * ‖(M *ᵥ u) b‖ ^ 2 ≤ A₃ ^ 2 * ∑ b, ‖f b‖ ^ 2)
    {D₀ : ℝ} {J : ι × ((ι × ι) × (X × κ)) → ℂ} (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a r.2.2.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × (X × κ))) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep e U r.2.1.1 * covariantStep e U r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × (X × κ))) ((X × ι) × κ) ℂ) *ᵥ u)‖ ≤
      √(2 * (1 + η / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) * A₁ ^ 2)) +
        2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) * A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by
  have hQ := sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq e U hη hκ₀ hθ hL
    hs hsL hE hdw hU hTu
  have e1 := sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq
    (fun x ↦ Real.exp (2 * a x) * (s x)⁻¹ ^ 4) u
  have e2 := sum_mul_norm_componentwise_covariantDiffMatrix_mulVec_sq_eq e U
    (fun x ↦ Real.exp (2 * a x) * (s x)⁻¹ ^ 2) u
  have e3 := sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq
    (fun x ↦ Real.exp (2 * a x)) (M *ᵥ u)
  have e0 := sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq
    (fun x ↦ Real.exp (2 * a x)) f
  have eN := sum_mul_norm_componentwise_covariantStep_mul_mulVec_sq_eq e U
    (fun x ↦ Real.exp (2 * a x)) u
  beta_reduce at e1 e2 e3 e0 eN
  have hf0 : ∑ b, Real.exp (2 * a b.1.1) * ‖f b‖ ^ 2 = ∑ b, ‖f b‖ ^ 2 :=
    sum_congr rfl fun b _ ↦ by
      by_cases hb : f b = 0
      · rw [hb, norm_zero]
        ring
      · rw [hf b hb, mul_zero, Real.exp_zero, one_mul]
  have hN0 : 0 ≤ ∑ b, ‖f b‖ ^ 2 := sum_nonneg fun b _ ↦ sq_nonneg _
  rw [← e0, ← e3, ← e1, ← e2, hf0, ← eN] at hQ
  have hB : ∑ r, Real.exp (2 * a r.2.2.1) * ‖((of fun (r : ι × ((ι × ι) × (X × κ)))
        (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then
          (covariantStep e U r.2.1.1 * covariantStep e U r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × (X × κ))) ((X × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 ≤
      (2 * (1 + η / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) * A₁ ^ 2)) +
        2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) * A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) * A₁ ^ 2) *
        ∑ b, ‖f b‖ ^ 2 := by
    refine hQ.trans ?_
    calc _ ≤ 2 * (1 + η / 2 * Fintype.card ι) * (3 * (∑ b, ‖f b‖ ^ 2 +
            A₃ ^ 2 * ∑ b, ‖f b‖ ^ 2 + (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) *
              (A₁ ^ 2 * ∑ b, ‖f b‖ ^ 2))) +
          2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) *
              (A₂ ^ 2 * ∑ b, ‖f b‖ ^ 2) +
          2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) *
              (A₁ ^ 2 * ∑ b, ‖f b‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hP := Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt
    (b := fun r : ι × ((ι × ι) × (X × κ)) ↦ a r.2.2.1) hJ
    (y := (of fun (r : ι × ((ι × ι) × (X × κ))) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then
          (covariantStep e U r.2.1.1 * covariantStep e U r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × (X × κ))) ((X × ι) × κ) ℂ) *ᵥ u)
  beta_reduce at hP
  have hsq := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_mul' _ hN0] at hsq
  refine hP.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
    (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans_eq ?_)
  ring
/-- **Entry 6 of (3.46) by the adjoint** (generic lattice; REDUCTION of CMP 99b (3.46), entry 6,
`‖h G(U) ∇_U⋆ ∇_U⋆ λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (Theorem 3.3, p. 399), on the bounds of
entries 1 and 2 in the print's target splits, named first): let `T = ½ Cᴴ C + D Dᴴ + M` be
Hermitian and invertible, `T u = g` with `a = 0` on the support of `g` (at the base sites), and let
`u` satisfy the three target splits of
`norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le` with `‖g‖` in the place of `‖f‖`.
Then for `J` on the rows of the componentwise second differences `N`, supported where `a ≥ D₀`,
`‖⟨g, T⁻¹ Nᴴ J⟩‖ ≤ √B e^{-D₀} ‖g‖ ‖J‖`, `B` the constant of entry 4
(`⟨g, T⁻¹ Nᴴ J⟩ = conj ⟨J, N T⁻¹ g⟩`, `Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec`,
and entry 4 at `u = T⁻¹ g`). -/
theorem norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η κ₀ θ L : ℝ} (hη : 0 ≤ η)
    (hκ₀ : 0 ≤ κ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hs : ∀ x, 0 < s x)
    (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    {M : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ}
    (hH : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M).IsHermitian)
    (hT : IsUnit (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M))
    {u g : (X × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M) *ᵥ u = g)
    (hg : ∀ b, g b ≠ 0 → a b.1.1 = 0) {A₁ A₂ A₃ : ℝ}
    (h1 : ∑ b, Real.exp (2 * a b.1.1) * (s b.1.1)⁻¹ ^ 4 * ‖u b‖ ^ 2 ≤ A₁ ^ 2 * ∑ b, ‖g b‖ ^ 2)
    (h2 : ∑ r, Real.exp (2 * a r.2.1.1) * (s r.2.1.1)⁻¹ ^ 2 *
      ‖((of fun (r : ι × ((X × ι) × κ)) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then covariantDiffMatrix e (fun _ _ ↦ True) U r.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((X × ι) × κ)) ((X × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 ≤ A₂ ^ 2 * ∑ b, ‖g b‖ ^ 2)
    (h3 : ∑ b, Real.exp (2 * a b.1.1) * ‖(M *ᵥ u) b‖ ^ 2 ≤ A₃ ^ 2 * ∑ b, ‖g b‖ ^ 2)
    {D₀ : ℝ} {J : ι × ((ι × ι) × (X × κ)) → ℂ} (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a r.2.2.1) :
    ‖star g ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
        M)⁻¹ *ᵥ ((of fun (r : ι × ((ι × ι) × (X × κ))) (b : (X × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep e U r.2.1.1 * covariantStep e U r.2.1.2) r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × (X × κ))) ((X × ι) × κ) ℂ)ᴴ *ᵥ J))‖ ≤
      √(2 * (1 + η / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * θ ^ 2 * L ^ 4) * A₁ ^ 2)) +
        2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) * A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ b, ‖g b‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
      covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ +
      M)⁻¹ *ᵥ g = u := by
    rw [← hTu, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hT), one_mulVec]
  rw [Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec hH, norm_star, hu,
    mul_comm (√(∑ b, ‖g b‖ ^ 2))]
  exact norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le e U hη hκ₀ hθ hL hs hsL hE
    hdw hU hTu hg h1 h2 h3 hJ

end Assembly

section MassTerm

open scoped Matrix.Norms.L2Operator

/-- **A matrix between exponentially weighted norms through its rescaling**: if
`e^{a} σ⁻¹ ≤ e^{φ}` pointwise (`σ > 0`) and the conjugate `e^{φ} (σ M σ) e^{-φ}` of the rescaled
matrix has `ℓ²` operator norm at most `m'`, then `∑ e^{2a} ‖M u‖² ≤ m'² ∑ e^{2φ} σ⁻² ‖u‖²`
(`M u = σ⁻¹ (σ M σ) σ⁻¹ u`; the mass term of the Weitzenböck step, `‖e^a M u‖` in the print's
target split, from the frame's bound on `S M S`). -/
theorem _root_.Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale {m : Type*} [Fintype m]
    [DecidableEq m] {M : Matrix m m ℂ} {σ : m → ℝ} (hσ : ∀ x, 0 < σ x) {a φ : m → ℝ}
    (haφ : ∀ x, Real.exp (a x) * (σ x)⁻¹ ≤ Real.exp (φ x)) {m' : ℝ}
    (hK : ‖diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) *
      (diagonal (fun x ↦ (σ x : ℂ)) * M * diagonal (fun x ↦ (σ x : ℂ))) *
      diagonal (fun x ↦ (Real.exp (-φ x) : ℂ))‖ ≤ m') (u : m → ℂ) :
    ∑ x, Real.exp (2 * a x) * ‖(M *ᵥ u) x‖ ^ 2 ≤
      m' ^ 2 * ∑ x, Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
  set X := diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) *
    (diagonal (fun x ↦ (σ x : ℂ)) * M * diagonal (fun x ↦ (σ x : ℂ))) *
    diagonal (fun x ↦ (Real.exp (-φ x) : ℂ)) with hX
  set v : m → ℂ := fun x ↦ (Real.exp (φ x) : ℂ) * ((σ x : ℂ))⁻¹ * u x with hv
  have hw : diagonal (fun x ↦ (σ x : ℂ)) *ᵥ (diagonal (fun x ↦ (Real.exp (-φ x) : ℂ)) *ᵥ v) =
      u := by
    funext y
    simp only [hv, mulVec_diagonal]
    have h1 : (Real.exp (-φ y) : ℂ) * (Real.exp (φ y) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have h2 : (σ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hσ y).ne'
    calc (σ y : ℂ) * ((Real.exp (-φ y) : ℂ) * ((Real.exp (φ y) : ℂ) * ((σ y : ℂ))⁻¹ * u y))
        = ((Real.exp (-φ y) : ℂ) * (Real.exp (φ y) : ℂ)) * ((σ y : ℂ) * ((σ y : ℂ))⁻¹) * u y := by
          ring
      _ = u y := by rw [h1, mul_inv_cancel₀ h2, one_mul, one_mul]
  have hXv (x : m) : (X *ᵥ v) x = (Real.exp (φ x) : ℂ) * ((σ x : ℂ) * (M *ᵥ u) x) := by
    simp only [hX, ← mulVec_mulVec]
    rw [hw, mulVec_diagonal, mulVec_diagonal]
  have hpt (x : m) : Real.exp (2 * a x) * ‖(M *ᵥ u) x‖ ^ 2 ≤ ‖(X *ᵥ v) x‖ ^ 2 := by
    rw [hXv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, Real.norm_eq_abs, abs_of_pos (hσ x)]
    have h' : Real.exp (a x) ≤ Real.exp (φ x) * σ x := by
      have h := mul_le_mul_of_nonneg_right (haφ x) (hσ x).le
      rwa [mul_assoc, inv_mul_cancel₀ (hσ x).ne', mul_one] at h
    have e2 : Real.exp (2 * a x) = Real.exp (a x) ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    rw [e2]
    calc Real.exp (a x) ^ 2 * ‖(M *ᵥ u) x‖ ^ 2 = (Real.exp (a x) * ‖(M *ᵥ u) x‖) ^ 2 := by ring
      _ ≤ (Real.exp (φ x) * σ x * ‖(M *ᵥ u) x‖) ^ 2 := by gcongr
      _ = (Real.exp (φ x) * (σ x * ‖(M *ᵥ u) x‖)) ^ 2 := by ring
  have hvn (x : m) : ‖v x‖ ^ 2 = Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
    simp only [hv]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, Real.norm_eq_abs, abs_of_pos (hσ x),
      show Real.exp (2 * φ x) = Real.exp (φ x) ^ 2 by rw [sq, ← Real.exp_add, two_mul]]
    ring
  calc ∑ x, Real.exp (2 * a x) * ‖(M *ᵥ u) x‖ ^ 2 ≤ ∑ x, ‖(X *ᵥ v) x‖ ^ 2 :=
        sum_le_sum fun x _ ↦ hpt x
    _ ≤ ‖X‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := sum_norm_mulVec_sq_le X v
    _ ≤ m' ^ 2 * ∑ x, ‖v x‖ ^ 2 := by gcongr
    _ = m' ^ 2 * ∑ x, Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
        rw [sum_congr rfl fun x _ ↦ hvn x]

end MassTerm

section WeightedSplits

/-- **A source at a sandwiched weight in the dual weighted norm**: if `e^{φ} ≤ c σ⁻¹ e^{a}`
pointwise and `a = 0` on the support of `f`, then `∑ ‖e^{φ} f‖² / (γ σ⁻²) ≤ (c²/γ) ‖f‖²`. -/
theorem _root_.Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le {m : Type*} [Fintype m]
    [DecidableEq m] {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ} (hσ : ∀ x, 0 < σ x) {φ a : m → ℝ} {c : ℝ}
    (hc : ∀ x, Real.exp (φ x) ≤ c * (σ x)⁻¹ * Real.exp (a x)) {f : m → ℂ}
    (hf : ∀ x, f x ≠ 0 → a x = 0) :
    ∑ x, ‖(diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) *ᵥ f) x‖ ^ 2 / (γ / σ x ^ 2) ≤
      c ^ 2 / γ * ∑ x, ‖f x‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_diagonal_exp_mulVec]
  by_cases h0 : f x = 0
  · rw [h0, norm_zero]
    simp
  · have hcx := hc x
    rw [hf x h0, Real.exp_zero, mul_one] at hcx
    have hσx := hσ x
    have h1 : Real.exp (φ x) * σ x ≤ c := by
      have h := mul_le_mul_of_nonneg_right hcx hσx.le
      rwa [mul_assoc, inv_mul_cancel₀ hσx.ne', mul_one] at h
    have h2 : (Real.exp (φ x) * σ x) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hσx.le) h1 2
    calc (Real.exp (φ x) * ‖f x‖) ^ 2 / (γ / σ x ^ 2) =
          (Real.exp (φ x) * σ x) ^ 2 / γ * ‖f x‖ ^ 2 := by
          rw [div_div_eq_mul_div]
          ring
      _ ≤ c ^ 2 / γ * ‖f x‖ ^ 2 := by gcongr

/-- **The weighted energy bound at a sandwiched weight** (abstract; toward the target splits of
CMP 99b (3.46), p. 398): let `∑ γ σ⁻² ‖w‖² ≤ Re ⟨w, A w⟩`, let the conjugation of `A` by `e^{φ}`
cost at most a quarter of that lower bound, and let `e^{φ} ≤ c σ⁻¹ e^{a}` pointwise. If `A u = f`
with `a = 0` on the support of `f`, then `∑ e^{2φ} σ⁻² ‖u‖² ≤ (4 c/(3 γ))² ‖f‖²`
(`Matrix.sum_mul_norm_exp_inv_mulVec_sq_le` at `s = 1/4`;
`Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le` for the source). With `φ = a - ψ`, `ψ` the scale
as a Lipschitz weight, this is the `(1, 1)` split of the frame moved to the target scale. -/
theorem _root_.Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℂ} {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ} (hσ : ∀ x, 0 < σ x)
    (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (A *ᵥ w)))
    {φ a : m → ℝ}
    (hconj : ∀ w, RCLike.re (star w ⬝ᵥ (A *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) * A *
        diagonal (fun x ↦ (Real.exp (-φ x) : ℂ))) *ᵥ w)))
    {c : ℝ} (hc : ∀ x, Real.exp (φ x) ≤ c * (σ x)⁻¹ * Real.exp (a x))
    {u f : m → ℂ} (hAu : A *ᵥ u = f) (hf : ∀ x, f x ≠ 0 → a x = 0) :
    ∑ x, Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 ≤ (4 / 3 * c / γ) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hΓ : ∀ x, 0 < γ / σ x ^ 2 := fun x ↦ div_pos hγ (pow_pos (hσ x) 2)
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  have hinv : A⁻¹ *ᵥ f = u := by
    rw [← hAu, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec]
  have key := sum_mul_norm_exp_inv_mulVec_sq_le hΓ hA (s := 1 / 4) (by norm_num) hconj f
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  rw [hinv, e43] at key
  have hl : ∑ x, γ / σ x ^ 2 * ‖(diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) *ᵥ u) x‖ ^ 2 =
      γ * ∑ x, Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [norm_diagonal_exp_mulVec, show Real.exp (2 * φ x) = Real.exp (φ x) ^ 2 by
      rw [sq, ← Real.exp_add, two_mul], div_eq_mul_inv, inv_pow]
    ring
  have hR := sum_norm_diagonal_exp_mulVec_sq_div_le hγ hσ hc hf
  have h3 : γ * ∑ x, Real.exp (2 * φ x) * (σ x)⁻¹ ^ 2 * ‖u x‖ ^ 2 ≤
      (4 / 3) ^ 2 * (c ^ 2 / γ * ∑ x, ‖f x‖ ^ 2) :=
    hl.symm.le.trans (key.trans (mul_le_mul_of_nonneg_left hR (by norm_num)))
  rw [show (4 / 3 * c / γ) ^ 2 * ∑ x, ‖f x‖ ^ 2 =
      (4 / 3) ^ 2 * (c ^ 2 / γ * ∑ x, ‖f x‖ ^ 2) / γ by ring, le_div_iff₀ hγ]
  exact (le_of_eq (mul_comm _ _)).trans h3

/-- **The weighted gradient bound at a sandwiched weight** (abstract; toward the target splits of
CMP 99b (3.46), p. 398): under the hypotheses of
`Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted`, let `‖D w‖² ≤ Re ⟨w, A w⟩` and let the
commutator `e^{φ'} D e^{-φ} - D` cost at most `η² ∑ γ σ⁻² ‖w‖²`. If `e^{a'} σ'⁻¹ ≤ e^{φ'}` on the
rows, then `∑ e^{2a'} σ'⁻² ‖D u‖² ≤ 2 (1 + η²) (4 c/3)² γ⁻¹ ‖f‖²`
(`Matrix.sum_norm_exp_mulVec_inv_mulVec_sq_le` at `s = 1/4` and
`Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le`). -/
theorem _root_.Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted {m ρ : Type*}
    [Fintype m] [DecidableEq m] [Fintype ρ] [DecidableEq ρ] {A : Matrix m m ℂ} {γ : ℝ}
    (hγ : 0 < γ) {σ : m → ℝ} (hσ : ∀ x, 0 < σ x)
    (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (A *ᵥ w)))
    {Dm : Matrix ρ m ℂ} (hDm : ∀ w, ∑ r, ‖(Dm *ᵥ w) r‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (A *ᵥ w)))
    {φ a : m → ℝ} {φ' a' σ' : ρ → ℝ} {η : ℝ}
    (hconj : ∀ w, RCLike.re (star w ⬝ᵥ (A *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) * A *
        diagonal (fun x ↦ (Real.exp (-φ x) : ℂ))) *ᵥ w)))
    (hcomm : ∀ w, ∑ r, ‖((diagonal (fun r ↦ (Real.exp (φ' r) : ℂ)) * Dm *
        diagonal (fun x ↦ (Real.exp (-φ x) : ℂ)) - Dm) *ᵥ w) r‖ ^ 2 ≤
          η ^ 2 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2)
    {c : ℝ} (hc : ∀ x, Real.exp (φ x) ≤ c * (σ x)⁻¹ * Real.exp (a x)) (hσ' : ∀ r, 0 < σ' r)
    (hc' : ∀ r, Real.exp (a' r) * (σ' r)⁻¹ ≤ Real.exp (φ' r))
    {u f : m → ℂ} (hAu : A *ᵥ u = f) (hf : ∀ x, f x ≠ 0 → a x = 0) :
    ∑ r, Real.exp (2 * a' r) * (σ' r)⁻¹ ^ 2 * ‖(Dm *ᵥ u) r‖ ^ 2 ≤
      2 * (1 + η ^ 2) * ((4 / 3) ^ 2 * (c ^ 2 / γ)) * ∑ x, ‖f x‖ ^ 2 := by
  have hΓ : ∀ x, 0 < γ / σ x ^ 2 := fun x ↦ div_pos hγ (pow_pos (hσ x) 2)
  have hU := isUnit_of_sum_mul_norm_sq_le hΓ hA
  have hinv : A⁻¹ *ᵥ f = u := by
    rw [← hAu, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec]
  have key := sum_norm_exp_mulVec_inv_mulVec_sq_le hΓ hA hDm (s := 1 / 4) (by norm_num)
    (by norm_num) hconj hcomm f
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  rw [hinv, e43] at key
  have hl (r : ρ) : Real.exp (2 * a' r) * (σ' r)⁻¹ ^ 2 * ‖(Dm *ᵥ u) r‖ ^ 2 ≤
      ‖(diagonal (fun r ↦ (Real.exp (φ' r) : ℂ)) *ᵥ (Dm *ᵥ u)) r‖ ^ 2 := by
    rw [norm_diagonal_exp_mulVec]
    have h0 : 0 ≤ Real.exp (a' r) * (σ' r)⁻¹ :=
      mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (hσ' r).le)
    calc Real.exp (2 * a' r) * (σ' r)⁻¹ ^ 2 * ‖(Dm *ᵥ u) r‖ ^ 2 =
          (Real.exp (a' r) * (σ' r)⁻¹ * ‖(Dm *ᵥ u) r‖) ^ 2 := by
          rw [show Real.exp (2 * a' r) = Real.exp (a' r) ^ 2 by
            rw [sq, ← Real.exp_add, two_mul]]
          ring
      _ ≤ (Real.exp (φ' r) * ‖(Dm *ᵥ u) r‖) ^ 2 := by
          gcongr
          exact hc' r
  have hR := sum_norm_diagonal_exp_mulVec_sq_div_le hγ hσ hc hf
  have hN : 0 ≤ 2 * (1 + η ^ 2) := by positivity
  calc ∑ r, Real.exp (2 * a' r) * (σ' r)⁻¹ ^ 2 * ‖(Dm *ᵥ u) r‖ ^ 2 ≤
        ∑ r, ‖(diagonal (fun r ↦ (Real.exp (φ' r) : ℂ)) *ᵥ (Dm *ᵥ u)) r‖ ^ 2 :=
        sum_le_sum fun r _ ↦ hl r
    _ ≤ 2 * (1 + η ^ 2) * ((4 / 3) ^ 2 *
          ∑ x, ‖(diagonal (fun x ↦ (Real.exp (φ x) : ℂ)) *ᵥ f) x‖ ^ 2 / (γ / σ x ^ 2)) := key
    _ ≤ 2 * (1 + η ^ 2) * ((4 / 3) ^ 2 * (c ^ 2 / γ * ∑ x, ‖f x‖ ^ 2)) := by gcongr
    _ = 2 * (1 + η ^ 2) * ((4 / 3) ^ 2 * (c ^ 2 / γ)) * ∑ x, ‖f x‖ ^ 2 := by ring

end WeightedSplits
section Transport

/-- **The inverse of a principal submatrix along an equivalence, read through a submatrix with the
same columns**: for an equivalence `e : n ≃ m`, every square matrix `A` on `m`, every `N` with
columns in `m` and every `f` on `n`, `N_{· e} (A_{e e})⁻¹ f = N A⁻¹ (f ∘ e⁻¹)`
(`Matrix.inv_submatrix_equiv`, `Matrix.submatrix_mulVec_equiv`): the operator of record on
`BondOn univ κ` is moved to all bonds of the torus by `Equiv.subtypeUnivEquiv`. -/
theorem _root_.Matrix.submatrix_id_mulVec_inv_submatrix_mulVec_equiv {m n ρ α : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing α] (e : n ≃ m)
    (A : Matrix m m α) (N : Matrix ρ m α) (f : n → α) :
    N.submatrix id e *ᵥ ((A.submatrix e e)⁻¹ *ᵥ f) = N *ᵥ (A⁻¹ *ᵥ (f ∘ e.symm)) := by
  rw [inv_submatrix_equiv, submatrix_mulVec_equiv, submatrix_mulVec_equiv, Function.comp_id,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end Transport

section TorusSplits

variable [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

open scoped Matrix.Norms.L2Operator

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The scale moved into an exponential weight** (Lemma 2.1 of T. Bałaban, CMP 96 (1984), as a
Lipschitz weight): under the separation `ϱ > 1` of the domains, with `θ = log L / (ϱ - 1)` and
`ψ = logScaleWeight L k Ω θ`, for `a` that is `t₀`-Lipschitz in the layer distance the weight
`a - ψ` is `(t₀ + θ)`-Lipschitz and `e^{a} ℓ⁻¹ ≤ e^{a - ψ} ≤ L ℓ⁻¹ e^{a}`
(`abs_logScaleWeight_sub_le`, `inv_layerScale_le_exp_neg_logScaleWeight_and`). -/
theorem abs_sub_logScaleWeight_sub_le_and_exp_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {t₀ : ℝ} {a : (ι → ZMod n) → ℝ} (ha : ∀ x y, |a x - a y| ≤ t₀ * layerDist 𝕋 (L : ℝ) k Ω x y) :
    (∀ x y, |(a x - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) -
        (a y - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) y)| ≤
      (t₀ + Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y) ∧
    ∀ x, Real.exp (a x) * (layerScale L k Ω x)⁻¹ ≤
        Real.exp (a x - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) ∧
      Real.exp (a x - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) ≤
        L * (layerScale L k Ω x)⁻¹ * Real.exp (a x) := by
  have hL0 : 0 < L := hgeom.one_le
  have hθ : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hL0)) (by linarith)
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 := ha x y
    have h2 := abs_logScaleWeight_sub_le (L := L) (k := k) (Ω := Ω) hθ x y
    have e : (a x - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) -
        (a y - logScaleWeight L k Ω (Real.log L / (ϱ - 1)) y) =
        (a x - a y) - (logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x -
          logScaleWeight L k Ω (Real.log L / (ϱ - 1)) y) := by ring
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · obtain ⟨h1, h2⟩ := inv_layerScale_le_exp_neg_logScaleWeight_and hgeom hϱ hsep x
    rw [sub_eq_add_neg (a x), Real.exp_add]
    exact ⟨mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le,
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (by ring)⟩

/-- **The rescaled matrix conjugated by a slowly varying weight** (`ℓ²` operator norm): if
`𝒩_ν(S M S) ≤ m₀` (block Schur norm at the rate `ν > 0`, the bonds grouped by the cells of their
base sites, `S` the scale of the base site) and `φ` is `t`-Lipschitz in the layer distance with
`t ≤ ν/2`, then `‖e^{φ} (S M S) e^{-φ}‖ ≤ (1 + t c_ν) m₀`, `c_ν = e^{2 d ν} (2 d + 2/ν)`
(`Matrix.l2_opNorm_le_blockSchurNorm`, `Matrix.l2_opNorm_exp_conj_sub_le_blockSchurNorm`). -/
theorem norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm (hgeom : IsMultiscaleGeometry L k Ω)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (htν : t ≤ ν / 2)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y) :
    ‖diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) *
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))‖ ≤
      (1 + t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀ := by
  have hcorner : ∀ b : ((ι → ZMod n) × ι) × κ,
      |φ b.1.1 - φ (layerCorner L k Ω b.1.1)| ≤ t * Fintype.card ι := by
    intro b
    refine (hφ _ _).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [layerDist_comm (Nat.cast_nonneg L)]
    exact layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block b.1.1
  have hcν : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν.le))
  set K := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) with hK
  have h1 : ‖K‖ ≤ m₀ :=
    (l2_opNorm_le_blockSchurNorm (Y := ι → ZMod n)
      (w := expWeight ν (layerDist 𝕋 (L : ℝ) k Ω)) (fun y y' ↦ one_le_expWeight hν.le
      (layerDist_nonneg (Nat.cast_nonneg L) y y'))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) K).trans hM
  have h2 := l2_opNorm_exp_conj_sub_le_blockSchurNorm
    (p := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
    (q := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
    (fun y y' ↦ layerDist_nonneg (Nat.cast_nonneg L) y y') ht htν hν (Nat.cast_nonneg _) hφ
    hcorner hcorner K
  calc _ = ‖K + (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) * K *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ)) - K)‖ := by
        congr 1
        abel
    _ ≤ ‖K‖ + ‖diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) * K *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ)) - K‖ :=
        norm_add_le _ _
    _ ≤ m₀ + t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg ht hcν)))
    _ = (1 + t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀ := by
        ring

/-- **The target splits of a solution at a background** (entries 1 and 2 of CMP 99b (3.46),
p. 398, and the mass term, in the print's target scales, at the weight `e^{a}`; REDUCTION on the
lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M` on the bonds of the torus, named
first): under the plaquette bound `κ₀`, `𝒩_ν(S M S) ≤ m₀` and the conjugation budget at the rate
`t` of a weight `φ` sandwiching `a` (`e^{a} ℓ⁻¹ ≤ e^{φ} ≤ L ℓ⁻¹ e^{a}`), a solution of `T u = f`
with `a = 0` on the support of `f` (at the base sites) has
`∑ e^{2a} ℓ⁻⁴ ‖u‖² ≤ (4L/(3γ))² ‖f‖²`,
`∑ e^{2a} ℓ⁻² ‖∇_U u‖² ≤ b² · 2 (1 + η²) (4/3)² (L²/γ) ‖f‖²` (`b² = 1 + (m₀ + d L² κ₀)/γ`,
`η = 2 √d t/(b √γ)`) and `∑ e^{2a} ‖M u‖² ≤ ((1 + t c_ν) m₀)² (4L/(3γ))² ‖f‖²`
(`Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted`,
`Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted`,
`Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale` with
`norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm`, and r46's conjugation, gradient and
commutator bounds). With `φ = a - ψ` (`abs_sub_logScaleWeight_sub_le_and_exp_le`) these are the
premises of the entries 4 and 6. -/
theorem target_splits_of_oneFormLaplacian_add_mulVec_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {φ a : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (hφa : ∀ x, Real.exp (a x) * (layerScale L k Ω x)⁻¹ ≤ Real.exp (φ x) ∧
      Real.exp (φ x) ≤ L * (layerScale L k Ω x)⁻¹ * Real.exp (a x))
    {u f : ((ι → ZMod n) × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ u = f)
    (hf : ∀ b, f b ≠ 0 → a b.1.1 = 0) :
    ∑ b, Real.exp (2 * a b.1.1) * (layerScale L k Ω b.1.1)⁻¹ ^ 4 * ‖u b‖ ^ 2 ≤
        (4 / 3 * L / γ) ^ 2 * ∑ b, ‖f b‖ ^ 2 ∧
    ∑ r, Real.exp (2 * a r.2.1.1) * (layerScale L k Ω r.2.1.1)⁻¹ ^ 2 *
        ‖((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 :
            Matrix (ι × (((ι → ZMod n) × ι) × κ)) (((ι → ZMod n) × ι) × κ) ℂ) *ᵥ u) r‖ ^ 2 ≤
        (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * t /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) * ∑ b, ‖f b‖ ^ 2 ∧
    ∑ b, Real.exp (2 * a b.1.1) * ‖(M *ᵥ u) b‖ ^ 2 ≤
        ((1 + t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀) ^ 2 *
          (4 / 3 * L / γ) ^ 2 * ∑ b, ‖f b‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hℓ : ∀ b : ((ι → ZMod n) × ι) × κ, 0 < layerScale L k Ω b.1.1 :=
    fun b ↦ layerScale_pos hL0 _
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hA : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := fun w ↦
    le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w)
  have hconj := re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1
    htν hbud hφ
  have hW := Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted hγ
    (σ := fun b : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω b.1.1) hℓ hA
    (φ := fun b : ((ι → ZMod n) × ι) × κ ↦ φ b.1.1)
    (a := fun b : ((ι → ZMod n) × ι) × κ ↦ a b.1.1) hconj (c := (L : ℝ))
    (fun b ↦ (hφa b.1.1).2) hTu hf
  have e2 : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 := fun x ↦ by
    rw [sq, ← Real.exp_add, two_mul]
  have hsq : ∀ x : ι → ZMod n,
      Real.exp (2 * a x) * (layerScale L k Ω x)⁻¹ ^ 2 ≤ Real.exp (2 * φ x) := fun x ↦ by
    rw [e2, e2, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (layerScale_pos hL0 x).le)) (hφa x).1 2
  refine ⟨le_trans (sum_le_sum fun b _ ↦ ?_) hW, ?_, ?_⟩
  · calc Real.exp (2 * a b.1.1) * (layerScale L k Ω b.1.1)⁻¹ ^ 4 * ‖u b‖ ^ 2
        = Real.exp (2 * a b.1.1) * (layerScale L k Ω b.1.1)⁻¹ ^ 2 *
          ((layerScale L k Ω b.1.1)⁻¹ ^ 2 * ‖u b‖ ^ 2) := by ring
      _ ≤ Real.exp (2 * φ b.1.1) * ((layerScale L k Ω b.1.1)⁻¹ ^ 2 * ‖u b‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hsq b.1.1) (by positivity)
      _ = Real.exp (2 * φ b.1.1) * (layerScale L k Ω b.1.1)⁻¹ ^ 2 * ‖u b‖ ^ 2 := by ring
  · have hc0 : 0 < 1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ := by positivity
    have hbpos : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
      Real.sqrt_pos.2 hc0
    have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
        -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤
          RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
      fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM
        (sum_nonneg fun b _ ↦ by positivity))).trans
        (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
    have hDm := sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj
      hκ₀ hU hm₀ hM' hγ hB
    have hcomm := sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U
      ht (ht1.trans (by norm_num)) hφ hγ hbpos
    have hG := Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted hγ
      (σ := fun b : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω b.1.1) hℓ hA hDm
      (φ := fun b : ((ι → ZMod n) × ι) × κ ↦ φ b.1.1)
      (a := fun b : ((ι → ZMod n) × ι) × κ ↦ a b.1.1)
      (φ' := fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ φ r.2.1.1)
      (a' := fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ a r.2.1.1)
      (σ' := fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ layerScale L k Ω r.2.1.1)
      hconj hcomm (c := (L : ℝ)) (fun b ↦ (hφa b.1.1).2) (fun r ↦ hℓ r.2)
      (fun r ↦ (hφa r.2.1.1).1) hTu hf
    have hb2 : (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ))⁻¹ ^ 2 =
        (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hc0.le]
    have hX : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) ≠ 0 := hc0.ne'
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left hG hc0.le).trans_eq (by ring))
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hbpos, mul_pow, hb2]
    field_simp
  · have hK := norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm hgeom hν hM ht htν hφ
    have h := Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale
      (σ := fun b : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω b.1.1) hℓ
      (a := fun b : ((ι → ZMod n) × ι) × κ ↦ a b.1.1)
      (φ := fun b : ((ι → ZMod n) × ι) × κ ↦ φ b.1.1) (fun b ↦ (hφa b.1.1).1) hK u
    exact h.trans ((mul_le_mul_of_nonneg_left hW (sq_nonneg _)).trans_eq (by ring))

omit [DecidableEq κ] in
/-- **The hypotheses of the scale form at the plaquette class** (the four premises of
`sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le` at `s = ℓ`): on the torus with a multiscale
geometry whose layers rise by at most one per step, a background with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`
and `a` that is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1/2`: `ℓ⁻¹` changes by at most the
factor `L` across a step, `e^{2a}` by at most `e^{2t}`, `|e^{2a(x)} - e^{2a(x + e_μ)}| ≤
4 t ℓ(x)⁻¹ e^{a(x)} e^{a(x + e_μ)}` and `‖U(□) - 1‖ ≤ κ₀ ℓ⁻²` for every square (the steps of
`sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_plaquette`, stated once). -/
theorem weight_scale_bounds_of_plaquette (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) {a : (ι → ZMod n) → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y) :
    (∀ x μ, (layerScale L k Ω x)⁻¹ ≤ (L : ℝ) * (layerScale L k Ω (x + Pi.single μ 1))⁻¹) ∧
    (∀ x μ, Real.exp (2 * a x) ≤ Real.exp (2 * t) * Real.exp (2 * a (x + Pi.single μ 1)) ∧
      Real.exp (2 * a (x + Pi.single μ 1)) ≤ Real.exp (2 * t) * Real.exp (2 * a x)) ∧
    (∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + Pi.single μ 1))| ≤
      4 * t * (layerScale L k Ω x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + Pi.single μ 1)))) ∧
    ∀ x μ ν, ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼) - 1‖ ≤ κ₀ * (layerScale L k Ω x)⁻¹ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht ha
  have hstep (x : ι → ZMod n) (μ : ι) : |a x - a (x + Pi.single μ 1)| ≤ t :=
    (hbond x μ).1.trans (div_le_self ht (one_le_layerScale hL0 x))
  refine ⟨fun x μ ↦ ?_, fun x μ ↦ ?_, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩
  · rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (layerScale_pos hL0 x)
      (layerScale_pos hL0 _), one_mul]
    exact layerScale_le_mul hL0 (hadj x μ)
  · have h := abs_le.1 (hstep x μ)
    rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  · have h := abs_exp_two_mul_sub_exp_two_mul_le (hbond x μ).1
      ((div_le_self ht (one_le_layerScale hL0 x)).trans ht1)
    rw [div_eq_mul_inv] at h
    linarith
  · rw [inv_pow, ← div_eq_mul_inv]
    by_cases hμν : μ = ν
    · subst hμν
      have h1 : squareHolonomy (Pi.single · (1 : ZMod n)) U x μ μ = 1 := by
        simp [squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hκ₀ (sq_nonneg _)
    · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν

/-- **Entry 4 of (3.46) at a background on the torus** (REDUCTION of CMP 99b (3.46), entry 4,
`‖h ∇_U ∇_U G(U) λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (Theorem 3.3, p. 399), BY SETTING on the
premises of the frame named first: the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of
`T = Δ₁(U) + M` on the bonds of the torus, `𝒩_ν(S M S) ≤ m₀`, the plaquette class `κ₀`; the torus
in the place of `Ω₀`, `M` a binder): under the separation `ϱ > 1`, `θ = log L / (ϱ - 1)`, a weight
`a` that is `t₀`-Lipschitz in the layer distance with the conjugation budget at the rate
`t₀ + θ ≤ min(1/2, ν/2)`, a solution of `T u = f` with `a = 0` on the support of `f` and `J` on
the rows of the componentwise second differences `N` supported where `a ≥ D₀`:
`‖⟨J, N u⟩‖ ≤ √B e^{-D₀} ‖J‖ ‖f‖`, `B` the constant of
`norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le` at `η = 4 t₀`, `θ = e^{2 t₀}`,
the scale ratio `L` and any `A₁, A₂, A₃` above the target-split constants of
`target_splits_of_oneFormLaplacian_add_mulVec_eq` at the rate `t₀ + θ`. No power of the scale
(the print's `(L^j η)⁰`), every source (no cube restriction: Lemma 2.1 enters through the weight
`a - ψ`, `abs_sub_logScaleWeight_sub_le_and_exp_le`). -/
theorem norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {a : (ι → ZMod n) → ℝ} (ha : ∀ x y, |a x - a y| ≤ t₀ * layerDist 𝕋 (L : ℝ) k Ω x y)
    {u f : ((ι → ZMod n) × ι) × κ → ℂ}
    (hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ u = f)
    (hf : ∀ b, f b ≠ 0 → a b.1.1 = 0) {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {D₀ : ℝ} {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a r.2.2.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ) *ᵥ u)‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hθ : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hL0)) (by linarith)
  obtain ⟨hφ, hφa⟩ := abs_sub_logScaleWeight_sub_le_and_exp_le hgeom hϱ hsep ha
  have hS := target_splits_of_oneFormLaplacian_add_mulVec_eq hgeom hadj hκ₀ hU hν hM hγ hB
    (add_nonneg ht₀ hθ) ht1 htν hbud hφ hφa hTu hf
  obtain ⟨hsL, hE, hdw, hU'⟩ := weight_scale_bounds_of_plaquette hgeom hadj hκ₀ hU ht₀
    (by linarith) ha
  have hN : 0 ≤ ∑ b, ‖f b‖ ^ 2 := sum_nonneg fun b _ ↦ sq_nonneg _
  exact norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le (Pi.single · 1) U
    (η := 4 * t₀) (θ := Real.exp (2 * t₀)) (L := (L : ℝ)) (by positivity) hκ₀
    (Real.exp_pos _).le (Nat.cast_nonneg L) (fun x ↦ layerScale_pos hL0 x) hsL hE hdw hU' hTu hf
    (hS.1.trans (mul_le_mul_of_nonneg_right hA₁ hN))
    (hS.2.1.trans (mul_le_mul_of_nonneg_right hA₂ hN))
    (hS.2.2.trans (mul_le_mul_of_nonneg_right hA₃ hN)) hJ

/-- **Entry 6 of (3.46) at a background on the torus** (REDUCTION of CMP 99b (3.46), entry 6,
`‖h G(U) ∇_U⋆ ∇_U⋆ λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (Theorem 3.3, p. 399), BY SETTING on the
premises of the frame named first, as in
`norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette`, and `T = Δ₁(U) + M` Hermitian):
for `g` with `a = 0` on its support (at the base sites) and `J` on the rows of `N` supported where
`a ≥ D₀`, `‖⟨g, T⁻¹ Nᴴ J⟩‖ ≤ √B e^{-D₀} ‖g‖ ‖J‖` with the constant `B` of that entry 4
(`T` invertible by its lower bound; `target_splits_of_oneFormLaplacian_add_mulVec_eq` at
`u = T⁻¹ g` and `norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le`). -/
theorem norm_star_dotProduct_inv_conjTranspose_covariantStep_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hH : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M).IsHermitian)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {a : (ι → ZMod n) → ℝ} (ha : ∀ x y, |a x - a y| ≤ t₀ * layerDist 𝕋 (L : ℝ) k Ω x y)
    {g : ((ι → ZMod n) × ι) × κ → ℂ} (hg : ∀ b, g b ≠ 0 → a b.1.1 = 0) {A₁ A₂ A₃ : ℝ}
    (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {D₀ : ℝ} {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a r.2.2.1) :
    ‖star g ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M)⁻¹ *ᵥ
        ((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ)ᴴ *ᵥ J))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ b, ‖g b‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hθ : 0 ≤ Real.log L / (ϱ - 1) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hL0)) (by linarith)
  have hΓ : ∀ b : ((ι → ZMod n) × ι) × κ, 0 < γ / layerScale L k Ω b.1.1 ^ 2 :=
    fun b ↦ div_pos hγ (pow_pos (layerScale_pos hL0 _) 2)
  have hA : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := fun w ↦
    le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w)
  have hT := isUnit_of_sum_mul_norm_sq_le hΓ hA
  have hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        M)⁻¹ *ᵥ g) = g := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hT), one_mulVec]
  obtain ⟨hφ, hφa⟩ := abs_sub_logScaleWeight_sub_le_and_exp_le hgeom hϱ hsep ha
  have hS := target_splits_of_oneFormLaplacian_add_mulVec_eq hgeom hadj hκ₀ hU hν hM hγ hB
    (add_nonneg ht₀ hθ) ht1 htν hbud hφ hφa hTu hg
  obtain ⟨hsL, hE, hdw, hU'⟩ := weight_scale_bounds_of_plaquette hgeom hadj hκ₀ hU ht₀
    (by linarith) ha
  have hN : 0 ≤ ∑ b, ‖g b‖ ^ 2 := sum_nonneg fun b _ ↦ sq_nonneg _
  exact norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le (Pi.single · 1) U
    (η := 4 * t₀) (θ := Real.exp (2 * t₀)) (L := (L : ℝ)) (by positivity) hκ₀
    (Real.exp_pos _).le (Nat.cast_nonneg L) (fun x ↦ layerScale_pos hL0 x) hsL hE hdw hU' hH hT
    hTu hg (hS.1.trans (mul_le_mul_of_nonneg_right hA₁ hN))
    (hS.2.1.trans (mul_le_mul_of_nonneg_right hA₂ hN))
    (hS.2.2.trans (mul_le_mul_of_nonneg_right hA₃ hN)) hJ
/-- **Entry 4 of (3.46) at the inverse of the operator read on `BondOn univ κ`** (REDUCTION of CMP
99b (3.46), entry 4, `‖h ∇_U ∇_U G(U) λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (Theorem 3.3, p. 399), BY
SETTING on the premises of `norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette`, named
first; `T = Δ₁(U) + M` read on the bonds meeting the torus, as the operator of record of the frames
is read): for `f` supported (at the base sites) in a nonempty `F` and `J` on the rows of the
componentwise second differences `N` supported where `t₀ · dist(·, F) ≥ D₀`,
`‖⟨J, N_{· val} (T_{val val})⁻¹ f⟩‖ ≤ √B e^{-D₀} ‖J‖ ‖f‖` with the constant `B` of that theorem
(the weight `a = t₀ · dist(·, F)`, `abs_mul_infLayerDist_sub_mul_infLayerDist_le`; `T` invertible by
its lower bound; `Matrix.submatrix_id_mulVec_inv_submatrix_mulVec_equiv` at
`Equiv.subtypeUnivEquiv`). -/
theorem norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hΓ : ∀ b : ((ι → ZMod n) × ι) × κ, 0 < γ / layerScale L k Ω b.1.1 ^ 2 :=
    fun b ↦ div_pos hγ (pow_pos (layerScale_pos hL0 _) 2)
  have hA : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := fun w ↦
    le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w)
  have hT := isUnit_of_sum_mul_norm_sq_le hΓ hA
  obtain ⟨e, he⟩ : ∃ e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ,
      ⇑e = Subtype.val := ⟨Equiv.subtypeUnivEquiv fun b ↦ Or.inl (mem_univ _), rfl⟩
  have hTu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M)⁻¹ *ᵥ (f ∘ e.symm)) = f ∘ e.symm := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hT), one_mulVec]
  have hfe : ∀ b, (f ∘ e.symm) b ≠ 0 → t₀ * infLayerDist L k Ω F hF b.1.1 = 0 := by
    intro b hb
    have hval : (e.symm b).1 = b := (congrFun he (e.symm b)).symm.trans (e.apply_symm_apply b)
    have hx := hf _ hb
    rw [hval] at hx
    rw [infLayerDist_eq_zero hF hx, mul_zero]
  have key := norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette hgeom hadj hϱ hsep hκ₀
    hU hν hM hγ hB ht₀ ht1 htν hbud (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht₀ hF) hTu hfe
    hA₁ hA₂ hA₃ hJ
  have hsum : ∑ b, ‖(f ∘ e.symm) b‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
    Equiv.sum_comp e.symm fun i ↦ ‖f i‖ ^ 2
  rw [hsum] at key
  rw [← he, Matrix.submatrix_id_mulVec_inv_submatrix_mulVec_equiv]
  exact key
/-- **Entry 6 of (3.46) at the inverse of the operator read on `BondOn univ κ`** (REDUCTION of CMP
99b (3.46), entry 6, `‖h G(U) ∇_U⋆ ∇_U⋆ λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖` (Theorem 3.3, p. 399), BY
SETTING on the premises of
`norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette`, named first, and
`T_{val val}` Hermitian): for `g` supported (at the base sites) in a nonempty `F` and `J` on the
rows of `N` supported where `t₀ · dist(·, F) ≥ D₀`,
`‖⟨g, (T_{val val})⁻¹ (N_{· val})ᴴ J⟩‖ ≤ √B e^{-D₀} ‖g‖ ‖J‖` with the constant `B` of that entry 4
(by the adjoint, `Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec`). -/
theorem norm_star_dotProduct_inv_submatrix_conjTranspose_covariantStep_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hH : (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).IsHermitian)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ}
    (hg : ∀ i, g i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
        J))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  rw [Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec hH, norm_star,
    mul_comm (√(∑ i, ‖g i‖ ^ 2))]
  exact norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette hgeom hadj hϱ hsep
    hκ₀ hU hν hM hγ hB ht₀ ht1 htν hbud hA₁ hA₂ hA₃ hF hg hJ

end TorusSplits

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_sum_exp_mul_norm_curvatureTerm_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_sum_exp_mul_norm_curvatureTerm_sq_le

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantLaplacian_mulVec_eq_of_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_sum_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_sum_exp_mul_norm_covariantLaplacian_sq_le_of_mulVec_eq

/-- info:
'Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.norm_star_dotProduct_le_exp_neg_mul_sqrt_mul_sqrt

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_eq_sum_sum_mul_norm_euclideanField_sq

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_componentwise_covariantStep_mul_mulVec_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_componentwise_covariantStep_mul_mulVec_sq_eq

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_componentwise_covariantDiffMatrix_mulVec_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_componentwise_covariantDiffMatrix_mulVec_sq_eq

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_covariantStep_mul_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_conjTranspose_componentwise_covariantStep_le

/-- info:
'Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_exp_mul_norm_mulVec_sq_le_of_conj_scale

/-- info:
'Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_exp_mul_inv_sq_mul_norm_sq_le_of_weighted

/-- info:
'Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_norm_diagonal_exp_mulVec_sq_div_le

/-- info:
'Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_exp_mul_inv_sq_mul_norm_mulVec_sq_le_of_weighted

/-- info:
'LatticeGauge.Multiscale.abs_sub_logScaleWeight_sub_le_and_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.abs_sub_logScaleWeight_sub_le_and_exp_le

/-- info:
'LatticeGauge.Multiscale.norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_exp_conj_scale_mul_scale_le_of_blockSchurNorm

/-- info:
'LatticeGauge.Multiscale.target_splits_of_oneFormLaplacian_add_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.target_splits_of_oneFormLaplacian_add_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.weight_scale_bounds_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.weight_scale_bounds_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_conjTranspose_covariantStep_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_conjTranspose_covariantStep_le_of_plaquette

/-- info:
'Matrix.submatrix_id_mulVec_inv_submatrix_mulVec_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.submatrix_id_mulVec_inv_submatrix_mulVec_equiv

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_submatrix_conjTranspose_covariantStep_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_submatrix_conjTranspose_covariantStep_le
