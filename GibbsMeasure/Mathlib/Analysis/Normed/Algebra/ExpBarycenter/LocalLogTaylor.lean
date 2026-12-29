/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogNearOne
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProd

/-!
# The local logarithm to second order, and the Baker–Campbell–Hausdorff formula to second order

In a complex Banach algebra, with the analytic local logarithm `NormedSpace.localLog`:

* `NormedSpace.exists_ball_norm_localLog_sub_add_le`: near `1`,
  `‖log a - (a - 1) + (a - 1)² / 2‖ ≤ 7 ‖a - 1‖³`;
* `NormedSpace.exists_norm_localLog_prod_exp_sub_le` (**BCH to second order**): for a list
  `x₁, …, x_m` of small total norm `σ`,
  `‖log (e^{x₁} ⋯ e^{x_m}) - (∑ xᵢ + ∑_{i<j} [xᵢ, xⱼ] / 2)‖ ≤ 59 σ³`, the commutator sum written
  `(D₂ - (∑ xᵢ)²) / 2` with `D₂ = List.expProdDeriv₂`;
* `NormedSpace.exists_norm_localLog_exp_mul_exp_sub_half_commutator_le`: for small `X`, `Y`,
  `‖log (e^X e^Y) - (X + Y + [X, Y] / 2)‖ ≤ 59 (‖X‖ + ‖Y‖)³`.
  The first order, `‖log (e^X e^Y) - X - Y‖ ≤ C ‖X‖ ‖Y‖`, is
  `NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le`.

None needs the logarithm series: the first inverts the third-order bound of the exponential
(`NormedSpace.norm_exp_sub_one_sub_sub_le`) at `W = log a`, using `‖W‖ ≤ 2 ‖a - 1‖`
(`NormedSpace.exists_ball_norm_localLog_le_one_add`); the others compose it with the second-order
expansion of a product of exponentials (`List.norm_prod_exp_sub_taylor_le`).
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The scalar third-order remainder: `e^t - 1 - t - t²/2 ≤ (2/9) t³` for `0 ≤ t ≤ 1`. -/
theorem _root_.Real.exp_sub_one_sub_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t - 1 - t - t ^ 2 / 2 ≤ 2 / 9 * t ^ 3 := by
  have h := Real.exp_bound (x := t) (by rwa [abs_of_nonneg h0]) (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, abs_of_nonneg h0] at h
  norm_num at h
  have := (abs_le.1 h).2
  nlinarith

/-- The scalar second-order remainder: `e^t - 1 - t ≤ t²` for `0 ≤ t ≤ 1`. -/
theorem _root_.Real.exp_sub_one_sub_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t - 1 - t ≤ t ^ 2 := by
  have h := Real.exp_bound (x := t) (by rwa [abs_of_nonneg h0]) (n := 2) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, abs_of_nonneg h0] at h
  norm_num at h
  have := (abs_le.1 h).2
  nlinarith [sq_nonneg t]

/-- **The local logarithm to second order at `1`**: there is `δ > 0` such that for
`‖a - 1‖ < δ`, `exp (log a) = a` and `‖log a - (a - 1) + (a - 1)² / 2‖ ≤ 7 ‖a - 1‖³`. -/
theorem exists_ball_norm_localLog_sub_add_le :
    ∃ δ > 0, ∀ a : A, ‖a - 1‖ < δ → exp (localLog ℂ A a) = a ∧
      ‖localLog ℂ A a - (a - 1) + (2 : ℝ)⁻¹ • ((a - 1) * (a - 1))‖ ≤ 7 * ‖a - 1‖ ^ 3 := by
  obtain ⟨δ, hδ, h⟩ := exists_ball_norm_localLog_le_one_add ℂ A (ε := 1) one_pos
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun a ha ↦ ?_⟩
  obtain ⟨hexp, hW⟩ := h a (ha.trans_le (min_le_left _ _))
  refine ⟨hexp, ?_⟩
  set Z := a - 1
  set W := localLog ℂ A a
  have hZ : ‖Z‖ ≤ 1 / 2 := (ha.trans_le (min_le_right _ _)).le
  have hZ0 : 0 ≤ ‖Z‖ := norm_nonneg _
  have hW2 : ‖W‖ ≤ 2 * ‖Z‖ := by linarith
  set R := exp W - 1 - W - (2 : ℝ)⁻¹ • (W * W)
  have hR : ‖R‖ ≤ 2 * ‖Z‖ ^ 3 := by
    have h1 : ‖R‖ ≤ Real.exp ‖W‖ - 1 - ‖W‖ - ‖W‖ ^ 2 / 2 := norm_exp_sub_one_sub_sub_le W
    have h2 := Real.exp_sub_one_sub_sub_le (norm_nonneg W) (by linarith)
    have h3 : ‖W‖ ^ 3 ≤ (2 * ‖Z‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg W) hW2 3
    have h3' : (2 * ‖Z‖) ^ 3 = 8 * ‖Z‖ ^ 3 := by ring
    nlinarith [pow_nonneg hZ0 3]
  have hZW : Z - W = (2 : ℝ)⁻¹ • (W * W) + R := by
    simp only [R, Z, hexp]
    abel
  have hZW' : ‖Z - W‖ ≤ 3 * ‖Z‖ ^ 2 := by
    rw [hZW]
    have h1 : ‖(2 : ℝ)⁻¹ • (W * W)‖ ≤ 2⁻¹ * (‖W‖ * ‖W‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
    have h2 : ‖W‖ * ‖W‖ ≤ (2 * ‖Z‖) * (2 * ‖Z‖) :=
      mul_le_mul hW2 hW2 (norm_nonneg _) (by positivity)
    calc ‖(2 : ℝ)⁻¹ • (W * W) + R‖ ≤ 2⁻¹ * (‖W‖ * ‖W‖) + 2 * ‖Z‖ ^ 3 :=
          (norm_add_le _ _).trans (add_le_add h1 hR)
      _ ≤ 3 * ‖Z‖ ^ 2 := by nlinarith
  have key : W - Z + (2 : ℝ)⁻¹ • (Z * Z) =
      (2 : ℝ)⁻¹ • (Z * (Z - W) + (Z - W) * W) - R := by
    rw [show W - Z = -((2 : ℝ)⁻¹ • (W * W) + R) by rw [← hZW, neg_sub]]
    simp only [mul_sub, sub_mul]
    module
  rw [key]
  have h4 : ‖Z * (Z - W) + (Z - W) * W‖ ≤ 9 * ‖Z‖ ^ 3 := by
    calc ‖Z * (Z - W) + (Z - W) * W‖ ≤ ‖Z‖ * ‖Z - W‖ + ‖Z - W‖ * ‖W‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖Z‖ * (3 * ‖Z‖ ^ 2) + (3 * ‖Z‖ ^ 2) * (2 * ‖Z‖) := by
          gcongr
      _ = 9 * ‖Z‖ ^ 3 := by ring
  calc ‖(2 : ℝ)⁻¹ • (Z * (Z - W) + (Z - W) * W) - R‖
      ≤ 2⁻¹ * ‖Z * (Z - W) + (Z - W) * W‖ + ‖R‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ 2⁻¹ * (9 * ‖Z‖ ^ 3) + 2 * ‖Z‖ ^ 3 := by gcongr
    _ ≤ 7 * ‖Z‖ ^ 3 := by nlinarith [pow_nonneg hZ0 3]

/-- **The Baker–Campbell–Hausdorff formula to second order, for a product of exponentials**:
there is `ρ > 0` such that for a list `x₁, …, x_m` with `σ = ∑ ‖xᵢ‖ < ρ`,
`‖log (e^{x₁} ⋯ e^{x_m}) - (∑ xᵢ + (D₂ - (∑ xᵢ)²) / 2)‖ ≤ 59 σ³`, where
`D₂ = ∑ xᵢ² + 2 ∑_{i<j} xᵢ xⱼ` (`List.expProdDeriv₂`), so that `(D₂ - (∑ xᵢ)²) / 2 =
∑_{i<j} [xᵢ, xⱼ] / 2`. -/
theorem exists_norm_localLog_prod_exp_sub_le :
    ∃ ρ > 0, ∀ l : List A, (l.map (‖·‖)).sum < ρ →
      ‖localLog ℂ A (l.map exp).prod -
          (l.sum + (2 : ℝ)⁻¹ • (List.expProdDeriv₂ l - l.sum * l.sum))‖ ≤
        59 * (l.map (‖·‖)).sum ^ 3 := by
  obtain ⟨δ, hδ, h⟩ := exists_ball_norm_localLog_sub_add_le (A := A)
  refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num), fun l hs ↦ ?_⟩
  have hS : ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
    clear hs
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  set s := (l.map (‖·‖)).sum with hsdef
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hS
  have hs1 : s ≤ 1 / 4 := (hs.trans_le (min_le_right _ _)).le
  have hsδ : s < δ / 2 := hs.trans_le (min_le_left _ _)
  have hD := (norm_prod_exp_sub_one_sub_sum_le l).trans
    (Real.exp_sub_one_sub_le_sq hs0 (by linarith))
  have hT := (List.norm_prod_exp_sub_taylor_le l).trans
    (Real.exp_sub_one_sub_sub_le hs0 (by linarith))
  set a := (l.map exp).prod
  set S := l.sum
  set D₂ := List.expProdDeriv₂ l
  set Z := a - 1
  have hD' : ‖Z - S‖ ≤ s ^ 2 := hD
  have hT' : ‖Z - S - (2 : ℝ)⁻¹ • D₂‖ ≤ 2 / 9 * s ^ 3 := hT
  have hZ : ‖Z‖ ≤ 2 * s := by
    calc ‖Z‖ = ‖(Z - S) + S‖ := by rw [sub_add_cancel]
      _ ≤ s ^ 2 + s := (norm_add_le _ _).trans (add_le_add hD' hS)
      _ ≤ 2 * s := by nlinarith
  obtain ⟨-, hL⟩ := h a (by
    change ‖Z‖ < δ
    linarith)
  have key : localLog ℂ A a - (S + (2 : ℝ)⁻¹ • (D₂ - S * S)) =
      (localLog ℂ A a - Z + (2 : ℝ)⁻¹ • (Z * Z)) + (Z - S - (2 : ℝ)⁻¹ • D₂) -
        (2 : ℝ)⁻¹ • (Z * (Z - S) + (Z - S) * S) := by
    simp only [mul_sub, sub_mul]
    module
  rw [key]
  have hQ : ‖Z * (Z - S) + (Z - S) * S‖ ≤ 3 * s ^ 3 := by
    calc ‖Z * (Z - S) + (Z - S) * S‖ ≤ ‖Z‖ * ‖Z - S‖ + ‖Z - S‖ * ‖S‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (2 * s) * s ^ 2 + s ^ 2 * s := by gcongr
      _ = 3 * s ^ 3 := by ring
  have hL' : ‖localLog ℂ A a - Z + (2 : ℝ)⁻¹ • (Z * Z)‖ ≤ 56 * s ^ 3 := by
    have h3 : ‖Z‖ ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hZ 3
    have : ‖a - 1‖ = ‖Z‖ := rfl
    rw [this] at hL
    nlinarith
  calc ‖(localLog ℂ A a - Z + (2 : ℝ)⁻¹ • (Z * Z)) + (Z - S - (2 : ℝ)⁻¹ • D₂) -
        (2 : ℝ)⁻¹ • (Z * (Z - S) + (Z - S) * S)‖
      ≤ 56 * s ^ 3 + 2 / 9 * s ^ 3 + 2⁻¹ * (3 * s ^ 3) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hL' hT')) ?_)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
    _ ≤ 59 * s ^ 3 := by nlinarith [pow_nonneg hs0 3]

/-- **The Baker–Campbell–Hausdorff formula to second order**: there is `ρ > 0` such that for
`‖X‖ + ‖Y‖ < ρ`, `‖log (e^X e^Y) - (X + Y + [X, Y] / 2)‖ ≤ 59 (‖X‖ + ‖Y‖)³`, `log` the local
logarithm. -/
theorem exists_norm_localLog_exp_mul_exp_sub_half_commutator_le :
    ∃ ρ > 0, ∀ X Y : A, ‖X‖ + ‖Y‖ < ρ →
      ‖localLog ℂ A (exp X * exp Y) - (X + Y + (2 : ℝ)⁻¹ • (X * Y - Y * X))‖ ≤
        59 * (‖X‖ + ‖Y‖) ^ 3 := by
  obtain ⟨ρ, hρ, h⟩ := exists_norm_localLog_prod_exp_sub_le (A := A)
  refine ⟨ρ, hρ, fun X Y hs ↦ ?_⟩
  have := h [X, Y] (by simpa using hs)
  have e : List.expProdDeriv₂ [X, Y] - [X, Y].sum * [X, Y].sum = X * Y - Y * X := by
    simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul,
      mul_zero]
    abel
  rw [e] at this
  simpa [add_assoc] using this

end NormedSpace
