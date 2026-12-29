/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesContraction
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp

/-!
# The mean of a small-diameter family

YM3/YM3_main.tex @5d883a6, Proposition I-3-28 (L907–956, proof L1562–1691), for the existing
mean `NormedSpace.lieExpMean ⊤` in a complex Banach algebra, at the printed constants:

* `exists_lieExpMean_top_eq_exp_mul`: (I-3-29)–(I-3-30), `av(V) = e^{Y*} V₁` with `‖Y*‖ ≤ 2d`,
  for every family of units whose relative matrices to one member are within `d ≤ 1/40` of `1`;
* `exists_units_lieExpMean_top`: (I-3-31), `av(V)` is a unit, `‖V_i av(V)⁻¹ - 1‖ ≤ 4d` and
  `∑_i log (V_i av(V)⁻¹) = 0`;
* `eq_lieExpMean_top_of_sum_seriesLog_eq_zero`: uniqueness, every unit `W` solving the mean
  equation with `‖V_i W⁻¹ - 1‖ ≤ 1/10` at one member is `av(V)`, at `d(V) ≤ 1/40` (I-3-26);
* `lieExpMean_top_mem_unitary`: a family of unitaries has a unitary mean (`Av`);
* `lieExpMean_top_unitary_mul_left`, `lieExpMean_top_unitary_mul_mul`: the covariance (I-3-24)
  under unitary left factors, on the whole domain of the mean.

The hypotheses of the first two items need only the distances to one member, which the source's
diameter `d(V)` (I-3-26) bounds. The uniqueness statement does not need the source's condition
`max_i ‖V_i W⁻¹ - 1‖ < 1`: it follows from the others. The determinant clause
(`V_i ∈ SL(2, ℂ) ⇒ av(V) ∈ SL(2, ℂ)`) is not proved here.
-/

@[expose] public section

open Finset Metric

namespace NormedSpace

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
  [Fintype ι]

/-- The relative bound of (I-3-31): `‖T e^{-Y} - 1‖ ≤ (1 + d) e^{2d} - 1 ≤ 4 d` for
`‖T - 1‖ ≤ d ≤ 1/40` and `‖Y‖ ≤ 2 d` (YM3 L1618–1624). -/
theorem norm_mul_exp_neg_sub_one_le_four_mul {T Y : B} {d : ℝ} (hd : d ≤ 1 / 40)
    (hT : ‖T - 1‖ ≤ d) (hY : ‖Y‖ ≤ 2 * d) : ‖T * exp (-Y) - 1‖ ≤ 4 * d := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans hT
  have hlt : 0 < 1 - 2 * d := by linarith
  have he : Real.exp ‖-Y‖ ≤ 1 / (1 - 2 * d) := by
    rw [norm_neg]
    have h1 := Real.add_one_le_exp (-(2 * d))
    have h2 : Real.exp ‖Y‖ ≤ Real.exp (2 * d) := Real.exp_le_exp.2 hY
    have h3 : Real.exp (2 * d) * Real.exp (-(2 * d)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [le_div_iff₀ hlt]
    nlinarith [Real.exp_pos (2 * d), Real.exp_pos (-(2 * d))]
  have hprod : T * exp (-Y) - 1 = (T - 1) * exp (-Y) + (exp (-Y) - 1) := by noncomm_ring
  rw [hprod]
  have hE := norm_exp_le_exp_norm' (-Y)
  have hE1 := norm_exp_sub_one_le (-Y)
  have hpos : 0 ≤ Real.exp ‖-Y‖ := (Real.exp_pos _).le
  calc ‖(T - 1) * exp (-Y) + (exp (-Y) - 1)‖
      ≤ ‖T - 1‖ * ‖exp (-Y)‖ + ‖exp (-Y) - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ d * Real.exp ‖-Y‖ + (Real.exp ‖-Y‖ - 1) :=
        add_le_add (mul_le_mul hT hE (norm_nonneg _) hd₀) hE1
    _ = (1 + d) * Real.exp ‖-Y‖ - 1 := by ring
    _ ≤ (1 + d) * (1 / (1 - 2 * d)) - 1 := by gcongr
    _ ≤ 4 * d := by
      rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hlt]
      nlinarith

/-- **The mean is `e^{Y*}` times the reference member** (YM3 I-3-29, I-3-30): for a family of
units with `‖V_j V_{j₀}⁻¹ - 1‖ ≤ d ≤ 1/40`, the solution `Y*` of the logarithmic mean equation
relative to `V_{j₀}` has `‖Y*‖ ≤ 2d` and `lieExpMean ⊤ V = e^{Y*} V_{j₀}`. -/
theorem exists_lieExpMean_top_eq_exp_mul (V : ι → Bˣ) (j₀ : ι) {d : ℝ} (hd : d ≤ 1 / 40)
    (hV : ∀ j, ‖(V j : B) * ↑(V j₀)⁻¹ - 1‖ ≤ d) :
    ∃ Y : B, ‖Y‖ ≤ 2 * d ∧
      ∑ j, seriesLog ℂ ((V j : B) * ↑(V j₀)⁻¹ * exp (-Y)) = 0 ∧
      lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V j : B)) = exp Y * V j₀ := by
  have : Nonempty ι := ⟨j₀⟩
  let T : ι → B := fun j ↦ (V j : B) * ↑(V j₀)⁻¹
  have hT (j : ι) : ‖T j - 1‖ ≤ 1 / 40 := (hV j).trans hd
  obtain ⟨Y, ⟨hY, hz⟩, -⟩ := existsUnique_seriesLog_mean_eq_zero (𝕂 := ℂ) T hT
  have hY2 := norm_le_two_mul_of_seriesLog_mean_eq_zero (𝕂 := ℂ) T hd hV hY hz
  obtain ⟨hdom, heq⟩ := lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero (𝕂 := ℂ) T hT hY hz
  refine ⟨Y, hY2, hz, ?_⟩
  have hh := lieExpMean_mul_right (V j₀) hdom
  have hfun : (fun j ↦ T j * (V j₀ : B)) = fun j ↦ (V j : B) := by
    funext j
    simp [T, mul_assoc]
  rw [hfun, heq] at hh
  exact hh

/-- **(I-3-31)**: the mean of a family of units with `‖V_j V_{j₀}⁻¹ - 1‖ ≤ d ≤ 1/40` is a unit,
`‖V_i av(V)⁻¹ - 1‖ ≤ 4d` for every member and `∑_i log (V_i av(V)⁻¹) = 0` (YM3 L923–930,
L1617–1624). -/
theorem exists_units_lieExpMean_top (V : ι → Bˣ) (j₀ : ι) {d : ℝ} (hd : d ≤ 1 / 40)
    (hV : ∀ j, ‖(V j : B) * ↑(V j₀)⁻¹ - 1‖ ≤ d) :
    ∃ u : Bˣ, (u : B) = lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V j : B)) ∧
      (∀ i, ‖(V i : B) * ↑u⁻¹ - 1‖ ≤ 4 * d) ∧ ∑ i, seriesLog ℂ ((V i : B) * ↑u⁻¹) = 0 := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  obtain ⟨Y, hY, hz, heq⟩ := exists_lieExpMean_top_eq_exp_mul V j₀ hd hV
  have h1 : exp Y * exp (-Y) = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_right, add_neg_cancel, exp_zero]
  have h2 : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
  let e : Bˣ := ⟨exp Y, exp (-Y), h1, h2⟩
  have hinv (i : ι) : (V i : B) * ↑(e * V j₀)⁻¹ = (V i : B) * ↑(V j₀)⁻¹ * exp (-Y) := by
    rw [mul_inv_rev, Units.val_mul, mul_assoc]
    rfl
  refine ⟨e * V j₀, heq.symm, fun i ↦ ?_, ?_⟩
  · rw [hinv]
    exact norm_mul_exp_neg_sub_one_le_four_mul hd (hV i) hY
  · simp_rw [hinv]
    exact hz

/-- **Uniqueness of the mean** (YM3 I-3-28, L931–933, proof L1626–1641): for a family of
units of relative diameter `d(V) ≤ 1/40` (I-3-26), every unit `W` with
`∑_i log (V_i W⁻¹) = 0` and `‖V_{i₁} W⁻¹ - 1‖ ≤ 1/10` at one member is the mean. The source's
condition `max_i ‖V_i W⁻¹ - 1‖ < 1` is not needed. -/
theorem eq_lieExpMean_top_of_sum_seriesLog_eq_zero (V : ι → Bˣ)
    (hd : ∀ i j, ‖(V i : B) * ↑(V j)⁻¹ - 1‖ ≤ 1 / 40) (W : Bˣ) (i₁ : ι)
    (h₁ : ‖(V i₁ : B) * ↑W⁻¹ - 1‖ ≤ 1 / 10)
    (hsum : ∑ i, seriesLog ℂ ((V i : B) * ↑W⁻¹) = 0) :
    (W : B) = lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V j : B)) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have : Nonempty ι := ⟨i₁⟩
  let X : B := (W : B) * ↑(V i₁)⁻¹
  have hXM : X * ((V i₁ : B) * ↑W⁻¹) = 1 := by
    simp only [X, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv]
  have hX : ‖X - 1‖ ≤ 1 / 9 := by
    have he : X - 1 = X * (1 - (V i₁ : B) * ↑W⁻¹) := by rw [mul_sub, hXM, mul_one]
    have hXn : ‖X‖ ≤ ‖X - 1‖ + 1 := by simpa using norm_le_norm_sub_add X 1
    have hn : ‖X - 1‖ ≤ (‖X - 1‖ + 1) * (1 / 10) := by
      calc ‖X - 1‖ = ‖X * (1 - (V i₁ : B) * ↑W⁻¹)‖ := by rw [he]
        _ ≤ ‖X‖ * ‖1 - (V i₁ : B) * ↑W⁻¹‖ := norm_mul_le _ _
        _ ≤ (‖X - 1‖ + 1) * (1 / 10) :=
          mul_le_mul hXn (by rw [norm_sub_rev]; exact h₁) (norm_nonneg _) (by positivity)
    linarith
  have hX1 : ‖X - 1‖ < 1 := hX.trans_lt (by norm_num)
  let Y : B := seriesLog ℂ X
  have heY : exp Y = X := exp_seriesLog hX1
  have hY : ‖Y‖ ≤ 1 / 8 := by
    refine (norm_seriesLog_le (𝕂 := ℂ) hX1).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hnegY : exp (-Y) = (V i₁ : B) * ↑W⁻¹ := by
    have h1 : exp (-Y) * X = 1 := by
      rw [← heY, ← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
    calc exp (-Y) = exp (-Y) * (X * ((V i₁ : B) * ↑W⁻¹)) := by rw [hXM, mul_one]
      _ = (V i₁ : B) * ↑W⁻¹ := by rw [← mul_assoc, h1, one_mul]
  let T : ι → B := fun j ↦ (V j : B) * ↑(V i₁)⁻¹
  have hT (j : ι) : ‖T j - 1‖ ≤ 1 / 40 := hd j i₁
  have hTW (j : ι) : T j * exp (-Y) = (V j : B) * ↑W⁻¹ := by
    simp only [T, hnegY, mul_assoc, Units.inv_mul_cancel_left]
  have hz : ∑ j, seriesLog ℂ (T j * exp (-Y)) = 0 := by
    simp_rw [hTW]
    exact hsum
  obtain ⟨hdom, heq⟩ := lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero (𝕂 := ℂ) T hT hY hz
  have hh := lieExpMean_mul_right (V i₁) hdom
  have hfun : (fun j ↦ T j * (V i₁ : B)) = fun j ↦ (V j : B) := by
    funext j
    simp [T, mul_assoc]
  rw [hfun, heq, heY] at hh
  rw [hh]
  simp [X, mul_assoc]

/-- The logarithmic series of an inverse: `log (N⁻¹) = -log N` whenever `‖N - 1‖ < 1` and
`‖log N‖ < log 2` (YM3 I-3-15: `e^{log X} = X` and `log e^Z = Z`). -/
theorem seriesLog_units_inv {N : Bˣ} (hN : ‖(N : B) - 1‖ < 1)
    (hl : ‖seriesLog ℂ (N : B)‖ < Real.log 2) :
    seriesLog ℂ (↑N⁻¹ : B) = -seriesLog ℂ (N : B) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have he : exp (seriesLog ℂ (N : B)) = N := exp_seriesLog hN
  have hinv : (↑N⁻¹ : B) = exp (-seriesLog ℂ (N : B)) := by
    have h1 : exp (-seriesLog ℂ (N : B)) * N = 1 := by
      have h0 := exp_add_of_commute (Commute.refl (seriesLog ℂ (N : B))).neg_left
      rw [neg_add_cancel, exp_zero, he] at h0
      exact h0.symm
    calc (↑N⁻¹ : B) = exp (-seriesLog ℂ (N : B)) * N * ↑N⁻¹ := by rw [h1, one_mul]
      _ = exp (-seriesLog ℂ (N : B)) := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [hinv]
  exact seriesLog_exp (by rwa [norm_neg])

section CStar

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

omit [Nontrivial A] in
/-- The logarithmic series commutes with the star operation (its coefficients are real). -/
theorem seriesLog_star (a : A) : seriesLog ℂ (star a) = star (seriesLog ℂ a) := by
  rw [seriesLog_eq_tsum, seriesLog_eq_tsum, tsum_star]
  congr 1
  funext k
  rw [star_smul, star_pow, star_sub, star_one]
  congr 1
  simp

/-- **A family of unitaries has a unitary mean** (YM3 I-3-28, L940–943, proof L1648–1655):
if `‖V_j V_{j₀}⁻¹ - 1‖ ≤ 1/40`, the solution `Y*` is skew-adjoint and
`lieExpMean ⊤ V = e^{Y*} V_{j₀}` is unitary (`Av(V)`). -/
theorem lieExpMean_top_mem_unitary (V : ι → unitary A) (j₀ : ι)
    (hV : ∀ j, ‖(V j : A) * star (V j₀ : A) - 1‖ ≤ 1 / 40) :
    lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (V j : A)) ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have : Nonempty ι := ⟨j₀⟩
  let Vu : ι → Aˣ := fun j ↦ Unitary.toUnits (V j)
  have hVu (j : ι) : ‖(Vu j : A) * ↑(Vu j₀)⁻¹ - 1‖ ≤ 1 / 40 := hV j
  obtain ⟨Y, hY, hz₀, heq₀⟩ := exists_lieExpMean_top_eq_exp_mul Vu j₀ le_rfl hVu
  let T : ι → A := fun j ↦ (V j : A) * star (V j₀ : A)
  have hz : ∑ j, seriesLog ℂ (T j * exp (-Y)) = 0 := hz₀
  have heq : lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (V j : A)) = exp Y * V j₀ := heq₀
  obtain ⟨Y₀, -, huniq⟩ := existsUnique_seriesLog_mean_eq_zero (𝕂 := ℂ) T hV
  have hY8 : ‖Y‖ ≤ 1 / 8 := hY.trans (by norm_num)
  have hYY₀ : Y = Y₀ := huniq Y ⟨hY8, hz⟩
  have hTu (j : ι) : star (T j) * T j = 1 ∧ T j * star (T j) = 1 := by
    have hu : T j ∈ unitary A := mul_mem (V j).2 (Unitary.star_mem (V j₀).2)
    exact ⟨Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu⟩
  have hstar : ∑ j, seriesLog ℂ (T j * exp (-(-star Y))) = 0 := by
    have hterm (j : ι) : seriesLog ℂ (T j * exp (-(-star Y))) =
        -star (seriesLog ℂ (T j * exp (-Y))) := by
      let M : A := T j * exp (-Y)
      have hM : ‖M - 1‖ < 1 / 6 := norm_mul_exp_neg_sub_one_lt_one_sixth (hV j) hY8
      have hlog : ‖seriesLog ℂ M‖ < Real.log 2 := by
        refine (norm_seriesLog_le (𝕂 := ℂ) (hM.trans (by norm_num))).trans_lt ?_
        have h2 : (1 / 5 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        refine lt_of_le_of_lt ?_ h2
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h1 : star M * (T j * exp (star Y)) = 1 := by
        simp only [M, star_mul, star_exp, star_neg, mul_assoc]
        rw [← mul_assoc (star (T j)), (hTu j).1, one_mul,
          ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
      have h2 : (T j * exp (star Y)) * star M = 1 := by
        simp only [M, star_mul, star_exp, star_neg, mul_assoc]
        rw [← mul_assoc (exp (star Y)), ← exp_add_of_commute (Commute.refl _).neg_right,
          add_neg_cancel, exp_zero, one_mul, (hTu j).2]
      let u : Aˣ := ⟨star M, T j * exp (star Y), h1, h2⟩
      have hMs : ‖(u : A) - 1‖ < 1 := by
        change ‖star M - 1‖ < 1
        rw [← star_one, ← star_sub, norm_star]
        exact hM.trans (by norm_num)
      have hls : ‖seriesLog ℂ (u : A)‖ < Real.log 2 := by
        change ‖seriesLog ℂ (star M)‖ < Real.log 2
        rw [seriesLog_star, norm_star]
        exact hlog
      have hinv := seriesLog_units_inv hMs hls
      rw [neg_neg]
      change seriesLog ℂ (↑u⁻¹ : A) = _
      rw [hinv]
      change -seriesLog ℂ (star M) = _
      rw [seriesLog_star]
    simp_rw [hterm]
    rw [sum_neg_distrib, ← star_sum, hz, star_zero, neg_zero]
  have hnorm : ‖-star Y‖ ≤ 1 / 8 := by rwa [norm_neg, norm_star]
  have hskew : -star Y = Y := (huniq _ ⟨hnorm, hstar⟩).trans hYY₀.symm
  have hexp : exp Y ∈ unitary A := by
    have hsY : star Y = -Y := neg_eq_iff_eq_neg.1 hskew
    have hs : star (exp Y) = exp (-Y) := by rw [star_exp, hsY]
    rw [Unitary.mem_iff, hs]
    constructor
    · rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
    · rw [← exp_add_of_commute (Commute.refl Y).neg_right, add_neg_cancel, exp_zero]
  rw [heq]
  exact mul_mem hexp (V j₀).2

omit [Nontrivial A] in
/-- A unitary left factor transports exponential barycenters at `⊤`, at the same radius:
`W U_j = e^{W X_j W⋆} (W V)`. -/
theorem IsLieExpBarycenter.unitary_mul_left (W : unitary A) {r : ℝ} {U : ι → A} {V : A}
    (h : IsLieExpBarycenter (⊤ : Submodule ℂ A) r U V) :
    IsLieExpBarycenter (⊤ : Submodule ℂ A) r (fun j ↦ (W : A) * U j) (W * V) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, -, hX, hUV, hs⟩ := h
  refine ⟨fun j ↦ (W : A) * X j * ((star W : unitary A) : A), fun _ ↦ Submodule.mem_top,
    fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hX j
  · have he := exp_units_conj (Unitary.toUnits W) (X j)
    change exp ((W : A) * X j * ((star W : unitary A) : A)) =
      (W : A) * exp (X j) * ((star W : unitary A) : A) at he
    rw [he]
    change (W : A) * U j = _
    rw [hUV j]
    simp only [mul_assoc, Unitary.coe_star]
    rw [← mul_assoc (star (W : A)), Unitary.star_mul_self_of_mem W.2, one_mul]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_zero, zero_mul]

omit [Nontrivial A] in
/-- **Left covariance of the mean under unitaries** (YM3 (I-3-24), left factor; CMP 109 (0.6)):
on the whole domain of the mean at `⊤`, the family `W U` is in the domain and its mean is
`W · lieExpMean ⊤ U`. -/
theorem lieExpMean_top_unitary_mul_left (W : unitary A) {U : ι → A}
    (hU : U ∈ lieExpMeanDomain (⊤ : Submodule ℂ A)) :
    (fun j ↦ (W : A) * U j) ∈ lieExpMeanDomain (⊤ : Submodule ℂ A) ∧
      lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (W : A) * U j) =
        W * lieExpMean (⊤ : Submodule ℂ A) U := by
  obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
  have hb := h.unitary_mul_left W
  have huniq : ∀ V', IsLieExpBarycenter (⊤ : Submodule ℂ A) r (fun j ↦ (W : A) * U j) V' →
      V' = W * lieExpMean (⊤ : Submodule ℂ A) U := by
    intro V' hV'
    have h' := hV'.unitary_mul_left (star W)
    have hfun : (fun j ↦ ((star W : unitary A) : A) * ((W : A) * U j)) = U := by
      funext j
      rw [← mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]
    rw [hfun] at h'
    have hh := hu _ h'
    rw [← hh, ← mul_assoc, Unitary.coe_star, Unitary.mul_star_self_of_mem W.2, one_mul]
  exact ⟨mem_lieExpMeanDomain_of_unique hb huniq, lieExpMean_eq_of_unique hb huniq⟩

omit [Nontrivial A] in
/-- **Covariance of the mean** (YM3 (I-3-24)): `av(W V W') = W av(V) W'` for unitaries `W, W'`,
on the whole domain of the mean at `⊤` (which contains `𝒪_n`,
`mem_lieExpMeanDomain_top_of_relative_norm_le`). -/
theorem lieExpMean_top_unitary_mul_mul (W W' : unitary A) {U : ι → A}
    (hU : U ∈ lieExpMeanDomain (⊤ : Submodule ℂ A)) :
    lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (W : A) * U j * W') =
      W * lieExpMean (⊤ : Submodule ℂ A) U * W' := by
  obtain ⟨hdom, heq⟩ := lieExpMean_top_unitary_mul_left W hU
  have h := lieExpMean_mul_right (Unitary.toUnits W') hdom
  rw [heq] at h
  exact h

end CStar

end NormedSpace
