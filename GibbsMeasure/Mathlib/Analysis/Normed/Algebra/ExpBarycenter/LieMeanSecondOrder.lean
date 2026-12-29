/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanDeriv
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesContraction
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogTaylor
public import GibbsMeasure.Mathlib.Analysis.Analytic.SecondOrderAtPoint
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The exponential mean to second order at the constant family `1`

In a complex Banach algebra `B` with `‖1‖ = 1`, for families indexed by a nonempty finite type,
the mean `NormedSpace.lieExpMean ⊤` is analytic at the constant family `1`
(`NormedSpace.analyticOnNhd_lieExpMean_top_norm_sub_one_lt`) with derivative the average
(`NormedSpace.hasFDerivAt_lieExpMean_top_one`). Here the second-order remainder of that
linearisation, and of the logarithm of the mean of a family of exponentials:

* `NormedSpace.exists_norm_lieExpMean_top_sub_one_sub_average_le_sq`:
  `‖av(V) - 1 - |ι|⁻¹ ∑ⱼ (Vⱼ - 1)‖ ≤ C ‖V - 1‖²` near `1`;
* `NormedSpace.exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq`:
  `‖log av(e^{Y}) - |ι|⁻¹ ∑ⱼ Yⱼ‖ ≤ C ‖Y‖²` near `0`, and `exp (log av(e^{Y})) = av(e^{Y})`;
* `NormedSpace.exists_norm_localLog_lieExpMean_top_exp_le_two_mul`: the absorption under a
  smallness with existential constants: if `‖Yⱼ‖ ≤ ϖ`, `ϖ < r` and `C ϖ ≤ 1`, then
  `‖log av(e^{Y})‖ ≤ 2 ϖ`;
* `NormedSpace.exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq_and_le_two_mul`: the
  second and the third with ONE pair of constants, and `e^{Y}` in `lieExpMeanDomain ⊤`.

The constants `C`, `r` are existential. Each of the first three statements binds its own pair,
after `B` and `ι` and before the family, and none of them says that the family lies in
`lieExpMeanDomain ⊤`; off that domain `lieExpMean` is `1` by definition. The fourth statement binds
ONE pair for its two conclusions and states that the family `e^{Y}` lies in `lieExpMeanDomain ⊤`
for `‖Y‖ < r`.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
  [Fintype ι]

omit [CompleteSpace B] [NormOneClass B] in
/-- **The complex average of a family is no larger than the family** in the sup norm:
`‖|ι|⁻¹ ∑ⱼ zⱼ‖ ≤ ‖z‖` (the real-scalar form is `norm_inv_card_smul_sum_le_of_forall_norm_le`). -/
theorem norm_complex_inv_card_smul_sum_le [Nonempty ι] (z : ι → B) :
    ‖(Fintype.card ι : ℂ)⁻¹ • ∑ j, z j‖ ≤ ‖z‖ := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ‖∑ j, z j‖ ≤ Fintype.card ι * ‖z‖ := by
    calc ‖∑ j, z j‖ ≤ ∑ j, ‖z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ι, ‖z‖ := sum_le_sum fun j _ ↦ norm_le_pi_norm z j
      _ = Fintype.card ι * ‖z‖ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ j, z j‖ ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * ‖z‖) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
    _ = ‖z‖ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

omit [NormOneClass B] in
/-- **The exponentials of a family are within `e^{‖Y‖} - 1` of `1`** in the sup norm. -/
theorem norm_exp_comp_sub_one_le (Y : ι → B) :
    ‖(fun j ↦ exp (Y j)) - 1‖ ≤ Real.exp ‖Y‖ - 1 := by
  have h0 : 0 ≤ Real.exp ‖Y‖ - 1 := by
    have := Real.add_one_le_exp ‖Y‖
    linarith [norm_nonneg Y]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j ↦ ?_
  rw [Pi.sub_apply, Pi.one_apply]
  exact (norm_exp_sub_one_le (Y j)).trans
    (by linarith [Real.exp_le_exp.2 (norm_le_pi_norm Y j)])

omit [NormOneClass B] in
/-- **The exponentials of a family minus `1` minus the family are within `e^{‖Y‖} - 1 - ‖Y‖`**
in the sup norm. -/
theorem norm_exp_comp_sub_one_sub_le (Y : ι → B) :
    ‖(fun j ↦ exp (Y j) - 1 - Y j)‖ ≤ Real.exp ‖Y‖ - 1 - ‖Y‖ := by
  have h0 : 0 ≤ Real.exp ‖Y‖ - 1 - ‖Y‖ := by linarith [Real.add_one_le_exp ‖Y‖]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j ↦ ?_
  refine (norm_exp_sub_one_sub_le (Y j)).trans ?_
  have hj := norm_le_pi_norm Y j
  have hm : Real.exp ‖Y j‖ - ‖Y j‖ ≤ Real.exp ‖Y‖ - ‖Y‖ := by
    have hd := Real.add_one_le_exp (‖Y‖ - ‖Y j‖)
    have he : Real.exp ‖Y‖ = Real.exp ‖Y j‖ * Real.exp (‖Y‖ - ‖Y j‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : 1 ≤ Real.exp ‖Y j‖ := Real.one_le_exp (norm_nonneg _)
    have hpos : 0 ≤ ‖Y‖ - ‖Y j‖ := by linarith
    have h2 : Real.exp ‖Y j‖ * (‖Y‖ - ‖Y j‖ + 1) ≤
        Real.exp ‖Y j‖ * Real.exp (‖Y‖ - ‖Y j‖) :=
      mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    have h3 : 0 ≤ (Real.exp ‖Y j‖ - 1) * (‖Y‖ - ‖Y j‖) := mul_nonneg (by linarith) hpos
    linarith
  linarith

/-- **The mean at `⊤` to second order at the constant family `1`**: there are `C ≥ 0` and
`r > 0` with `‖av(V) - 1 - |ι|⁻¹ ∑ⱼ (Vⱼ - 1)‖ ≤ C ‖V - 1‖²` for `‖V - 1‖ < r` (sup norm), `av` the
mean `lieExpMean ⊤`. The second-order Taylor bound
(`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq_of_analyticAt`) of the mean, analytic at `1`
(`analyticOnNhd_lieExpMean_top_norm_sub_one_lt`), with derivative the average there
(`hasFDerivAt_lieExpMean_top_one`) and value `1` (`lieExpMean_const`). The constants depend on `ι`
and `B` only.
The statement does not say that the family lies in `lieExpMeanDomain ⊤`. -/
theorem exists_norm_lieExpMean_top_sub_one_sub_average_le_sq [Nonempty ι] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ V : ι → B, ‖V - 1‖ < r →
      ‖lieExpMean (⊤ : Submodule ℂ B) V - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, (V j - 1)‖ ≤
        C * ‖V - 1‖ ^ 2 := by
  have han : AnalyticAt ℂ (lieExpMean (⊤ : Submodule ℂ B) : (ι → B) → B) 1 :=
    analyticOnNhd_lieExpMean_top_norm_sub_one_lt 1 fun j ↦ by
      rw [Pi.one_apply, sub_self, norm_zero]
      norm_num
  obtain ⟨C, r, hC, hr, h⟩ := han.exists_norm_sub_sub_fderiv_le_sq_of_analyticAt
  have hD := (hasFDerivAt_lieExpMean_top_one ℂ (A := B) (ι := ι)).fderiv
  have h1 : lieExpMean (⊤ : Submodule ℂ B) (1 : ι → B) = 1 :=
    lieExpMean_const ℂ (ι := ι) (⊤ : Submodule ℂ B) isUnit_one
  refine ⟨C, r, hC, hr, fun V hV ↦ ?_⟩
  have hV' := h V hV
  rw [hD, h1] at hV'
  simpa only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.one_apply] using hV'

/-- **The logarithm of the mean of a family of exponentials, to second order**: there are `C ≥ 0`
and `r > 0` such that for `‖Y‖ < r` (sup norm) the mean `a = av(e^{Y})` has `exp (log a) = a` and
`‖log a - |ι|⁻¹ ∑ⱼ Yⱼ‖ ≤ C ‖Y‖²`. From `exists_norm_lieExpMean_top_sub_one_sub_average_le_sq` at
`V = e^{Y}` (`‖V - 1‖ ≤ 2 ‖Y‖` and `‖V - 1 - Y‖ ≤ ‖Y‖²` for `‖Y‖ ≤ 1/4`) and the logarithm to
second order (`exists_ball_norm_localLog_sub_add_le`), with `C = 4 C₁ + 17`. The constants depend
on `ι` and `B` only.
The statement does not say that the family lies in `lieExpMeanDomain ⊤`. -/
theorem exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq [Nonempty ι] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ Y : ι → B, ‖Y‖ < r →
      exp (localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))) =
          lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j)) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ ≤ C * ‖Y‖ ^ 2 := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ :=
    exists_norm_lieExpMean_top_sub_one_sub_average_le_sq (B := B) (ι := ι)
  obtain ⟨δ, hδ, hlog⟩ := exists_ball_norm_localLog_sub_add_le (A := B)
  have hC1 : 0 < 4 * C₁ + 1 := by linarith
  refine ⟨4 * C₁ + 17, min (min (r₁ / 2) (1 / 4)) (min (δ / 2) (1 / (4 * C₁ + 1))),
    by linarith, lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith)
      (one_div_pos.2 hC1)), fun Y hY ↦ ?_⟩
  have hy0 : 0 ≤ ‖Y‖ := norm_nonneg _
  have hyr₁ : ‖Y‖ < r₁ / 2 := hY.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy4 : ‖Y‖ < 1 / 4 := hY.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hyδ : ‖Y‖ < δ / 2 := hY.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyC : ‖Y‖ < 1 / (4 * C₁ + 1) := hY.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyC' : (4 * C₁ + 1) * ‖Y‖ ≤ 1 := by
    rw [lt_div_iff₀ hC1] at hyC
    linarith
  have hE : Real.exp ‖Y‖ - 1 - ‖Y‖ ≤ ‖Y‖ ^ 2 := Real.exp_sub_one_sub_le_sq hy0 (by linarith)
  have hV1 : ‖(fun j ↦ exp (Y j)) - 1‖ ≤ 2 * ‖Y‖ := by
    have h := norm_exp_comp_sub_one_le Y
    have hq : 0 ≤ ‖Y‖ * (1 / 4 - ‖Y‖) := mul_nonneg hy0 (by linarith)
    linarith
  have hm : ‖lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) - 1 -
      (Fintype.card ι : ℂ)⁻¹ • ∑ j, (exp (Y j) - 1)‖ ≤
        C₁ * ‖(fun j ↦ exp (Y j)) - 1‖ ^ 2 := h₁ _ (by linarith)
  have havg : ‖(Fintype.card ι : ℂ)⁻¹ • ∑ j, (exp (Y j) - 1) -
      (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ ≤ ‖Y‖ ^ 2 := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact (norm_complex_inv_card_smul_sum_le (fun j ↦ exp (Y j) - 1 - Y j)).trans
      ((norm_exp_comp_sub_one_sub_le Y).trans hE)
  have hY1 : ‖(Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ ≤ ‖Y‖ := norm_complex_inv_card_smul_sum_le Y
  set a := lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) with ha
  have hlin : ‖a - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ ≤ (4 * C₁ + 1) * ‖Y‖ ^ 2 := by
    have e : a - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j =
        (a - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, (exp (Y j) - 1)) +
          ((Fintype.card ι : ℂ)⁻¹ • ∑ j, (exp (Y j) - 1) -
            (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j) := by abel
    rw [e]
    have hV2 : ‖(fun j ↦ exp (Y j)) - 1‖ ^ 2 ≤ (2 * ‖Y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hV1 2
    calc _ ≤ C₁ * ‖(fun j ↦ exp (Y j)) - 1‖ ^ 2 + ‖Y‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add hm havg)
      _ ≤ C₁ * (2 * ‖Y‖) ^ 2 + ‖Y‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hV2 hC₁) le_rfl
      _ = (4 * C₁ + 1) * ‖Y‖ ^ 2 := by ring
  have ha1 : ‖a - 1‖ ≤ 2 * ‖Y‖ := by
    have e : a - 1 = (a - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j) +
        (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j := by abel
    rw [e]
    have h2 : ‖Y‖ * ((4 * C₁ + 1) * ‖Y‖) ≤ ‖Y‖ * 1 := mul_le_mul_of_nonneg_left hyC' hy0
    calc _ ≤ (4 * C₁ + 1) * ‖Y‖ ^ 2 + ‖Y‖ := (norm_add_le _ _).trans (add_le_add hlin hY1)
      _ ≤ 2 * ‖Y‖ := by linarith
  have haδ : ‖a - 1‖ < δ := by linarith
  obtain ⟨hexp, hL⟩ := hlog a haδ
  refine ⟨hexp, ?_⟩
  have hsq : ‖(2 : ℝ)⁻¹ • ((a - 1) * (a - 1))‖ ≤ 2⁻¹ * ‖a - 1‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), sq]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
  have hlog1 : ‖localLog ℂ B a - (a - 1)‖ ≤ 7 * ‖a - 1‖ ^ 3 + 2⁻¹ * ‖a - 1‖ ^ 2 := by
    have e : localLog ℂ B a - (a - 1) =
        (localLog ℂ B a - (a - 1) + (2 : ℝ)⁻¹ • ((a - 1) * (a - 1))) -
          (2 : ℝ)⁻¹ • ((a - 1) * (a - 1)) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hL hsq)
  have ha0 : 0 ≤ ‖a - 1‖ := norm_nonneg _
  have hs2 : ‖a - 1‖ ^ 2 ≤ (2 * ‖Y‖) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
  have hs3 : ‖a - 1‖ ^ 3 ≤ (2 * ‖Y‖) ^ 3 := pow_le_pow_left₀ ha0 ha1 3
  have hy3 : ‖Y‖ ^ 3 ≤ ‖Y‖ ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_left hy4.le (sq_nonneg ‖Y‖)
    linarith
  have e : localLog ℂ B a - (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j =
      (localLog ℂ B a - (a - 1)) + (a - 1 - (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j) := by abel
  rw [e]
  calc _ ≤ (7 * ‖a - 1‖ ^ 3 + 2⁻¹ * ‖a - 1‖ ^ 2) + (4 * C₁ + 1) * ‖Y‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hlog1 hlin)
    _ ≤ (4 * C₁ + 17) * ‖Y‖ ^ 2 := by linarith

/-- **The logarithm of the mean of a family of small exponentials is at most twice the
bound of the family**: there are `C ≥ 0` and `r > 0` such that, whenever `‖Yⱼ‖ ≤ ϖ` for every `j`,
`ϖ < r` and `C ϖ ≤ 1`, the mean `a = av(e^{Y})` (`lieExpMean ⊤`) has `exp (log a) = a` and
`‖log a‖ ≤ 2 ϖ`. The constants are bound existentially in this statement, after `B` and `ι` and
before `ϖ` and `Y`; the statement does not say that they are those of
`exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq` (the proof takes them from it and bounds
`‖log a‖` by `ϖ + C ϖ²`), so the smallness is existential. The statement does not say that the
family `e^{Y}` lies in `lieExpMeanDomain ⊤`; off that domain `lieExpMean` is `1` by definition. -/
theorem exists_norm_localLog_lieExpMean_top_exp_le_two_mul [Nonempty ι] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ ϖ : ℝ, ϖ < r → C * ϖ ≤ 1 → ∀ Y : ι → B, (∀ j, ‖Y j‖ ≤ ϖ) →
      exp (localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))) =
          lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))‖ ≤ 2 * ϖ := by
  obtain ⟨C, r, hC, hr, h⟩ :=
    exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq (B := B) (ι := ι)
  refine ⟨C, r, hC, hr, fun ϖ hϖr hCϖ Y hY ↦ ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hϖ0 : 0 ≤ ϖ := (norm_nonneg _).trans (hY j₀)
  have hYn : ‖Y‖ ≤ ϖ := (pi_norm_le_iff_of_nonneg hϖ0).2 hY
  obtain ⟨hexp, hrem⟩ := h Y (hYn.trans_lt hϖr)
  refine ⟨hexp, ?_⟩
  have hY1 := norm_complex_inv_card_smul_sum_le Y
  have hY2 : ‖Y‖ ^ 2 ≤ ϖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYn 2
  have hCϖ' : C * ϖ * ϖ ≤ 1 * ϖ := mul_le_mul_of_nonneg_right hCϖ hϖ0
  have hCY : C * ‖Y‖ ^ 2 ≤ C * ϖ ^ 2 := mul_le_mul_of_nonneg_left hY2 hC
  calc ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))‖
      = ‖(localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j)) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j) + (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ := by
        rw [sub_add_cancel]
    _ ≤ C * ‖Y‖ ^ 2 + ‖Y‖ := (norm_add_le _ _).trans (add_le_add hrem hY1)
    _ ≤ 2 * ϖ := by linarith

/-- **The second-order bound and the absorption with one pair of constants, on the genuine
branch of the mean**: there are `C ≥ 0` and `r > 0` such that (a) for `‖Y‖ < r` (sup norm) the
family `e^{Y}` lies in the domain `lieExpMeanDomain ⊤` of the mean, and the mean `a = av(e^{Y})`
has `exp (log a) = a` and `‖log a - |ι|⁻¹ ∑ⱼ Yⱼ‖ ≤ C ‖Y‖²`; (b) with the same `C` and `r`, if
every `‖Yⱼ‖ ≤ ϖ` with `ϖ < r` and `C ϖ ≤ 1`, then `e^{Y}` lies in the domain, `exp (log a) = a`
and `‖log a‖ ≤ 2 ϖ`. The constants are those of
`exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq`, with `r` cut to `1/80` so that the
family lies in the `1/40` ball of `mem_lieExpMeanDomain_top_of_norm_sub_one_le`; they are
existential and depend on `ι` and `B` only. -/
theorem exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq_and_le_two_mul [Nonempty ι] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      (∀ Y : ι → B, ‖Y‖ < r →
        (fun j ↦ exp (Y j)) ∈ lieExpMeanDomain (⊤ : Submodule ℂ B) ∧
        exp (localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))) =
          lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j)) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ ≤ C * ‖Y‖ ^ 2) ∧
      ∀ ϖ : ℝ, ϖ < r → C * ϖ ≤ 1 → ∀ Y : ι → B, (∀ j, ‖Y j‖ ≤ ϖ) →
        (fun j ↦ exp (Y j)) ∈ lieExpMeanDomain (⊤ : Submodule ℂ B) ∧
        exp (localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))) =
          lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ exp (Y j)) ∧
        ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))‖ ≤ 2 * ϖ := by
  obtain ⟨C, r₀, hC, hr₀, h⟩ :=
    exists_norm_localLog_lieExpMean_top_exp_sub_average_le_sq (B := B) (ι := ι)
  have hdom : ∀ Y : ι → B, ‖Y‖ < 1 / 80 →
      (fun j ↦ exp (Y j)) ∈ lieExpMeanDomain (⊤ : Submodule ℂ B) := by
    intro Y hY
    refine mem_lieExpMeanDomain_top_of_norm_sub_one_le (𝕂 := ℂ) _ fun j ↦ ?_
    show ‖exp (Y j) - 1‖ ≤ 1 / 40
    have hj : ‖Y j‖ ≤ ‖Y‖ := norm_le_pi_norm Y j
    have h0 : 0 ≤ ‖Y j‖ := norm_nonneg _
    have hE := Real.exp_sub_one_sub_le_sq h0 (by linarith)
    have h1 := norm_exp_sub_one_le (Y j)
    nlinarith
  refine ⟨C, min r₀ (1 / 80), hC, lt_min hr₀ (by norm_num), fun Y hY ↦
    ⟨hdom Y (hY.trans_le (min_le_right _ _)), h Y (hY.trans_le (min_le_left _ _))⟩,
    fun ϖ hϖr hCϖ Y hY ↦ ?_⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hϖ0 : 0 ≤ ϖ := (norm_nonneg _).trans (hY j₀)
  have hYn : ‖Y‖ ≤ ϖ := (pi_norm_le_iff_of_nonneg hϖ0).2 hY
  have hYr : ‖Y‖ < min r₀ (1 / 80) := hYn.trans_lt hϖr
  obtain ⟨hexp, hrem⟩ := h Y (hYr.trans_le (min_le_left _ _))
  refine ⟨hdom Y (hYr.trans_le (min_le_right _ _)), hexp, ?_⟩
  have hY1 := norm_complex_inv_card_smul_sum_le Y
  have hY2 : ‖Y‖ ^ 2 ≤ ϖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYn 2
  have hCϖ' : C * ϖ * ϖ ≤ 1 * ϖ := mul_le_mul_of_nonneg_right hCϖ hϖ0
  have hCY : C * ‖Y‖ ^ 2 ≤ C * ϖ ^ 2 := mul_le_mul_of_nonneg_left hY2 hC
  calc ‖localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j))‖
      = ‖(localLog ℂ B (lieExpMean (⊤ : Submodule ℂ B) fun j ↦ exp (Y j)) -
          (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j) + (Fintype.card ι : ℂ)⁻¹ • ∑ j, Y j‖ := by
        rw [sub_add_cancel]
    _ ≤ C * ‖Y‖ ^ 2 + ‖Y‖ := (norm_add_le _ _).trans (add_le_add hrem hY1)
    _ ≤ 2 * ϖ := by linarith

end NormedSpace
