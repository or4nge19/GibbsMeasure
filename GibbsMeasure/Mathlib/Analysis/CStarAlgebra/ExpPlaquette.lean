/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpProductSum
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.ExpISubOne
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMeanSL
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp

/-!
# Plaquette products of unitary exponentials

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6160–6181 and L6224–6241): for self-adjoint
`φ₁, …, φ₄` in a C⋆-algebra with `σ = ∑ ‖φⱼ‖ ≤ 1`, the plaquette product
`P = e^{iφ₁} e^{iφ₂} e^{-iφ₃} e^{-iφ₄}` and the exponential `e^{iH}` of the signed sum
`H = φ₁ + φ₂ - φ₃ - φ₄` (self-adjoint) are within `2σ²`
(`NormedSpace.norm_list_prod_exp_sub_exp_sum_le`), so

* `norm_exp_plaquette_sub_one_le`: `‖P - 1‖ ≤ ‖H‖ + 2σ²` (`‖e^{iH} - 1‖ ≤ ‖H‖`; the coarse product
  error, L6171–6181);
* `norm_signedSum_le_norm_exp_plaquette_sub_one_add`: `‖H‖ ≤ ‖P - 1‖ + 2σ² + ‖H‖³/24`
  (`‖H‖ ≤ ‖e^{iH} - 1‖ + ‖H‖³/24`, `IsSelfAdjoint.norm_le_norm_exp_I_smul_sub_one_add`; the fine
  plaquette estimate, L6224–6241);
* `norm_exp_plaquette_sub_one_le_of_approx`: if `‖φⱼ‖ ≤ t`, `‖φⱼ - Dⱼ‖ ≤ 2t²`, `4t ≤ 1`, then
  `‖P - 1‖ ≤ ‖D₁ + D₂ - D₃ - D₄‖ + 40 t²` (L6171–6181 with the Taylor errors, L6243–6248);
* `norm_signedSum_le_norm_exp_plaquette_sub_one_add_of_le`: if `‖aⱼ‖ ≤ s ≤ 1/16`, then
  `‖a₁ + a₂ - a₃ - a₄‖ ≤ ‖P - 1‖ + 35 s²` (L6236–6241: `32 s² + (64/24) s³ ≤ 35 s²`);
* `Unitary.neg_I_smul_seriesLog_eq_argSelfAdjoint`: a unitary `u` with `‖u - 1‖ < 1` and
  `‖i⁻¹ log u‖ ≤ 1/4` has `i⁻¹ log u = arg u`, a self-adjoint element, and `u = e^{i (i⁻¹ log u)}`
  (L6141–6143: "The average is real, and its series logarithm exists by I-10-93, so
  `φ(c) ∈ 𝔤`").
-/

@[expose] public section

open NormedSpace Complex

variable {A : Type*} [CStarAlgebra A]

/-- The plaquette product against the exponential of the signed sum, `‖P - e^{iH}‖ ≤ 2σ²`. -/
theorem norm_exp_plaquette_sub_exp_signedSum_le {φ₁ φ₂ φ₃ φ₄ : A}
    (hσ : ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ ≤ 1) :
    ‖exp (I • φ₁) * exp (I • φ₂) * exp (-(I • φ₃)) * exp (-(I • φ₄)) -
        exp (I • (φ₁ + φ₂ - φ₃ - φ₄))‖ ≤ 2 * (‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖) ^ 2 := by
  have hn (φ : A) : ‖I • φ‖ = ‖φ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hl : (([I • φ₁, I • φ₂, -(I • φ₃), -(I • φ₄)] : List A).map (‖·‖)).sum =
      ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, hn]
    ring
  have h := NormedSpace.norm_list_prod_exp_sub_exp_sum_le
    ([I • φ₁, I • φ₂, -(I • φ₃), -(I • φ₄)] : List A) (hl.trans_le hσ)
  rw [hl] at h
  convert h using 3
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  · simp only [List.sum_cons, List.sum_nil, add_zero, smul_sub, smul_add]
    abel_nf

/-- **The coarse product error of I-10-97** (YM3 L6160–6181): for self-adjoint `φⱼ` with
`σ = ∑ ‖φⱼ‖ ≤ 1`, `‖e^{iφ₁} e^{iφ₂} e^{-iφ₃} e^{-iφ₄} - 1‖ ≤ ‖φ₁ + φ₂ - φ₃ - φ₄‖ + 2σ²`. -/
theorem norm_exp_plaquette_sub_one_le {φ₁ φ₂ φ₃ φ₄ : A} (h₁ : IsSelfAdjoint φ₁)
    (h₂ : IsSelfAdjoint φ₂) (h₃ : IsSelfAdjoint φ₃) (h₄ : IsSelfAdjoint φ₄)
    (hσ : ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ ≤ 1) :
    ‖exp (I • φ₁) * exp (I • φ₂) * exp (-(I • φ₃)) * exp (-(I • φ₄)) - 1‖ ≤
      ‖φ₁ + φ₂ - φ₃ - φ₄‖ + 2 * (‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖) ^ 2 := by
  have hH : IsSelfAdjoint (φ₁ + φ₂ - φ₃ - φ₄) := ((h₁.add h₂).sub h₃).sub h₄
  have hE := Unitary.norm_expUnitary_sub_one_le (⟨_, hH⟩ : selfAdjoint A)
  rw [selfAdjoint.expUnitary_coe] at hE
  have hP := norm_exp_plaquette_sub_exp_signedSum_le hσ
  calc _ ≤ ‖exp (I • φ₁) * exp (I • φ₂) * exp (-(I • φ₃)) * exp (-(I • φ₄)) -
          exp (I • (φ₁ + φ₂ - φ₃ - φ₄))‖ + ‖exp (I • (φ₁ + φ₂ - φ₃ - φ₄)) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      have : ‖exp (I • (φ₁ + φ₂ - φ₃ - φ₄)) - 1‖ ≤ ‖φ₁ + φ₂ - φ₃ - φ₄‖ := hE
      linarith

/-- **The fine plaquette estimate of I-10-97** (YM3 L6224–6241): for self-adjoint `aⱼ` with
`σ = ∑ ‖aⱼ‖ ≤ 1` and `H = a₁ + a₂ - a₃ - a₄`,
`‖H‖ ≤ ‖e^{ia₁} e^{ia₂} e^{-ia₃} e^{-ia₄} - 1‖ + 2σ² + ‖H‖³/24`. -/
theorem norm_signedSum_le_norm_exp_plaquette_sub_one_add {a₁ a₂ a₃ a₄ : A}
    (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂) (h₃ : IsSelfAdjoint a₃)
    (h₄ : IsSelfAdjoint a₄) (hσ : ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ ≤ 1) :
    ‖a₁ + a₂ - a₃ - a₄‖ ≤
      ‖exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) - 1‖ +
        2 * (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖) ^ 2 + ‖a₁ + a₂ - a₃ - a₄‖ ^ 3 / 24 := by
  have hH : IsSelfAdjoint (a₁ + a₂ - a₃ - a₄) := ((h₁.add h₂).sub h₃).sub h₄
  have hS := hH.norm_le_norm_exp_I_smul_sub_one_add
  have hP := norm_exp_plaquette_sub_exp_signedSum_le hσ
  have hT : ‖exp (I • (a₁ + a₂ - a₃ - a₄)) - 1‖ ≤
      ‖exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) - 1‖ +
        ‖exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) -
          exp (I • (a₁ + a₂ - a₃ - a₄))‖ := by
    calc _ = ‖(exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) - 1) -
          (exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) -
            exp (I • (a₁ + a₂ - a₃ - a₄)))‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- **The coarse product error with the four Taylor errors** (YM3 L6160–6181, L6243–6248): for
self-adjoint `φⱼ` with `‖φⱼ‖ ≤ t`, `4 t ≤ 1` and `‖φⱼ - Dⱼ‖ ≤ 2 t²`,
`‖e^{iφ₁} e^{iφ₂} e^{-iφ₃} e^{-iφ₄} - 1‖ ≤ ‖D₁ + D₂ - D₃ - D₄‖ + 40 t²`. -/
theorem norm_exp_plaquette_sub_one_le_of_approx {φ₁ φ₂ φ₃ φ₄ D₁ D₂ D₃ D₄ : A} {t : ℝ}
    (h₁ : IsSelfAdjoint φ₁) (h₂ : IsSelfAdjoint φ₂) (h₃ : IsSelfAdjoint φ₃)
    (h₄ : IsSelfAdjoint φ₄) (b₁ : ‖φ₁‖ ≤ t) (b₂ : ‖φ₂‖ ≤ t) (b₃ : ‖φ₃‖ ≤ t) (b₄ : ‖φ₄‖ ≤ t)
    (ht : 4 * t ≤ 1) (d₁ : ‖φ₁ - D₁‖ ≤ 2 * t ^ 2) (d₂ : ‖φ₂ - D₂‖ ≤ 2 * t ^ 2)
    (d₃ : ‖φ₃ - D₃‖ ≤ 2 * t ^ 2) (d₄ : ‖φ₄ - D₄‖ ≤ 2 * t ^ 2) :
    ‖exp (I • φ₁) * exp (I • φ₂) * exp (-(I • φ₃)) * exp (-(I • φ₄)) - 1‖ ≤
      ‖D₁ + D₂ - D₃ - D₄‖ + 40 * t ^ 2 := by
  have hσ : ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ ≤ 1 := by linarith
  have k := norm_exp_plaquette_sub_one_le h₁ h₂ h₃ h₄ hσ
  have e : φ₁ + φ₂ - φ₃ - φ₄ =
      (D₁ + D₂ - D₃ - D₄) + ((φ₁ - D₁) + (φ₂ - D₂) - (φ₃ - D₃) - (φ₄ - D₄)) := by abel
  have hE : ‖(φ₁ - D₁) + (φ₂ - D₂) - (φ₃ - D₃) - (φ₄ - D₄)‖ ≤
      ‖φ₁ - D₁‖ + ‖φ₂ - D₂‖ + ‖φ₃ - D₃‖ + ‖φ₄ - D₄‖ := by
    calc _ ≤ ‖(φ₁ - D₁) + (φ₂ - D₂) - (φ₃ - D₃)‖ + ‖φ₄ - D₄‖ := norm_sub_le _ _
      _ ≤ ‖(φ₁ - D₁) + (φ₂ - D₂)‖ + ‖φ₃ - D₃‖ + ‖φ₄ - D₄‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hH : ‖φ₁ + φ₂ - φ₃ - φ₄‖ ≤ ‖D₁ + D₂ - D₃ - D₄‖ +
      (‖φ₁ - D₁‖ + ‖φ₂ - D₂‖ + ‖φ₃ - D₃‖ + ‖φ₄ - D₄‖) := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hE)
  have hσ0 : 0 ≤ ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ := by positivity
  have hσt : ‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖ ≤ 4 * t := by linarith
  have hsq : (‖φ₁‖ + ‖φ₂‖ + ‖φ₃‖ + ‖φ₄‖) ^ 2 ≤ (4 * t) ^ 2 := pow_le_pow_left₀ hσ0 hσt 2
  nlinarith

/-- **The fine plaquette estimate at `‖aⱼ‖ ≤ s ≤ 1/16`** (YM3 L6224–6241):
`‖a₁ + a₂ - a₃ - a₄‖ ≤ ‖e^{ia₁} e^{ia₂} e^{-ia₃} e^{-ia₄} - 1‖ + 35 s²`. -/
theorem norm_signedSum_le_norm_exp_plaquette_sub_one_add_of_le {a₁ a₂ a₃ a₄ : A} {s : ℝ}
    (h₁ : IsSelfAdjoint a₁) (h₂ : IsSelfAdjoint a₂) (h₃ : IsSelfAdjoint a₃)
    (h₄ : IsSelfAdjoint a₄) (b₁ : ‖a₁‖ ≤ s) (b₂ : ‖a₂‖ ≤ s) (b₃ : ‖a₃‖ ≤ s) (b₄ : ‖a₄‖ ≤ s)
    (hs : s ≤ 1 / 16) :
    ‖a₁ + a₂ - a₃ - a₄‖ ≤
      ‖exp (I • a₁) * exp (I • a₂) * exp (-(I • a₃)) * exp (-(I • a₄)) - 1‖ + 35 * s ^ 2 := by
  have hs0 : 0 ≤ s := (norm_nonneg a₁).trans b₁
  have hσ : ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ ≤ 1 := by linarith
  have k := norm_signedSum_le_norm_exp_plaquette_sub_one_add h₁ h₂ h₃ h₄ hσ
  have hH : ‖a₁ + a₂ - a₃ - a₄‖ ≤ 4 * s := by
    calc _ ≤ ‖a₁ + a₂ - a₃‖ + ‖a₄‖ := norm_sub_le _ _
      _ ≤ ‖a₁ + a₂‖ + ‖a₃‖ + ‖a₄‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * s := by linarith
  have hσ0 : 0 ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by positivity
  have hsq : (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖) ^ 2 ≤ (4 * s) ^ 2 :=
    pow_le_pow_left₀ hσ0 (by linarith) 2
  have hcube : ‖a₁ + a₂ - a₃ - a₄‖ ^ 3 ≤ (4 * s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hH 3
  have hs3 : (4 * s) ^ 3 / 24 ≤ s ^ 2 := by nlinarith
  nlinarith

/-- **The series logarithm of a unitary near `1` is `i` times a self-adjoint element** (YM3
L6141–6143): if `‖u - 1‖ < 1` and `‖i⁻¹ log u‖ ≤ 1/4`, then `‖u - 1‖ ≤ e^{1/4} - 1 < 2/5`, so
`i⁻¹ log u = arg u` (`Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint`). -/
theorem Unitary.neg_I_smul_seriesLog_eq_argSelfAdjoint [Nontrivial A] {u : unitary A}
    (h1 : ‖(u : A) - 1‖ < 1) (hφ : ‖(-I) • seriesLog ℂ (u : A)‖ ≤ 1 / 4) :
    (-I) • seriesLog ℂ (u : A) = (Unitary.argSelfAdjoint u : A) := by
  have hexp : exp (seriesLog ℂ (u : A)) = u := exp_seriesLog h1
  have hlog : seriesLog ℂ (u : A) = I • ((-I) • seriesLog ℂ (u : A)) := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hn : ‖(u : A) - 1‖ ≤ 2 / 5 := by
    have e : ‖(u : A) - 1‖ = ‖exp (I • ((-I) • seriesLog ℂ (u : A))) - 1‖ := by
      rw [← hlog, hexp]
    rw [e]
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    set t := ‖(-I) • seriesLog ℂ (u : A)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have h := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; linarith)
    have h' := (le_abs_self _).trans h
    nlinarith
  rw [Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint hn, smul_smul, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul]
