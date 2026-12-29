/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.GaugeAverageSecondOrder
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLocalInverse
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie

/-!
# The logarithmic gauge average at a centre of norm up to `1/4`

The one-step gauge average `h′ = exp (-∑ᵢ wᵢ log (e^{u} e^{tᵢ} e^{-(u + vᵢ)})) e^{u} exp (∑ᵢ wᵢ tᵢ)`
of `NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic`, for a centre `u` of
norm up to `1/4` instead of a small one, in a complete normed algebra over `ℂ` with `‖1‖ = 1`.

* `NormedSpace.exists_localLog_exp_neg_mul_exp_add_taylor`: `D(v) = log (e^{-u} e^{u + v})` to
  second order in `v`, uniformly for `‖u‖ ≤ 1/4`;
* `NormedSpace.exists_exp_eq_exp_mul_exp_of_norm_sub_le`: `e^{u} exp Λ = exp u'` with `u'` near
  `u + V` when `Λ` is near `D(V)` (by the local inverse
  `NormedSpace.exists_exp_eq_of_norm_sub_exp_le`);
* `NormedSpace.exp_neg_sum_smul_localLog_mul_exp_mul_exp_eq`: conjugating the average through
  the centre.
* `NormedSpace.exists_norm_exp_mul_exp_mul_exp_neg_add_sub_one_le`: the relative variables
  `e^{u} e^{t} e^{-(u + v)}` stay within `K (‖t‖ + ‖v‖)` of `1`.

Host: `NormedSpace.exp` (Mathlib) and `NormedSpace.localLog`
(`GibbsMeasure/Mathlib/Analysis/Normed/Algebra/ExpBarycenter.lean`); searched as for
`GaugeAverage.lean`.
-/

@[expose] public section

open Metric Asymptotics Topology

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

variable (A) in
/-- **The local logarithm of `e^{-u} e^{u + v}` to second order in `v`, uniformly for
`‖u‖ ≤ 1/4`**: there are `ρ > 0`, `K ≥ 0` and `C ≥ 0` such that for `‖u‖ ≤ 1/4` some continuous
`ℂ`-linear map `L` has, for `‖v‖ ≤ ρ`, `exp (log (e^{-u} e^{u + v})) = e^{-u} e^{u + v}`,
`‖log (e^{-u} e^{u + v})‖ ≤ K ‖v‖` and `‖log (e^{-u} e^{u + v}) - L v‖ ≤ C ‖v‖ ^ 2`. -/
theorem exists_localLog_exp_neg_mul_exp_add_taylor : ∃ ρ > 0, ∃ K ≥ 0, ∃ C ≥ 0,
    ∀ u : A, ‖u‖ ≤ 1 / 4 → ∃ L : A →L[ℂ] A, ∀ v : A, ‖v‖ ≤ ρ →
      exp (localLog ℂ A (exp (-u) * exp (u + v))) = exp (-u) * exp (u + v) ∧
      ‖localLog ℂ A (exp (-u) * exp (u + v))‖ ≤ K * ‖v‖ ∧
      ‖localLog ℂ A (exp (-u) * exp (u + v)) - L v‖ ≤ C * ‖v‖ ^ 2 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρ₁, hρ₁, han, hlog⟩ := exists_ball_localLog A
  obtain ⟨ρ, hρ0, hρ8, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 12 * ρ ≤ ρ₁ :=
    ⟨min (1 / 8) (ρ₁ / 12), lt_min (by norm_num) (by positivity), min_le_left _ _,
      by linarith [min_le_right (1 / 8) (ρ₁ / 12)]⟩
  have he3 : Real.exp (1 / 4) * Real.exp (1 / 2) ≤ 3 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (1 / 4 + 1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  refine ⟨ρ, hρ0, 1 / ρ, by positivity, 1 / (2 * ρ ^ 2), by positivity, fun u hu ↦ ?_⟩
  have hnu : exp (-u) * exp u = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl u)), neg_add_cancel, exp_zero]
  have hEnu : ‖exp (-u)‖ ≤ Real.exp (1 / 4) :=
    (norm_exp_le_exp_norm' _).trans (Real.exp_le_exp.2 (by rw [norm_neg]; exact hu))
  have hball : ∀ v : A, ‖v‖ < 2 * ρ → ‖exp (-u) * exp (u + v) - 1‖ ≤ ρ₁ / 2 := fun v hv ↦ by
    have h₁ : exp (-u) * exp (u + v) - 1 = exp (-u) * (exp (u + v) - exp u) := by
      rw [mul_sub, hnu]
    have h₂ := norm_exp_sub_exp_le u (u + v)
    have h₃ : max ‖u‖ ‖u + v‖ ≤ 1 / 2 :=
      max_le (by linarith) (by linarith [norm_add_le u v])
    have h₄ : Real.exp (max ‖u‖ ‖u + v‖) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h₃
    rw [add_sub_cancel_left] at h₂
    rw [h₁]
    calc ‖exp (-u) * (exp (u + v) - exp u)‖ ≤ ‖exp (-u)‖ * ‖exp (u + v) - exp u‖ :=
          norm_mul_le _ _
      _ ≤ Real.exp (1 / 4) * (Real.exp (1 / 2) * ‖v‖) :=
          mul_le_mul hEnu (h₂.trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (1 / 4) * Real.exp (1 / 2) * ‖v‖ := by ring
      _ ≤ 3 * (2 * ρ) := mul_le_mul he3 hv.le (norm_nonneg _) (by norm_num)
      _ ≤ ρ₁ / 2 := by linarith
  obtain ⟨g, hg⟩ : ∃ g : A → A, g = fun v ↦ localLog ℂ A (exp (-u) * exp (u + v)) := ⟨_, rfl⟩
  have hdg : DifferentiableOn ℂ g (ball 0 (2 * ρ)) := fun v hv ↦ by
    have hv' : ‖v‖ < 2 * ρ := mem_ball_zero_iff.1 hv
    have h1 : DifferentiableAt ℂ (fun v : A ↦ u + v) v :=
      (differentiableAt_const u).add differentiableAt_id
    have h2 : DifferentiableAt ℂ (fun v : A ↦ exp (-u) * exp (u + v)) v :=
      (differentiableAt_const (exp (-u))).mul
        ((exp_analytic (𝕂 := ℂ) (u + v)).differentiableAt.comp v h1)
    have h3 : exp (-u) * exp (u + v) ∈ ball (1 : A) ρ₁ := by
      rw [mem_ball, dist_eq_norm]
      linarith [hball v hv']
    rw [hg]
    exact ((han _ h3).differentiableAt.comp v h2).differentiableWithinAt
  have hg0 : g 0 = 0 := by
    rw [hg]
    simp only [add_zero]
    rw [hnu]
    exact (localLog_spec ℂ A).2.1
  have hgle : ∀ v ∈ ball (0 : A) (2 * ρ), ‖g v‖ ≤ 1 := fun v hv ↦ by
    have h1 := hball v (mem_ball_zero_iff.1 hv)
    have h2 := (hlog (exp (-u) * exp (u + v)) (by linarith)).2
    rw [hg]
    calc ‖localLog ℂ A (exp (-u) * exp (u + v))‖
        ≤ 2 / ρ₁ * ‖exp (-u) * exp (u + v) - 1‖ := h2
      _ ≤ 2 / ρ₁ * (ρ₁ / 2) := by gcongr
      _ = 1 := by rw [div_mul_div_comm, mul_comm (2 : ℝ) ρ₁, div_self (by positivity)]
  have hgd : HasFDerivAt g (fderiv ℂ g 0) 0 :=
    (hdg.differentiableAt (ball_mem_nhds 0 (by positivity))).hasFDerivAt
  have hL : ‖fderiv ℂ g 0‖ ≤ 1 / (2 * ρ) :=
    Complex.norm_fderiv_le_div_of_mapsTo_ball hdg
      (fun v hv ↦ by
        rw [mem_closedBall, dist_eq_norm, hg0, sub_zero]
        exact hgle v hv)
      (by positivity)
  refine ⟨fderiv ℂ g 0, fun v hv ↦ ?_⟩
  have hv2 : ‖v‖ < 2 * ρ := by linarith
  have hf0 : g 0 - fderiv ℂ g 0 0 = 0 := by rw [hg0, map_zero, sub_zero]
  have hfd : DifferentiableOn ℂ (fun w ↦ g w - fderiv ℂ g 0 w) (ball 0 (2 * ρ)) :=
    hdg.sub (fderiv ℂ g 0).differentiableOn
  have hfmaps : Set.MapsTo (fun w ↦ g w - fderiv ℂ g 0 w) (ball 0 (2 * ρ))
      (closedBall (g 0 - fderiv ℂ g 0 0) 2) := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm, hf0, sub_zero]
    have h1 := hgle w hw
    have h2 : ‖fderiv ℂ g 0 w‖ ≤ 1 / (2 * ρ) * ‖w‖ :=
      ((fderiv ℂ g 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have h3 : 1 / (2 * ρ) * ‖w‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact (mem_ball_zero_iff.1 hw).le
    calc ‖g w - fderiv ℂ g 0 w‖ ≤ ‖g w‖ + ‖fderiv ℂ g 0 w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hn : (fun w ↦ (g w - fderiv ℂ g 0 w) - (g 0 - fderiv ℂ g 0 0)) =o[𝓝 0]
      fun w ↦ ‖w - 0‖ ^ 1 := by
    have h := hasFDerivAt_iff_isLittleO_nhds_zero.1 hgd
    simp only [zero_add, hg0, sub_zero] at h
    simp only [hf0, sub_zero, pow_one]
    exact h.norm_right
  have key := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hfd hfmaps hn
    (mem_ball_zero_iff.2 hv2)
  beta_reduce at key
  rw [dist_eq_norm, hf0, sub_zero, dist_zero_right] at key
  have e : g v = localLog ℂ A (exp (-u) * exp (u + v)) := by rw [hg]
  rw [e] at key
  have hq : ‖localLog ℂ A (exp (-u) * exp (u + v)) - fderiv ℂ g 0 v‖ ≤
      1 / (2 * ρ ^ 2) * ‖v‖ ^ 2 :=
    calc _ ≤ 2 * (‖v‖ / (2 * ρ)) ^ (1 + 1) := key
      _ = 1 / (2 * ρ ^ 2) * ‖v‖ ^ 2 := by ring
  have hLv : ‖fderiv ℂ g 0 v‖ ≤ 1 / (2 * ρ) * ‖v‖ :=
    ((fderiv ℂ g 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hvsq : 1 / (2 * ρ ^ 2) * ‖v‖ ^ 2 ≤ 1 / (2 * ρ) * ‖v‖ := by
    have h1 : ‖v‖ * ρ⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hρ0]
      exact hv
    calc 1 / (2 * ρ ^ 2) * ‖v‖ ^ 2 = 1 / (2 * ρ) * ‖v‖ * (‖v‖ * ρ⁻¹) := by ring
      _ ≤ 1 / (2 * ρ) * ‖v‖ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (2 * ρ) * ‖v‖ := mul_one _
  refine ⟨(hlog _ (by linarith [hball v hv2])).1, ?_, hq⟩
  calc ‖localLog ℂ A (exp (-u) * exp (u + v))‖
      ≤ ‖fderiv ℂ g 0 v‖ + ‖localLog ℂ A (exp (-u) * exp (u + v)) - fderiv ℂ g 0 v‖ := by
        have h := norm_add_le (fderiv ℂ g 0 v)
          (localLog ℂ A (exp (-u) * exp (u + v)) - fderiv ℂ g 0 v)
        rwa [add_sub_cancel] at h
    _ ≤ 1 / (2 * ρ) * ‖v‖ + 1 / (2 * ρ) * ‖v‖ := add_le_add hLv (hq.trans hvsq)
    _ = 1 / ρ * ‖v‖ := by ring

/-- **A logarithm of `e^{u} exp Λ` near `u + V`**: if `exp D = e^{-u} e^{u + V}` with
`‖u‖, ‖V‖, ‖D‖ ≤ 1/4` and `‖Λ - D‖ ≤ 1/4000`, then `e^{u} exp Λ = exp u'` for some `u'` with
`‖u' - u - V‖ ≤ 15 ‖Λ - D‖`. -/
theorem exists_exp_eq_exp_mul_exp_of_norm_sub_le {u V D Λ : A} (hu : ‖u‖ ≤ 1 / 4)
    (hV : ‖V‖ ≤ 1 / 4) (hD : ‖D‖ ≤ 1 / 4) (hΛ : ‖Λ - D‖ ≤ 1 / 4000)
    (hexpD : exp D = exp (-u) * exp (u + V)) :
    ∃ u', exp u' = exp u * exp Λ ∧ ‖u' - u - V‖ ≤ 15 * ‖Λ - D‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have he3 : Real.exp (1 / 4) * Real.exp (1 / 2) ≤ 3 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (1 / 4 + 1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hD' : exp u * exp D = exp (u + V) := by
    rw [hexpD, ← mul_assoc, exp_mul_exp_neg u, one_mul]
  have hEu : ‖exp u‖ ≤ Real.exp (1 / 4) :=
    (norm_exp_le_exp_norm' u).trans (Real.exp_le_exp.2 hu)
  have hΛn : ‖Λ‖ ≤ 1 / 2 := by
    have h := norm_le_norm_add_norm_sub' Λ D
    linarith
  have hlip := norm_exp_sub_exp_le D Λ
  have hmax : Real.exp (max ‖D‖ ‖Λ‖) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.2 (max_le (by linarith) hΛn)
  have hdiff : ‖exp u * exp Λ - exp (u + V)‖ ≤ 3 * ‖Λ - D‖ := by
    rw [← hD', ← mul_sub]
    calc ‖exp u * (exp Λ - exp D)‖ ≤ ‖exp u‖ * ‖exp Λ - exp D‖ := norm_mul_le _ _
      _ ≤ Real.exp (1 / 4) * (Real.exp (1 / 2) * ‖Λ - D‖) :=
          mul_le_mul hEu (hlip.trans (mul_le_mul_of_nonneg_right hmax (norm_nonneg _)))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (1 / 4) * Real.exp (1 / 2) * ‖Λ - D‖ := by ring
      _ ≤ 3 * ‖Λ - D‖ := mul_le_mul_of_nonneg_right he3 (norm_nonneg _)
  have huV : ‖u + V‖ ≤ 1 / 2 := by linarith [norm_add_le u V]
  obtain ⟨u', hu', hn⟩ :=
    exists_exp_eq_of_norm_sub_exp_le (y := exp u * exp Λ) huV (by linarith)
  refine ⟨u', hu', ?_⟩
  calc ‖u' - u - V‖ = ‖u' - (u + V)‖ := by rw [sub_sub]
    _ ≤ 5 * ‖exp u * exp Λ - exp (u + V)‖ := hn
    _ ≤ 5 * (3 * ‖Λ - D‖) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = 15 * ‖Λ - D‖ := by ring

omit [NormOneClass A] in
/-- If `exp D = e^{-u} e^{u + v}`, then `e^{-D} e^{-u} = e^{-(u + v)}`. -/
theorem exp_neg_mul_exp_neg_eq_exp_neg_add {u v D : A} (hD : exp D = exp (-u) * exp (u + v)) :
    exp (-D) * exp (-u) = exp (-(u + v)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hDD : exp (-D) * exp D = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl D)), neg_add_cancel, exp_zero]
  calc exp (-D) * exp (-u) = exp (-D) * exp (-u) * (exp (u + v) * exp (-(u + v))) := by
        rw [exp_mul_exp_neg, mul_one]
    _ = exp (-D) * (exp (-u) * exp (u + v)) * exp (-(u + v)) := by simp only [mul_assoc]
    _ = exp (-D) * exp D * exp (-(u + v)) := by rw [hD]
    _ = exp (-(u + v)) := by rw [hDD, one_mul]

omit [NormOneClass A] in
/-- **Conjugating a logarithmic average through the centre**: if `log Xᵢ = e^{u} (log Yᵢ) e^{-u}`
for every `i ∈ s`, then `exp (-∑ wᵢ log Xᵢ) e^{u} exp T = e^{u} (exp (-∑ wᵢ log Yᵢ) exp T)`. -/
theorem exp_neg_sum_smul_localLog_mul_exp_mul_exp_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (u T : A) (X Y : ι → A)
    (hXY : ∀ i ∈ s, localLog ℂ A (X i) = exp u * localLog ℂ A (Y i) * exp (-u)) :
    exp (-∑ i ∈ s, w i • localLog ℂ A (X i)) * exp u * exp T =
      exp u * (exp (-∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp T) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hnu : exp (-u) * exp u = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl u)), neg_add_cancel, exp_zero]
  have hsum : ∑ i ∈ s, w i • localLog ℂ A (X i) =
      exp u * (∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp (-u) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hXY i hi, mul_smul_comm, smul_mul_assoc]
  have hneg : -(exp u * (∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp (-u)) =
      exp u * (-∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp (-u) := by
    rw [mul_neg, neg_mul]
  rw [hsum, hneg, exp_exp_mul_mul_exp_neg]
  calc exp u * exp (-∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp (-u) * exp u * exp T
      = exp u * exp (-∑ i ∈ s, w i • localLog ℂ A (Y i)) * (exp (-u) * exp u) * exp T := by
        simp only [mul_assoc]
    _ = exp u * (exp (-∑ i ∈ s, w i • localLog ℂ A (Y i)) * exp T) := by
        rw [hnu, mul_one, mul_assoc]

variable (A) in
/-- **A relative gauge variable at a centre of norm up to `1/4` is near `1`**: there are `ρ > 0`
and `K ≥ 0` such that `‖e^{u} e^{t} e^{-(u + v)} - 1‖ ≤ K (‖t‖ + ‖v‖)` for `‖u‖ ≤ 1/4` and
`‖t‖, ‖v‖ ≤ ρ`. -/
theorem exists_norm_exp_mul_exp_mul_exp_neg_add_sub_one_le : ∃ ρ > 0, ∃ K ≥ 0,
    ∀ u t v : A, ‖u‖ ≤ 1 / 4 → ‖t‖ ≤ ρ → ‖v‖ ≤ ρ →
      ‖exp u * exp t * exp (-(u + v)) - 1‖ ≤ K * (‖t‖ + ‖v‖) := by
  obtain ⟨ρD, hρD, KD, hKD, CD, -, HD⟩ := exists_localLog_exp_neg_mul_exp_add_taylor A
  have hKD1 : 0 < 1 + KD := by linarith
  have h4K : 0 < 4 * (1 + KD) := mul_pos (by norm_num) hKD1
  refine ⟨min ρD (1 / (4 * (1 + KD))), lt_min hρD (div_pos one_pos h4K), 8 * (1 + KD),
    mul_nonneg (by norm_num) hKD1.le, fun u t v hu ht hv ↦ ?_⟩
  have h4m := (le_div_iff₀ h4K).1 (ht.trans (min_le_right _ _))
  have hvm : ‖v‖ ≤ min ρD (1 / (4 * (1 + KD))) := hv
  have h4m' := (le_div_iff₀ h4K).1 (hvm.trans (min_le_right _ _))
  obtain ⟨L, hL⟩ := HD u hu
  obtain ⟨hexpD, hDn, -⟩ := hL v (hv.trans (min_le_left _ _))
  obtain ⟨D, hD⟩ : ∃ D : A, D = localLog ℂ A (exp (-u) * exp (u + v)) := ⟨_, rfl⟩
  rw [← hD] at hexpD hDn
  have hX : exp u * exp t * exp (-(u + v)) - 1 = exp u * (exp t * exp (-D) - 1) * exp (-u) := by
    rw [← exp_neg_mul_exp_neg_eq_exp_neg_add hexpD, mul_sub, mul_one, sub_mul, exp_mul_exp_neg]
    simp only [mul_assoc]
  have hs : ‖t‖ + ‖D‖ ≤ 1 := by
    nlinarith [mul_nonneg hKD (norm_nonneg v), mul_nonneg hKD (norm_nonneg t)]
  have hY : ‖exp t * exp (-D) - 1‖ ≤ 2 * (‖t‖ + KD * ‖v‖) := by
    have h1 := norm_exp_mul_exp_sub_one_le t (-D)
    rw [norm_neg] at h1
    have h0 : (0 : ℝ) ≤ ‖t‖ + ‖D‖ := by positivity
    have h2 := Real.abs_exp_sub_one_le (x := ‖t‖ + ‖D‖) (by rw [abs_of_nonneg h0]; exact hs)
    rw [abs_of_nonneg h0] at h2
    linarith [le_abs_self (Real.exp (‖t‖ + ‖D‖) - 1)]
  have hEu : ‖exp u‖ ≤ 2 := norm_exp_le_two (by linarith)
  have hEnu : ‖exp (-u)‖ ≤ 2 := norm_exp_le_two (by rw [norm_neg]; linarith)
  rw [hX]
  calc ‖exp u * (exp t * exp (-D) - 1) * exp (-u)‖
      ≤ ‖exp u‖ * ‖exp t * exp (-D) - 1‖ * ‖exp (-u)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * (2 * (‖t‖ + KD * ‖v‖)) * 2 :=
        mul_le_mul (mul_le_mul hEu hY (norm_nonneg _) zero_le_two) hEnu (norm_nonneg _)
          (mul_nonneg zero_le_two (mul_nonneg zero_le_two
            (add_nonneg (norm_nonneg _) (mul_nonneg hKD (norm_nonneg _)))))
    _ ≤ 8 * (1 + KD) * (‖t‖ + ‖v‖) := by
        nlinarith [mul_nonneg hKD (norm_nonneg t), norm_nonneg v]

end NormedSpace

/-! ### Axiom guards -/

/-- info:
'NormedSpace.exists_localLog_exp_neg_mul_exp_add_taylor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_localLog_exp_neg_mul_exp_add_taylor

/-- info:
'NormedSpace.exists_exp_eq_exp_mul_exp_of_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_exp_eq_exp_mul_exp_of_norm_sub_le

/-- info:
'NormedSpace.exp_neg_mul_exp_neg_eq_exp_neg_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_neg_mul_exp_neg_eq_exp_neg_add

/-- info:
'NormedSpace.exp_neg_sum_smul_localLog_mul_exp_mul_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_neg_sum_smul_localLog_mul_exp_mul_exp_eq

/-- info:
'NormedSpace.exists_norm_exp_mul_exp_mul_exp_neg_add_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_exp_mul_exp_mul_exp_neg_add_sub_one_le
