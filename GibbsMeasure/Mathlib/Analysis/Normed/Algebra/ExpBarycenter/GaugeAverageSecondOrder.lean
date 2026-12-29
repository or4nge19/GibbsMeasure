/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.GaugeAverage

/-!
# The logarithmic gauge average to second order

The steps of the second-order estimate of the one-step gauge average
`h′ = exp (-∑ᵢ wᵢ log (e^{u} e^{tᵢ} e^{-(u + vᵢ)})) e^{u} exp (∑ᵢ wᵢ tᵢ)`
(`NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le` is the first-order form), in a
complete normed algebra over `ℂ`. Write `G(x) = log (e^{u} e^{-(u + x)})`.

* `NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_add_le`: `‖G(x) + x‖ ≤ C ‖u‖ ‖x‖`;
* `norm_sum_smul_apply_sub_apply_sum_le`: an average commutes with a map up to its second-order
  remainder (applied to `G` with `NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_sub_le_sq`).

Host: `NormedSpace.exp` (Mathlib) and `NormedSpace.localLog`
(`GibbsMeasure/Mathlib/Analysis/Normed/Algebra/ExpBarycenter.lean`); searched as for
`GaugeAverage.lean`.
-/

@[expose] public section

open Metric

/-- **A weighted average commutes with a map up to its second-order remainder**: if
`‖g x - L x‖ ≤ C ω ^ 2` for `‖x‖ ≤ ω`, `L` continuous linear, then for weights `wᵢ ≥ 0` of sum `1`
and `‖vᵢ‖ ≤ ω`, `‖∑ wᵢ g vᵢ - g (∑ wᵢ vᵢ)‖ ≤ 2 C ω ^ 2`. -/
theorem norm_sum_smul_apply_sub_apply_sum_le {ι E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (L : E →L[ℝ] F)
    {C ω : ℝ} (hg : ∀ x, ‖x‖ ≤ ω → ‖g x - L x‖ ≤ C * ω ^ 2) (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {v : ι → E} (hv : ∀ i ∈ s, ‖v i‖ ≤ ω) :
    ‖∑ i ∈ s, w i • g (v i) - g (∑ i ∈ s, w i • v i)‖ ≤ 2 * C * ω ^ 2 := by
  have hVn : ‖∑ i ∈ s, w i • v i‖ ≤ ω := norm_sum_smul_le hw hw1 hv
  have hLV : L (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i • L (v i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L (w i) (v i)
  have heq : ∑ i ∈ s, w i • g (v i) - g (∑ i ∈ s, w i • v i) =
      ∑ i ∈ s, w i • (g (v i) - L (v i)) -
        (g (∑ i ∈ s, w i • v i) - L (∑ i ∈ s, w i • v i)) := by
    rw [hLV]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have h1 : ‖∑ i ∈ s, w i • (g (v i) - L (v i))‖ ≤ C * ω ^ 2 :=
    norm_sum_smul_le hw hw1 fun i hi ↦ hg (v i) (hv i hi)
  have h2 := hg _ hVn
  rw [heq]
  calc _ ≤ ‖∑ i ∈ s, w i • (g (v i) - L (v i))‖ +
        ‖g (∑ i ∈ s, w i • v i) - L (∑ i ∈ s, w i • v i)‖ := norm_sub_le _ _
    _ ≤ 2 * C * ω ^ 2 := by linarith

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

variable (A) in
/-- **The local logarithm of `e^{u} e^{-(u + x)}`**: there are `ρ > 0` and `C ≥ 0` such that for
`‖u‖, ‖x‖ ≤ ρ`, `exp (log (e^{u} e^{-(u + x)})) = e^{u} e^{-(u + x)}` and
`‖log (e^{u} e^{-(u + x)}) + x‖ ≤ C ‖u‖ ‖x‖`. -/
theorem exists_norm_localLog_exp_mul_exp_neg_add_add_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ u x : A, ‖u‖ ≤ ρ → ‖x‖ ≤ ρ →
      exp (localLog ℂ A (exp u * exp (-(u + x)))) = exp u * exp (-(u + x)) ∧
      ‖localLog ℂ A (exp u * exp (-(u + x))) + x‖ ≤ C * ‖u‖ * ‖x‖ := by
  obtain ⟨ρB, hρB, CB, hCB, _ρ₁, -, -, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  refine ⟨ρB / 2, by positivity, CB, hCB, fun u x hu hx ↦ ?_⟩
  have huB : ‖u‖ ≤ ρB := by linarith
  have hux : ‖-(u + x)‖ ≤ ρB := by
    rw [norm_neg]
    linarith [norm_add_le u x]
  have hnu : ‖-u‖ ≤ ρB := by rw [norm_neg]; exact huB
  obtain ⟨-, hexp, -, hlip⟩ := hB u (-(u + x)) huB hux
  refine ⟨hexp, ?_⟩
  have h := hlip u (-u) huB hnu
  rw [exp_mul_exp_neg u, (localLog_spec ℂ A).2.1] at h
  have hux' : -(u + x) - -u = -x := by abel
  calc _ = ‖(localLog ℂ A (exp u * exp (-(u + x))) - u - -(u + x)) - (0 - u - -u)‖ := by
        congr 1; abel
    _ ≤ CB * (‖-(u + x)‖ * ‖u - u‖ + ‖u‖ * ‖-(u + x) - -u‖) := h
    _ = CB * ‖u‖ * ‖x‖ := by
        rw [sub_self, norm_zero, mul_zero, zero_add, hux', norm_neg]; ring

variable (A) in
/-- **One relative gauge variable, split to second order**: there are `ρ > 0` and `C ≥ 0` such
that for `‖u‖ ≤ ρ`, `‖t‖ ≤ σ ≤ ρ` and `‖x‖ ≤ ω ≤ ρ`, `‖log (e^{u} e^{-(u + x)})‖ ≤ 2 ω` and
`‖log (e^{u} e^{t} e^{-(u + x)}) - e^{u} t e^{-u} - log (e^{u} e^{-(u + x)})‖ ≤ C σ ω`. -/
theorem exists_norm_localLog_exp_mul_exp_mul_exp_neg_add_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ (u t x : A) (σ ω : ℝ), ‖u‖ ≤ ρ → ‖t‖ ≤ σ → σ ≤ ρ → ‖x‖ ≤ ω → ω ≤ ρ →
      ‖localLog ℂ A (exp u * exp (-(u + x)))‖ ≤ 2 * ω ∧
      ‖localLog ℂ A (exp u * exp t * exp (-(u + x))) - exp u * t * exp (-u) -
          localLog ℂ A (exp u * exp (-(u + x)))‖ ≤ C * σ * ω := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρB, hρB, CB, hCB, _ρ₁, -, -, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  obtain ⟨ρG, hρG, CG, hCG, hG⟩ := exists_norm_localLog_exp_mul_exp_neg_add_add_le A
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ y : A, ‖y‖ ≤ 1 / 2 → ‖exp y‖ ≤ K :=
    ⟨‖(1 : A)‖ + 1, by linarith [norm_nonneg (1 : A)], fun y hy ↦ norm_exp_le_norm_one_add_one hy⟩
  obtain ⟨ρ, hρ0, hρ1, hρG', hρB', hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ρ ≤ ρG ∧
      (K ^ 2 + 2) * ρ ≤ ρB ∧ CG * ρ ≤ 1 := by
    have hK2 : 0 < K ^ 2 + 2 := by positivity
    have hD : 0 < CG + 1 := by positivity
    have h0 : 0 ≤ min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 2)) (1 / (CG + 1))) :=
      le_min (le_min (by norm_num) hρG.le) (le_min (div_pos hρB hK2).le (div_pos one_pos hD).le)
    have h1 : min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 2)) (1 / (CG + 1))) * (CG + 1) ≤ 1 := by
      rw [← le_div_iff₀ hD]
      exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 2)) (1 / (CG + 1))),
      lt_min (lt_min (by norm_num) hρG) (lt_min (div_pos hρB hK2) (div_pos one_pos hD)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ?_, by linarith⟩
    rw [mul_comm (K ^ 2 + 2), ← le_div_iff₀ hK2]
    exact (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρ, hρ0, 2 * CB * K ^ 2, by positivity, fun u t x σ ω hu ht hσ hx hω ↦ ?_⟩
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans ht
  have hK2ρ : 0 ≤ K ^ 2 * ρ := by positivity
  have hexpneg : exp (-u) * exp u = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl u)), neg_add_cancel, exp_zero]
  obtain ⟨hGe, hGx⟩ := hG u x (hu.trans hρG') ((hx.trans hω).trans hρG')
  have hGn : ‖localLog ℂ A (exp u * exp (-(u + x)))‖ ≤ 2 * ω := by
    have hCu : CG * ‖u‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu hCG
      linarith
    have h1 : CG * ‖u‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hCu
    calc ‖localLog ℂ A (exp u * exp (-(u + x)))‖
        = ‖(localLog ℂ A (exp u * exp (-(u + x))) + x) - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖localLog ℂ A (exp u * exp (-(u + x))) + x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 2 * ω := by linarith
  refine ⟨hGn, ?_⟩
  have hEu : ‖exp u‖ ≤ K := hK u (hu.trans hρ1)
  have hEnu : ‖exp (-u)‖ ≤ K := hK (-u) (by rw [norm_neg]; exact hu.trans hρ1)
  have hPn : ‖exp u * t * exp (-u)‖ ≤ K ^ 2 * σ :=
    calc ‖exp u * t * exp (-u)‖ ≤ ‖exp u‖ * ‖t‖ * ‖exp (-u)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * σ * K := by gcongr
      _ = K ^ 2 * σ := by ring
  have hKσ : K ^ 2 * σ ≤ K ^ 2 * ρ := mul_le_mul_of_nonneg_left hσ (by positivity)
  have hPB : ‖exp u * t * exp (-u)‖ ≤ ρB := by linarith
  have hGB : ‖localLog ℂ A (exp u * exp (-(u + x)))‖ ≤ ρB := by linarith
  have hprod : exp u * exp t * exp (-(u + x)) =
      exp (exp u * t * exp (-u)) * exp (localLog ℂ A (exp u * exp (-(u + x)))) := by
    rw [hGe, exp_exp_mul_mul_exp_neg]
    calc exp u * exp t * exp (-(u + x))
        = exp u * exp t * (exp (-u) * exp u) * exp (-(u + x)) := by rw [hexpneg, mul_one]
      _ = exp u * exp t * exp (-u) * (exp u * exp (-(u + x))) := by simp only [mul_assoc]
  rw [hprod]
  calc _ ≤ CB * ‖exp u * t * exp (-u)‖ * ‖localLog ℂ A (exp u * exp (-(u + x)))‖ :=
        (hB _ _ hPB hGB).2.2.1
    _ ≤ CB * (K ^ 2 * σ) * (2 * ω) := by gcongr
    _ = 2 * CB * K ^ 2 * σ * ω := by ring

variable (A) in
/-- **The outer step of the gauge average**: there are `ρ > 0` and `C ≥ 0` such that for
`‖Λ‖, ‖P‖ ≤ ρ`, `exp (log (e^{-Λ} e^{P})) = e^{-Λ} e^{P}` and
`‖log (e^{-Λ} e^{P}) + Λ - P‖ ≤ C ‖P‖ ‖P - Λ‖`. -/
theorem exists_norm_localLog_exp_neg_mul_exp_add_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ Λ P : A, ‖Λ‖ ≤ ρ → ‖P‖ ≤ ρ →
      exp (localLog ℂ A (exp (-Λ) * exp P)) = exp (-Λ) * exp P ∧
      ‖localLog ℂ A (exp (-Λ) * exp P) + Λ - P‖ ≤ C * ‖P‖ * ‖P - Λ‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρB, hρB, CB, hCB, _ρ₁, -, -, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  refine ⟨ρB, hρB, CB, hCB, fun Λ P hΛ hP ↦ ?_⟩
  have hnΛ : ‖-Λ‖ ≤ ρB := by rw [norm_neg]; exact hΛ
  have hnP : ‖-P‖ ≤ ρB := by rw [norm_neg]; exact hP
  obtain ⟨-, hexp, -, hlip⟩ := hB (-Λ) P hnΛ hP
  refine ⟨hexp, ?_⟩
  have h := hlip (-P) P hnP hP
  have hneg : exp (-P) * exp P = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl P)), neg_add_cancel, exp_zero]
  rw [hneg, (localLog_spec ℂ A).2.1] at h
  have hPΛ : -Λ - -P = P - Λ := by abel
  calc ‖localLog ℂ A (exp (-Λ) * exp P) + Λ - P‖
      = ‖(localLog ℂ A (exp (-Λ) * exp P) - -Λ - P) - (0 - -P - P)‖ := by congr 1; abel
    _ ≤ CB * (‖P‖ * ‖-Λ - -P‖ + ‖-P‖ * ‖P - P‖) := h
    _ = CB * ‖P‖ * ‖P - Λ‖ := by rw [sub_self, norm_zero, mul_zero, add_zero, hPΛ]; ring

/-- **The gauge average as a product**: if `exp P = e^{u} e^{T} e^{-u}`, `exp Y = e^{-Λ} exp P`,
`exp G = e^{u} e^{-(u + V)}` and `exp Z = exp Y exp G`, then
`e^{-Λ} e^{u} e^{T} = exp Z e^{u + V}`. -/
theorem exp_neg_mul_exp_mul_exp_eq_exp_mul_exp_add {u T V Λ P Y G Z : A}
    (hP : exp P = exp u * exp T * exp (-u)) (hY : exp Y = exp (-Λ) * exp P)
    (hG : exp G = exp u * exp (-(u + V))) (hZ : exp Z = exp Y * exp G) :
    exp (-Λ) * exp u * exp T = exp Z * exp (u + V) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h₁ : exp (-u) * exp u = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl u)), neg_add_cancel, exp_zero]
  have h₂ : exp (-(u + V)) * exp (u + V) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl (u + V))), neg_add_cancel,
      exp_zero]
  rw [hZ, hG, hY, hP]
  calc exp (-Λ) * exp u * exp T
      = exp (-Λ) * exp u * exp T * (exp (-u) * exp u) * (exp (-(u + V)) * exp (u + V)) := by
        rw [h₁, h₂, mul_one, mul_one]
    _ = exp (-Λ) * (exp u * exp T * exp (-u)) * (exp u * exp (-(u + V))) * exp (u + V) := by
        simp only [mul_assoc]

variable (A) in
/-- **The logarithmic gauge average, with a remainder quadratic in the data.** There are `r > 0`,
`C ≥ 0` and `ρ₁ > 0`, depending on `A` only, such that in the setting of
`exists_norm_localLog_relativeGaugeAverage_sub_le` the element `h′` satisfies
`‖log h′ - u - ∑ wᵢ vᵢ‖ ≤ C (σ + ω) ω`: the size of `u` does not enter the remainder. -/
theorem exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic :
    ∃ r > 0, ∃ C ≥ 0, ∃ ρ₁ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
    ∀ (u : A) (t v : ι → A) (σ ω : ℝ), ‖u‖ ≤ r → σ ≤ r → ω ≤ r →
      (∀ i ∈ s, ‖t i‖ ≤ σ) → (∀ i ∈ s, ‖v i‖ ≤ ω) →
      ∀ h' : A, h' = exp (-∑ i ∈ s, w i • localLog ℂ A (exp u * exp (t i) * exp (-(u + v i)))) *
          exp u * exp (∑ i ∈ s, w i • t i) →
        ‖h' - 1‖ < ρ₁ ∧ exp (localLog ℂ A h') = h' ∧
          ‖localLog ℂ A h' - u - ∑ i ∈ s, w i • v i‖ ≤ C * (σ + ω) * ω := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, han, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  obtain ⟨ρ1, hρ1, _C1, -, hG1⟩ := exists_norm_localLog_exp_mul_exp_neg_add_add_le A
  obtain ⟨ρT, hρT, KT, hKT, hTay⟩ := exists_norm_localLog_exp_mul_exp_neg_add_sub_le_sq A
  obtain ⟨ρ3, hρ3, C3, hC3, hO⟩ := exists_norm_localLog_exp_mul_exp_mul_exp_neg_add_sub_sub_le A
  obtain ⟨ρ4, hρ4, C4, hC4, hYs⟩ := exists_norm_localLog_exp_neg_mul_exp_add_sub_le A
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : A, ‖x‖ ≤ 1 / 2 → ‖exp x‖ ≤ K :=
    ⟨‖(1 : A)‖ + 1, by linarith [norm_nonneg (1 : A)], fun x hx ↦ norm_exp_le_norm_one_add_one hx⟩
  have hK3 : 0 < K ^ 2 + 3 := by positivity
  have hD : 0 < 2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) + 1 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min (min (1 / 2) ρ1) (min ρT ρ3))
      (min (ρ4 / (K ^ 2 + 3)) (min (ρB / 4)
        (1 / (2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) + 1)))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (lt_min (lt_min (by norm_num) hρ1) (lt_min hρT hρ3))
      (lt_min (div_pos hρ4 hK3) (lt_min (by positivity) (div_pos one_pos hD)))
  have hmh : m ≤ 1 / 2 := by
    rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm1 : m ≤ ρ1 := by
    rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmT : m ≤ ρT := by
    rw [hm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ≤ ρ3 := by
    rw [hm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm4 : (K ^ 2 + 3) * m ≤ ρ4 := by
    rw [mul_comm (K ^ 2 + 3) m, ← le_div_iff₀ hK3, hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmB : 4 * m ≤ ρB := by
    have h : m ≤ ρB / 4 := by
      rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hmC : 2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * m ≤ 1 := by
    have h : m * (2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) + 1) ≤ 1 := by
      rw [← le_div_iff₀ hD, hm]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨m, hm0, 2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB), by positivity, ρ₁, hρ₁, han, ?_⟩
  intro ι s w hw hw1 u t v σ ω hu hσ hω ht hv h' hh'
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (ht i₀ hi₀)
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hv i₀ hi₀)
  -- the averages
  obtain ⟨T, hTs⟩ : ∃ T : A, T = ∑ i ∈ s, w i • t i := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : A, V = ∑ i ∈ s, w i • v i := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : A,
      Λ = ∑ i ∈ s, w i • localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) := ⟨_, rfl⟩
  rw [← hTs, ← hΛ] at hh'
  rw [← hV]
  have hTn : ‖T‖ ≤ σ := by rw [hTs]; exact norm_sum_smul_le hw hw1 ht
  have hVn : ‖V‖ ≤ ω := by rw [hV]; exact norm_sum_smul_le hw hw1 hv
  obtain ⟨Pb, hPb⟩ : ∃ Pb : A, Pb = exp u * T * exp (-u) := ⟨_, rfl⟩
  have hEu : ‖exp u‖ ≤ K := hK u (hu.trans hmh)
  have hEnu : ‖exp (-u)‖ ≤ K := hK (-u) (by rw [norm_neg]; exact hu.trans hmh)
  have hPbn : ‖Pb‖ ≤ K ^ 2 * σ := by
    rw [hPb]
    calc ‖exp u * T * exp (-u)‖ ≤ ‖exp u‖ * ‖T‖ * ‖exp (-u)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * σ * K := by gcongr
      _ = K ^ 2 * σ := by ring
  have hKσ : K ^ 2 * σ ≤ K ^ 2 * m := mul_le_mul_of_nonneg_left hσ (by positivity)
  have hPbsum : Pb = ∑ i ∈ s, w i • (exp u * t i * exp (-u)) := by
    rw [hPb, hTs]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hPe : exp Pb = exp u * exp T * exp (-u) := by
    rw [hPb]
    exact exp_exp_mul_mul_exp_neg u T
  obtain ⟨GV, hGV⟩ : ∃ GV : A, GV = localLog ℂ A (exp u * exp (-(u + V))) := ⟨_, rfl⟩
  have hGVn : ‖GV‖ ≤ 2 * ω := by
    rw [hGV]
    exact (hO u 0 V 0 ω (hu.trans hm3) norm_zero.le hρ3.le hVn (hω.trans hm3)).1
  have hGVe : exp GV = exp u * exp (-(u + V)) := by
    rw [hGV]
    exact (hG1 u V (hu.trans hm1) (hVn.trans (hω.trans hm1))).1
  -- `E = Λ - Pb - GV`: the one-term remainders and the Jensen gap of `G`
  obtain ⟨E, hE⟩ : ∃ E : A, E = Λ - Pb - GV := ⟨_, rfl⟩
  have hEeq : E = ∑ i ∈ s, w i • (localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) -
        exp u * t i * exp (-u) - localLog ℂ A (exp u * exp (-(u + v i)))) +
      (∑ i ∈ s, w i • localLog ℂ A (exp u * exp (-(u + v i))) - GV) := by
    rw [hE, hΛ, hPbsum]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  obtain ⟨Lu, hLu⟩ := hTay u (hu.trans hmT)
  have hEn : ‖E‖ ≤ C3 * σ * ω + 2 * KT * ω ^ 2 := by
    have hS1 : ‖∑ i ∈ s, w i • (localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) -
        exp u * t i * exp (-u) - localLog ℂ A (exp u * exp (-(u + v i))))‖ ≤ C3 * σ * ω :=
      norm_sum_smul_le hw hw1 fun i hi ↦
        (hO u (t i) (v i) σ ω (hu.trans hm3) (ht i hi) (hσ.trans hm3) (hv i hi)
          (hω.trans hm3)).2
    have hS2 : ‖∑ i ∈ s, w i • localLog ℂ A (exp u * exp (-(u + v i))) - GV‖ ≤
        2 * KT * ω ^ 2 := by
      rw [hGV, hV]
      exact norm_sum_smul_apply_sub_apply_sum_le (Lu.restrictScalars ℝ)
        (g := fun x ↦ localLog ℂ A (exp u * exp (-(u + x))))
        (fun x hx ↦ (hLu x (hx.trans (hω.trans hmT))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hKT)) s hw hw1 hv
    rw [hEeq]
    exact (norm_add_le _ _).trans (add_le_add hS1 hS2)
  have hq : C3 * σ + 2 * KT * ω ≤ 1 := by
    have h1 : C3 * σ ≤ C3 * m := mul_le_mul_of_nonneg_left hσ hC3
    have h2 : KT * ω ≤ KT * m := mul_le_mul_of_nonneg_left hω hKT
    have h3 : 0 ≤ C4 * K ^ 2 * m := by positivity
    have h4 : 0 ≤ CB * m := by positivity
    linarith
  have hEω : ‖E‖ ≤ ω := by
    have h := mul_le_of_le_one_left hω0 hq
    linarith
  have hΛeq : Λ = Pb + GV + E := by rw [hE]; abel
  have hΛn : ‖Λ‖ ≤ ρ4 := by
    rw [hΛeq]
    have h1 := norm_add_le (Pb + GV) E
    have h2 := norm_add_le Pb GV
    linarith
  have hPbn4 : ‖Pb‖ ≤ ρ4 := by linarith
  -- the outer step: `exp (-Λ) exp Pb = exp Y`, `Y = (Y + Λ - Pb) - GV - E`
  obtain ⟨hYexp, hDn⟩ := hYs Λ Pb hΛn hPbn4
  obtain ⟨Y, hY⟩ : ∃ Y : A, Y = localLog ℂ A (exp (-Λ) * exp Pb) := ⟨_, rfl⟩
  rw [← hY] at hYexp hDn
  have hD3 : ‖Y + Λ - Pb‖ ≤ 3 * C4 * K ^ 2 * σ * ω := by
    have hPΛ : Pb - Λ = -(GV + E) := by rw [hΛeq]; abel
    have hGE : ‖GV + E‖ ≤ 3 * ω := by have := norm_add_le GV E; linarith
    calc ‖Y + Λ - Pb‖ ≤ C4 * ‖Pb‖ * ‖Pb - Λ‖ := hDn
      _ = C4 * ‖Pb‖ * ‖GV + E‖ := by rw [hPΛ, norm_neg]
      _ ≤ C4 * (K ^ 2 * σ) * (3 * ω) := by gcongr
      _ = 3 * C4 * K ^ 2 * σ * ω := by ring
  have hYn : ‖Y‖ ≤ 4 * ω := by
    have hYeq : Y = (Y + Λ - Pb) - GV - E := by rw [hΛeq]; abel
    have h1 : ‖(Y + Λ - Pb) - GV - E‖ ≤ ‖Y + Λ - Pb‖ + ‖GV‖ + ‖E‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h2 : 3 * C4 * K ^ 2 * σ ≤ 1 := by
      have h3 : C4 * K ^ 2 * σ ≤ C4 * K ^ 2 * m := mul_le_mul_of_nonneg_left hσ (by positivity)
      have h4 : 0 ≤ C3 * m := by positivity
      have h5 : 0 ≤ KT * m := by positivity
      have h6 : 0 ≤ CB * m := by positivity
      linarith
    have h7 : 3 * C4 * K ^ 2 * σ * ω ≤ ω := mul_le_of_le_one_left hω0 h2
    rw [hYeq]
    linarith
  -- `exp Y exp GV = exp Z`
  have hYB : ‖Y‖ ≤ ρB := by linarith
  have hGVB : ‖GV‖ ≤ ρB := by linarith
  obtain ⟨-, hZexp, hZn, -⟩ := hB Y GV hYB hGVB
  obtain ⟨Z, hZ⟩ : ∃ Z : A, Z = localLog ℂ A (exp Y * exp GV) := ⟨_, rfl⟩
  rw [← hZ] at hZexp hZn
  have hZb : ‖Z‖ ≤ (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * (σ + ω) * ω := by
    have hZeq : Z = (Z - Y - GV) + (Y + Λ - Pb) - E := by rw [hΛeq]; abel
    have h1 : ‖(Z - Y - GV) + (Y + Λ - Pb) - E‖ ≤ ‖Z - Y - GV‖ + ‖Y + Λ - Pb‖ + ‖E‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : CB * ‖Y‖ * ‖GV‖ ≤ CB * (4 * ω) * (2 * ω) := by gcongr
    have e1 : 0 ≤ C3 * ω * ω := by positivity
    have e2 : 0 ≤ KT * σ * ω := by positivity
    have e3 : 0 ≤ C4 * K ^ 2 * ω * ω := by positivity
    have e4 : 0 ≤ CB * σ * ω := by positivity
    rw [hZeq]
    linarith
  have hZω : ‖Z‖ ≤ ω := by
    have h1 : (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * (σ + ω) ≤ 1 := by
      have h2 : (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * (σ + ω) ≤
          (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * (2 * m) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3 := mul_le_of_le_one_left hω0 h1
    linarith
  have hZB : ‖Z‖ ≤ ρB := by linarith
  have huV : ‖u + V‖ ≤ ρB := by linarith [norm_add_le u V]
  have hh'Z : h' = exp Z * exp (u + V) :=
    hh'.trans (exp_neg_mul_exp_mul_exp_eq_exp_mul_exp_add hPe hYexp hGVe hZexp)
  -- the last step: `log (exp Z exp (u + V)) = Z + u + V + O(‖Z‖ ‖u + V‖)`
  obtain ⟨h1, h2, hfin, -⟩ := hB Z (u + V) hZB huV
  rw [hh'Z]
  refine ⟨h1, h2, ?_⟩
  have hCuV : CB * ‖u + V‖ ≤ 1 := by
    have h3 : CB * ‖u + V‖ ≤ CB * (2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_add_le u V]) hCB
    have h4 : 0 ≤ C3 * m := by positivity
    have h5 : 0 ≤ KT * m := by positivity
    have h6 : 0 ≤ C4 * K ^ 2 * m := by positivity
    linarith
  have h7 : CB * ‖Z‖ * ‖u + V‖ ≤ ‖Z‖ := by
    calc CB * ‖Z‖ * ‖u + V‖ = ‖Z‖ * (CB * ‖u + V‖) := by ring
      _ ≤ ‖Z‖ * 1 := mul_le_mul_of_nonneg_left hCuV (norm_nonneg _)
      _ = ‖Z‖ := mul_one _
  have hfinal : localLog ℂ A (exp Z * exp (u + V)) - u - V =
      (localLog ℂ A (exp Z * exp (u + V)) - Z - (u + V)) + Z := by abel
  rw [hfinal]
  calc ‖(localLog ℂ A (exp Z * exp (u + V)) - Z - (u + V)) + Z‖
      ≤ ‖localLog ℂ A (exp Z * exp (u + V)) - Z - (u + V)‖ + ‖Z‖ := norm_add_le _ _
    _ ≤ 2 * (C3 + 2 * KT + 3 * C4 * K ^ 2 + 8 * CB) * (σ + ω) * ω := by linarith

end NormedSpace

/-- info:
'norm_sum_smul_apply_sub_apply_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sum_smul_apply_sub_apply_sum_le

/-- info:
'NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_add_le

/-- info:
'NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_add_sub_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_add_sub_sub_le

/-- info:
'NormedSpace.exists_norm_localLog_exp_neg_mul_exp_add_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_exp_neg_mul_exp_add_sub_le

/-- info:
'NormedSpace.exp_neg_mul_exp_mul_exp_eq_exp_mul_exp_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_neg_mul_exp_mul_exp_eq_exp_mul_exp_add

/-- info:
'NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic
