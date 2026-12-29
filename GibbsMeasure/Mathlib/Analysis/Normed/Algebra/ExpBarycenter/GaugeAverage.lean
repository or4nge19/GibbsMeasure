/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogGauge
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Complex.Schwarz

/-!
# The logarithmic average of relative gauge variables

Let `A` be a complete normed algebra over `ℂ`, `e^{u}` the value of a gauge function at a centre,
`e^{u + vᵢ}` its values at the ends of finitely many paths, transported to the centre, and
`e^{tᵢ}` the relative path variables. The one-step gauge average replaces `e^{u}` by
`h′ = exp (-∑ᵢ wᵢ log (e^{u} e^{tᵢ} e^{-(u + vᵢ)})) e^{u} exp (∑ᵢ wᵢ tᵢ)`, for weights `wᵢ ≥ 0`
of sum `1`. At `v = 0` it returns `e^{u}` (the conjugated relative variables cancel); in general
`log h′ = u + ∑ᵢ wᵢ vᵢ` up to a remainder that vanishes with `v`.

## Main results

* `NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le`:
  `‖log h′ - u - ∑ᵢ wᵢ vᵢ‖ ≤ C (‖u‖ + σ) ω` for `‖tᵢ‖ ≤ σ`, `‖vᵢ‖ ≤ ω`, `‖u‖`, `σ`, `ω` small.

Host: `NormedSpace.exp` (Mathlib) and the analytic local logarithm `NormedSpace.localLog`
(`GibbsMeasure/Mathlib/Analysis/Normed/Algebra/ExpBarycenter.lean`). Searched by mechanism: pinned
Mathlib (no Baker–Campbell–Hausdorff estimate), the QuantumlibCore `bch` branches (formal series).
-/

@[expose] public section

open Metric Asymptotics Topology

namespace NormedSpace

section Real

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `‖exp x‖ ≤ ‖1‖ + 1` for `‖x‖ ≤ 1 / 2`. -/
theorem norm_exp_le_norm_one_add_one {x : A} (hx : ‖x‖ ≤ 1 / 2) : ‖exp x‖ ≤ ‖(1 : A)‖ + 1 := by
  have h₁ : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
    simpa only [exp_zero, mul_one, norm_zero, add_zero] using norm_exp_mul_exp_sub_one_le x 0
  have h₂ : |Real.exp ‖x‖ - 1| ≤ 2 * |‖x‖| :=
    Real.abs_exp_sub_one_le (by rw [abs_norm]; linarith)
  rw [abs_norm] at h₂
  calc ‖exp x‖ = ‖(exp x - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp x - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ ‖(1 : A)‖ + 1 := by linarith [le_abs_self (Real.exp ‖x‖ - 1)]

end Real

section Complex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Conjugation by `exp u`: `exp (exp u * t * exp (-u)) = exp u * exp t * exp (-u)`. -/
theorem exp_exp_mul_mul_exp_neg (u t : A) :
    exp (exp u * t * exp (-u)) = exp u * exp t * exp (-u) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h : exp (-u) * exp u = 1 := by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl u)), neg_add_cancel, exp_zero]
  exact exp_units_conj ⟨exp u, exp (-u), exp_mul_exp_neg u, h⟩ t

variable (A) in
/-- **The logarithmic gauge average, to first order.** There are `r > 0`, `C ≥ 0` and `ρ₁ > 0`,
depending on `A` only, such that for weights `wᵢ ≥ 0` of sum `1`, `‖u‖ ≤ r`, `‖tᵢ‖ ≤ σ ≤ r` and
`‖vᵢ‖ ≤ ω ≤ r`, the element `h′ = exp (-∑ wᵢ log (e^{u} e^{tᵢ} e^{-(u + vᵢ)})) e^{u} exp (∑ wᵢ tᵢ)`
lies within `ρ₁` of `1`, where `log` is analytic and inverse to `exp`, and
`‖log h′ - u - ∑ wᵢ vᵢ‖ ≤ C (‖u‖ + σ) ω`. -/
theorem exists_norm_localLog_relativeGaugeAverage_sub_le : ∃ r > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
    ∀ (u : A) (t v : ι → A) (σ ω : ℝ), ‖u‖ ≤ r → σ ≤ r → ω ≤ r →
      (∀ i ∈ s, ‖t i‖ ≤ σ) → (∀ i ∈ s, ‖v i‖ ≤ ω) →
      ∀ h' : A, h' = exp (-∑ i ∈ s, w i • localLog ℂ A (exp u * exp (t i) * exp (-(u + v i)))) *
          exp u * exp (∑ i ∈ s, w i • t i) →
        ‖h' - 1‖ < ρ₁ ∧ exp (localLog ℂ A h') = h' ∧
          ‖localLog ℂ A h' - u - ∑ i ∈ s, w i • v i‖ ≤ C * (‖u‖ + σ) * ω := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, han, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  obtain ⟨ρG, hρG, CG, hCG, _ρG₁, -, -, hG⟩ := exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le A
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : A, ‖x‖ ≤ 1 / 2 → ‖exp x‖ ≤ K :=
    ⟨‖(1 : A)‖ + 1, by linarith [norm_nonneg (1 : A)], fun x hx ↦ norm_exp_le_norm_one_add_one hx⟩
  obtain ⟨r, hr0, hr1, hrG, hrB, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ ρG ∧
      (K ^ 2 + 3) * r ≤ ρB ∧ 2 * (CG + 2 * CB * K ^ 2) * r ≤ 1 := by
    have hK3 : 0 < K ^ 2 + 3 := by positivity
    have hD : 0 < 2 * (CG + 2 * CB * K ^ 2) + 1 := by positivity
    have h0 : 0 ≤ min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 3))
        (1 / (2 * (CG + 2 * CB * K ^ 2) + 1))) :=
      le_min (le_min (by norm_num) hρG.le) (le_min (div_pos hρB hK3).le (div_pos one_pos hD).le)
    have h1 : min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 3))
        (1 / (2 * (CG + 2 * CB * K ^ 2) + 1))) * (2 * (CG + 2 * CB * K ^ 2) + 1) ≤ 1 := by
      rw [← le_div_iff₀ hD]
      exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min (min (1 / 2) ρG) (min (ρB / (K ^ 2 + 3)) (1 / (2 * (CG + 2 * CB * K ^ 2) + 1))),
      lt_min (lt_min (by norm_num) hρG) (lt_min (div_pos hρB hK3) (div_pos one_pos hD)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ?_, by linarith⟩
    rw [mul_comm (K ^ 2 + 3), ← le_div_iff₀ hK3]
    exact (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨r, hr0, CG + 2 * CB * K ^ 2 + 3 * CB, by positivity, ρ₁, hρ₁, han, ?_⟩
  intro ι s w hw hw1 u t v σ ω hu hσ hω ht hv h' hh'
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (ht i₀ hi₀)
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hv i₀ hi₀)
  have hK2r : 0 ≤ K ^ 2 * r := by positivity
  have hrB' : r ≤ ρB := by linarith
  have hlogexp : ∀ x : A, ‖x‖ ≤ ρB → localLog ℂ A (exp x) = x := fun x hx ↦ by
    have h := (hB x 0 hx (by rw [norm_zero]; exact hρB.le)).2.2.1
    rw [exp_zero, mul_one, norm_zero, mul_zero, sub_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hexpneg : ∀ x : A, exp (-x) * exp x = 1 := fun x ↦ by
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl x)), neg_add_cancel, exp_zero]
  have hEu : ‖exp u‖ ≤ K := hK u (hu.trans hr1)
  have hEnu : ‖exp (-u)‖ ≤ K := hK (-u) (by rw [norm_neg]; exact hu.trans hr1)
  have hP : ∀ x : A, ‖x‖ ≤ σ → ‖exp u * x * exp (-u)‖ ≤ K ^ 2 * σ := fun x hx ↦
    calc ‖exp u * x * exp (-u)‖ ≤ ‖exp u‖ * ‖x‖ * ‖exp (-u)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K * σ * K := by gcongr
      _ = K ^ 2 * σ := by ring
  have hKσ : K ^ 2 * σ ≤ K ^ 2 * r := mul_le_mul_of_nonneg_left hσ (by positivity)
  -- one term: `log (e^{u} e^{tᵢ} e^{-(u + vᵢ)}) = e^{u} tᵢ e^{-u} - vᵢ + Rᵢ`
  have hR : ∀ i ∈ s, ‖localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) -
      exp u * t i * exp (-u) + v i‖ ≤ CG * (‖u‖ + σ) * ω := fun i hi ↦ by
    have huG : ‖u‖ ≤ ρG := hu.trans hrG
    have hti := ht i hi
    have hvi := hv i hi
    have h := (hG (t i) u (v i) (hti.trans (hσ.trans hrG)) huG
      (hvi.trans (hω.trans hrG))).2.2.2 u 0 huG (by rw [norm_zero]; exact hρG.le)
    have hPi : localLog ℂ A (exp u * exp (t i) * exp (-u)) = exp u * t i * exp (-u) := by
      rw [← exp_exp_mul_mul_exp_neg]
      exact hlogexp _ ((hP _ hti).trans (hKσ.trans (by linarith)))
    simp only [add_zero, hPi, sub_self, norm_zero, mul_zero, sub_zero] at h
    calc _ = ‖localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) - t i + v i -
          (exp u * t i * exp (-u) - t i)‖ := by congr 1; abel
      _ ≤ CG * ((‖t i‖ + ‖u‖) * ‖v i‖) := h
      _ ≤ CG * ((σ + ‖u‖) * ω) := by gcongr
      _ = CG * (‖u‖ + σ) * ω := by ring
  -- the averages
  obtain ⟨T, hT⟩ : ∃ T : A, T = ∑ i ∈ s, w i • t i := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : A, V = ∑ i ∈ s, w i • v i := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : A,
      Λ = ∑ i ∈ s, w i • localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) := ⟨_, rfl⟩
  rw [← hT, ← hΛ] at hh'
  rw [← hV]
  have hTn : ‖T‖ ≤ σ := by rw [hT]; exact norm_sum_smul_le hw hw1 ht
  have hVn : ‖V‖ ≤ ω := by rw [hV]; exact norm_sum_smul_le hw hw1 hv
  obtain ⟨Pb, hPb⟩ : ∃ Pb : A, Pb = exp u * T * exp (-u) := ⟨_, rfl⟩
  have hPbn : ‖Pb‖ ≤ K ^ 2 * σ := by rw [hPb]; exact hP T hTn
  have hPbsum : Pb = ∑ i ∈ s, w i • (exp u * t i * exp (-u)) := by
    rw [hPb, hT]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  obtain ⟨E, hE⟩ : ∃ E : A, E = Λ - Pb + V := ⟨_, rfl⟩
  have hEn : ‖E‖ ≤ CG * (‖u‖ + σ) * ω := by
    have hEsum : E = ∑ i ∈ s, w i • (localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) -
        exp u * t i * exp (-u) + v i) := by
      rw [hE, hΛ, hPbsum, hV]
      simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hEsum]
    exact norm_sum_smul_le hw hw1 hR
  have hCGr : CG * (‖u‖ + σ) ≤ 1 := by
    have h1 : CG * (‖u‖ + σ) ≤ CG * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hCG
    have h2 : 0 ≤ CB * K ^ 2 * r := by positivity
    linarith
  have hEω : ‖E‖ ≤ ω := hEn.trans (mul_le_of_le_one_left hω0 hCGr)
  have hΛeq : Λ = Pb - V + E := by rw [hE]; abel
  have hPbB : ‖Pb‖ ≤ ρB := by linarith
  have hΛn : ‖-Λ‖ ≤ ρB := by
    rw [norm_neg, hΛeq]
    have h1 := norm_add_le (Pb - V) E
    have h2 := norm_sub_le Pb V
    linarith
  -- `exp (-Λ) exp Pb = exp Y` with `Y = V - E + D`, `D` the defect against `(-Pb, Pb)`
  have hnPb : ‖-Pb‖ ≤ ρB := by rw [norm_neg]; exact hPbB
  obtain ⟨-, hYexp, -, hYlip⟩ := hB (-Λ) Pb hΛn hPbB
  have hD := hYlip (-Pb) Pb hnPb hPbB
  obtain ⟨Y, hY⟩ : ∃ Y : A, Y = localLog ℂ A (exp (-Λ) * exp Pb) := ⟨_, rfl⟩
  rw [← hY] at hYexp hD
  rw [hexpneg Pb, (localLog_spec ℂ A).2.1] at hD
  have hVE : Pb - Λ = V - E := by rw [hΛeq]; abel
  have hDn : ‖Y + Λ - Pb‖ ≤ 2 * CB * K ^ 2 * σ * ω := by
    have hVEn : ‖V - E‖ ≤ 2 * ω := by have := norm_sub_le V E; linarith
    calc ‖Y + Λ - Pb‖ = ‖(Y - -Λ - Pb) - (0 - -Pb - Pb)‖ := by congr 1; abel
      _ ≤ CB * (‖Pb‖ * ‖-Λ - -Pb‖ + ‖-Pb‖ * ‖Pb - Pb‖) := hD
      _ = CB * ‖Pb‖ * ‖V - E‖ := by
        rw [sub_self, norm_zero, mul_zero, add_zero, neg_sub_neg, hVE]; ring
      _ ≤ CB * (K ^ 2 * σ) * (2 * ω) := by gcongr
      _ = 2 * CB * K ^ 2 * σ * ω := by ring
  have hCBσ : 2 * CB * K ^ 2 * σ ≤ 1 := by
    have h1 : 0 ≤ CG * r := by positivity
    have h2 : CB * K ^ 2 * σ ≤ CB * K ^ 2 * r := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have hYn : ‖Y‖ ≤ 3 * ω := by
    have hYeq : Y = (Y + Λ - Pb) + V - E := by rw [hΛeq]; abel
    have h1 : ‖(Y + Λ - Pb) + V - E‖ ≤ ‖Y + Λ - Pb‖ + ‖V‖ + ‖E‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h2 : 2 * CB * K ^ 2 * σ * ω ≤ ω := mul_le_of_le_one_left hω0 hCBσ
    rw [hYeq]
    linarith
  -- `h′ = exp Y exp u`, and the defect of `(Y, u)` against `(0, u)`
  have hconj : exp u * exp T = exp Pb * exp u := by
    rw [hPb, exp_exp_mul_mul_exp_neg, mul_assoc, hexpneg, mul_one]
  have hh'Y : h' = exp Y * exp u := by
    rw [hh', mul_assoc, hconj, ← mul_assoc, hYexp]
  have huB : ‖u‖ ≤ ρB := hu.trans hrB'
  have hYB : ‖Y‖ ≤ ρB := by linarith
  obtain ⟨h1, h2, -, hlip⟩ := hB Y u hYB huB
  have hfin := hlip 0 u (by rw [norm_zero]; exact hρB.le) huB
  have hlog0 : localLog ℂ A (exp 0 * exp u) = u := by
    rw [exp_zero, one_mul]; exact hlogexp u huB
  have hfin' : ‖localLog ℂ A (exp Y * exp u) - Y - u‖ ≤ CB * ‖u‖ * ‖Y‖ := by
    calc _ = ‖(localLog ℂ A (exp Y * exp u) - Y - u) -
          (localLog ℂ A (exp 0 * exp u) - 0 - u)‖ := by rw [hlog0]; congr 1; abel
      _ ≤ CB * (‖u‖ * ‖Y - 0‖ + ‖(0 : A)‖ * ‖u - u‖) := hfin
      _ = CB * ‖u‖ * ‖Y‖ := by rw [sub_zero, sub_self, norm_zero, zero_mul, add_zero]; ring
  rw [hh'Y]
  refine ⟨h1, h2, ?_⟩
  have hfinal : localLog ℂ A (exp Y * exp u) - u - V =
      (localLog ℂ A (exp Y * exp u) - Y - u) + (Y + Λ - Pb) - E := by rw [hE]; abel
  have h3 : CB * ‖u‖ * ‖Y‖ ≤ CB * ‖u‖ * (3 * ω) := mul_le_mul_of_nonneg_left hYn (by positivity)
  have e1 : 0 ≤ CB * K ^ 2 * ‖u‖ * ω := by positivity
  have e2 : 0 ≤ CB * σ * ω := by positivity
  rw [hfinal]
  calc ‖(localLog ℂ A (exp Y * exp u) - Y - u) + (Y + Λ - Pb) - E‖
      ≤ ‖localLog ℂ A (exp Y * exp u) - Y - u‖ + ‖Y + Λ - Pb‖ + ‖E‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (CG + 2 * CB * K ^ 2 + 3 * CB) * (‖u‖ + σ) * ω := by linarith

variable (A) in
/-- **The local logarithm of `e^{u} e^{-(u + v)}` to second order in `v`, uniformly in `u`**:
there are `ρ > 0` and `C ≥ 0` such that for `‖u‖ ≤ ρ` some continuous `ℂ`-linear map `L` has
`‖log (e^{u} e^{-(u + v)}) - L v‖ ≤ C ‖v‖ ^ 2` for `‖v‖ ≤ ρ` (Schwarz's lemma to second order, on
a ball where the map is bounded independently of `u`). -/
theorem exists_norm_localLog_exp_mul_exp_neg_add_sub_le_sq : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ u : A, ‖u‖ ≤ ρ → ∃ L : A →L[ℂ] A, ∀ v : A, ‖v‖ ≤ ρ →
      ‖localLog ℂ A (exp u * exp (-(u + v))) - L v‖ ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨ρ₁, hρ₁, han, hlog⟩ := exists_ball_localLog A
  obtain ⟨ρ, hρ0, hρ8, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 16 * ρ ≤ ρ₁ :=
    ⟨min (1 / 8) (ρ₁ / 16), lt_min (by norm_num) (by positivity), min_le_left _ _,
      by linarith [min_le_right (1 / 8) (ρ₁ / 16)]⟩
  refine ⟨ρ, hρ0, 1 / (2 * ρ ^ 2), by positivity, fun u hu ↦ ?_⟩
  have hball : ∀ v : A, ‖v‖ < 2 * ρ → ‖exp u * exp (-(u + v)) - 1‖ ≤ ρ₁ / 2 := fun v hv ↦ by
    have h₁ := norm_exp_mul_exp_sub_one_le u (-(u + v))
    have h₂ : ‖u‖ + ‖-(u + v)‖ ≤ 4 * ρ := by
      rw [norm_neg]
      linarith [norm_add_le u v]
    have h₃ : |Real.exp (4 * ρ) - 1| ≤ 2 * |4 * ρ| :=
      Real.abs_exp_sub_one_le (by rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * ρ)]; linarith)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * ρ)] at h₃
    have h₄ := Real.exp_le_exp.2 h₂
    linarith [le_abs_self (Real.exp (4 * ρ) - 1)]
  obtain ⟨g, hg⟩ : ∃ g : A → A, g = fun v ↦ localLog ℂ A (exp u * exp (-(u + v))) := ⟨_, rfl⟩
  have hdg : DifferentiableOn ℂ g (ball 0 (2 * ρ)) := fun v hv ↦ by
    have hv' : ‖v‖ < 2 * ρ := mem_ball_zero_iff.1 hv
    have h1 : DifferentiableAt ℂ (fun v : A ↦ -(u + v)) v :=
      ((differentiableAt_const u).add differentiableAt_id).neg
    have h2 : DifferentiableAt ℂ (fun v : A ↦ exp u * exp (-(u + v))) v :=
      (differentiableAt_const (exp u)).mul
        ((exp_analytic (𝕂 := ℂ) (-(u + v))).differentiableAt.comp v h1)
    have h3 : exp u * exp (-(u + v)) ∈ ball (1 : A) ρ₁ := by
      rw [mem_ball, dist_eq_norm]
      linarith [hball v hv']
    rw [hg]
    exact ((han _ h3).differentiableAt.comp v h2).differentiableWithinAt
  have hg0 : g 0 = 0 := by
    rw [hg]
    simp only [add_zero]
    rw [exp_mul_exp_neg]
    exact (localLog_spec ℂ A).2.1
  have hgle : ∀ v ∈ ball (0 : A) (2 * ρ), ‖g v‖ ≤ 1 := fun v hv ↦ by
    have h1 := hball v (mem_ball_zero_iff.1 hv)
    have h2 := (hlog (exp u * exp (-(u + v))) (by linarith)).2
    rw [hg]
    calc ‖localLog ℂ A (exp u * exp (-(u + v)))‖
        ≤ 2 / ρ₁ * ‖exp u * exp (-(u + v)) - 1‖ := h2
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
    (mem_ball_zero_iff.2 (by linarith : ‖v‖ < 2 * ρ))
  beta_reduce at key
  rw [dist_eq_norm, hf0, sub_zero, dist_zero_right] at key
  have e : g v = localLog ℂ A (exp u * exp (-(u + v))) := by rw [hg]
  rw [e] at key
  calc _ ≤ 2 * (‖v‖ / (2 * ρ)) ^ (1 + 1) := key
    _ = 1 / (2 * ρ ^ 2) * ‖v‖ ^ 2 := by ring

end Complex

end NormedSpace

/-- info:
'NormedSpace.norm_exp_le_norm_one_add_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.norm_exp_le_norm_one_add_one

/-- info:
'NormedSpace.exp_exp_mul_mul_exp_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_exp_mul_mul_exp_neg

/-- info:
'NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_relativeGaugeAverage_sub_le

/-- info:
'NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_sub_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_norm_localLog_exp_mul_exp_neg_add_sub_le_sq
