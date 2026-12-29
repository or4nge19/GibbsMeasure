/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPairTower
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAnalytic

/-!
# An analytic branch for the pair gauge average

The estimate is quadratic in the relative log and block oscillation. The parameter
can range over any subset of a complex normed space. The identification with the
unitary pair average is pointwise, so no unitary extension off the real slice is needed.
-/

@[expose] public section

open Finset Complex Metric NormedSpace

namespace LatticeGauge

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Analytic logarithm of the pair average with prescribed centre exponent and
transported endpoint exponents. The centre contributes no linear error. -/
theorem exists_analyticOnNhd_log_stepPairGaugeAverage (A : Type*) [CStarAlgebra A] :
    ∃ r > 0, ∃ C ≥ 0, ∀ {L M : ℕ} [NeZero L]
      {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (z : ι → ZMod M)
      (D : Set E) (u : E → A) (a : E → (ι → ℤ) → List (ι × Bool) → A) (σ ω : ℝ),
    let c := torusBlockCenter L M z
    let P := fun γ ↦ pathHolonomy (Pi.single · 1) V₀ c γ
    σ ≤ r → ω ≤ r →
    (∀ n ∈ blockOffsets L, ∀ γ ∈ F n, ∃ t : A,
      ((pathHolonomy (Pi.single · 1) V c γ * (P γ)⁻¹ : unitary A) : A) = exp t ∧ ‖t‖ ≤ σ) →
    AnalyticOnNhd ℂ u D → (∀ x ∈ D, ‖u x‖ ≤ r) →
    (∀ n ∈ blockOffsets L, ∀ γ ∈ F n, AnalyticOnNhd ℂ (fun x ↦ a x n γ) D ∧
      ∀ x ∈ D, ‖a x n γ - u x‖ ≤ ω) →
    ∃ f : E → A, AnalyticOnNhd ℂ f D ∧ ∀ x ∈ D,
      ‖f x - contourAverage F L (a x)‖ ≤ C * (σ + ω) * ω ∧
      ∀ h : (ι → ZMod (L * M)) → unitary A, (h c : A) = exp (u x) →
        (∀ n ∈ blockOffsets L, ∀ γ ∈ F n, unitaryConj (P γ)
          (h (pathEnd (Pi.single · 1) c γ) : A) = exp (a x n γ)) →
        exp (f x) = (stepPairGaugeAverage F L M V₀ V h z : A) := by
  obtain ⟨r, hr, C, hC, ρ, hρ, ha, H⟩ :=
    exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic A
  obtain ⟨b, hb, hlog⟩ := eventually_nhds_iff_ball.mp (eventually_localLog_coe_unitary A)
  obtain ⟨d, hd, he⟩ := eventually_nhds_iff_ball.mp (localLog_spec ℂ A).2.2.2.1
  let G := fun p : A × A × A ↦ exp p.1 * exp p.2.1 * exp (-p.2.2)
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨s, hs, hG⟩ := eventually_nhds_iff_ball.mp
    ((hc.continuousAt (x := 0)).eventually (ball_mem_nhds (G 0) (lt_min hb hρ)))
  let R := min r (min (s / 3) (d / 2))
  have hr' : R ≤ r := min_le_left _ _
  have hs' : R ≤ s / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : R ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, by unfold R; positivity, C, hC, ?_⟩
  intro L M _ F hF V₀ V z D u a σ ω c P hσ hω ht hu hU hv
  choose! t ht using ht
  let Y x n γ := exp (u x) * exp (t n γ) * exp (-a x n γ)
  let Y' x := exp (-contourAverage F L (fun n γ ↦ localLog ℂ A (Y x n γ))) *
    exp (u x) * exp (contourAverage F L t)
  have small (p q w : A) (hp : ‖p‖ < s) (hq : ‖q‖ < s) (hw : ‖w‖ < s) :
      ‖exp p * exp q * exp (-w) - 1‖ < min b ρ := by
    have hh := hG (p, q, w) (mem_ball_zero_iff.mpr (by
      simp only [Prod.norm_def, max_lt_iff]; exact ⟨hp, hq, hw⟩))
    simpa [G, mem_ball, dist_eq_norm] using hh
  have hY (x) (hx : x ∈ D) (n) (hn : n ∈ blockOffsets L) (γ) (hγ : γ ∈ F n) :
      ‖Y x n γ - 1‖ < min b ρ :=
    small _ _ _ (by linarith [hU x hx]) (by linarith [(ht n hn γ hγ).2])
      (by linarith [(hv n hn γ hγ).2 x hx, hU x hx, norm_le_norm_sub_add (a x n γ) (u x)])
  have hY' (x) (hx : x ∈ D) : ‖Y' x - 1‖ < ρ ∧ exp (localLog ℂ A (Y' x)) = Y' x ∧
      ‖localLog ℂ A (Y' x) - contourAverage F L (a x)‖ ≤ C * (σ + ω) * ω := by
    let v := fun n γ ↦ a x n γ - u x
    have h := H ((blockOffsets L).sigma F)
      (fun p ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹)
      (fun _ _ ↦ by positivity) (sum_contourWeight_eq_one hF L)
      (u x) (fun p ↦ t p.1 p.2) (fun p ↦ v p.1 p.2) σ ω
      ((hU x hx).trans hr') (hσ.trans hr') (hω.trans hr')
      (fun p hp ↦ (ht _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2).2)
      (fun p hp ↦ (hv _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2).2 x hx)
      (Y' x) (by
        unfold Y' Y
        rw [contourAverage_eq_sum_sigma, contourAverage_eq_sum_sigma]
        simp only [v, add_sub_cancel])
    rw [← contourAverage_eq_sum_sigma F L v] at h
    have heq : contourAverage F L v = contourAverage F L (a x) - u x := by
      unfold v
      rw [contourAverage_sub (a x) (fun _ _ ↦ u x), contourAverage_const hF]
    rw [heq, sub_sub_sub_cancel_right] at h
    exact h
  refine ⟨fun x ↦ localLog ℂ A (Y' x), fun x hx ↦ ?_, fun x hx ↦
    ⟨(hY' x hx).2.2, fun h h₀ h₁ ↦ ?_⟩⟩
  · apply (ha _ (mem_ball.mpr (by rw [dist_eq_norm]; exact (hY' x hx).1))).comp
    have hy : AnalyticAt ℂ (fun y ↦ contourAverage F L
        (fun n γ ↦ localLog ℂ A (Y y n γ))) x := by
      refine analyticAt_contourAverage fun n hn γ hγ ↦ ?_
      have hy : Y x n γ ∈ ball (1 : A) ρ := by
        rw [mem_ball, dist_eq_norm]
        exact (hY x hx n hn γ hγ).trans_le (min_le_right _ _)
      have hYx : AnalyticAt ℂ (fun y ↦ Y y n γ) x :=
        (((exp_analytic (𝕂 := ℂ) _).comp (hu x hx)).mul analyticAt_const).mul
          ((exp_analytic (𝕂 := ℂ) _).comp ((hv n hn γ hγ).1 x hx).neg)
      exact (ha _ hy).comp_of_eq hYx rfl
    exact (((exp_analytic (𝕂 := ℂ) _).comp hy.neg).mul
      ((exp_analytic (𝕂 := ℂ) _).comp (hu x hx))).mul analyticAt_const
  · let V' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V
    have heq (n) (hn : n ∈ blockOffsets L) (γ) (hγ : γ ∈ F n) :
        ((pathHolonomy (Pi.single · 1) V' c γ * (P γ)⁻¹ : unitary A) : A) = Y x n γ := by
      unfold V' P
      have he' : ((P γ * h (pathEnd (Pi.single · 1) c γ) * (P γ)⁻¹ :
          unitary A) : A) = exp (a x n γ) := h₁ n hn γ hγ
      rw [pathHolonomy_gaugeTransform_mul_inv, Submonoid.coe_mul,
        Submonoid.coe_mul, h₀, (ht n hn γ hγ).1, coe_inv_unitary_eq_exp_neg he']
    change exp (localLog ℂ A (Y' x)) = _
    rw [(hY' x hx).2.1, coe_stepPairGaugeAverage_eq F (r := b)
      (fun w hw ↦ hlog _ (mem_ball.mpr (by rwa [dist_eq_norm])) w rfl) V₀ V h z]
    · have h₃ : relativeLogAverage F L (Pi.single · 1) V₀ V c = contourAverage F L t :=
        contourAverage_congr fun n hn γ hγ ↦ by
          rw [(ht n hn γ hγ).1]
          exact he _ (mem_ball_zero_iff.mpr (by linarith [(ht n hn γ hγ).2]))
      have h₄ : relativeLogAverage F L (Pi.single · 1) V₀ V' c =
          contourAverage F L (fun n γ ↦ localLog ℂ A (Y x n γ)) :=
        contourAverage_congr fun n hn γ hγ ↦ congrArg _ (heq n hn γ hγ)
      rw [h₃, h₄, h₀]
    · intro X hX n hn γ hγ
      rcases hX with rfl | hX
      · rw [(ht n hn γ hγ).1]
        simpa using (small 0 (t n γ) 0 (by simpa using hs) (by linarith [(ht n hn γ hγ).2])
          (by simpa using hs)).trans_le (min_le_left _ _)
      · rw [Set.mem_singleton_iff] at hX
        rw [hX, heq n hn γ hγ]
        exact (hY x hx n hn γ hγ).trans_le (min_le_left _ _)

end LatticeGauge
