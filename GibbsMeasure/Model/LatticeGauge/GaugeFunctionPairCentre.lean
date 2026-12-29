/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPair
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.GaugeAverageLargeCentre

/-!
# The pair gauge average at a centre of norm up to `1/4`

The one-step gauge average of `GaugeFunctionPair.lean` when the gauge function at the block centre
is `e^{u}` with `‖u‖ ≤ 1/4` (Bałaban's range `|μ_c| ≤ 1/4`) instead of a small `u`: its value is
`exp u'` with `u'` within `C (σ + ω) ω` of `u + avg v`.

## Main results

* `LatticeGauge.exists_localLog_exp_mul_exp_mul_exp_neg_add_eq_conj`: one relative variable,
  conjugated to the centre;
* `LatticeGauge.exists_exp_eq_relativeGaugeAverage_and_norm_sub_le`: the abstract average;
* `LatticeGauge.exists_exp_eq_stepPairGaugeAverage_and_norm_sub_le`: the lattice one-step estimate.

Host: `LatticeGauge.stepPairGaugeAverage` (`NewAverageNormaliser.lean`), the conjugation lemma
`LatticeGauge.exists_localLog_conj` and the local inverse
`NormedSpace.exists_exp_eq_of_norm_sub_exp_le`; no new object.
-/

@[expose] public section

open Complex Finset Metric NormedSpace

namespace LatticeGauge

variable (A : Type*) [CStarAlgebra A] [Nontrivial A] in
/-- **One relative gauge variable, conjugated to the centre**: there is `ρ > 0`, depending on `A`
only, such that if `exp D = e^{-u} e^{u + v}`, `‖u‖ ≤ 1/4` and `‖t‖, ‖D‖ ≤ ρ`, then
`log (e^{u} e^{t} e^{-(u + v)}) = e^{u} log (e^{t} e^{-D}) e^{-u}`. -/
theorem exists_localLog_exp_mul_exp_mul_exp_neg_add_eq_conj : ∃ ρ > 0, ∀ u t v D : A,
    ‖u‖ ≤ 1 / 4 → ‖t‖ ≤ ρ → ‖D‖ ≤ ρ → exp D = exp (-u) * exp (u + v) →
      localLog ℂ A (exp u * exp t * exp (-(u + v))) =
        exp u * localLog ℂ A (exp t * exp (-D)) * exp (-u) := by
  obtain ⟨ρc, hρc, _Cc, -, Hc⟩ := exists_localLog_conj A
  refine ⟨min (ρc / 32) (1 / 4), lt_min (by positivity) (by norm_num),
    fun u t v D hu ht hD hexpD ↦ ?_⟩
  have ht' : ‖t‖ ≤ ρc / 32 := ht.trans (min_le_left _ _)
  have hD' : ‖D‖ ≤ ρc / 32 := hD.trans (min_le_left _ _)
  have ht1 : ‖t‖ ≤ 1 / 4 := ht.trans (min_le_right _ _)
  have hD1 : ‖D‖ ≤ 1 / 4 := hD.trans (min_le_right _ _)
  have hX : exp u * exp t * exp (-(u + v)) = exp u * (exp t * exp (-D)) * exp (-u) := by
    rw [← exp_neg_mul_exp_neg_eq_exp_neg_add hexpD]
    simp only [mul_assoc]
  have hY : ‖exp t * exp (-D) - 1‖ ≤ ρc / 8 := by
    have h1 := norm_exp_mul_exp_sub_one_le t (-D)
    rw [norm_neg] at h1
    have h0 : (0 : ℝ) ≤ ‖t‖ + ‖D‖ := by positivity
    have h2 := Real.abs_exp_sub_one_le (x := ‖t‖ + ‖D‖)
      (by rw [abs_of_nonneg h0]; linarith)
    rw [abs_of_nonneg h0] at h2
    linarith [le_abs_self (Real.exp (‖t‖ + ‖D‖) - 1)]
  have hYρ : ‖exp t * exp (-D) - 1‖ < ρc := by linarith
  have hEu : ‖exp u‖ ≤ 2 := norm_exp_le_two (by linarith)
  have hEnu : ‖exp (-u)‖ ≤ 2 := norm_exp_le_two (by rw [norm_neg]; linarith)
  have hprod : ‖((expUnit u : Aˣ) : A)‖ * ‖(((expUnit u)⁻¹ : Aˣ) : A)‖ *
      ‖exp t * exp (-D) - 1‖ < ρc := by
    rw [coe_expUnit, coe_expUnit_inv]
    calc ‖exp u‖ * ‖exp (-u)‖ * ‖exp t * exp (-D) - 1‖ ≤ 2 * 2 * (ρc / 8) :=
          mul_le_mul (mul_le_mul hEu hEnu (norm_nonneg _) zero_le_two) hY (norm_nonneg _)
            (by norm_num)
      _ < ρc := by linarith
  have key := (Hc _ hYρ).2.2 (expUnit u) hprod
  rw [coe_expUnit, coe_expUnit_inv] at key
  rw [hX]
  exact key

universe uA uκ

variable (A : Type uA) [CStarAlgebra A] [Nontrivial A] in
/-- **The logarithmic gauge average at a centre of norm up to `1/4`**: there are `r > 0` and
`C ≥ 0`, depending on `A` only, such that for weights `wᵢ ≥ 0` of sum `1`, `‖u‖ ≤ 1/4`,
`‖tᵢ‖ ≤ σ ≤ r` and `‖vᵢ‖ ≤ ω ≤ r`, the element
`h′ = exp (-∑ wᵢ log (e^{u} e^{tᵢ} e^{-(u + vᵢ)})) e^{u} exp (∑ wᵢ tᵢ)` is `exp u′` for some `u′`
with `‖u′ - u - ∑ wᵢ vᵢ‖ ≤ C (σ + ω) ω`. -/
theorem exists_exp_eq_relativeGaugeAverage_and_norm_sub_le : ∃ r > 0, ∃ C ≥ 0,
    ∀ {κ : Type uκ} (s : Finset κ) (w : κ → ℝ), (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
    ∀ (u : A) (t v : κ → A) (σ ω : ℝ), ‖u‖ ≤ 1 / 4 → σ ≤ r → ω ≤ r →
      (∀ i ∈ s, ‖t i‖ ≤ σ) → (∀ i ∈ s, ‖v i‖ ≤ ω) →
      ∀ h' : A, h' = exp (-∑ i ∈ s, w i • localLog ℂ A (exp u * exp (t i) * exp (-(u + v i)))) *
          exp u * exp (∑ i ∈ s, w i • t i) →
        ∃ u' : A, exp u' = h' ∧ ‖u' - u - ∑ i ∈ s, w i • v i‖ ≤ C * (σ + ω) * ω := by
  obtain ⟨r₀, hr₀, C₀, hC₀, _ρ₁, -, -, H0⟩ :=
    exists_norm_localLog_relativeGaugeAverage_sub_le_quadratic.{uA, uκ} A
  obtain ⟨ρD, hρD, KD, hKD, CD, hCD, HD⟩ := exists_localLog_exp_neg_mul_exp_add_taylor A
  obtain ⟨ρc, hρc, Hc⟩ := exists_localLog_exp_mul_exp_mul_exp_neg_add_eq_conj A
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = C₀ * KD * (1 + KD) + 2 * CD := ⟨_, rfl⟩
  have hKD1 : 0 < 1 + KD := by linarith
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact add_nonneg (mul_nonneg (mul_nonneg hC₀ hKD) hKD1.le) (mul_nonneg zero_le_two hCD)
  have hK₁1 : 0 < 8000 * (K₁ + 1) := by linarith
  obtain ⟨r, hr0, hrD, hr₀', hrc, hr4, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρD ∧ (1 + KD) * r ≤ r₀ ∧
      (1 + KD) * r ≤ ρc ∧ (1 + KD) * r ≤ 1 / 4 ∧ 8000 * (K₁ + 1) * r ≤ 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min ρD (r₀ / (1 + KD)))
        (min (ρc / (1 + KD)) (min (1 / 4 / (1 + KD)) (1 / (8000 * (K₁ + 1))))) := ⟨_, rfl⟩
    have h1 : m ≤ r₀ / (1 + KD) := by
      rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : m ≤ ρc / (1 + KD) := by
      rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h3 : m ≤ 1 / 4 / (1 + KD) := by
      rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : m ≤ 1 / (8000 * (K₁ + 1)) := by
      rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm]
      exact lt_min (lt_min hρD (div_pos hr₀ hKD1)) (lt_min (div_pos hρc hKD1)
        (lt_min (div_pos (by norm_num) hKD1) (div_pos one_pos hK₁1)))
    · rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [mul_comm]; exact (le_div_iff₀ hKD1).1 h1
    · rw [mul_comm]; exact (le_div_iff₀ hKD1).1 h2
    · rw [mul_comm]; exact (le_div_iff₀ hKD1).1 h3
    · rw [mul_comm]; exact (le_div_iff₀ hK₁1).1 h4
  have hrKD : r ≤ (1 + KD) * r := le_mul_of_one_le_left hr0.le (by linarith)
  refine ⟨r, hr0, 15 * K₁, mul_nonneg (by norm_num) hK₁0, ?_⟩
  intro κ s w hw hw1 u t v σ ω hu hσ hω ht hv h' hh'
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (ht i₀ hi₀)
  have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hv i₀ hi₀)
  obtain ⟨Lu, hLu⟩ := HD u hu
  obtain ⟨D, hD⟩ : ∃ D : A → A, D = fun x ↦ localLog ℂ A (exp (-u) * exp (u + x)) := ⟨_, rfl⟩
  have hDx : ∀ x : A, ‖x‖ ≤ ρD → exp (D x) = exp (-u) * exp (u + x) ∧ ‖D x‖ ≤ KD * ‖x‖ ∧
      ‖D x - Lu x‖ ≤ CD * ‖x‖ ^ 2 := fun x hx ↦ by
    rw [hD]
    exact hLu x hx
  have hKDω : KD * ω ≤ (1 + KD) * r := by
    have h := mul_le_mul_of_nonneg_left hω hKD
    linarith
  have hconj : ∀ i ∈ s, localLog ℂ A (exp u * exp (t i) * exp (-(u + v i))) =
      exp u * localLog ℂ A (exp (t i) * exp (-D (v i))) * exp (-u) := fun i hi ↦ by
    have hvi : ‖v i‖ ≤ ρD := (hv i hi).trans (hω.trans hrD)
    have hDn : ‖D (v i)‖ ≤ KD * ω :=
      ((hDx (v i) hvi).2.1).trans (mul_le_mul_of_nonneg_left (hv i hi) hKD)
    exact Hc u (t i) (v i) (D (v i)) hu ((ht i hi).trans (hσ.trans (hrKD.trans hrc)))
      (hDn.trans (hKDω.trans hrc)) (hDx (v i) hvi).1
  have hY0 : ∀ i, localLog ℂ A (exp (0 : A) * exp (t i) * exp (-((0 : A) + D (v i)))) =
      localLog ℂ A (exp (t i) * exp (-D (v i))) := fun i ↦ by
    rw [NormedSpace.exp_zero, one_mul, zero_add]
  obtain ⟨H0', hH0'⟩ : ∃ H0' : A, H0' = exp (-∑ i ∈ s, w i • localLog ℂ A
      (exp (0 : A) * exp (t i) * exp (-((0 : A) + D (v i))))) * exp (0 : A) *
        exp (∑ i ∈ s, w i • t i) :=
    ⟨_, rfl⟩
  have key0 := H0 s w hw hw1 0 t (fun i ↦ D (v i)) σ (KD * ω) (by rw [norm_zero]; exact hr₀.le)
    (hσ.trans (hrKD.trans hr₀')) (hKDω.trans hr₀') ht
    (fun i hi ↦ ((hDx (v i) ((hv i hi).trans (hω.trans hrD))).2.1).trans
      (mul_le_mul_of_nonneg_left (hv i hi) hKD)) H0' hH0'
  have hh'2 : h' = exp u * H0' := by
    have e := exp_neg_sum_smul_localLog_mul_exp_mul_exp_eq s w u (∑ i ∈ s, w i • t i)
      (fun i ↦ exp u * exp (t i) * exp (-(u + v i))) (fun i ↦ exp (t i) * exp (-D (v i))) hconj
    have e2 : H0' = exp (-∑ i ∈ s, w i • localLog ℂ A (exp (t i) * exp (-D (v i)))) *
        exp (∑ i ∈ s, w i • t i) := by
      rw [hH0']
      simp only [hY0]
      rw [NormedSpace.exp_zero, mul_one]
    rw [hh', e2]
    exact e
  obtain ⟨V, hV⟩ : ∃ V : A, V = ∑ i ∈ s, w i • v i := ⟨_, rfl⟩
  have hVn : ‖V‖ ≤ ω := hV ▸ norm_sum_smul_le hw hw1 hv
  have hDV := hDx V (hVn.trans (hω.trans hrD))
  have hJ := norm_sum_smul_apply_sub_apply_sum_le (Lu.restrictScalars ℝ) (g := D) (C := CD)
    (ω := ω) (fun x hx ↦ ((hDx x (hx.trans (hω.trans hrD))).2.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hCD)) s hw hw1 hv
  rw [← hV] at hJ
  have hΛ : ‖localLog ℂ A H0' - D V‖ ≤
      C₀ * (σ + KD * ω) * (KD * ω) + 2 * CD * ω ^ 2 := by
    have h3 : localLog ℂ A H0' - D V = (localLog ℂ A H0' - 0 - ∑ i ∈ s, w i • D (v i)) +
        (∑ i ∈ s, w i • D (v i) - D V) := by abel
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add key0.2.2 hJ)
  have e1 : C₀ * (σ + KD * ω) * (KD * ω) ≤ C₀ * KD * (1 + KD) * ((σ + ω) * ω) := by
    have h1 : σ + KD * ω ≤ (1 + KD) * (σ + ω) := by nlinarith [mul_nonneg hKD hσ0]
    calc C₀ * (σ + KD * ω) * (KD * ω) = C₀ * KD * ω * (σ + KD * ω) := by ring
      _ ≤ C₀ * KD * ω * ((1 + KD) * (σ + ω)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hC₀ hKD) hω0)
      _ = C₀ * KD * (1 + KD) * ((σ + ω) * ω) := by ring
  have e2 : 2 * CD * ω ^ 2 ≤ 2 * CD * ((σ + ω) * ω) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hσ0 hω0]) (mul_nonneg zero_le_two hCD)
  have hΛK : ‖localLog ℂ A H0' - D V‖ ≤ K₁ * ((σ + ω) * ω) := by
    calc ‖localLog ℂ A H0' - D V‖ ≤ C₀ * (σ + KD * ω) * (KD * ω) + 2 * CD * ω ^ 2 := hΛ
      _ ≤ C₀ * KD * (1 + KD) * ((σ + ω) * ω) + 2 * CD * ((σ + ω) * ω) := add_le_add e1 e2
      _ = K₁ * ((σ + ω) * ω) := by rw [hK₁]; ring
  have hsω : (σ + ω) * ω ≤ 2 * r * r := by
    calc (σ + ω) * ω ≤ (r + r) * r := mul_le_mul (add_le_add hσ hω) hω hω0 (by linarith)
      _ = 2 * r * r := by ring
  have h8 : (K₁ + 1) * r ≤ 1 / 8000 := by linarith
  have hsmall : ‖localLog ℂ A H0' - D V‖ ≤ 1 / 4000 := by
    calc ‖localLog ℂ A H0' - D V‖ ≤ K₁ * ((σ + ω) * ω) := hΛK
      _ ≤ K₁ * (2 * r * r) := mul_le_mul_of_nonneg_left hsω hK₁0
      _ ≤ (K₁ + 1) * (2 * r * r) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (mul_nonneg zero_le_two hr0.le) hr0.le)
      _ = 2 * r * ((K₁ + 1) * r) := by ring
      _ ≤ 2 * r * (1 / 8000) := mul_le_mul_of_nonneg_left h8 (mul_nonneg zero_le_two hr0.le)
      _ ≤ 1 / 4000 := by linarith
  have hV4 : ‖V‖ ≤ 1 / 4 := hVn.trans (hω.trans (hrKD.trans hr4))
  have hDV4 : ‖D V‖ ≤ 1 / 4 :=
    hDV.2.1.trans ((mul_le_mul_of_nonneg_left hVn hKD).trans (hKDω.trans hr4))
  obtain ⟨u', hu', hn⟩ := exists_exp_eq_exp_mul_exp_of_norm_sub_le hu hV4 hDV4 hsmall hDV.1
  refine ⟨u', ?_, ?_⟩
  · rw [hu', key0.2.1, hh'2]
  · rw [← hV]
    calc ‖u' - u - V‖ ≤ 15 * ‖localLog ℂ A H0' - D V‖ := hn
      _ ≤ 15 * (K₁ * ((σ + ω) * ω)) := mul_le_mul_of_nonneg_left hΛK (by norm_num)
      _ = 15 * K₁ * (σ + ω) * ω := by ring

variable (A : Type uA) [CStarAlgebra A] [Nontrivial A] in
/-- **One step of the pair gauge average at a centre of norm up to `1/4`** (Bałaban, CMP 98
(1985), pp. 31–32, (89)–(91), (105), with the contour average of `contourAverage`): there are
`r > 0` and `C ≥ 0`, depending on `A` only, such that for every choice of contours, block and
fields: if the gauge function is `e^{u}` at the block centre, `‖u‖ ≤ 1/4`, the relative contour
variables of `V` are `e^{t}`, `‖t‖ ≤ σ ≤ r`, and the transports of the gauge function from the
contour ends are `e^{u + v}`, `‖v‖ ≤ ω ≤ r`, then the pair average is `exp u′` for some `u′` with
`‖u′ - u - avg v‖ ≤ C (σ + ω) ω`. -/
theorem exists_exp_eq_stepPairGaugeAverage_and_norm_sub_le : ∃ r > 0, ∃ C ≥ 0,
    ∀ {ι : Type uκ} [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))),
      IsContourChoice F → ∀ (L M : ℕ) [NeZero L]
      (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (h : (ι → ZMod (L * M)) → unitary A) (z : ι → ZMod M) (u : A)
      (t v : (ι → ℤ) → List (ι × Bool) → A) (σ ω : ℝ), ‖u‖ ≤ 1 / 4 → σ ≤ r → ω ≤ r →
      (h (torusBlockCenter L M z) : A) = exp u →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            exp (t q Γ) ∧ ‖t q Γ‖ ≤ σ) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ *
          h (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            exp (u + v q Γ) ∧ ‖v q Γ‖ ≤ ω) →
      ∃ u' : A, exp u' = (stepPairGaugeAverage F L M V₀ V h z : A) ∧
        ‖u' - u - contourAverage F L v‖ ≤ C * (σ + ω) * ω := by
  obtain ⟨r₀, hr₀, C, hC, H⟩ := exists_exp_eq_relativeGaugeAverage_and_norm_sub_le.{uA, uκ} A
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  obtain ⟨δ, hδ, hδlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρX, hρX, KX, hKX, HX⟩ := exists_norm_exp_mul_exp_mul_exp_neg_add_sub_one_le A
  obtain ⟨r, hr0, hrr₀, hrX, hrδ, hrρ, hr8, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ ρX ∧
      2 * r < δ ∧ 16 * r < ρ ∧ r ≤ 1 / 8 ∧ 4 * (KX + 1) * r < ρ := by
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min (min r₀ ρX) (δ / 4))
        (min (min (ρ / 32) (1 / 8)) (ρ / (8 * (KX + 1)))) := ⟨_, rfl⟩
    have hKX1 : 0 < 8 * (KX + 1) := by linarith
    have h1 : m ≤ δ / 4 := by
      rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 : m ≤ ρ / 32 := by
      rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h3 : m ≤ ρ / (8 * (KX + 1)) := by
      rw [hm]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h3' := (le_div_iff₀ hKX1).1 h3
    refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm]
      exact lt_min (lt_min (lt_min hr₀ hρX) (div_pos hδ (by norm_num)))
        (lt_min (lt_min (div_pos hρ (by norm_num)) (by norm_num)) (div_pos hρ hKX1))
    · rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · linarith
    · linarith
    · rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · linarith
  refine ⟨r, hr0, C, hC, ?_⟩
  intro ι _ _ F hF L M _ V₀ V h z u t v σ ω hu hσ hω hhu ht hv
  have hlog : ∀ x : unitary A, ‖(x : A) - 1‖ < ρ →
      localLog ℂ A x = I • (Unitary.argSelfAdjoint x : A) := fun x hx ↦
    hball (x : A) (by rw [mem_ball, dist_eq_norm]; exact hx) x rfl
  have hexp2 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Real.exp y - 1 ≤ 2 * y := fun y hy0 hy1 ↦ by
    have h := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
    rw [abs_of_nonneg hy0] at h
    exact (le_abs_self _).trans h
  have hrelV : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖
          < ρ := fun q hq Γ hΓ ↦ by
    rw [(ht q hq Γ hΓ).1]
    have h1 := norm_exp_sub_one_le (t q Γ)
    have h2 : ‖t q Γ‖ ≤ r := (ht q hq Γ hΓ).2.trans hσ
    have h3 := hexp2 ‖t q Γ‖ (norm_nonneg _) (by linarith)
    linarith
  have hrelhV : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V) (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖
          < ρ := fun q hq Γ hΓ ↦ by
    rw [coe_pathHolonomy_gaugeTransform_mul_inv_eq _ V₀ V h _ Γ hhu (ht q hq Γ hΓ).1
      (hv q hq Γ hΓ).1]
    have h2 : ‖t q Γ‖ ≤ r := (ht q hq Γ hΓ).2.trans hσ
    have h3 : ‖v q Γ‖ ≤ r := (hv q hq Γ hΓ).2.trans hω
    have h1 := HX u (t q Γ) (v q Γ) hu (h2.trans hrX) (h3.trans hrX)
    have h4 : KX * (‖t q Γ‖ + ‖v q Γ‖) ≤ KX * (2 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) hKX
    linarith [mul_nonneg hKX hr0.le]
  have hrel : ∀ X ∈ ({V, gaugeTransform LatticeLink.site
                           (LatticeLink.target (Pi.single · 1)) h V} : Set _),
      ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy (Pi.single · 1) X (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
            1‖ < ρ := by
    intro X hX
    rcases hX with rfl | hX
    · exact hrelV
    · rw [Set.mem_singleton_iff] at hX
      subst hX
      exact hrelhV
  have hP := coe_stepPairGaugeAverage_eq F hlog V₀ V h z hrel
  have hV : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) =
      contourAverage F L t := contourAverage_congr fun q hq Γ hΓ ↦ by
    rw [(ht q hq Γ hΓ).1]
    exact hδlog _ (by rw [mem_ball, dist_zero_right]; linarith [(ht q hq Γ hΓ).2])
  have hhV := relativeLogAverage_gaugeTransform_eq_contourAverage F V₀ V h z hhu
    (fun q hq Γ hΓ ↦ (ht q hq Γ hΓ).1) (fun q hq Γ hΓ ↦ (hv q hq Γ hΓ).1)
  rw [hhV, hV, hhu, contourAverage_eq_sum_sigma, contourAverage_eq_sum_sigma] at hP
  obtain ⟨u', hu'1, hu'2⟩ := H ((blockOffsets L).sigma F)
    (fun p ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((#(F p.1) : ℝ))⁻¹)
    (fun p _ ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))
      (inv_nonneg.2 (Nat.cast_nonneg _)))
    (sum_contourWeight_eq_one hF L) u (fun p ↦ t p.1 p.2) (fun p ↦ v p.1 p.2) σ ω
    hu (hσ.trans hrr₀) (hω.trans hrr₀)
    (fun p hp ↦ (ht p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2).2)
    (fun p hp ↦ (hv p.1 (Finset.mem_sigma.1 hp).1 p.2 (Finset.mem_sigma.1 hp).2).2) _ hP
  refine ⟨u', hu'1, ?_⟩
  rw [contourAverage_eq_sum_sigma F L v]
  exact hu'2

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_localLog_exp_mul_exp_mul_exp_neg_add_eq_conj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_localLog_exp_mul_exp_mul_exp_neg_add_eq_conj

/-- info:
'LatticeGauge.exists_exp_eq_relativeGaugeAverage_and_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_exp_eq_relativeGaugeAverage_and_norm_sub_le

/-- info:
'LatticeGauge.exists_exp_eq_stepPairGaugeAverage_and_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_exp_eq_stepPairGaugeAverage_and_norm_sub_le
