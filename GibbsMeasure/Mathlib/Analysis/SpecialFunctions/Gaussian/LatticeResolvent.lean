/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeHeat
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ProperTime
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lattice resolvent integrals near zero mass

Let `ε(κ) = ∑_μ 4 sin² (κ_μ / 2)` be the symbol of the lattice Laplacian of `ℤ^ι`, `d = card ι`,
and `P` continuous on the Brillouin zone. We describe `∫_{[-π,π]^ι} P(κ) (ε(κ) + m)^{-j} dκ` as
the mass `m ↓ 0`.

* `integral_brillouinZone_div_pow_eq`: **the proper-time representation**
  `∫ P (ε + m)^{-j} = ((j-1)!)⁻¹ ∫_0^∞ σ^{j-1} e^{-mσ} (∫ e^{-σε} P) dσ` (Gamma integral and
  Fubini).
* `exists_abs_integral_brillouinZone_div_pow_sub_le`: **the logarithmic case.** If `P` has a
  principal part `Pₘ` at zero momentum, homogeneous of degree `m_P`, with `2j = d + m_P`, then
  `∫ P (ε + m)^{-j} = ((j-1)!)⁻¹ (∫_{ℝ^ι} e^{-|u|²} Pₘ(u) du) log m⁻¹ + O(1)` for `0 < m ≤ 1`.
* `exists_abs_integral_brillouinZone_div_pow_le`: **the convergent case.** If `2j + 1 ≤ d`, the
  integral is bounded for `0 < m ≤ 1`.
* `exists_abs_sub_le_of_contDiff`: a `C¹` function differs from its value at zero by
  `O(|κ|)` on the Brillouin zone (the hypothesis of the logarithmic case with `m_P = 0`).

The large-time behaviour of the heat integrals is `exists_abs_integral_brillouinZone_sub_le`; the
logarithm comes from `∫_1^∞ σ⁻¹ e^{-mσ} dσ = log m⁻¹ + O(1)`
(`abs_integral_Ioi_one_inv_mul_exp_sub_log_le`, by Frullani's integral). These are the analytic
steps of the lattice one-loop determinant at zero mass. Searched: Mathlib at the pin (no lattice
Green functions near zero mass), open Mathlib PRs ("lattice Green function", "resolvent
asymptotics": none).
-/

@[expose] public section

open MeasureTheory Real Set Filter

/-! ### Gamma integrals and the exponential integral -/

/-- The Gamma integral of a natural power: `∫_0^∞ σ^{j-1} e^{-aσ} dσ = (j-1)! / a^j`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul {j : ℕ} (hj : 1 ≤ j) {a : ℝ} (ha : 0 < a) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(a * σ)) = (j - 1).factorial / a ^ j := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ)) (r := a) (by exact_mod_cast hj) ha
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have hint : ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(a * σ)) =
      ∫ σ in Ioi (0 : ℝ), σ ^ ((j : ℝ) - 1) * exp (-(a * σ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
    rw [← hcast, rpow_natCast]
  have hΓ : Gamma (j : ℝ) = (j - 1).factorial := by
    rw [← Gamma_nat_eq_factorial, Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
  rw [hint, h, rpow_natCast, one_div_pow, hΓ]
  ring

theorem integrableOn_Ioi_pow_mul_exp_neg_mul (j : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun σ : ℝ ↦ σ ^ j * exp (-(a * σ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1) (b := a)
    (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) one_pos ha
  refine h.congr_fun (fun σ (hσ : 0 < σ) ↦ ?_) measurableSet_Ioi
  simp [rpow_natCast, rpow_one]

/-- **The exponential integral near zero**: `|∫_1^∞ σ⁻¹ e^{-mσ} dσ - log m⁻¹| ≤ 2` for
`0 < m ≤ 1`, from Frullani's integral. -/
theorem abs_integral_Ioi_one_inv_mul_exp_sub_log_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    |(∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(m * σ))) - log m⁻¹| ≤ 2 := by
  set g : ℝ → ℝ := fun σ ↦ σ⁻¹ * (exp (-(m * σ)) - exp (-(1 * σ)))
  have hg : IntegrableOn g (Ioi 0) := integrableOn_inv_mul_exp_neg_sub hm one_pos
  have hfr : ∫ σ in Ioi (0 : ℝ), g σ = log m⁻¹ := by
    rw [integral_Ioi_inv_mul_exp_neg_sub hm one_pos, log_one, log_inv, zero_sub]
  have hsplit : ∫ σ in Ioi (0 : ℝ), g σ =
      (∫ σ in Ioc (0 : ℝ) 1, g σ) + ∫ σ in Ioi (1 : ℝ), g σ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg.mono_set Ioc_subset_Ioi_self)
      (hg.mono_set (Ioi_subset_Ioi zero_le_one))]
  have he : IntegrableOn (fun σ : ℝ ↦ σ⁻¹ * exp (-(1 * σ))) (Ioi 1) := by
    refine (exp_neg_integrableOn_Ioi 1 one_pos).mono' ?_ ?_
    · exact (ContinuousOn.mul (continuousOn_inv₀.mono
        (show Ioi (1 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ (zero_lt_one.trans hx).ne'))
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun σ (hσ : 1 < σ) ↦ ?_
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (exp_pos _).le, neg_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hσ.le)
  have hsum : ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(m * σ)) =
      (∫ σ in Ioi (1 : ℝ), g σ) + ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(1 * σ)) := by
    rw [← integral_add (hg.mono_set (Ioi_subset_Ioi zero_le_one)) he]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
    simp only [g]
    ring
  have h₁ : |∫ σ in Ioc (0 : ℝ) 1, g σ| ≤ 1 := by
    have hb : ∀ σ ∈ Ioc (0 : ℝ) 1, ‖g σ‖ ≤ 1 := fun σ hσ ↦ by
      have := abs_inv_mul_exp_neg_sub_le (a := m) (b := 1) hσ.1
      rw [Real.norm_eq_abs]
      refine this.trans ?_
      rw [abs_of_nonneg (by linarith)]
      have : exp (-(min m 1 * σ)) ≤ 1 := exp_le_one_iff.2 (by
        have := hσ.1.le; have : 0 ≤ min m 1 := le_min hm.le zero_le_one; nlinarith)
      nlinarith
    have := norm_setIntegral_le_of_norm_le_const (s := Ioc (0 : ℝ) 1)
      (measure_Ioc_lt_top (μ := volume)) hb
    rw [Real.volume_real_Ioc_of_le zero_le_one, Real.norm_eq_abs] at this
    simpa using this
  have h₂ : 0 ≤ ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(1 * σ)) :=
    setIntegral_nonneg measurableSet_Ioi fun σ (hσ : 1 < σ) ↦
      mul_nonneg (inv_nonneg.2 (by linarith)) (exp_pos _).le
  have h₃ : ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(1 * σ)) ≤ 1 := by
    have hle : ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(1 * σ)) ≤ ∫ σ in Ioi (1 : ℝ), exp (-σ) := by
      refine setIntegral_mono_on he (exp_neg_integrableOn_Ioi 1 one_pos |>.congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi) measurableSet_Ioi fun σ (hσ : 1 < σ) ↦ ?_
      rw [one_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hσ.le)
    refine hle.trans ?_
    rw [integral_exp_neg_Ioi]
    exact exp_le_one_iff.2 (by norm_num)
  have hkey : (∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(m * σ))) - log m⁻¹ =
      -(∫ σ in Ioc (0 : ℝ) 1, g σ) + ∫ σ in Ioi (1 : ℝ), σ⁻¹ * exp (-(1 * σ)) := by
    rw [hsum, ← hfr, hsplit]
    ring
  rw [hkey]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg h₂]
  linarith

/-- An integral over `(0, ∞)` whose integrand is bounded on `(0, 1]` and equals
`G σ⁻¹ e^{-mσ} + O(σ^{-3/2})` on `(1, ∞)` is `G log m⁻¹ + O(1)`, for `0 < m ≤ 1`. -/
theorem abs_integral_Ioi_sub_mul_log_le {F : ℝ → ℝ} {G C₀ K m : ℝ} (hF : IntegrableOn F (Ioi 0))
    (hm : 0 < m) (hm1 : m ≤ 1) (h₀ : ∀ σ ∈ Ioc (0 : ℝ) 1, |F σ| ≤ C₀)
    (h₁ : ∀ σ ∈ Ioi (1 : ℝ), |F σ - G * (σ⁻¹ * exp (-(m * σ)))| ≤ K * σ ^ (-(3 / 2) : ℝ)) :
    |(∫ σ in Ioi (0 : ℝ), F σ) - G * log m⁻¹| ≤ C₀ + 2 * K + 2 * |G| := by
  set w : ℝ → ℝ := fun σ ↦ σ⁻¹ * exp (-(m * σ))
  have hw : IntegrableOn w (Ioi 1) := by
    refine (exp_neg_integrableOn_Ioi 1 hm).mono' ?_ ?_
    · exact (ContinuousOn.mul (continuousOn_inv₀.mono
        (show Ioi (1 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ (zero_lt_one.trans hx).ne'))
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun σ (hσ : 1 < σ) ↦ ?_
      simp only [w]
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (exp_pos _).le, neg_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hσ.le)
  have hsplit : ∫ σ in Ioi (0 : ℝ), F σ =
      (∫ σ in Ioc (0 : ℝ) 1, F σ) + ∫ σ in Ioi (1 : ℝ), F σ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hF.mono_set Ioc_subset_Ioi_self)
      (hF.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hF₁ : IntegrableOn F (Ioi 1) := hF.mono_set (Ioi_subset_Ioi zero_le_one)
  have hdiff : ∫ σ in Ioi (1 : ℝ), F σ =
      (∫ σ in Ioi (1 : ℝ), (F σ - G * w σ)) + G * ∫ σ in Ioi (1 : ℝ), w σ := by
    rw [integral_sub hF₁ (hw.const_mul G), integral_const_mul]
    ring
  have hb₀ : |∫ σ in Ioc (0 : ℝ) 1, F σ| ≤ C₀ := by
    have := norm_setIntegral_le_of_norm_le_const (s := Ioc (0 : ℝ) 1) (C := C₀)
      (measure_Ioc_lt_top (μ := volume)) (fun σ hσ ↦ by rw [Real.norm_eq_abs]; exact h₀ σ hσ)
    rw [Real.volume_real_Ioc_of_le zero_le_one, Real.norm_eq_abs] at this
    simpa using this
  have hrpow : IntegrableOn (fun σ : ℝ ↦ σ ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hb₁ : |∫ σ in Ioi (1 : ℝ), (F σ - G * w σ)| ≤ 2 * K := by
    have := norm_integral_le_of_norm_le (hrpow.const_mul K)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ by
        rw [Real.norm_eq_abs]; exact h₁ σ hσ)
    rw [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
      at this
    norm_num at this
    linarith
  have hb₂ : |G * (∫ σ in Ioi (1 : ℝ), w σ) - G * log m⁻¹| ≤ 2 * |G| := by
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_integral_Ioi_one_inv_mul_exp_sub_log_le hm hm1)
      (abs_nonneg G)
  rw [hsplit, hdiff]
  calc |(∫ σ in Ioc (0 : ℝ) 1, F σ) + ((∫ σ in Ioi (1 : ℝ), (F σ - G * w σ)) +
        G * ∫ σ in Ioi (1 : ℝ), w σ) - G * log m⁻¹|
      = |(∫ σ in Ioc (0 : ℝ) 1, F σ) + (∫ σ in Ioi (1 : ℝ), (F σ - G * w σ)) +
        (G * (∫ σ in Ioi (1 : ℝ), w σ) - G * log m⁻¹)| := by congr 1; ring
    _ ≤ C₀ + 2 * K + 2 * |G| := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add hb₀ hb₁)) hb₂

/-! ### The proper-time representation -/

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem isCompact_brillouinZone : IsCompact (brillouinZone ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem integrable_brillouinZone_prod {P : (ι → ℝ) → ℝ} (hP : Continuous P) (j : ℕ) {m : ℝ}
    (hm : 0 < m) :
    Integrable (Function.uncurry fun (κ : ι → ℝ) (σ : ℝ) ↦
        P κ * (σ ^ j * exp (-((latticeLaplaceSymbol κ + m) * σ))))
      ((volume.restrict (brillouinZone ι)).prod (volume.restrict (Ioi 0))) := by
  have : IsFiniteMeasure (volume.restrict (brillouinZone ι)) :=
    isFiniteMeasure_restrict.2 isCompact_brillouinZone.measure_lt_top.ne
  obtain ⟨M, hM⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn hP.continuousOn
  have hσ := integrableOn_Ioi_pow_mul_exp_neg_mul j hm
  refine (Integrable.mul_prod (μ := volume.restrict (brillouinZone ι)) (integrable_const M)
    hσ).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by
      have := continuous_latticeLaplaceSymbol (ι := ι)
      fun_prop)
  · rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem
      (isClosed_brillouinZone.measurableSet.prod measurableSet_Ioi) fun z hz ↦ ?_
    obtain ⟨hκ, hσ₀ : 0 < z.2⟩ := hz
    change ‖P z.1 * (z.2 ^ j * exp (-((latticeLaplaceSymbol z.1 + m) * z.2)))‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs]
    have h₁ := hM z.1 hκ
    rw [Real.norm_eq_abs] at h₁
    rw [abs_of_nonneg (pow_nonneg hσ₀.le j), abs_of_nonneg (exp_pos _).le]
    have h₂ : exp (-((latticeLaplaceSymbol z.1 + m) * z.2)) ≤ exp (-(m * z.2)) :=
      exp_le_exp.2 (by nlinarith [latticeLaplaceSymbol_nonneg z.1])
    have h₃ : 0 ≤ z.2 ^ j := pow_nonneg hσ₀.le j
    calc |P z.1| * (z.2 ^ j * exp (-((latticeLaplaceSymbol z.1 + m) * z.2)))
        ≤ M * (z.2 ^ j * exp (-(m * z.2))) := by
          refine mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ h₃) (by positivity)
            ((abs_nonneg _).trans h₁)
      _ = _ := rfl

/-- **The proper-time representation of lattice resolvent integrals**:
`∫ P (ε + m)^{-j} = ((j-1)!)⁻¹ ∫_0^∞ σ^{j-1} e^{-mσ} (∫ e^{-σε} P) dσ`. -/
theorem integral_brillouinZone_div_pow_eq {P : (ι → ℝ) → ℝ} (hP : Continuous P) {j : ℕ}
    (hj : 1 ≤ j) {m : ℝ} (hm : 0 < m) :
    ∫ κ in brillouinZone ι, P κ / (latticeLaplaceSymbol κ + m) ^ j =
      ((j - 1).factorial : ℝ)⁻¹ * ∫ σ in Ioi (0 : ℝ), σ ^ (j - 1) * exp (-(m * σ)) *
        ∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ)) * P κ := by
  have hfac : (0 : ℝ) < (j - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpt (κ : ι → ℝ) : P κ / (latticeLaplaceSymbol κ + m) ^ j =
      ((j - 1).factorial : ℝ)⁻¹ * ∫ σ in Ioi (0 : ℝ),
        P κ * (σ ^ (j - 1) * exp (-((latticeLaplaceSymbol κ + m) * σ))) := by
    rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul hj
      (add_pos_of_nonneg_of_pos (latticeLaplaceSymbol_nonneg κ) hm)]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_integral_swap (integrable_brillouinZone_prod hP (j - 1) hm)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
  simp only
  rw [show -((latticeLaplaceSymbol κ + m) * σ) = -(m * σ) + -(σ * latticeLaplaceSymbol κ) by ring,
    exp_add]
  ring

/-! ### The logarithmic and the convergent case -/

/-- The heat integral is bounded by the volume of the Brillouin zone times a bound of `P`. -/
theorem abs_integral_brillouinZone_exp_mul_le {P : (ι → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ κ ∈ brillouinZone ι, |P κ| ≤ M) {σ : ℝ} (hσ : 0 ≤ σ) :
    |∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ)) * P κ| ≤
      M * (volume (brillouinZone ι)).toReal := by
  have hb : ∀ κ ∈ brillouinZone ι, ‖exp (-(σ * latticeLaplaceSymbol κ)) * P κ‖ ≤ M := by
    intro κ hκ
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ?_)).trans (hM κ hκ)
    nlinarith [latticeLaplaceSymbol_nonneg κ]
  have := norm_setIntegral_le_of_norm_le_const
    (isCompact_brillouinZone.measure_lt_top (μ := volume)) hb
  rwa [Real.norm_eq_abs, measureReal_def] at this

/-- `σ^{-3/2} = (σ √σ)⁻¹` for `σ > 0`. -/
theorem rpow_neg_three_halves {σ : ℝ} (hσ : 0 < σ) : σ ^ (-(3 / 2) : ℝ) = (σ * √σ)⁻¹ := by
  rw [rpow_neg hσ.le, sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    rpow_add hσ, rpow_one]

/-- **Lattice resolvent integrals near zero mass, the logarithmic case.** If `P` differs on the
Brillouin zone from a continuous `Pₘ`, homogeneous of degree `m_P`, by `O(|κ|^{m_P + 1})`, and
`2j = d + m_P`, then for `0 < m ≤ 1`
`∫_{[-π,π]^ι} P (ε + m)^{-j} = ((j-1)!)⁻¹ (∫_{ℝ^ι} e^{-|u|²} Pₘ(u) du) log m⁻¹ + O(1)`. -/
theorem exists_abs_integral_brillouinZone_div_pow_sub_le {P Pm : (ι → ℝ) → ℝ} {mP j : ℕ}
    (hP : Continuous P) (hPm : Continuous Pm)
    (hhom : ∀ c : ℝ, 0 < c → ∀ u, Pm (c • u) = c ^ mP * Pm u)
    {A B : ℝ} (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : ∀ u, |Pm u| ≤ A * √(∑ μ, u μ ^ 2) ^ mP)
    (hB : ∀ κ ∈ brillouinZone ι, |P κ - Pm κ| ≤ B * √(∑ μ, κ μ ^ 2) ^ (mP + 1))
    (hj : 1 ≤ j) (hjd : 2 * j = Fintype.card ι + mP) :
    ∃ C, ∀ m : ℝ, 0 < m → m ≤ 1 →
      |(∫ κ in brillouinZone ι, P κ / (latticeLaplaceSymbol κ + m) ^ j) -
        ((j - 1).factorial : ℝ)⁻¹ * (∫ u, exp (-∑ μ, u μ ^ 2) * Pm u) * log m⁻¹| ≤ C := by
  obtain ⟨K, hK⟩ := exists_abs_integral_brillouinZone_sub_le hP hPm hhom hA₀ hB₀ hA hB
  obtain ⟨M, hM⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn hP.continuousOn
  set G := ∫ u, exp (-∑ μ, u μ ^ 2) * Pm u
  set V := (volume (brillouinZone (ι := ι))).toReal
  set h : ℝ → ℝ := fun σ ↦ ∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ)) * P κ
  have hfac : (0 : ℝ) < (j - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨((j - 1).factorial : ℝ)⁻¹ * (M * V + 2 * K + 2 * |G|), fun m hm hm1 ↦ ?_⟩
  rw [integral_brillouinZone_div_pow_eq hP hj hm, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hfac)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hfac).le
  have hint := (integrable_brillouinZone_prod hP (j - 1) hm).integral_prod_right
  have hF : IntegrableOn (fun σ ↦ σ ^ (j - 1) * exp (-(m * σ)) * h σ) (Ioi 0) := by
    refine hint.congr (Eventually.of_forall fun σ ↦ ?_)
    simp only [h, Function.uncurry_apply_pair]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
    simp only
    rw [show -((latticeLaplaceSymbol κ + m) * σ) = -(m * σ) + -(σ * latticeLaplaceSymbol κ) by
      ring, exp_add]
    ring
  refine abs_integral_Ioi_sub_mul_log_le hF hm hm1 (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · have h₁ : |h σ| ≤ M * V := abs_integral_brillouinZone_exp_mul_le
      (fun κ hκ ↦ by have := hM κ hκ; rwa [Real.norm_eq_abs] at this) hσ.1.le
    have h₂ : 0 ≤ σ ^ (j - 1) * exp (-(m * σ)) := by
      have := hσ.1.le; positivity
    have h₃ : σ ^ (j - 1) * exp (-(m * σ)) ≤ 1 := by
      have := mul_le_mul (pow_le_one₀ (n := j - 1) hσ.1.le hσ.2)
        (exp_le_one_iff.2 (by nlinarith [hσ.1] : -(m * σ) ≤ 0)) (exp_pos (-(m * σ))).le
        zero_le_one
      rwa [one_mul] at this
    rw [abs_mul, abs_of_nonneg h₂]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans h₁
  · have hσ₁ : (1 : ℝ) ≤ σ := le_of_lt hσ
    have hσ₀ : (0 : ℝ) < σ := by linarith
    have hs : (1 : ℝ) ≤ √σ := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hσ₁
    have hsq : √σ ^ 2 = σ := sq_sqrt hσ₀.le
    have h₁ := hK (√σ) hs
    rw [hsq] at h₁
    have hpow : √σ ^ (Fintype.card ι + mP) = σ ^ j := by
      rw [← hjd, pow_mul, hsq]
    have hpow' : √σ ^ (Fintype.card ι + mP + 1) = σ ^ j * √σ := by
      rw [pow_succ, hpow]
    rw [hpow, hpow'] at h₁
    have hsj : σ ^ (j - 1) * (σ ^ j)⁻¹ = σ⁻¹ := by
      rw [show j = j - 1 + 1 by omega, pow_succ]
      field_simp
      rw [show j - 1 + 1 - 1 = j - 1 by omega]
    have hrw : σ ^ (j - 1) * exp (-(m * σ)) * h σ - G * (σ⁻¹ * exp (-(m * σ))) =
        σ ^ (j - 1) * exp (-(m * σ)) * (h σ - (σ ^ j)⁻¹ * G) := by
      rw [← hsj]
      ring
    rw [hrw, abs_mul, abs_of_nonneg (by positivity), rpow_neg_three_halves hσ₀]
    have hK₀ : 0 ≤ K := by
      have := (abs_nonneg _).trans h₁
      have hpos : 0 < (σ ^ j * √σ)⁻¹ := by positivity
      exact nonneg_of_mul_nonneg_left this hpos
    calc σ ^ (j - 1) * exp (-(m * σ)) * |h σ - (σ ^ j)⁻¹ * G|
        ≤ σ ^ (j - 1) * 1 * (K * (σ ^ j * √σ)⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (by nlinarith))
            (by positivity)) h₁ (abs_nonneg _) (by positivity)
      _ = K * (σ * √σ)⁻¹ := by
          rw [mul_one, mul_inv, ← mul_assoc, mul_comm (σ ^ (j - 1)), mul_assoc K,
            ← mul_assoc (σ ^ (j - 1)), hsj, ← mul_inv]

/-- **Lattice resolvent integrals near zero mass, the convergent case.** If `2j + 1 ≤ d`, the
integral `∫_{[-π,π]^ι} P (ε + m)^{-j}` of a continuous `P` is bounded for `0 < m ≤ 1`. -/
theorem exists_abs_integral_brillouinZone_div_pow_le {P : (ι → ℝ) → ℝ} (hP : Continuous P)
    {j : ℕ} (hj : 1 ≤ j) (hjd : 2 * j + 1 ≤ Fintype.card ι) :
    ∃ C, ∀ m : ℝ, 0 < m → m ≤ 1 →
      |∫ κ in brillouinZone ι, P κ / (latticeLaplaceSymbol κ + m) ^ j| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn hP.continuousOn
  have hM' (κ : ι → ℝ) (hκ : κ ∈ brillouinZone ι) : |P κ| ≤ M := by
    have := hM κ hκ; rwa [Real.norm_eq_abs] at this
  -- the heat integral of `1`
  obtain ⟨K₁, hK₁⟩ := exists_abs_integral_brillouinZone_sub_le (ι := ι) (P := fun _ ↦ (1 : ℝ))
    (Pm := fun _ ↦ 1) (m := 0) continuous_const continuous_const (fun c _ u ↦ by simp)
    zero_le_one le_rfl (fun u ↦ by simp) (fun κ _ ↦ by simp)
  set G₁ := ∫ u : ι → ℝ, exp (-∑ μ, u μ ^ 2) * 1
  set V := (volume (brillouinZone (ι := ι))).toReal
  set h : ℝ → ℝ := fun σ ↦ ∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ)) * P κ
  have hfac : (0 : ℝ) < (j - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨((j - 1).factorial : ℝ)⁻¹ * (M * V + 2 * (|M| * (|G₁| + |K₁|)) + 2 * |0|),
    fun m hm hm1 ↦ ?_⟩
  have key := abs_integral_Ioi_sub_mul_log_le (F := fun σ ↦ σ ^ (j - 1) * exp (-(m * σ)) * h σ)
    (G := 0) (C₀ := M * V) (K := |M| * (|G₁| + |K₁|)) ?_ hm hm1 ?_ ?_
  · rw [zero_mul, sub_zero] at key
    rw [integral_brillouinZone_div_pow_eq hP hj hm, abs_mul, abs_of_pos (inv_pos.2 hfac)]
    exact mul_le_mul_of_nonneg_left key (inv_pos.2 hfac).le
  · have hint := (integrable_brillouinZone_prod hP (j - 1) hm).integral_prod_right
    refine hint.congr (Eventually.of_forall fun σ ↦ ?_)
    simp only [h, Function.uncurry_apply_pair]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
    simp only
    rw [show -((latticeLaplaceSymbol κ + m) * σ) = -(m * σ) + -(σ * latticeLaplaceSymbol κ) by
      ring, exp_add]
    ring
  · intro σ hσ
    have h₁ : |h σ| ≤ M * V := abs_integral_brillouinZone_exp_mul_le hM' hσ.1.le
    have h₂ : 0 ≤ σ ^ (j - 1) * exp (-(m * σ)) := by
      have := hσ.1.le; positivity
    have h₃ : σ ^ (j - 1) * exp (-(m * σ)) ≤ 1 := by
      have := mul_le_mul (pow_le_one₀ (n := j - 1) hσ.1.le hσ.2)
        (exp_le_one_iff.2 (by nlinarith [hσ.1] : -(m * σ) ≤ 0)) (exp_pos (-(m * σ))).le
        zero_le_one
      rwa [one_mul] at this
    rw [abs_mul, abs_of_nonneg h₂]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans h₁
  · intro σ hσ
    have hσ₁ : (1 : ℝ) ≤ σ := le_of_lt hσ
    have hσ₀ : (0 : ℝ) < σ := by linarith
    have hs : (1 : ℝ) ≤ √σ := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hσ₁
    have hs₀ : 0 < √σ := by linarith
    have hsq : √σ ^ 2 = σ := sq_sqrt hσ₀.le
    -- `|h σ| ≤ |M| (|G₁| + |K₁|) / √σ^d`
    have hE := hK₁ (√σ) hs
    simp only [hsq, mul_one, add_zero] at hE
    set E := ∫ κ in brillouinZone ι, exp (-(σ * latticeLaplaceSymbol κ))
    have hE₀ : 0 ≤ E := setIntegral_nonneg isClosed_brillouinZone.measurableSet
      fun κ _ ↦ (exp_pos _).le
    have hd : (√σ ^ (Fintype.card ι + 1))⁻¹ ≤ (√σ ^ Fintype.card ι)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by omega))
    have hEb : E ≤ (|G₁| + |K₁|) * (√σ ^ Fintype.card ι)⁻¹ := by
      have := (abs_sub_abs_le_abs_sub _ _).trans hE
      rw [abs_of_nonneg hE₀, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (√σ ^ _)⁻¹)] at this
      have hK₁' : K₁ * (√σ ^ (Fintype.card ι + 1))⁻¹ ≤ |K₁| * (√σ ^ Fintype.card ι)⁻¹ :=
        mul_le_mul (le_abs_self K₁) hd (by positivity) (abs_nonneg _)
      nlinarith [abs_nonneg G₁, mul_comm (√σ ^ Fintype.card ι)⁻¹ |G₁|]
    have hhb : |h σ| ≤ |M| * ((|G₁| + |K₁|) * (√σ ^ Fintype.card ι)⁻¹) := by
      have hcont : Continuous fun κ : ι → ℝ ↦ |M| * exp (-(σ * latticeLaplaceSymbol κ)) := by
        have := continuous_latticeLaplaceSymbol (ι := ι)
        fun_prop
      have hgi : IntegrableOn (fun κ : ι → ℝ ↦ |M| * exp (-(σ * latticeLaplaceSymbol κ)))
          (brillouinZone ι) := hcont.continuousOn.integrableOn_compact isCompact_brillouinZone
      have hb : ∀ κ ∈ brillouinZone ι, ‖exp (-(σ * latticeLaplaceSymbol κ)) * P κ‖ ≤
          |M| * exp (-(σ * latticeLaplaceSymbol κ)) := by
        intro κ hκ
        rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM' κ hκ).trans (le_abs_self M)) (exp_pos _).le
      have := norm_integral_le_of_norm_le hgi
        (ae_restrict_of_forall_mem isClosed_brillouinZone.measurableSet hb)
      rw [Real.norm_eq_abs, integral_const_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hEb (abs_nonneg M))
    have hpow : σ ^ j * √σ ≤ √σ ^ Fintype.card ι := by
      calc σ ^ j * √σ = √σ ^ (2 * j + 1) := by rw [pow_succ, pow_mul, hsq]
        _ ≤ √σ ^ Fintype.card ι := pow_le_pow_right₀ hs hjd
    have hsj : σ ^ (j - 1) = σ ^ j * σ⁻¹ := by
      rw [show j = j - 1 + 1 by omega, pow_succ]
      field_simp
      rw [show j - 1 + 1 - 1 = j - 1 by omega]
    rw [zero_mul, sub_zero, abs_mul, abs_of_nonneg (by positivity), rpow_neg_three_halves hσ₀]
    calc σ ^ (j - 1) * exp (-(m * σ)) * |h σ|
        ≤ σ ^ (j - 1) * 1 * (|M| * ((|G₁| + |K₁|) * (√σ ^ Fintype.card ι)⁻¹)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (by nlinarith))
            (by positivity)) hhb (abs_nonneg _) (by positivity)
      _ ≤ σ ^ (j - 1) * 1 * (|M| * ((|G₁| + |K₁|) * (σ ^ j * √σ)⁻¹)) := by
          gcongr
      _ = |M| * (|G₁| + |K₁|) * (σ * √σ)⁻¹ := by
          rw [hsj]
          field_simp

/-- A `C¹` function differs from its value at zero by `O(|κ|)` on the Brillouin zone. -/
theorem exists_abs_sub_le_of_contDiff {P : (ι → ℝ) → ℝ} (hP : ContDiff ℝ 1 P) :
    ∃ B, 0 ≤ B ∧ ∀ κ ∈ brillouinZone ι, |P κ - P 0| ≤ B * √(∑ μ, κ μ ^ 2) := by
  obtain ⟨C, hC⟩ := isCompact_brillouinZone.exists_bound_of_continuousOn
    ((hP.continuous_fderiv one_ne_zero).continuousOn (s := brillouinZone ι))
  have hconv : Convex ℝ (brillouinZone ι) := convex_pi fun _ _ ↦ convex_Icc _ _
  have h0 : (0 : ι → ℝ) ∈ brillouinZone ι := fun μ _ ↦
    ⟨by simp only [Pi.zero_apply]; linarith [pi_pos], by simp only [Pi.zero_apply]; exact pi_pos.le⟩
  refine ⟨max C 0, le_max_right _ _, fun κ hκ ↦ ?_⟩
  have := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hP.differentiable one_ne_zero) x) (fun x hx ↦ (hC x hx).trans (le_max_left C 0))
    h0 hκ
  rw [Real.norm_eq_abs, sub_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  exact le_sqrt_of_sq_le (pi_norm_sq_le_sum_sq κ)
