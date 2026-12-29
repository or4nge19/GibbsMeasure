/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAt
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairLevel

/-!
# The step of (0.4) has the one-step hypotheses at link-small backgrounds (the witness of D3)

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D; the step of (0.4) at `contourFamily` (the new average is the
carrier's reading: the root average CMP 109 (0.4) with the mean over its contour family, where CMP
98 has (15) and one contour per block point). The definitions `stepChartAt`, `IsStepChartAt` are
compiled together with this witness, the restriction lemma at `Y = 0`
(`IsStepChartAt.stepChartAt_zero`), `IsStepChart.mono` and the exported forms W4, W5.

* `exists_norm_stepNewAverageUnits_pair_sub_one_lt` — **W4 exported**: for a contour choice with
  contours of at most `K` steps there are `ρ > 0`, with `exp (log a) = a` for `‖a − 1‖ < ρ`, and
  `r > 0` such that `S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹` is within `ρ / 2` of `1` for
  every pair `(Y, z)` of the ball of radius `r` (the bound inside the proof of
  `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart`, not exported there);
  `exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt` at `contourFamily`.
* W5 exported is `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg`
  (`NewAverageComplexPairKernelAll`): one combined statement, every `α ≥ 0`.
* `isStepChartAt_stepNewAverageUnits` — **the witness**: constants `r`, `B`, `r₀`, `C₁′` before the
  threshold `M₀`, for every `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`.
-/

@[expose] public section

open Complex Metric NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **W4 exported: the quotient of the step at a pair stays within `ρ / 2` of `1`, uniformly in
the torus** (CMP 98 (63), (89), (105), (120)–(121) on complex configurations). AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` small (complex here); the print's backgrounds are all `V₀`
with the plaquette bound (109); the regular-background form is owed. WEAKER THAN THE PRINT in the
constants: `ρ` and `r` depend on `d`, `L`, `K` and the algebra `A` (a READING of "depend on d and
L only", extract D l.325). For a contour choice `F` with contours of at most `K` steps there is
`ρ > 0` such that `exp (log a) = a` for `‖a − 1‖ < ρ`, and `r > 0` such that on every torus, at
every coarse link `c` and for every pair `(Y, z)` of complex link fields in the ball of radius
`r`, `‖S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹ − 1‖ < ρ / 2` (the bound used inside the
proof of `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart`). -/
theorem exists_norm_stepNewAverageUnits_pair_sub_one_lt (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (L : ℕ) [NeZero L] (hF : IsContourChoice F) {K : ℕ}
    (hK : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ K) :
    ∃ ρ > 0, (∀ a : A, ‖a - 1‖ < ρ → exp (localLog ℂ A a) = a) ∧
      ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι),
        ∀ Yz ∈ ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
            (LatticeLink (ι → ZMod (L * M)) ι → A)) r,
          ‖((stepNewAverageUnits F L M (expField Yz.1) (expField Yz.2 * expField Yz.1) c *
            (stepNewAverageUnits F L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) : A) - 1‖ <
              ρ / 2 := by
  obtain ⟨ρ, hρ, -, hlog⟩ := exists_ball_localLog A
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * K + L := ⟨_, rfl⟩
  obtain ⟨r, hr, hfr⟩ := exists_pos_lt_of_continuous
    (f := fun r : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp r * Real.exp r - 1)) ^ D - 1)) ^ 4 *
      (1 + ((1 + (Real.exp r * Real.exp r - 1)) ^ D - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ)
  refine ⟨ρ, hρ, fun a ha ↦ (hlog a ha).1, r, hr, fun M _ c Yz hYz ↦ ?_⟩
  have hYz' : ‖Yz‖ < r := mem_ball_zero_iff.1 hYz
  have hY : ∀ l, ‖Yz.1 l‖ ≤ r := fun l ↦
    ((norm_le_pi_norm Yz.1 l).trans (norm_fst_le Yz)).trans hYz'.le
  have hz : ∀ l, ‖Yz.2 l‖ ≤ r := fun l ↦
    ((norm_le_pi_norm Yz.2 l).trans (norm_snd_le Yz)).trans hYz'.le
  have hδ : 0 ≤ Real.exp r * Real.exp r - 1 := by
    have h1 : 1 ≤ Real.exp r := Real.one_le_exp hr.le
    nlinarith
  have hlinks := norm_coe_expField_pair_sub_one_le hY hz
  exact (stepNewAverageUnits_estimates_of_links F L M hF hK hρ (fun a ha ↦ (hlog a ha).2) hδ
    (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) (by rw [← hD]; exact hfr) c).2.2.2

variable (A) in
/-- **W4 exported at the contour family** (`contourFamily`, contours of at most `d L` steps; the
new average is the carrier's reading: the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point). AT LINK-SMALL BACKGROUNDS
ONLY: `V₀ = exp (i Y)`, `Y` small; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed. The case
`F = contourFamily` of `exists_norm_stepNewAverageUnits_pair_sub_one_lt`. -/
theorem exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt (L : ℕ) [NeZero L] :
    ∃ ρ > 0, (∀ a : A, ‖a - 1‖ < ρ → exp (localLog ℂ A a) = a) ∧
      ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι),
        ∀ Yz ∈ ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
            (LatticeLink (ι → ZMod (L * M)) ι → A)) r,
          ‖((stepNewAverageUnits contourFamily L M (expField Yz.1)
            (expField Yz.2 * expField Yz.1) c *
            (stepNewAverageUnits contourFamily L M (expField Yz.1) (expField Yz.1) c)⁻¹ :
              Aˣ) : A) - 1‖ < ρ / 2 :=
  exists_norm_stepNewAverageUnits_pair_sub_one_lt A contourFamily L isContourChoice_contourFamily
    fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The witness of D3: the step of (0.4) has the one-step hypotheses at link-small backgrounds,
with constants before the threshold** (CMP 98 §D, first paragraph, (109), (121)–(123),
(139)–(140); the new average is the carrier's reading: the root average CMP 109 (0.4) with the mean
over its contour family, where CMP 98 has (15) and one contour per block point).
AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the
print's backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is
owed. WEAKER THAN THE PRINT: the constants `r`, `B`, `r₀`, `C₁′` depend on `d`, `L` and the
algebra `A` (a READING of "depend on d and L only", extract D l.325); the coarse side is
`M ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀` (`R = coarsePlaquetteRadius`); `C₁′` stands for the print's
`C₁′ L³`. NOT WITNESSED: that `C₁′ > 0` is needed at (0.4) (for a commutative algebra the pair chart
does not depend on the background). THE GAUGE STEP IS EXERCISED at pure-gauge backgrounds along one
Hermitian direction, `Y_l = (θ(l₋) − θ(l₊)) H` with `‖Y‖ ≤ r₀`
(`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_pureGauge`: plaquettes
equal to 1, links not zero where `θ` jumps and `H ≠ 0`, the bound without remainder — the compiled
(139) at `α = 0`; that the chart at such a background differs from the flat chart for a non-central
`H` is by hand, not compiled); NOT WITNESSED: a background whose plaquettes are small and not 1
while its links are larger (the remainder term `C₁′ α Q″|w|` at `0 < α < 8 ‖Y‖`). For `2 ≤ L` and
finite-dimensional `A` there are `r > 0`, `B ≥ 0`, `r₀ > 0` and `C₁′ ≥ 0` such that for every
threshold `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀` the step `stepNewAverageUnits contourFamily L` satisfies
`IsStepChartAt L M₀ _ r B r₀ C₁′`: `flat` from `isStepChart_stepNewAverageUnits` and
`IsStepChart.mono`; (s1) from
`exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField`; (s1′) from W4
(`exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt`); `norm_fderiv_le` from W5 and
`hasFDerivAt_pi'`; `congr` from `stepNewAverageUnits_contourFamily_congr_doubleBlockLinks`. -/
theorem isStepChartAt_stepNewAverageUnits [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      IsStepChartAt L M₀ (stepNewAverageUnits (ι := ι) (A := A) contourFamily L) r B r₀ C₁' := by
  obtain ⟨rf, hrf, Bf, -, Hf⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ra, hra, HA⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField (ι := ι) A L
  obtain ⟨ρw, hρw, hexpw, rW, hrW, HW⟩ :=
    exists_norm_stepNewAverageUnits_contourFamily_pair_sub_one_lt (ι := ι) A L
  obtain ⟨r₀k, hr₀k, C₁', hC₁', HK⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg
      (ι := ι) A L hL
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min rf (min ra rW) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hrf (lt_min hra hrW)
  have hrf' : r ≤ rf := hr ▸ min_le_left _ _
  have hra' : r ≤ ra := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrW' : r ≤ rW := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min r₀k (r / 2) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := hr₀ ▸ lt_min hr₀k (half_pos hr0)
  have hr₀k' : r₀ ≤ r₀k := hr₀ ▸ min_le_left _ _
  have hr₀2 : r₀ ≤ r / 2 := hr₀ ▸ min_le_right _ _
  have hr₀r : r₀ < r := hr₀2.trans_lt (half_lt_self hr0)
  refine ⟨r, hr0, max Bf 1, le_max_of_le_right zero_le_one, r₀, hr₀0, C₁', hC₁',
    fun M₀ hM₀ hM₀4 ↦ ?_⟩
  exact
    { flat := (Hf M₀ hM₀).mono le_rfl hr0 hrf' (le_max_left _ _)
      pos_r₀ := hr₀0
      analyticOnNhd := fun M _ _ Y _ hY ↦
        ((HA M Y ((hY.trans_lt hr₀r).trans_le hra')).1).mono (ball_subset_ball hra')
      norm_le := fun M _ _ Y _ hY z hz ↦
        ((HA M Y ((hY.trans_lt hr₀r).trans_le hra')).2.1 z (ball_subset_ball hra' hz)).trans
          (le_max_right _ _)
      exp_localLog := fun M _ _ Y _ hY z hz c ↦ by
        have hmem : (Y, z) ∈ ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
            (LatticeLink (ι → ZMod (L * M)) ι → A)) rW := by
          rw [mem_ball_zero_iff, Prod.norm_mk]
          exact max_lt ((hY.trans_lt hr₀r).trans_le hrW') ((mem_ball_zero_iff.1 hz).trans_le hrW')
        have h := HW M c (Y, z) hmem
        dsimp only at h
        exact hexpw _ (h.trans (half_lt_self hρw))
      norm_fderiv_le := fun M _ hM Y hY hYr c α hα hp w ↦ by
        have hd := ((HA M Y ((hYr.trans_lt hr₀r).trans_le hra')).1 0
          (mem_ball_self hra)).differentiableAt
        have h := HK M₀ hM₀ M hM (hM₀4.trans hM) c Y hY (hYr.trans hr₀k') α hα hp w
        rw [(hasFDerivAt_pi'.1 hd.hasFDerivAt c).fderiv] at h
        exact h
      congr := fun M _ _ V₀ V₀' V V' c h ↦
        stepNewAverageUnits_contourFamily_congr_doubleBlockLinks h }

end LatticeGauge
