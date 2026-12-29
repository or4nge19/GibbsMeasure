/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernel

/-!
# The kernel bound (139) of one step at a link-small background, for every plaquette bound

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (124),
(139)–(140), at the print's contours (`contourFamily`, CMP 109 (0.4)).

* `IsStepChart.mono` — the one-step bundle at the flat background is kept by a smaller radius, a
  larger bound and a larger threshold (the first field of the witness of the bundle at a
  background).
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg` — **(139)
  for every `α ≥ 0`**: the smallness of `α` in
  `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le` is traded for a
  smaller background radius `r₀`; for a large `α` the localised Cauchy estimate
  (`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le`) at `ρ = r₀`
  already gives the bound.
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_le` — the witness:
  the premise holds for EVERY `α ≥ 8 ‖Y‖` at every small Hermitian `Y`, the large `α` included.
-/

@[expose] public section

open Complex Metric NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **The one-step bundle is monotone** (at the flat background (`U₀ = 1`), the §F use of CMP 102b;
the regular-background form is owed): every field of `IsStepChart` is read on the ball of radius
`r`, bounds by `B`, or holds on every torus `M ≥ M₀`, so a smaller positive radius, a larger bound
and a larger threshold keep it. `IsStepChart` is the field `flat` of `IsStepChartAt`. -/
theorem mono (hS : IsStepChart L M₀ S r B) {M₀' : ℕ} {r' B' : ℝ} (hM₀ : M₀ ≤ M₀')
    (hr' : 0 < r') (hrr : r' ≤ r) (hBB : B ≤ B') : IsStepChart L M₀' S r' B' where
  pos := hr'
  analyticOnNhd M _ hM := (hS.analyticOnNhd M (hM₀.trans hM)).mono (ball_subset_ball hrr)
  norm_le M _ hM z hz := (hS.norm_le M (hM₀.trans hM) z (ball_subset_ball hrr hz)).trans hBB
  map_zero M _ hM := hS.map_zero M (hM₀.trans hM)
  exp_localLog M _ hM z hz := hS.exp_localLog M (hM₀.trans hM) z (ball_subset_ball hrr hz)
  fderiv_zero M _ hM := hS.fderiv_zero M (hM₀.trans hM)
  congr M _ hM := hS.congr M (hM₀.trans hM)

end IsStepChart

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The kernel bound (139)–(140) of the linear part of one step at a link-small background, for
every plaquette bound `α ≥ 0`** (CMP 98 §D, (124), (139)–(140), on the print's contours
`contourFamily`, CMP 109 (0.4)). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — the backgrounds here are `e^{iY}` with `Y` Hermitian and
`‖Y‖ ≤ r₀` (LINK-SMALL backgrounds only), not every background `V₀` with the plaquette bound (109)
of the print. WEAKER THAN THE PRINT also in the constants (`r₀` and `C₁′` depend on the algebra `A`
through the balls of the local logarithm: a READING of "depend on d and L only", review RV117 B2)
and in the coarse side (`M ≥ 4`, and `M ≥ M₀` of the flat bundle); the factor `L` of (122) and `L²`
of (139) are absorbed in `C₁′` (the Lean `C₁′` stands for the print's `C₁′ L³`; the entry bound has
no `L^{-d}` gain, so `C₁′ ∝ L^d`). NO smallness of `α` is assumed: this removes the smallness
`(π / 2) (d - 1) (2 L - 1) α ≤ r / 4` of
`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le` at the price of a smaller
`r₀`. For `2 ≤ L` and finite-dimensional `A` there are `r₀ > 0` and `C₁′ ≥ 0` such that for every
threshold `M₀` of the flat bundle, every torus side `M ≥ max M₀ 4`, every coarse link `c`, every
Hermitian `Y` with `‖Y‖ ≤ r₀` and every `α ≥ 0`, if every plaquette of `e^{iY}` with all corners in
`B(c₋) ∪ B(c₊)` is within `α` of `1`, then for every `w` the derivative at `z = 0` of
`z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` is at most `L^{-d} ∑_{x ∈ B(c₋)}
∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + C₁′ α L^{-d} ∑_{b ∈ B(c₋) ∪ B(c₊)} ‖w_b‖`. Proof: for
`(π / 2) (d - 1) (2 L - 1) α ≤ r / 4` it is the small-`α` theorem; otherwise the flat line sums plus
the localised Cauchy estimate at `ρ = r₀ ≤ r₁² / (4 r)` give `(8 / r₁²) r₀ ≤ 2 / r < C₁′ α L^{-d}`.
-/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A), fieldStar Y = Y → ‖Y‖ ≤ r₀ →
        ∀ α : ℝ, 0 ≤ α →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
            torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r₁, hr₁, H1⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le (ι := ι) A L
  obtain ⟨r₂, hr₂, r₀, hr₀, H2⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le (ι := ι) A L hL
  obtain ⟨rf, -, Bf, -, Hf⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hπ := Real.pi_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (min (r₁ / 4) (r₁ ^ 2 / (4 * r₂))) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (lt_min (by positivity) (by positivity))
  have hsr₀ : s ≤ r₀ := hs ▸ min_le_left _ _
  have hsr₁ : s ≤ r₁ / 4 := hs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hs₃ : s ≤ r₁ ^ 2 / (4 * r₂) := hs ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hC0 : 0 ≤ 8 / r₂ ^ 2 * (π / 2 * Kr) * (L : ℝ) ^ Fintype.card ι := by positivity
  refine ⟨s, hs0, 8 / r₂ ^ 2 * (π / 2 * Kr) * (L : ℝ) ^ Fintype.card ι, hC0,
    fun M₀ hM₀ M _ hM hM4 c Y hY hYs α hα hp w ↦ ?_⟩
  by_cases hsmall : π / 2 * (Kr * α) ≤ r₂ / 4
  · have h := H2 M₀ hM₀ M hM hM4 c Y hY (hYs.trans hsr₀) α hα (hKr ▸ hsmall) hp w
    rw [← hKr] at h
    exact h
  · have hlt : r₂ / 4 < π / 2 * (Kr * α) := not_le.1 hsmall
    have hr₁' : r₁ ≠ 0 := hr₁.ne'
    have hr₂' : r₂ ≠ 0 := hr₂.ne'
    have hflat := norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le
      (Hf M₀ hM₀) hM c w
    have hdiff := H1 M c Y s hs0.le hsr₁ (fun l _ ↦ (norm_le_pi_norm Y l).trans hYs) w
    have hX0 : 0 ≤ ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h1 : 8 / r₁ ^ 2 * s ≤ 2 / r₂ := by
      calc 8 / r₁ ^ 2 * s ≤ 8 / r₁ ^ 2 * (r₁ ^ 2 / (4 * r₂)) :=
            mul_le_mul_of_nonneg_left hs₃ (by positivity)
        _ = 2 / r₂ := by field_simp; ring
    have h2 : 2 / r₂ ≤ 8 / r₂ ^ 2 * (π / 2 * Kr) * (L : ℝ) ^ Fintype.card ι * α *
        ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
      have e : 8 / r₂ ^ 2 * (π / 2 * Kr) * (L : ℝ) ^ Fintype.card ι * α *
          ((L : ℝ) ^ Fintype.card ι)⁻¹ =
          8 / r₂ ^ 2 * (π / 2 * (Kr * α)) *
            ((L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ Fintype.card ι)⁻¹) := by ring
      rw [e, mul_inv_cancel₀ hLd.ne', mul_one]
      calc 2 / r₂ = 8 / r₂ ^ 2 * (r₂ / 4) := by field_simp; ring
        _ ≤ 8 / r₂ ^ 2 * (π / 2 * (Kr * α)) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have h3 : 8 / r₁ ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ ≤
        8 / r₂ ^ 2 * (π / 2 * Kr) * (L : ℝ) ^ Fintype.card ι * α *
          (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
      exact (mul_le_mul_of_nonneg_right (h1.trans h2) hX0).trans_eq (by ring)
    exact (norm_le_insert' _ _).trans ((add_le_add hflat hdiff).trans (add_le_add le_rfl h3))

variable (A L) in
/-- **Witness: (139) for every `α` is applied at every `α ≥ 8 ‖Y‖`** (the plaquette premise holds
there by `norm_plaquetteHolonomy_expField_sub_one_le`), the large `α` included, so
`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg` is not vacuous
on its premises in either regime. AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed. For `2 ≤ L` and finite-dimensional `A` there are `s > 0` and
`C₁′ ≥ 0` such that on every torus of side `M ≥ max M₀ 4` (`M₀` a threshold of the flat bundle), at
every coarse link `c`, for every Hermitian `Y` with `‖Y‖ ≤ s`, every `α ≥ 8 ‖Y‖` and every `w`, the
derivative at `z = 0` of the pair chart at `Y` is at most
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + C₁′ α L^{-d} ∑_{db(c)} ‖w_b‖`. -/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ s > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A), fieldStar Y = Y → ‖Y‖ ≤ s →
        ∀ α : ℝ, 8 * ‖Y‖ ≤ α → ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r₀, hr₀, C₁', hC₁', H⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg
      (ι := ι) A L hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (1 / 4) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (by norm_num)
  refine ⟨s, hs0, C₁', hC₁', fun M₀ hM₀ M _ hM hM4 c Y hY hYs α hα w ↦ ?_⟩
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
  have hs₄ : s ≤ 1 / 4 := hs ▸ min_le_right _ _
  exact H M₀ hM₀ M hM hM4 c Y hY (hYs.trans (hs ▸ min_le_left _ _)) α
    ((mul_nonneg (by norm_num) hY0).trans hα)
    (fun p _ ↦ (norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1)
      (fun l ↦ norm_le_pi_norm Y l) hY0 (hYs.trans hs₄) p).trans hα) w

end LatticeGauge
