/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernelAll

/-!
# One level of the composite of the (0.4) steps at a link-small background, in the ε-form

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed
(the first statement also at complex `Y` with `‖Y‖ < r`). T. Bałaban, CMP 98 (1985) 17, §D,
(121)–(132), (139)–(140): the per-level
lemmas of the induction for Propositions 4–5 at a level background `V₀ = Ū₀^j`, for the step of the
print's contours (`contourFamily`, CMP 109 (0.4)), in the kernel-bound form of lane BAL-P4
(`StepChartLevel`) with `ε = C₁′ α`. These are the first statements of T2′ (CMP 102b (72) at a
background): the composite at a background is built from them.

* `exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField` — the pair chart
  at the background `e^{iY}` as a map of the fine fields to the coarse ones (every coarse link at
  once) is holomorphic on a ball of radius `r` uniform in the torus, bounded there by `1`, and `0`
  at `0` (CMP 98 (121)–(123), Proposition 3 at `V₀ = e^{iY}`).
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChartField_le` — the linear part at a
  link-small Hermitian background obeys (139) for every `α` on every coarse link, hence the sup
  bound `(L + 2 d C₁′ α) ‖w‖` and the column bound `L^{-d} (L + 2 d C₁′ α) ∑ ‖w‖` (the per-level
  factor of (143)–(147) at the background).
* `exists_norm_stepNewAverageUnits_contourFamily_pairChartField_sub_fderiv_le` — **T2-1 for one
  level at a link-small background** (CMP 98 (128), (132) at `V₀ = e^{iY}`):
  `‖Q_Y a − Q_Y′(0) b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 / r²) x²` for `‖a‖ ≤ x ≤ r / 4`.
* `exists_norm_stepNewAverageUnits_contourFamily_pairChartField_sub_fderiv_le_of_norm_le` — the
  witness: the premises hold with `α = 8 ‖Y‖` at every small Hermitian `Y`.
-/

@[expose] public section

open Complex Metric NormedSpace Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The pair chart at a background, as a map of fields, is holomorphic and bounded on a ball
uniform in the torus** (CMP 98 (121)–(123), Proposition 3 at the background `V₀ = e^{iY}`, on the
print's contours `contourFamily`, CMP 109 (0.4)). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — the backgrounds are `e^{iY}` with `‖Y‖ < r` (LINK-SMALL), not
every background with the plaquette bound (109). WEAKER THAN THE PRINT in the constant: `r` depends
on `d`, `L` and the algebra `A` (a READING of "depend on d and L only", review RV117 B2). There is
`r > 0` such that on every torus, for every `Y` with `‖Y‖ < r`, the map
`z ↦ (c ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹))` is holomorphic on the ball of
radius `r`, bounded there by `1` in the sup norm, and `0` at `z = 0`. -/
theorem exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (Y : LatticeLink (ι → ZMod (L * M)) ι → A), ‖Y‖ < r →
      AnalyticOnNhd ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
        (ball 0 r) ∧
      (∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ‖fun c : LatticeLink (ι → ZMod M) ι ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
            (expField z * expField Y) c *
            (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
              A))‖ ≤ 1) ∧
      (fun c : LatticeLink (ι → ZMod M) ι ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
            (expField 0 * expField Y) c *
            (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
              A))) = 0 := by
  obtain ⟨r, hr, H⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  refine ⟨r, hr, fun M _ Y hY ↦ ?_⟩
  have hmem : ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      (Y, z) ∈ ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod (L * M)) ι → A)) r := fun z hz ↦ by
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt hY (mem_ball_zero_iff.1 hz)
  refine ⟨AnalyticOnNhd.pi fun c z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · exact ((H M c).1 (Y, z) (hmem z hz)).comp (analyticAt_const.prod analyticAt_id)
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (H M c).2 (Y, z) (hmem z hz)
  · funext c
    rw [expField_zero, one_mul, mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero,
      neg_zero, Pi.zero_apply]

variable (A L) in
/-- **The linear part of one step at a link-small background: (139) on every coarse link, and
the per-level factor in the sup and the column norms** (CMP 98 (124), (139)–(140), and the factor
of one level in (143)–(147), at the background `V₀ = e^{iY}`, on the print's contours). AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed — the backgrounds
are `e^{iY}` with `Y` Hermitian and `‖Y‖ ≤ r₀` (LINK-SMALL), not every background with (109). WEAKER
THAN THE PRINT in the constants (`r₀`, `C₁′` depend on the algebra `A`: a READING, review RV117 B2)
and in the coarse side (`M ≥ max M₀ 4`). For `2 ≤ L` and finite-dimensional `A` there are `r₀ > 0`
and `C₁′ ≥ 0` such that on every torus `M ≥ max M₀ 4`, for every Hermitian `Y` with `‖Y‖ ≤ r₀` whose
plaquettes are within `α` of `1`, the derivative `D` at `0` of the pair chart of `Y` (all coarse
links at once) satisfies, for every `w`,
`‖D w c‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + C₁′ α L^{-d} ∑_{db(c)} ‖w‖` on every
coarse link `c`, `‖D w‖ ≤ (L + 2 d C₁′ α) ‖w‖` and `∑_c ‖D w c‖ ≤ L^{-d} (L + 2 d C₁′ α) ∑_l ‖w l‖`
(BAL-P4's `norm_le_of_lineSumKernelBound`, `sum_norm_le_of_lineSumKernelBound` at `ε = C₁′ α`). -/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChartField_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M →
        ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y = Y → ‖Y‖ ≤ r₀ →
        ∀ α : ℝ, 0 ≤ α →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          (∀ c : LatticeLink (ι → ZMod M) ι,
            ‖fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
                (c' : LatticeLink (ι → ZMod M) ι) ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c' *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
                  A))) 0 w c‖ ≤
              ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                  ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                    ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
                C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                  ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)) ∧
          ‖fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
              (c' : LatticeLink (ι → ZMod M) ι) ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
              (expField z * expField Y) c' *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
                A))) 0 w‖ ≤
            (L + 2 * Fintype.card ι * (C₁' * α)) * ‖w‖ ∧
          ∑ c,
            ‖fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
                (c' : LatticeLink (ι → ZMod M) ι) ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c' *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
                  A))) 0 w c‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) *
              ∑ l, ‖w l‖ := by
  obtain ⟨ra, hra, HA⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField (ι := ι) A L
  obtain ⟨r₀, hr₀, C₁', hC₁', HK⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le_of_nonneg
      (ι := ι) A L hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (ra / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (half_pos hra)
  have hsr₀ : s ≤ r₀ := hs ▸ min_le_left _ _
  have hsra : s ≤ ra / 2 := hs ▸ min_le_right _ _
  refine ⟨s, hs0, C₁', hC₁', fun M₀ hM₀ M _ hM hM4 Y hY hYs α hα hp w ↦ ?_⟩
  have hYa : ‖Y‖ < ra := hYs.trans_lt (hsra.trans_lt (half_lt_self hra))
  obtain ⟨han, -, -⟩ := HA M Y hYa
  have hd := (han 0 (mem_ball_self hra)).differentiableAt
  have hc : ∀ c : LatticeLink (ι → ZMod M) ι,
      ‖fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c' *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
            A))) 0 w c‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
          C₁' * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := fun c ↦ by
    have h := HK M₀ hM₀ M hM hM4 c Y hY (hYs.trans hsr₀) α hα (fun p _ ↦ hp p) w
    rw [(hasFDerivAt_pi'.1 hd.hasFDerivAt c).fderiv] at h
    exact h
  have hε : 0 ≤ C₁' * α := mul_nonneg hC₁' hα
  exact ⟨hc, norm_le_of_lineSumKernelBound hε hc, sum_norm_le_of_lineSumKernelBound hε hc⟩

variable (A L) in
/-- **T2-1 for one level at a link-small background, in the kernel-bound form** (CMP 98 (128),
(132), the per-level step of (130)–(131) at the level background `V₀ = e^{iY}`, on the print's
contours). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed — the
backgrounds are `e^{iY}` with `Y` Hermitian and `‖Y‖ ≤ r₀` (LINK-SMALL), not every background with
(109). WEAKER THAN THE PRINT in the constants (`r`, `r₀`, `C₁′` depend on the algebra `A`: a
READING, review RV117 B2) and in the coarse side (`M ≥ max M₀ 4`); the print's `C₁ (L |A|)²` of
(123), (128) is `(8 / r²) x²` here (Cauchy on the ball of radius `r`, bound `1`). For `2 ≤ L` and
finite-dimensional `A` there are `r, r₀ > 0` and `C₁′ ≥ 0` such that on every torus `M ≥ max M₀ 4`,
for every Hermitian `Y` with `‖Y‖ ≤ r₀` whose plaquettes are within `α` of `1`, the pair chart `Q_Y`
of `Y` and its linear part `D = Q_Y′(0)` satisfy
`‖Q_Y a − D b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 / r²) x²` for `‖a‖ ≤ x ≤ r / 4` and every `b`:
BAL-P4's `norm_sub_le_of_lineSumKernelBound` at `ε = C₁′ α`, from
`exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField` and
`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChartField_le`. -/
theorem exists_norm_stepNewAverageUnits_contourFamily_pairChartField_sub_fderiv_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M →
        ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y = Y → ‖Y‖ ≤ r₀ →
        ∀ α : ℝ, 0 ≤ α →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α) →
        ∀ (a b : LatticeLink (ι → ZMod (L * M)) ι → A) (x : ℝ), ‖a‖ ≤ x → x ≤ r / 4 →
          ‖(fun c : LatticeLink (ι → ZMod M) ι ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField a * expField Y) c *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                  A))) -
            fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
                (c' : LatticeLink (ι → ZMod M) ι) ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c' *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
                  A))) 0 b‖ ≤
            (L + 2 * Fintype.card ι * (C₁' * α)) * ‖a - b‖ + 8 / r ^ 2 * x ^ 2 := by
  obtain ⟨ra, hra, HA⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChartField (ι := ι) A L
  obtain ⟨r₀, hr₀, C₁', hC₁', HK⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChartField_le (ι := ι) A L hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (ra / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (half_pos hra)
  have hsr₀ : s ≤ r₀ := hs ▸ min_le_left _ _
  have hsra : s ≤ ra / 2 := hs ▸ min_le_right _ _
  refine ⟨ra, hra, s, hs0, C₁', hC₁', fun M₀ hM₀ M _ hM hM4 Y hY hYs α hα hp a b x ha hx ↦ ?_⟩
  have hYa : ‖Y‖ < ra := hYs.trans_lt (hsra.trans_lt (half_lt_self hra))
  obtain ⟨han, hB, h0⟩ := HA M Y hYa
  have hP := fun w ↦ (HK M₀ hM₀ M hM hM4 Y hY (hYs.trans hsr₀) α hα hp w).1
  exact (norm_sub_le_of_lineSumKernelBound hra han hB h0 (mul_nonneg hC₁' hα) hP ha hx).trans_eq
    (by rw [mul_one])

variable (A L) in
/-- **Witness: T2-1 for one level at a link-small background is not vacuous** (the plaquette
premise holds with `α = 8 ‖Y‖` at every Hermitian `Y` with `‖Y‖ ≤ 1 / 4`,
`norm_plaquetteHolonomy_expField_sub_one_le`; at `Y = 0` it is the flat one-level bound with
`ε = 0`). AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed. There
are `r, s > 0` and `C₁′ ≥ 0` such that on every torus `M ≥ max M₀ 4`, for every Hermitian `Y` with
`‖Y‖ ≤ s`, `‖Q_Y a − D b‖ ≤ (L + 2 d C₁′ (8 ‖Y‖)) ‖a − b‖ + (8 / r²) x²` for `‖a‖ ≤ x ≤ r / 4` and
every `b`. -/
theorem exists_norm_stepNewAverageUnits_contourFamily_pairChartField_sub_fderiv_le_of_norm_le
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ s > 0, ∃ C₁' ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M →
        ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A, fieldStar Y = Y → ‖Y‖ ≤ s →
        ∀ (a b : LatticeLink (ι → ZMod (L * M)) ι → A) (x : ℝ), ‖a‖ ≤ x → x ≤ r / 4 →
          ‖(fun c : LatticeLink (ι → ZMod M) ι ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField a * expField Y) c *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                  A))) -
            fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
                (c' : LatticeLink (ι → ZMod M) ι) ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c' *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c')⁻¹ : Aˣ) :
                  A))) 0 b‖ ≤
            (L + 2 * Fintype.card ι * (C₁' * (8 * ‖Y‖))) * ‖a - b‖ +
              8 / r ^ 2 * x ^ 2 := by
  obtain ⟨r, hr, r₀, hr₀, C₁', hC₁', H⟩ :=
    exists_norm_stepNewAverageUnits_contourFamily_pairChartField_sub_fderiv_le (ι := ι) A L hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min r₀ (1 / 4) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min hr₀ (by norm_num)
  have hsr₀ : s ≤ r₀ := hs ▸ min_le_left _ _
  have hs₄ : s ≤ 1 / 4 := hs ▸ min_le_right _ _
  refine ⟨r, hr, s, hs0, C₁', hC₁', fun M₀ hM₀ M _ hM hM4 Y hY hYs a b x ha hx ↦ ?_⟩
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
  exact H M₀ hM₀ M hM hM4 Y hY (hYs.trans hsr₀) (8 * ‖Y‖) (by positivity)
    (fun p ↦ norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1)
      (fun l ↦ norm_le_pi_norm Y l) hY0 (hYs.trans hs₄) p) a b x ha hx

end LatticeGauge
