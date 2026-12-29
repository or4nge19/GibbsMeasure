/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNewAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeColumn
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The linear part of one step at a complex background small on the double block

The linear part at `z = 0` of the pair chart
`z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` of one step of the new averages
of CMP 109 (0.4) (`stepNewAverageUnits contourFamily`) is, at a COMPLEX background field `Y`
whose links on the double block `B(c₋) ∪ B(c₊)` of `c` have norm at most `ρ ≤ r / 4`, bounded in
the kernel form of T. Bałaban, CMP 98 (1985), 17, (139)–(140): the line sums
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖` of the flat linear part plus
`ε L^{-d} ∑_{b ∈ B(c₋) ∪ B(c₊)} ‖w_b‖` with `ε = (8 / r²) ρ L^d`. The remainder is controlled by
the links of the background on the double block (Cauchy's estimate in `Y`), not by its plaquettes,
and no self-adjointness of `Y` is used; `r` depends on `d`, `L` and the algebra `A`.

* `exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock`: the
  kernel bound at one coarse link (the flat line sums,
  `norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le`, and the localised Cauchy
  estimate, `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le`);
* `exists_norm_fderiv_contourFamily_pairChart_rows_cols_le_of_doubleBlock`:
  for a background small on the double blocks of the links of a set `P`, the row bound
  `‖D w (c)‖ ≤ (L + 2 d ε) ‖w‖` at every `c ∈ P` and the column bound
  `∑_{c ∈ P} ‖D w (c)‖ ≤ L^{-d} (L + 2 d ε) ∑_l ‖w_l‖` (`norm_le_of_lineSumKernelBound`,
  `sum_filter_norm_le_of_lineSumKernelBound`). In the normalisation `L^{d/2 - 1}` of the averages of
  one-forms these are `L^{d/2} (1 + C ρ)` and `L^{-d/2} (1 + C ρ)`, `C = 16 d L^{d-1} / r²`.
* `exists_analyticOnNhd_fderiv_contourFamily_pairChart_smul`: at the background `s Y`, `s ∈ ℂ`,
  the linear part is holomorphic in `s` on the disk `|s| < r / ρ`, `ρ` a bound of `Y` on the
  double block (the chart reads `Y` there only,
  `stepNewAverageUnits_contourFamily_congr_doubleBlockLinks`, and `AnalyticOnNhd.fderiv`). The
  radius `r₂` of this theorem and the radius `r₁` of the kernel bounds above are independent;
  with `r := min r₁ r₂`, the kernel bounds at `|s| ρ ≤ r / 4` and the holomorphy on `|s| < r / ρ`
  are the hypotheses of Cauchy's estimate in `s`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A) in
/-- **The kernel bound of one step at a complex background small on the double block**: for
`L ≥ 2` and finite-dimensional `A` there is `r > 0` such that for every threshold `M₀` of the
flat step (`2 (R + 1) ≤ L M₀`, `R = coarsePlaquetteRadius`), every torus `M ≥ M₀`, every coarse
link `c` and every complex field `Y` with `‖Y_l‖ ≤ ρ ≤ r / 4` on the double block of `c`, the
derivative `D` at `z = 0` of the pair chart at `Y` satisfies
`‖D w‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ + ε L^{-d} ∑_{B(c₋) ∪ B(c₊)} ‖w‖`,
`ε = (8 / r²) ρ L^d`. -/
theorem exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A) (ρ : ℝ), 0 ≤ ρ → ρ ≤ r / 4 →
        (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ ρ) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                  A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              8 / r ^ 2 * ρ * (L : ℝ) ^ Fintype.card ι *
                (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                  ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r, hr, Hloc⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le (ι := ι) A L
  obtain ⟨r₂, -, B, -, Hflat⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  refine ⟨r, hr, fun M₀ hM₀ M _ hM c Y ρ hρ0 hρ hY w ↦ ?_⟩
  have h1 := Hloc M c Y ρ hρ0 hρ hY w
  have h2 := norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_zero_apply_le
    (Hflat M₀ hM₀) hM c w
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  set D₁ := fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
      (expField z * expField Y) c *
      (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) 0 w
    with hD₁
  set D₀ := fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField 0)
      (expField z * expField 0) c *
      (stepNewAverageUnits contourFamily L M (expField 0) (expField 0) c)⁻¹ : Aˣ) : A))) 0 w
    with hD₀
  calc ‖D₁‖ = ‖D₀ + (D₁ - D₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖D₀‖ + ‖D₁ - D₀‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h2 h1
    _ = _ := by rw [mul_assoc (8 / r ^ 2 * ρ), mul_inv_cancel_left₀ hLd.ne']

variable (A) in
/-- **Rows and columns of one step at a complex background small on the double blocks**: with
`r` of `exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock`,
for a set `P` of coarse links and a complex field `Y` with `‖Y_l‖ ≤ ρ ≤ r / 4` on the double
block of every `c ∈ P`, the derivatives `D_c` at `z = 0` of the pair charts at `Y` satisfy
`‖D_c w‖ ≤ (L + 2 d ε) ‖w‖` for `c ∈ P` and `∑_{c ∈ P} ‖D_c w‖ ≤ L^{-d} (L + 2 d ε) ∑_l ‖w_l‖`,
`ε = (8 / r²) ρ L^d`. -/
theorem exists_norm_fderiv_contourFamily_pairChart_rows_cols_le_of_doubleBlock
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (P : LatticeLink (ι → ZMod M) ι → Prop) [DecidablePred P]
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A) (ρ : ℝ), 0 ≤ ρ → ρ ≤ r / 4 →
        (∀ c, P c → ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ ρ) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          (∀ c, P c →
            ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                  A))) 0 w‖ ≤
              (L + 2 * Fintype.card ι * (8 / r ^ 2 * ρ * (L : ℝ) ^ Fintype.card ι)) * ‖w‖) ∧
          ∑ c ∈ Finset.univ.filter P,
            ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField z * expField Y) c *
                (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                  A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              (L + 2 * Fintype.card ι * (8 / r ^ 2 * ρ * (L : ℝ) ^ Fintype.card ι)) *
                ∑ l, ‖w l‖ := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock
      (ι := ι) A hL
  refine ⟨r, hr, fun M₀ hM₀ M _ hM P _ Y ρ hρ0 hρ hY w ↦ ⟨fun c hc ↦ ?_, ?_⟩⟩
  · have hε : 0 ≤ 8 / r ^ 2 * ρ * (L : ℝ) ^ Fintype.card ι := by positivity
    have hv := norm_le_of_lineSumKernelBound hε (w := w)
      (v := fun c' ↦ if c' = c then fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
            0 w else 0) fun c' ↦ by
      by_cases h : c' = c
      · simp only [h, ite_true]
        exact H M₀ hM₀ M hM c Y ρ hρ0 hρ (hY c hc) w
      · simp only [h, ite_false, norm_zero]
        have hL0 : (0 : ℝ) ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
        exact add_nonneg
          (mul_nonneg hL0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (mul_nonneg hε (mul_nonneg hL0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    have h := norm_le_pi_norm (fun c' ↦ if c' = c then fderiv ℂ
      (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
            0 w else 0) c
    simp only [ite_true] at h
    exact h.trans hv
  · have hε : 0 ≤ 8 / r ^ 2 * ρ * (L : ℝ) ^ Fintype.card ι := by positivity
    exact sum_filter_norm_le_of_lineSumKernelBound hε P (w := w)
      (v := fun c ↦ fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField z * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
            0 w)
      fun c hc ↦ H M₀ hM₀ M hM c Y ρ hρ0 hρ (hY c hc) w

variable (A L) in
/-- **One step at the background `s Y` is holomorphic in `s`**: there is `r > 0` (that of
`exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart`) such that on every
torus, at every coarse link `c`, for every complex field `Y` with `‖Y_l‖ ≤ ρ` on the double block
of `c` (`ρ > 0`) and every direction `w`, the derivative at `z = 0` of the pair chart at the
background `s Y` applied to `w` is holomorphic in `s ∈ ℂ` on the disk `|s| < r / ρ`: the chart at
`c` reads `Y` on the double block only, where `s Y` stays in the ball of holomorphy of the pair
chart. -/
theorem exists_analyticOnNhd_fderiv_contourFamily_pairChart_smul :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
      (Y : LatticeLink (ι → ZMod (L * M)) ι → A) (ρ : ℝ), 0 < ρ →
      (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ ρ) →
      ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
        AnalyticOnNhd ℂ (fun s : ℂ ↦ fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField (s • Y))
            (expField z * expField (s • Y)) c *
            (stepNewAverageUnits contourFamily L M (expField (s • Y)) (expField (s • Y)) c)⁻¹ :
              Aˣ) : A))) 0 w) (Metric.ball 0 (r / ρ)) := by
  obtain ⟨r, hr, H⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  refine ⟨r, hr, fun M _ c Y ρ hρ hY w ↦ ?_⟩
  classical
  obtain ⟨hf₀, -⟩ := H M c
  obtain ⟨f, hfdef⟩ : ∃ f : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A) → A, f = fun Yz ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Yz.1)
          (expField Yz.2 * expField Yz.1) c *
          (stepNewAverageUnits contourFamily L M (expField Yz.1) (expField Yz.1) c)⁻¹ : Aˣ) :
            A)) := ⟨_, rfl⟩
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := by
    rw [hfdef]
    exact hf₀
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A),
      ∀ v l, P v l = if l ∈ LargeField.doubleBlockLinks L M c then v l else 0 :=
    ⟨ContinuousLinearMap.pi fun l ↦
      if l ∈ LargeField.doubleBlockLinks L M c then ContinuousLinearMap.proj l else 0,
      fun v l ↦ by
        by_cases hl : l ∈ LargeField.doubleBlockLinks L M c <;> simp [hl]⟩
  have hPl : ∀ v, ∀ l ∈ LargeField.doubleBlockLinks L M c, v l = P v l := fun v l hl ↦ by
    simp [hP, hl]
  have hloc : ∀ Y₁ z : LatticeLink (ι → ZMod (L * M)) ι → A, f (Y₁, z) = f (P Y₁, z) := by
    intro Y₁ z
    have hY₁ : ∀ l ∈ LargeField.doubleBlockLinks L M c, expField Y₁ l = expField (P Y₁) l :=
      fun l hl ↦ Units.ext (by rw [coe_expField, coe_expField, hPl Y₁ l hl])
    rw [hfdef]
    dsimp only
    rw [stepNewAverageUnits_contourFamily_congr_doubleBlockLinks (V₀ := expField Y₁)
        (V := expField z * expField Y₁) (V₀' := expField (P Y₁))
        (V' := expField z * expField (P Y₁))
        fun l hl ↦ ⟨hY₁ l hl, by rw [Pi.mul_apply, Pi.mul_apply, hY₁ l hl]⟩,
      stepNewAverageUnits_contourFamily_congr_doubleBlockLinks (V₀ := expField Y₁)
        (V := expField Y₁) (V₀' := expField (P Y₁)) (V' := expField (P Y₁))
        fun l hl ↦ ⟨hY₁ l hl, hY₁ l hl⟩]
  have hPY : ‖P Y‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).2 fun l ↦ by
    rw [hP]
    split_ifs with hl
    · exact hY l hl
    · rw [norm_zero]
      exact hρ.le
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) (r / ρ),
      (s • P Y, (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) ∈ Metric.ball 0 r := by
    intro s hs
    rw [mem_ball_zero_iff] at hs ⊢
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul]
    calc ‖s‖ * ‖P Y‖ ≤ ‖s‖ * ρ := mul_le_mul_of_nonneg_left hPY (norm_nonneg _)
      _ < r / ρ * ρ := mul_lt_mul_of_pos_right hs hρ
      _ = r := div_mul_cancel₀ r hρ.ne'
  have han : AnalyticOnNhd ℂ (fun s : ℂ ↦ fderiv ℂ f (s • P Y, 0)
      (ContinuousLinearMap.inr ℂ (LatticeLink (ι → ZMod (L * M)) ι → A)
        (LatticeLink (ι → ZMod (L * M)) ι → A) w)) (Metric.ball 0 (r / ρ)) := fun s hs ↦ by
    have h1 : AnalyticAt ℂ (fderiv ℂ f) (s • P Y, 0) := hf.fderiv _ (hmem s hs)
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦
        (s • P Y, (0 : LatticeLink (ι → ZMod (L * M)) ι → A))) s :=
      (analyticAt_id.smul analyticAt_const).prod analyticAt_const
    have h3 : AnalyticAt ℂ (fun s' : ℂ ↦ fderiv ℂ f (s' • P Y, 0)) s :=
      h1.comp_of_eq h2 rfl
    exact ((ContinuousLinearMap.apply ℂ A (ContinuousLinearMap.inr ℂ
      (LatticeLink (ι → ZMod (L * M)) ι → A) (LatticeLink (ι → ZMod (L * M)) ι → A) w)).analyticAt
        _).comp h3
  refine han.congr Metric.isOpen_ball fun s hs ↦ ?_
  have hfun : (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField (s • Y))
        (expField z * expField (s • Y)) c *
        (stepNewAverageUnits contourFamily L M (expField (s • Y)) (expField (s • Y)) c)⁻¹ :
          Aˣ) : A))) = fun z ↦ f (s • P Y, z) := by
    funext z
    rw [← map_smul, ← hloc, hfdef]
  have hcomp : fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦ f (s • P Y, z)) 0 =
      (fderiv ℂ f (s • P Y, 0)).comp (ContinuousLinearMap.inr ℂ _ _) :=
    ((hf _ (hmem s hs)).differentiableAt.hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right (s • P Y) 0)).fderiv
  rw [hfun, hcomp, ContinuousLinearMap.comp_apply]

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock

/-- info:
'LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_rows_cols_le_of_doubleBlock' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_rows_cols_le_of_doubleBlock

/-- info:
'LatticeGauge.exists_analyticOnNhd_fderiv_contourFamily_pairChart_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticOnNhd_fderiv_contourFamily_pairChart_smul
