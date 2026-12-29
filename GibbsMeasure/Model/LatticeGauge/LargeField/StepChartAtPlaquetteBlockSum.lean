/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairTower
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepBackgroundLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLoops
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto

/-!
# The linear part of one step at a background with the plaquette bound (109)

T. Bałaban, CMP 98 (1985) 17, (109), (121), (124), PDF pp. 34, 36, 39, for the step of CMP 109
(0.4) with its contour family: on Hermitian directions, the `ℂ`-derivative at `0` of the chart of
one step at a background whose plaquettes on the double block of the link are small is the
block-sum average of the step at that background.

* `norm_pathHolonomy_blockLoopWord_unitaryField_sub_one_le` — the loops of a link-small field.
* `coe_stepBlockSumAverage_frameConjInv_inv_apply_of_eqOn` — the block-sum average at a background
  equal on the double block to a gauge transform.
* `exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_conj_of_plaquette_le` — the derivative of
  the chart transported to a link-small background.
* `exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_stepBlockSumAverage` — the derivative on
  Hermitian directions is the block-sum average.
-/

@[expose] public section

open Complex Metric NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The loops of the double-contour average of a link-small Hermitian field**: if every
`‖Z_l‖ ≤ ε`, every loop of the average from any point is within `exp (2 (d + 1) L ε) − 1` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_unitaryField_sub_one_le {M : ℕ}
    (Z : LatticeLink (ι → ZMod M) ι → A) (hZ : fieldStar Z = Z) {ε : ℝ} (hε : 0 ≤ ε)
    (hZε : ∀ l, ‖Z l‖ ≤ ε) (y : ι → ZMod M) (μ : ι) {L : ℕ}
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (unitaryField Z hZ) y (blockLoopWord L μ t.2.1 t.2.2) :
        unitary A) : A) - 1‖ ≤ Real.exp ((2 * (Fintype.card ι + 1) * L : ℕ) * ε) - 1 := by
  rw [coe_pathHolonomy_unitaryField]
  refine (norm_pathHolonomy_expField_sub_one_le _ Z y _ hZε).trans
    (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hε)) 1)
  exact_mod_cast length_blockLoopWord_le_of_mem ht μ

/-- **One step of the block-sum average at a background equal on the double block to a gauge
transform** (the locality `stepBlockSumAverage_apply_congr_background` and the covariance
`coe_stepBlockSumAverage_gaugeTransform_apply`): if `W = h · V₀` on the links with both ends in the
two blocks of `c` and the coordinates of `c` at `V₀` and at `h · V₀` are differentiable, then
`Q^B(W) (Ad(h) w) (c) = Ad(h(y)) Q^B(V₀) w (c)`, `y` the centre of the block of the site of `c`. -/
theorem coe_stepBlockSumAverage_frameConjInv_inv_apply_of_eqOn {L M : ℕ} [NeZero L] [NeZero M]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (h : (ι → ZMod (L * M)) → unitary A) {V₀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {c : LatticeLink (ι → ZMod M) ι}
    (hW : ∀ l ∈ LargeField.doubleBlockLinks L M c,
      W l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l)
    (hdV : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V₀ Y c) 0)
    (hdV' : DifferentiableAt ℝ (fun Y ↦ stepCoord L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀) Y c) 0)
    (w : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    (stepBlockSumAverage F W (frameConjInv (fun x ↦ (h x)⁻¹) w) c : A) =
      unitaryConj (h (torusBlockCenter L M c.site)) (stepBlockSumAverage F V₀ w c) := by
  have hloc : stepBlockSumAverage F W (frameConjInv (fun x ↦ (h x)⁻¹) w) c =
      stepBlockSumAverage F
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀)
        (frameConjInv (fun x ↦ (h x)⁻¹) w) c :=
    stepBlockSumAverage_apply_congr_background hF (fun l h1 h2 ↦ hW l (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2⟩)) _
  rw [hloc, coe_stepBlockSumAverage_gaugeTransform_apply F h rfl hdV hdV',
    frameConjInv_frameConjInv_inv]

variable (A) in
/-- **The derivative of the chart of one step at a background with the plaquette bound (109) is
conjugate to the derivative at a link-small background**: the transport
`exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` differentiated at `0`,
`D_0 Q(V₀, ·, c) v = h(y)⁻¹ D_0 Q(e^{iY}, ·, c) v^h h(y)`, `y` the centre of the block of `c`. -/
theorem exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_conj_of_plaquette_le (L : ℕ)
    [NeZero L] :
    ∃ r₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α →
      π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ r₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ (h : (ι → ZMod (L * M)) → unitary A) (Y : LatticeLink (ι → ZMod (L * M)) ι → A),
        fieldStar Y = Y ∧ ‖Y‖ ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ∧
        (∀ l ∈ LargeField.doubleBlockLinks L M c, exp (I • Y l) =
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :
            unitary A) : A)) ∧
        ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A,
          fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                (expField z * (Unitary.toUnits ∘ V₀)) c *
                (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                  (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 v =
            ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) *
              fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L) M Y z c) 0
                (fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A)) *
              (h (torusBlockCenter L M c.site) : A) := by
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨r₀, hr₀, HT⟩ := exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (ι := ι) A L
  refine ⟨min r₀ (ra / 2), lt_min hr₀ (half_pos hra), fun M _ hM4 c V₀ α hα hsmall hplaq ↦ ?_⟩
  obtain ⟨h, Y, hYs, hYn, hYdb, hev⟩ :=
    HT M hM4 c V₀ α hα (hsmall.trans (min_le_left _ _)) hplaq
  have hYm : ‖Y‖ ≤ ra / 2 := hYn.trans (hsmall.trans (min_le_right _ _))
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
        ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
          (ContinuousLinearMap.proj l), fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) * a *
        (h (torusBlockCenter L M c.site) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((star (h (torusBlockCenter L M c.site)) : unitary A) :
        A)).comp ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L M c.site) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hEq : ∀ v ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField (T v) * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) :=
    fun v hv ↦ by
      have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
        funext (hT v)
      rw [hev v hv, hAd, hTv]
  have hmem : (Y, T 0) ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
    rw [mem_ball_zero_iff, Prod.norm_mk, map_zero T, norm_zero]
    exact max_lt (hYm.trans_lt (half_lt_self hra)) hra
  have h1 := (((Ha M c).1 _ hmem).differentiableAt.hasFDerivAt.comp (T 0)
    (hasFDerivAt_prodMk_right Y (T 0))).differentiableAt.hasFDerivAt
  have hD0 := ((Ad.hasFDerivAt.comp (T 0) h1).comp 0 T.hasFDerivAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) fun v hv ↦ hEq v hv)
  refine ⟨h, Y, hYs, hYn, hYdb, fun v ↦ ?_⟩
  rw [hD0.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    funext (hT v)
  rw [hAd, map_zero T, hTv]
  rfl

variable (A) in
/-- **On Hermitian directions, the `ℂ`-derivative of the chart of one step at a background with the
plaquette bound (109) is the block-sum average** (CMP 98 (124), PDF p. 39, at such a background):
there is `α₁ > 0` such that for every `M ≥ 4`, coarse link `c`, unitary background `V₀` whose
plaquettes with all corners in the two blocks of `c` are within `α ≤ α₁` of `1`, and every
Hermitian field `w`, `D_0 Q(V₀, ·, c) w = Q^B(V₀) w (c)`. -/
theorem exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_stepBlockSumAverage (L : ℕ)
    [NeZero L] :
    ∃ α₁ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₁ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∀ w : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A,
        fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (expField z * (Unitary.toUnits ∘ V₀)) c *
              (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 (fun l ↦ (w l : A)) =
          (stepBlockSumAverage contourFamily V₀ w c : A) := by
  obtain ⟨r₀, hr₀, HD⟩ :=
    exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨rK, hrK, HK⟩ := exists_fderiv_stepChartAt_apply_eq_stepBlockSumAverage (ι := ι) A
  obtain ⟨rs, hrs, Hs⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min 1 (min rK rs) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ lt_min one_pos (lt_min hrK hrs)
  have hq1 : q ≤ 1 := hq ▸ min_le_left _ _
  have hqr : q ≤ min rK rs := hq ▸ min_le_right _ _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = q / (4 * (D + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := hε₁ ▸ div_pos hq0 (by positivity)
  have hloop : ∀ ε, 0 ≤ ε → ε ≤ ε₁ → Real.exp (D * ε) - 1 < min rK rs := by
    intro ε hε0 hε
    have h2 : D * ε ≤ D * ε₁ := mul_le_mul_of_nonneg_left hε hD0
    have h3 : D * ε₁ ≤ q / 4 := by
      rw [hε₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hx0 : 0 ≤ D * ε := mul_nonneg hD0 hε0
    have hx1 : D * ε ≤ 1 := by linarith
    have he := Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, hx1⟩)
    rw [abs_of_nonneg hx0] at he
    linarith [le_abs_self (Real.exp (D * ε) - 1)]
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  obtain ⟨mm, hmm⟩ : ∃ mm : ℝ, mm = min r₀ ε₁ := ⟨_, rfl⟩
  have hmm0 : 0 < mm := hmm ▸ lt_min hr₀ hε₁0
  have hmr₀ : mm ≤ r₀ := hmm ▸ min_le_left _ _
  have hmε : mm ≤ ε₁ := hmm ▸ min_le_right _ _
  refine ⟨mm / (π / 2 * Kr + 1), div_pos hmm0 hden, fun M _ hM4 c V₀ α hα hαα₁ hplaq w ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ mm := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ mm :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (mm / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₁ hden.le
        _ = mm := mul_div_cancel₀ mm hden.ne'
    nlinarith
  obtain ⟨h, Y, hYs, hYn, hYdb, hder⟩ := HD M hM4 c V₀ α hα (hKa.trans hmr₀) hplaq
  have hYε : ‖Y‖ ≤ ε₁ := hYn.trans (hKa.trans hmε)
  have hloops : ∀ (y : ι → ZMod (L * M)) (μ : ι)
      (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)), t ∈ loopIndex L →
      ‖((pathHolonomy (Pi.single · 1) (unitaryField Y hYs) y (blockLoopWord L μ t.2.1 t.2.2) :
        unitary A) : A) - 1‖ < min rK rs := fun y μ _ ht ↦ by
    have h4 := norm_pathHolonomy_blockLoopWord_unitaryField_sub_one_le Y hYs (norm_nonneg Y)
      (fun l ↦ norm_le_pi_norm Y l) y μ ht
    rw [← hD] at h4
    exact h4.trans_lt (hloop _ (norm_nonneg Y) hYε)
  have hVh : ∀ t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool), t ∈ loopIndex L →
      pathHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀)
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
        pathHolonomy (Pi.single · 1) (unitaryField Y hYs) (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) := fun _ ht ↦
    pathHolonomy_congr fun l hl ↦ by
      have hm := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hdb : l ∈ LargeField.doubleBlockLinks L M c := by
        simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm
      exact Subtype.ext (by rw [coe_unitaryField]; exact (hYdb l hdb).symm)
  have hdV' : DifferentiableAt ℝ (fun Y' ↦ stepCoord L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀) Y' c) 0 :=
    (Hs (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀) c
      fun _ ht ↦ by
        rw [hVh _ ht]
        exact (hloops _ _ _ ht).trans_le (min_le_right _ _)).differentiableAt
  have hdV : DifferentiableAt ℝ (fun Y' ↦ stepCoord L M V₀ Y' c) 0 :=
    (Hs V₀ c fun _ ht ↦ by
      rw [← norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one h V₀
        (torusBlockCenter L M c.site) c.dir ht, hVh _ ht]
      exact (hloops _ _ _ ht).trans_le (min_le_right _ _)).differentiableAt
  have hb := coe_stepBlockSumAverage_frameConjInv_inv_apply_of_eqOn
    (isContourChoice_contourFamily (ι := ι)) h (V₀ := V₀) (W := unitaryField Y hYs) (c := c)
    (fun l hl ↦ Subtype.ext (by rw [coe_unitaryField]; exact hYdb l hl)) hdV hdV' w
  have hK : fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L) M Y z c) 0
      (fun l ↦ (frameConjInv (fun x ↦ (h x)⁻¹) w l : A)) =
        (stepBlockSumAverage contourFamily (unitaryField Y hYs)
          (frameConjInv (fun x ↦ (h x)⁻¹) w) c : A) :=
    HK contourFamily (L := L) (M := M) (fun l ↦ ⟨Y l, congrFun hYs l⟩)
      (fun _ _ ht ↦ (hloops _ _ _ ht).trans_le (min_le_left _ _)) _ c
  have hTw : (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
      (h l.site : A) * (w l : A) * ((star (h l.site) : unitary A) : A)) =
        fun l ↦ (frameConjInv (fun x ↦ (h x)⁻¹) w l : A) := funext fun l ↦ by
    rw [coe_frameConjInv_apply, inv_inv, Unitary.coe_star]
  have hconj : ∀ (u : unitary A) (x : A),
      ((star u : unitary A) : A) * ((u : A) * x * star (u : A)) * (u : A) = x := fun u x ↦ by
    rw [Unitary.coe_star]
    calc star (u : A) * ((u : A) * x * star (u : A)) * (u : A) =
          (star (u : A) * (u : A)) * x * (star (u : A) * (u : A)) := by simp only [mul_assoc]
      _ = x := by rw [Unitary.star_mul_self_of_mem u.2, one_mul, mul_one]
  rw [hder, hTw, hK, hb, unitaryConj_apply]
  exact hconj _ _

end LatticeGauge

/-- info:
'LatticeGauge.norm_pathHolonomy_blockLoopWord_unitaryField_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomy_blockLoopWord_unitaryField_sub_one_le

/-- info:
'LatticeGauge.coe_stepBlockSumAverage_frameConjInv_inv_apply_of_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_stepBlockSumAverage_frameConjInv_inv_apply_of_eqOn

/-- info:
'LatticeGauge.exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_conj_of_plaquette_le' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_conj_of_plaquette_le

/-- info:
'LatticeGauge.exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_stepBlockSumAverage' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_stepNewAverageUnits_pairChart_apply_eq_stepBlockSumAverage
