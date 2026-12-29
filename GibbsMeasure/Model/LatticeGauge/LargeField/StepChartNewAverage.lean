/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.ComplexLinkStep
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification

/-!
# The new average of one step of (0.4) is a normalised step chart

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125); CMP 109 (1987) 249, (0.4): the new
average of one step at the flat background, built on the root average (0.4) of the axis-ordered
contours (`stepNewAverageUnits contourFamily L M 1`), satisfies every field of `IsStepChart`, with
the radius and the bound depending on `d`, `L ≥ 2` and `A` only, for every threshold `M₀` with
`2 (R + 1) ≤ L M₀` (`R = coarsePlaquetteRadius`; the fine torus of side `L M` carries the
plaquette ball of the chart). It is the witness of the bundle at the flat background, and through
`structureNewCoordC_one_eq_towerStepUnits` its composite is the carrier's (0.4) chart.

## Main statements

* `stepChart_stepNewAverageUnits_eq_towerNewCoordC`: the logarithmic chart of one step is the
  continued chart `towerNewCoordC` of depth `1`.
* `exists_exp_localLog_stepNewAverageUnits_one` ((s1′)): on a ball uniform in the torus the step
  stays in the principal domain of `log` (the step is a gauge transform of `exp (i coarseLogC z)`
  by `exp (-α′)` with `α′` small, `exists_stepNewAverageUnits_gaugeTransform`, and `coarseLogC z`
  is small, `exists_norm_coarseLogC_le`).
* `isStepChart_stepNewAverageUnits`: the instance. (s1) from the depth-1 chart on the curl-aware
  ball (`exists_towerNewCoordC_curlBall_level`; the sup ball of radius `r₀ / (4 L²)` lies inside);
  (s2) from `fderiv_towerNewCoordC_one` and the line-sum formula
  `towerBlockSumAverage_one_realPart_add_imaginaryPart`; (s3) from
  `stepNewAverageUnits_apply_congr` (the block average reads the two blocks, the contours from a
  block centre stay in the block).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- **The logarithmic chart of one step of the new averages at the flat background is the
continued chart of depth `1`** (`towerNewCoordC_one_eq_towerStepUnits` at `K = 1`, `i = 0`). -/
theorem stepChart_stepNewAverageUnits_eq_towerNewCoordC (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (M : ℕ) :
    (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A (stepNewAverageUnits F L M 1 (expField z) c : A))) =
      towerNewCoordC (L := L) (N := M) (K := 1) F 1 0 := by
  funext z c
  rw [towerNewCoordC_one_eq_towerStepUnits F (Nat.zero_le 1) z,
    towerStepUnits_of_lt _ _ Nat.zero_lt_one, towerStepUnits_self]
  rfl

omit [Fintype ι] [NeZero L] in
/-- **The sup norm controls the curl**: `‖curl z (p)‖ ≤ 4 ‖z‖`. -/
theorem norm_curlC_le_four_mul_norm {X : Type*} [AddCommGroup X] [Fintype X] [Fintype ι]
    (e : ι → X) (z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ‖curlC e z p‖ ≤ 4 * ‖z‖ := by
  rw [curlC_eq_sub]
  have t1 := norm_sub_le (z ⟨p.site, p.dir1⟩ + z ⟨p.site + e p.dir1, p.dir2⟩ -
    z ⟨p.site + e p.dir2, p.dir1⟩) (z ⟨p.site, p.dir2⟩)
  have t2 := norm_sub_le (z ⟨p.site, p.dir1⟩ + z ⟨p.site + e p.dir1, p.dir2⟩)
    (z ⟨p.site + e p.dir2, p.dir1⟩)
  have t3 := norm_add_le (z ⟨p.site, p.dir1⟩) (z ⟨p.site + e p.dir1, p.dir2⟩)
  linarith [norm_le_pi_norm z ⟨p.site, p.dir1⟩, norm_le_pi_norm z ⟨p.site + e p.dir1, p.dir2⟩,
    norm_le_pi_norm z ⟨p.site + e p.dir2, p.dir1⟩, norm_le_pi_norm z ⟨p.site, p.dir2⟩]

variable (A L) in
/-- **(s1′) for one step of (0.4)**: there is `δ₀ > 0`, depending on `d`, `L` and `A` only, such
that on every torus, for a field `z` with links at most `δ₀`, the new average of one step at the
flat background of `exp (i z)` lies in the principal domain of the logarithm:
`exp (log S(exp (i z)) c) = S(exp (i z)) c`. -/
theorem exists_exp_localLog_stepNewAverageUnits_one :
    ∃ δ₀ > 0, ∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → A),
      (∀ l, ‖z l‖ ≤ δ₀) → ∀ c : LatticeLink (ι → ZMod M) ι,
        exp (localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField z) c : A)) =
          (stepNewAverageUnits contourFamily L M 1 (expField z) c : A) := by
  obtain ⟨τ, hτ, k, hk, C, hC, Hs⟩ := exists_stepNewAverageUnits_gaugeTransform (ι := ι) A L
  obtain ⟨ρc, hρc, Cc, hCc, Hcl⟩ := exists_norm_coarseLogC_le (ι := ι) A L
  obtain ⟨ρl, hρl, -, hlog⟩ := exists_ball_localLog A
  have hCS := linkStokesConstant_nonneg (ι := ι) L
  set CS := linkStokesConstant ι L with hCSdef
  set f : ℝ → ℝ := fun δ ↦ Real.exp (2 * (k * δ + C * (k * δ) ^ 2) +
    (L * δ + CS * (4 * δ + 16 * (4 * δ) ^ 2) + Cc * δ ^ 2)) - 1 with hf
  obtain ⟨δ₀, hδ₀, hfδ₀⟩ := exists_pos_lt_of_continuous (f := f) (by fun_prop) (by simp [hf]) hρl
  set δ₁ := min δ₀ (min τ (min ρc (1 / 16))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (lt_min hτ (lt_min hρc (by norm_num)))
  have hδ₁δ₀ : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ₁τ : δ₁ ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁ρ : δ₁ ≤ ρc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁16 : δ₁ ≤ 1 / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ₁, hδ₁0, fun M _ z hz c ↦ ?_⟩
  have h1' : Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) = 1 := by
    funext l
    exact map_one Unitary.toUnits
  have h1 : Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) =
      expField (0 : LatticeLink (ι → ZMod (L * M)) ι → A) := by
    rw [expField_zero, h1']
  obtain ⟨⟨α', hα', heq⟩, -, -⟩ := Hs contourFamily isContourChoice_contourFamily M 1 0 z 0 δ₁ 0
    hδ₁0.le hδ₁τ le_rfl hτ.le h1 (fun l ↦ by simpa using hδ₁0.le) hz (fun x ↦ by simp)
  have hg0 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x : ι → ZMod (L * M) ↦ (expUnit ((0 : (ι → ZMod (L * M)) → A) x))⁻¹) (expField z) =
      expField z := by
    have : (fun x : ι → ZMod (L * M) ↦ (expUnit ((0 : (ι → ZMod (L * M)) → A) x))⁻¹) = 1 := by
      funext x
      simp [expUnit_zero]
    rw [this, gaugeTransform_one]
  rw [h1', hg0] at heq
  have hval : (stepNewAverageUnits contourFamily L M 1 (expField z) c : A) =
      exp (-α' c.site) * exp (I • coarseLogC L M z c) *
        exp (-(-α' (c.target (Pi.single · 1)))) := by
    rw [heq, gaugeTransform_apply, Units.val_mul, Units.val_mul, coe_expUnit_inv, inv_inv,
      coe_expField, coe_expUnit, neg_neg]
  have hzn : ‖z‖ ≤ δ₁ := (pi_norm_le_iff_of_nonneg hδ₁0.le).2 hz
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * Fintype.card ι * L + 2 * L + 2 →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField z) p : Aˣ) : A) - 1‖ ≤
        4 * δ₁ + 16 * (4 * δ₁) ^ 2 := by
    intro p _
    have h := norm_plaquetteHolonomy_expField_sub_one_le_of_curlC (Pi.single · 1) z
      (η := 1) (r := 4 * δ₁) zero_le_one le_rfl (by linarith)
      (fun l ↦ by rw [one_mul]; linarith [hz l]) p
      (by rw [one_pow, one_mul]; exact (norm_curlC_le_four_mul_norm _ z p).trans (by linarith))
    simpa using h
  have hw := Hcl M z c δ₁ (4 * δ₁ + 16 * (4 * δ₁) ^ 2) hδ₁0.le hδ₁ρ (by positivity) hz hpl
  have hα : ∀ x, ‖α' x‖ ≤ k * δ₁ + C * (k * δ₁) ^ 2 := fun x ↦ by
    simpa using hα' x
  have hnorm : ‖(stepNewAverageUnits contourFamily L M 1 (expField z) c : A) - 1‖ < ρl := by
    rw [hval]
    refine (norm_exp_mul_exp_mul_exp_sub_one_le _ _ _).trans_lt (lt_of_le_of_lt ?_ hfδ₀)
    rw [hf]
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
    simp only [norm_neg, norm_smul, Complex.norm_I, one_mul]
    have h3 := hα c.site
    have h4 := hα (c.target (Pi.single · 1))
    have hmono : 2 * (k * δ₁ + C * (k * δ₁) ^ 2) +
        (L * δ₁ + CS * (4 * δ₁ + 16 * (4 * δ₁) ^ 2) + Cc * δ₁ ^ 2) ≤
        2 * (k * δ₀ + C * (k * δ₀) ^ 2) +
        (L * δ₀ + CS * (4 * δ₀ + 16 * (4 * δ₀) ^ 2) + Cc * δ₀ ^ 2) := by
      gcongr
    linarith
  exact (hlog _ hnorm).1

variable (A L) in
/-- **The new average of one step of (0.4) is a normalised step chart at the flat background**
(CMP 98 (63), (89), (105), (121)–(125); CMP 109 (0.4)): there are `r > 0` and `B ≥ 0`, depending
on `d`, `L ≥ 2` and `A` only, such that for every threshold `M₀` with `2 (R + 1) ≤ L M₀`
(`R = coarsePlaquetteRadius`) `S M = stepNewAverageUnits contourFamily L M 1` satisfies every
field of `IsStepChart L M₀`. -/
theorem isStepChart_stepNewAverageUnits [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      IsStepChart (ι := ι) (A := A) L M₀ (fun M ↦ stepNewAverageUnits contourFamily L M 1) r B := by
  obtain ⟨r₀, hr₀, Mb, hMb, Hc⟩ := exists_towerNewCoordC_curlBall_level (ι := ι) A L hL
  obtain ⟨δ₀, hδ₀, Hexp⟩ := exists_exp_localLog_stepNewAverageUnits_one (ι := ι) A L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  set r := min (r₀ / (4 * L ^ 2)) δ₀ with hr
  have hr0 : 0 < r := lt_min (by positivity) hδ₀
  have hrr₀ : r ≤ r₀ / (4 * L ^ 2) := min_le_left _ _
  have hrδ : r ≤ δ₀ := min_le_right _ _
  have key : ∀ (M : ℕ) [NeZero M], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        towerNewCoordC (L := L) (N := M) (K := 1) contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 0 0 = 0 ∧
        AnalyticAt ℂ (towerNewCoordC (L := L) (N := M) (K := 1) contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 0) z ∧
        ∀ c, ‖towerNewCoordC (L := L) (N := M) (K := 1) contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 0 z c‖ ≤ Mb := by
    intro M _ hN z hz
    set η : ℝ := (L : ℝ)⁻¹ with hη
    have hη0 : 0 < η := inv_pos.2 hL0
    have hLη : (L : ℝ) * η = 1 := by rw [hη, mul_inv_cancel₀ hL0.ne']
    have hσ : (L : ℝ) ^ (1 - 0) * η ≤ 1 := by rw [Nat.sub_zero, pow_one, hLη]
    have hZ₀ : fieldStar (ScaledSup.toFun
        (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L M 1) η hη0))) =
        ScaledSup.toFun (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L M 1) η hη0)) := by
      rw [ScaledSup.toFun_zero, map_zero]
    have hU1 : unitaryField (ScaledSup.toFun
        (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L M 1) η hη0))) hZ₀ = 1 := by
      funext l
      ext
      simp
    have hzn : ‖z‖ < r := mem_ball_zero_iff.1 hz
    have h4 : r₀ / (4 * L ^ 2) * (4 * L ^ 2) = r₀ := by field_simp
    have hZl : r ≤ r₀ * η := by
      refine hrr₀.trans ?_
      rw [hη, div_le_iff₀ (by positivity)]
      have : r₀ * (L : ℝ)⁻¹ * (4 * L ^ 2) = 4 * L * r₀ := by field_simp
      rw [this]
      nlinarith
    have hZp : 4 * r ≤ r₀ * η ^ 2 := by
      have : r₀ * η ^ 2 = r₀ / (4 * L ^ 2) * 4 := by rw [hη]; field_simp
      rw [this]
      linarith
    have hZc : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L M 1) η hη0) z‖ ≤ r₀ := by
      refine (CurlNorm.norm_le_iff hr₀.le).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
      · exact (norm_le_pi_norm z l).trans (hzn.le.trans hZl)
      · exact (norm_curlC_le_four_mul_norm _ z p).trans (by linarith)
    have H' := Hc contourFamily isContourChoice_contourFamily M 1 η hη0 hN 0 (Nat.zero_le 1) hσ
      0 hZ₀ (by rw [norm_zero]; exact hr₀.le) _ hZc
    rw [hU1] at H'
    refine ⟨H'.1, H'.2.1, fun c ↦ (H'.2.2 c).trans (le_of_eq ?_)⟩
    rw [Nat.sub_zero, pow_one, hLη, one_mul]
  have hchart (M : ℕ) (z : LatticeLink (ι → ZMod (L * M)) ι → A) :
      (fun c : LatticeLink (ι → ZMod M) ι ↦
        -(I • localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField z) c : A))) =
      towerNewCoordC (L := L) (N := M) (K := 1) contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 0 z :=
    congrFun (stepChart_stepNewAverageUnits_eq_towerNewCoordC (A := A) contourFamily M) z
  refine ⟨r, hr0, Mb, hMb, fun M₀ hM₀ ↦
    ⟨hr0, fun M _ hM z hz ↦ ?_, fun M _ hM z hz ↦ ?_, fun M _ hM ↦ ?_,
    fun M _ hM z hz c ↦ ?_, fun M _ hM z c ↦ ?_, fun M _ hM W W' c hW ↦ ?_⟩⟩
  · rw [stepChart_stepNewAverageUnits_eq_towerNewCoordC (A := A) contourFamily M]
    exact (key M (hM₀.trans (Nat.mul_le_mul_left L hM)) z hz).2.1
  · rw [hchart M z]
    exact (pi_norm_le_iff_of_nonneg hMb).2
      (key M (hM₀.trans (Nat.mul_le_mul_left L hM)) z hz).2.2
  · rw [hchart M 0]
    exact (key M (hM₀.trans (Nat.mul_le_mul_left L hM)) 0 (mem_ball_self hr0)).1
  · exact Hexp M z (fun l ↦ ((norm_le_pi_norm z l).trans (mem_ball_zero_iff.1 hz).le).trans hrδ) c
  · rw [stepChart_stepNewAverageUnits_eq_towerNewCoordC (A := A) contourFamily M]
    refine (congrFun (fderiv_towerNewCoordC_one (A := A) contourFamily M 1 (Nat.zero_le 1) z)
      c).trans ?_
    refine (towerBlockSumAverage_one_realPart_add_imaginaryPart (Nat.zero_le 1) z c).trans ?_
    congr 1
    · push_cast
      simp
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : towerIndex L M 1 0 x = torusBlockIndex L M x :=
        towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := M) 0 x
      have hiff : Multiscale.blockCorner L (1 - 0) x = towerCorner L M 1 0 c.site ↔
          torusBlockIndex L M x = c.site := by
        rw [blockCorner_eq_towerCorner_towerIndex (Nat.zero_le 1) x]
        exact ((towerCorner_injective (ι := ι) (L := L) (N := M) (K := 1)
          (Nat.zero_le 1)).eq_iff).trans (Iff.of_eq (congrArg (· = c.site) hx))
      by_cases h : torusBlockIndex L M x = c.site
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
        exact Finset.sum_congr (by simp) fun t _ ↦ rfl
      · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  · refine stepNewAverageUnits_apply_congr contourFamily (fun l hl ↦ hW l ?_)
      fun z hz n hn Γ hΓ l hl ↦ ⟨rfl, hW l ?_⟩
    · have h := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
      have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
      simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl
      · exact ⟨Or.inl hb.1, Or.inl hb.2⟩
      · exact ⟨Or.inr hb.1, Or.inr hb.2⟩

end LatticeGauge
