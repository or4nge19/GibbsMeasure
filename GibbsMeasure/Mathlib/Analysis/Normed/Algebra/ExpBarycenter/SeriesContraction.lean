/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Exp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Uniform
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction

/-!
# The quantitative logarithmic mean contraction

The logarithmic iteration of YM3/YM3_main.tex @5d883a6, I-3-29 and I-3-32
(L1584–1608), in a Banach algebra. The diameter threshold, ball radius and contraction
constant are the printed `1/40`, `1/8` and `2/5`, uniformly in the number of inputs.
-/

@[expose] public section

open Finset Metric Filter Topology

namespace NormedSpace

variable {𝕂 A ι : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- A rational majorant with enough precision for the printed mean contraction. -/
theorem _root_.Real.exp_one_eighth_le : Real.exp (1 / 8) ≤ 91 / 80 := by
  have h := Real.exp_bound (x := 1 / 8) (by norm_num) (n := 3) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.1 h).2]

/-- Every logarithm used by the mean iteration on the printed ball lies in the
`1/6` convergence ball (YM3 I-3-28, L1567–1575). -/
theorem norm_mul_exp_neg_sub_one_lt_one_sixth {T Y : A}
    (hT : ‖T - 1‖ ≤ 1 / 40) (hY : ‖Y‖ ≤ 1 / 8) :
    ‖T * exp (-Y) - 1‖ < 1 / 6 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have he : Real.exp ‖-Y‖ ≤ 91 / 80 := by
    rw [norm_neg]
    exact (Real.exp_le_exp.2 hY).trans Real.exp_one_eighth_le
  have hprod : T * exp (-Y) - 1 = (T - 1) * exp (-Y) + (exp (-Y) - 1) := by
    noncomm_ring
  rw [hprod]
  calc ‖(T - 1) * exp (-Y) + (exp (-Y) - 1)‖
      ≤ ‖T - 1‖ * ‖exp (-Y)‖ + ‖exp (-Y) - 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ 1 / 40 * Real.exp ‖-Y‖ + (Real.exp ‖-Y‖ - 1) :=
      add_le_add (mul_le_mul hT (norm_exp_le_exp_norm' _) (norm_nonneg _) (by norm_num))
        (norm_exp_sub_one_le _)
    _ ≤ 1 / 40 * (91 / 80) + (91 / 80 - 1) := by linarith
    _ < 1 / 6 := by norm_num

/-- Cancellation of the identity with the linear term of the logarithm gives the
printed `2/5` contraction for each summand (YM3 I-3-32). -/
theorem norm_add_seriesLog_mul_exp_neg_sub_le {T Y Z : A}
    (hT : ‖T - 1‖ ≤ 1 / 40) (hY : ‖Y‖ ≤ 1 / 8) (hZ : ‖Z‖ ≤ 1 / 8) :
    ‖(Y - Z) + (seriesLog 𝕂 (T * exp (-Y)) - seriesLog 𝕂 (T * exp (-Z)))‖ ≤
      2 / 5 * ‖Y - Z‖ := by
  have he : Real.exp (max ‖-Z‖ ‖-Y‖) ≤ 91 / 80 := by
    rw [norm_neg, norm_neg]
    exact (Real.exp_le_exp.2 (max_le hZ hY)).trans Real.exp_one_eighth_le
  have hD : ‖(exp (-Y) - exp (-Z)) + (Y - Z)‖ ≤ (91 / 80 - 1) * ‖Y - Z‖ := by
    have hh := norm_exp_sub_sub_exp_sub_le (-Z) (-Y)
    have heq : (exp (-Y) - -Y) - (exp (-Z) - -Z) =
        (exp (-Y) - exp (-Z)) + (Y - Z) := by abel
    rw [heq, show -Y - -Z = -(Y - Z) by abel] at hh
    simp only [norm_neg] at hh he
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hD' : ‖exp (-Y) - exp (-Z)‖ ≤ 91 / 80 * ‖Y - Z‖ := by
    have hh := norm_sub_le ((exp (-Y) - exp (-Z)) + (Y - Z)) (Y - Z)
    rw [add_sub_cancel_right] at hh
    linarith
  have hTn : ‖T‖ ≤ 41 / 40 := by
    have hh := norm_le_norm_sub_add T 1
    rw [norm_one] at hh
    linarith
  have hM : ‖T * exp (-Y) - T * exp (-Z)‖ ≤ 41 / 40 * (91 / 80 * ‖Y - Z‖) := by
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul hTn hD' (norm_nonneg _) (by norm_num))
  have hlog := norm_seriesLog_sub_sub_seriesLog_sub_le (𝕂 := 𝕂)
    (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) < 1)
    (norm_mul_exp_neg_sub_one_lt_one_sixth hT hY).le
    (norm_mul_exp_neg_sub_one_lt_one_sixth hT hZ).le
  norm_num at hlog
  have hmul : ‖(T - 1) * (exp (-Y) - exp (-Z))‖ ≤
      1 / 40 * (91 / 80 * ‖Y - Z‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hT hD' (norm_nonneg _) (by norm_num))
  have heq : (Y - Z) +
      (seriesLog 𝕂 (T * exp (-Y)) - seriesLog 𝕂 (T * exp (-Z))) =
      ((seriesLog 𝕂 (T * exp (-Y)) - (T * exp (-Y) - 1)) -
        (seriesLog 𝕂 (T * exp (-Z)) - (T * exp (-Z) - 1))) +
      (T - 1) * (exp (-Y) - exp (-Z)) + ((exp (-Y) - exp (-Z)) + (Y - Z)) := by
    simp only [sub_mul, mul_sub, one_mul]
    abel
  rw [heq]
  apply (norm_add₃_le).trans
  have hn := norm_nonneg (Y - Z)
  linarith

variable [Fintype ι] [Nonempty ι]

/-- Averaging preserves the printed contraction constant independently of cardinality
(YM3 I-3-29, I-3-32). -/
theorem norm_seriesLog_meanMap_sub_le (T : ι → A) (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40)
    {Y Z : A} (hY : ‖Y‖ ≤ 1 / 8) (hZ : ‖Z‖ ≤ 1 / 8) :
    ‖(Y + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j * exp (-Y))) -
      (Z + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j * exp (-Z)))‖ ≤
        2 / 5 * ‖Y - Z‖ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card ι : ℝ)⁻¹ • ∑ _j : ι, (Y - Z) = Y - Z := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have heq : (Y + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j * exp (-Y))) -
      (Z + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j * exp (-Z))) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ j, ((Y - Z) +
        (seriesLog 𝕂 (T j * exp (-Y)) - seriesLog 𝕂 (T j * exp (-Z)))) := by
    rw [sum_add_distrib, smul_add, hc, sum_sub_distrib, smul_sub]
    abel
  rw [heq]
  exact norm_inv_card_smul_sum_le_of_forall_norm_le _
    fun j ↦ norm_add_seriesLog_mul_exp_neg_sub_le (hT j) hY hZ

/-- The mean iteration sends the printed closed `1/8` ball into itself
(YM3 I-3-28, L1595–1602). -/
theorem mapsTo_seriesLog_meanMap (T : ι → A) (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40) :
    Set.MapsTo (fun Y ↦ Y + (Fintype.card ι : ℝ)⁻¹ •
      ∑ j, seriesLog 𝕂 (T j * exp (-Y))) (closedBall 0 (1 / 8)) (closedBall 0 (1 / 8)) := by
  intro Y hY
  rw [mem_closedBall_zero_iff] at hY ⊢
  have h0 : ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j)‖ ≤ 1 / 39 := by
    apply norm_inv_card_smul_sum_le_of_forall_norm_le
    intro j
    have h := norm_seriesLog_le (𝕂 := 𝕂) ((hT j).trans_lt (by norm_num))
    apply h.trans
    exact (div_le_iff₀ (by linarith [hT j])).2 (by linarith [hT j])
  have hl := norm_seriesLog_meanMap_sub_le (𝕂 := 𝕂) T hT hY
    (by simp : ‖(0 : A)‖ ≤ 1 / 8)
  simp only [neg_zero, exp_zero, mul_one, zero_add, sub_zero] at hl
  have hn := norm_le_norm_sub_add
    (Y + (Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j * exp (-Y)))
    ((Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j))
  linarith

/-- The logarithmic mean equation has exactly one solution in the printed ball
(YM3 I-3-28, the contraction assertion). This does not yet identify its exponential
with `lieExpMean`. -/
theorem existsUnique_seriesLog_mean_eq_zero (T : ι → A)
    (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40) :
    ∃! Y : A, ‖Y‖ ≤ 1 / 8 ∧ ∑ j, seriesLog 𝕂 (T j * exp (-Y)) = 0 := by
  let f : A → A := fun Y ↦ Y + (Fintype.card ι : ℝ)⁻¹ •
    ∑ j, seriesLog 𝕂 (T j * exp (-Y))
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq (Y : A) : f Y = Y ↔ ∑ j, seriesLog 𝕂 (T j * exp (-Y)) = 0 := by
    simp only [f, add_eq_left, smul_eq_zero, inv_eq_zero, hcard, false_or]
  have hm : Set.MapsTo f (closedBall 0 (1 / 8)) (closedBall 0 (1 / 8)) :=
    mapsTo_seriesLog_meanMap (𝕂 := 𝕂) T hT
  have hlip : LipschitzOnWith (2 / 5) f (closedBall 0 (1 / 8)) :=
    lipschitzOnWith_iff_norm_sub_le.2 fun Y hY Z hZ ↦ norm_seriesLog_meanMap_sub_le (𝕂 := 𝕂) T hT
      (mem_closedBall_zero_iff.1 hY) (mem_closedBall_zero_iff.1 hZ)
  obtain ⟨Y, hY, hfix, huniq, -⟩ :=
    hlip.exists_unique_isFixedPt_mem_closedBall_of_mapsTo (by norm_num) (by norm_num) hm
  exact ⟨Y, ⟨mem_closedBall_zero_iff.1 hY, (heq Y).1 hfix⟩,
    fun Z hZ ↦ huniq Z (mem_closedBall_zero_iff.2 hZ.1) ((heq Z).2 hZ.2)⟩

/-- The solution has the printed `2 d` bound, for every `d ≤ 1/40` that bounds
the relative inputs (YM3 I-3-28, L1603–1608). -/
theorem norm_le_two_mul_of_seriesLog_mean_eq_zero (T : ι → A) {d : ℝ}
    (hd : d ≤ 1 / 40) (hT : ∀ j, ‖T j - 1‖ ≤ d) {Y : A} (hY : ‖Y‖ ≤ 1 / 8)
    (hzero : ∑ j, seriesLog 𝕂 (T j * exp (-Y)) = 0) : ‖Y‖ ≤ 2 * d := by
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans (hT (Classical.arbitrary ι))
  have h0 : ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j)‖ ≤ d / (1 - d) := by
    apply norm_inv_card_smul_sum_le_of_forall_norm_le
    intro j
    have h := norm_seriesLog_le (𝕂 := 𝕂) ((hT j).trans_lt (hd.trans_lt (by norm_num)))
    apply h.trans
    apply (div_le_div_iff₀ (by linarith [hT j]) (by linarith)).2
    nlinarith [hT j]
  have hl := norm_seriesLog_meanMap_sub_le (𝕂 := 𝕂) T (fun j ↦ (hT j).trans hd) hY
    (by simp : ‖(0 : A)‖ ≤ 1 / 8)
  simp only [hzero, smul_zero, add_zero, neg_zero, exp_zero, mul_one, zero_add,
    sub_zero] at hl
  have hn := norm_le_norm_sub_add Y
    ((Fintype.card ι : ℝ)⁻¹ • ∑ j, seriesLog 𝕂 (T j))
  have hfrac : d / (1 - d) ≤ 6 / 5 * d :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr hd)])
  linarith

variable [IsScalarTower ℝ 𝕂 A]

/-- The solution of the printed mean contraction is the existing exponential mean
at `⊤`; in particular its chooser uses the unique barycenter (YM3 I-3-28). -/
theorem lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero (T : ι → A)
    (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40) {Y : A} (hY : ‖Y‖ ≤ 1 / 8)
    (hzero : ∑ j, seriesLog 𝕂 (T j * exp (-Y)) = 0) :
    T ∈ lieExpMeanDomain (⊤ : Submodule 𝕂 A) ∧
      lieExpMean (⊤ : Submodule 𝕂 A) T = exp Y := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hYsmall : ‖Y‖ ≤ 1 / 20 := by
    have h := norm_le_two_mul_of_seriesLog_mean_eq_zero (𝕂 := 𝕂) T le_rfl hT hY hzero
    norm_num at h
    exact h
  have hrel (j : ι) : ‖T j * exp (-Y) - 1‖ ≤ 3 / 38 := by
    have he : Real.exp ‖-Y‖ ≤ 20 / 19 := by
      rw [norm_neg]
      exact (Real.exp_le_exp.2 hYsmall).trans Real.exp_one_div_twenty_lt.le
    have heq : T j * exp (-Y) - 1 = (T j - 1) * exp (-Y) + (exp (-Y) - 1) := by
      noncomm_ring
    rw [heq]
    calc ‖(T j - 1) * exp (-Y) + (exp (-Y) - 1)‖
        ≤ ‖T j - 1‖ * ‖exp (-Y)‖ + ‖exp (-Y) - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ 1 / 40 * Real.exp ‖-Y‖ + (Real.exp ‖-Y‖ - 1) :=
        add_le_add (mul_le_mul (hT j) (norm_exp_le_exp_norm' _) (norm_nonneg _)
          (by norm_num)) (norm_exp_sub_one_le _)
      _ ≤ 3 / 38 := by linarith
  have hX (j : ι) : ‖seriesLog 𝕂 (T j * exp (-Y))‖ < 1 / 8 := by
    apply (norm_seriesLog_le ((hrel j).trans_lt (by norm_num))).trans_lt
    apply lt_of_le_of_lt _ (by norm_num : (3 / 35 : ℝ) < 1 / 8)
    exact (div_le_iff₀ (by linarith [hrel j])).2 (by linarith [hrel j])
  have hTi (j : ι) : IsUnit (T j) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(T j - 1))
      (by rw [norm_neg]; exact (hT j).trans_lt (by norm_num))
    simpa using h
  have hb : IsLieExpBarycenter (⊤ : Submodule 𝕂 A) (1 / 8) T (exp Y) := by
    refine ⟨fun j ↦ seriesLog 𝕂 (T j * exp (-Y)), fun _ ↦ Submodule.mem_top,
      hX, fun j ↦ ?_, hzero⟩
    dsimp only
    rw [seriesLog_restrictScalars, exp_seriesLog_real ((hrel j).trans_lt (by norm_num)),
      mul_assoc, ← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero,
      mul_one]
  have hu (V : A) (hV : IsLieExpBarycenter (⊤ : Submodule 𝕂 A) (1 / 8) T V) :
      V = exp Y :=
    hV.isExpBarycenter.eq_of_le_one_eighth le_rfl hTi hb.isExpBarycenter
  exact ⟨mem_lieExpMeanDomain_of_unique hb hu, lieExpMean_eq_of_unique hb hu⟩

/-- Every nonempty finite family in the printed `1/40` ball is in the domain of
the existing mean, without a dimension-dependent smallness constant (YM3 I-3-28). -/
theorem mem_lieExpMeanDomain_top_of_norm_sub_one_le (T : ι → A)
    (hT : ∀ j, ‖T j - 1‖ ≤ 1 / 40) : T ∈ lieExpMeanDomain (⊤ : Submodule 𝕂 A) := by
  obtain ⟨Y, ⟨hY, hz⟩, -⟩ := existsUnique_seriesLog_mean_eq_zero (𝕂 := 𝕂) T hT
  exact (lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero T hT hY hz).1

/-- A family of units with relative diameter at most the printed `1/40` lies in
the domain of the existing mean. Only distances to one reference member are needed. -/
theorem mem_lieExpMeanDomain_top_of_relative_norm_le (V : ι → Aˣ) (j₀ : ι)
    (hV : ∀ j, ‖(V j : A) * ↑(V j₀)⁻¹ - 1‖ ≤ 1 / 40) :
    (fun j ↦ (V j : A)) ∈ lieExpMeanDomain (⊤ : Submodule 𝕂 A) := by
  let T : ι → A := fun j ↦ (V j : A) * ↑(V j₀)⁻¹
  obtain ⟨Y, ⟨hY, hz⟩, -⟩ := existsUnique_seriesLog_mean_eq_zero (𝕂 := 𝕂) T hV
  obtain ⟨r, hb, hu⟩ := isLieExpBarycenter_lieExpMean
    (lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero T hV hY hz).1
  refine mem_lieExpMeanDomain_of_unique (r := r)
    (V := lieExpMean (⊤ : Submodule 𝕂 A) T * (V j₀ : A)) ?_ ?_
  · obtain ⟨X, hg, hX, he, hs⟩ := hb
    refine ⟨X, hg, hX, fun j ↦ ?_, hs⟩
    have hh := congrArg (fun a : A ↦ a * (V j₀ : A)) (he j)
    simpa [T, mul_assoc] using hh
  · intro W hW
    obtain ⟨X, hg, hX, he, hs⟩ := hW
    have hh : IsLieExpBarycenter (⊤ : Submodule 𝕂 A) r T (W * ↑(V j₀)⁻¹) :=
      ⟨X, hg, hX, fun j ↦ by simp only [T, he j, mul_assoc], hs⟩
    have h := congrArg (fun a : A ↦ a * (V j₀ : A)) (hu _ hh)
    simpa [mul_assoc] using h

/-- The existing mean is holomorphic on the full printed open ball of normalized
families (YM3 I-3-28), uniformly in the number of inputs. -/
theorem analyticOnNhd_lieExpMean_top_norm_sub_one_lt
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B] :
    AnalyticOnNhd ℂ (lieExpMean (⊤ : Submodule ℂ B) : (ι → B) → B)
      {T | ∀ j, ‖T j - 1‖ < 1 / 40} := by
  let P : Set (ι → B) := {T | ∀ j, ‖T j - 1‖ < 1 / 40}
  have hP : IsOpen P := by
    have heq : P = ⋂ j, {T : ι → B | ‖T j - 1‖ < 1 / 40} := by
      ext T
      simp [P]
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt
      (((continuous_apply j).sub continuous_const).norm) continuous_const
  let f : B × (ι → B) → B := fun p ↦ p.1 + (Fintype.card ι : ℝ)⁻¹ •
    ∑ j, seriesLog ℂ (p.2 j * exp (-p.1))
  have han : AnalyticOnNhd ℂ f (closedBall 0 (1 / 8) ×ˢ P) := by
    intro p hp
    apply analyticAt_fst.add
    apply AnalyticAt.const_smul
    apply Finset.analyticAt_fun_sum
    intro j _
    have hprod : AnalyticAt ℂ (fun q : B × (ι → B) ↦ q.2 j * exp (-q.1)) p :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ B) j).analyticAt p.2
        |>.comp analyticAt_snd).mul
          ((exp_analytic (𝕂 := ℂ) (-p.1)).comp
            (f := fun q : B × (ι → B) ↦ -q.1) analyticAt_fst.neg)
    apply (analyticOnNhd_seriesLog ℂ _ ?_).comp hprod
    rw [mem_ball, dist_eq_norm]
    exact (norm_mul_exp_neg_sub_one_lt_one_sixth (hp.2 j).le
      (mem_closedBall_zero_iff.1 hp.1)).trans (by norm_num)
  obtain ⟨F, hF, hFan, -⟩ := exists_analyticOnNhd_fixedPoint (T := f) hP
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num : (2 / 5 : ℝ) < 1) han
    (fun T hT Y hY ↦ mapsTo_seriesLog_meanMap (𝕂 := ℂ) T (fun j ↦ (hT j).le) hY)
    (fun T hT Y hY Z hZ ↦ norm_seriesLog_meanMap_sub_le (𝕂 := ℂ) T
      (fun j ↦ (hT j).le) (mem_closedBall_zero_iff.1 hY) (mem_closedBall_zero_iff.1 hZ))
  have heq (T : ι → B) (hT : T ∈ P) : lieExpMean (⊤ : Submodule ℂ B) T = exp (F T) := by
    have hz := (hF T hT).2.1
    change F T + (Fintype.card ι : ℝ)⁻¹ •
      ∑ j, seriesLog ℂ (T j * exp (-(F T))) = F T at hz
    rw [add_eq_left, smul_eq_zero] at hz
    have hcard : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := by
      exact inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    exact (lieExpMean_top_eq_exp_of_seriesLog_mean_eq_zero T (fun j ↦ (hT j).le)
      (mem_closedBall_zero_iff.1 (hF T hT).1) (hz.resolve_left hcard)).2
  intro T hT
  apply ((exp_analytic (𝕂 := ℂ) (F T)).comp (hFan T hT)).congr
  filter_upwards [hP.mem_nhds hT] with S hS
  exact (heq S hS).symm

/-- The mean of a holomorphic family of units is holomorphic at every family with
relative diameter less than the printed `1/40` (YM3 I-3-28). -/
theorem analyticAt_lieExpMean_top_units
    {B E : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → ι → Bˣ) (j₀ : ι) {p : E}
    (hV : ∀ j, AnalyticAt ℂ (fun q ↦ (V q j : B)) p)
    (hd : ∀ j, ‖(V p j : B) * ↑(V p j₀)⁻¹ - 1‖ < 1 / 40) :
    AnalyticAt ℂ (fun q ↦ lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V q j : B))) p := by
  let T : E → ι → B := fun q j ↦ (V q j : B) * ↑(V q j₀)⁻¹
  have hTi (j : ι) : AnalyticAt ℂ (fun q ↦ T q j) p := by
    have hi := (analyticAt_inverse (𝕜 := ℂ) (V p j₀)).comp_of_eq (hV j₀) rfl
    apply ((hV j).mul hi).congr
    exact Eventually.of_forall fun q ↦ by
      change (V q j : B) * Ring.inverse (V q j₀ : B) = T q j
      rw [Ring.inverse_unit]
  have hT : AnalyticAt ℂ T p := AnalyticAt.pi hTi
  let P : Set (ι → B) := {S | ∀ j, ‖S j - 1‖ < 1 / 40}
  have hPT : ∀ᶠ q in 𝓝 p, T q ∈ P := by
    apply eventually_all.2
    intro j
    exact ((hTi j).continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (hd j))
  have han := (analyticOnNhd_lieExpMean_top_norm_sub_one_lt (B := B) (T p) hd).comp hT
  apply (han.mul (hV j₀)).congr
  filter_upwards [hPT] with q hq
  have hdom := mem_lieExpMeanDomain_top_of_norm_sub_one_le (𝕂 := ℂ) (T q)
    (fun j ↦ (hq j).le)
  have hh := lieExpMean_mul_right (V q j₀) hdom
  have heq : (fun j ↦ T q j * (V q j₀ : B)) = fun j ↦ (V q j : B) := by
    funext j
    simp [T, mul_assoc]
  rw [heq] at hh
  exact hh.symm

end NormedSpace
