/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningIterateCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockLinksCombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwistChart

/-!
# Sharp straightening estimates from local plaquette bounds

The existing comb gauge transports the sharp linear bound and quadratic remainder to
arbitrary special-unitary backgrounds with small plaquettes on a double block. The
perturbation is complex and no bound on the original links is assumed. The coarse side
restriction is that of the existing double-block comb gauge.
-/

@[expose] public section

open NormedSpace Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The sharp one-step estimate on the local plaquette class. The smallness condition
ensures that the comb logarithm lies in the existing traceless chart at every rank.
The domain and estimate apply to complex perturbations at the original background. -/
theorem straighteningStepDefined_and_norm_le_of_plaquette_le
    (hN : 4 ≤ N)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) <
      min (straighteningRadius (Fintype.card ι) L)
        (2 * Real.pi / (Fintype.card n + 1)))
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = c.site ∨
        torusBlockIndex L N x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α)
    {a : Form ι n (ι → ZMod (L * N))}
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    let W := Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U
    straighteningStepDefined L N W a c ∧
      ‖straighteningStep L N W a c‖ ≤
        (L + straighteningKernelConstant (Fintype.card ι) L *
          (Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α))) * ‖a‖ +
          straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  intro W
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have hW : W = 1 := Subsingleton.elim _ _
    have haz : a = 0 := Subsingleton.elim _ _
    rw [hW, haz]
    exact ⟨straighteningStepDefined_one_zero L N c, by simp [straighteningStep_one_zero]⟩
  let φ := Matrix.specialUnitaryGroup.toUnitary (n := n)
  let V := φ ∘ U
  let o := (univ : Finset ι).toList
  let y := ZMod.torusCast (L * N) fun κ ↦ (L : ℤ) * (c.site κ).val
  let h := combGauge o y V
  let g := combGauge o y U
  let Vh := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V
  let B := Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α)
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hBr : B < straighteningRadius (Fintype.card ι) L :=
    hsmall.trans_le (min_le_left _ _)
  have hBtr : (Fintype.card n : ℝ) * B < 2 * Real.pi := by
    have hb := (lt_div_iff₀ (by positivity)).1 (hsmall.trans_le (min_le_right _ _))
    change B * (Fintype.card n + 1) < 2 * Real.pi at hb
    nlinarith
  have htwo : ((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α < 2 := by
    have hb := hBr.trans_le
      ((straighteningRadius_le_min (Fintype.card ι) L).1.trans (averageLogRadius_le _ L))
    dsimp only [B] at hb
    nlinarith [Real.pi_gt_three]
  have hφ (x : ι → ZMod (L * N)) : φ (g x) = h x :=
    map_pathHolonomy (e := (Pi.single · 1)) U φ y _
  have hVh (l : LatticeLink (ι → ZMod (L * N)) ι) :
      Vh l = φ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l) := by
    simp only [Vh, gaugeTransform_apply, map_mul, map_inv, hφ, V, Function.comp_apply]
  have hmem (l : LatticeLink (ι → ZMod (L * N)) ι) :
      (Vh l : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [hVh]
    exact (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l).2
  have hcomb (l : LatticeLink (ι → ZMod (L * N)) ι)
      (hl : l ∈ doubleBlockLinks L N c) :
      exp (Complex.I • (Unitary.argSelfAdjoint (Vh l) : Matrix n n ℂ)) =
        (Vh l : Matrix n n ℂ) ∧ ‖Unitary.argSelfAdjoint (Vh l)‖ ≤ B := by
    apply exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks
      hN (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) V c hα _ htwo hl
    intro p hp
    have he := map_plaquetteHolonomy (e := (Pi.single · 1)) φ U p
    exact (congrArg (fun u : unitary (Matrix n n ℂ) ↦ ‖(u : Matrix n n ℂ) - 1‖) he).symm
      |>.trans_le (hU p hp)
  have htrace (l : LatticeLink (ι → ZMod (L * N)) ι)
      (hl : l ∈ doubleBlockLinks L N c) :
      (Unitary.argSelfAdjoint (Vh l) : Matrix n n ℂ).trace = 0 :=
    Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup
      ((hcomb l hl).1.symm ▸ hmem l)
      ((mul_le_mul_of_nonneg_left (hcomb l hl).2 (Nat.cast_nonneg _)).trans_lt hBtr)
  let b : Form ι n (ι → ZMod (L * N)) := fun l ↦
    ⟨if hl : l ∈ doubleBlockLinks L N c then
      (Unitary.argSelfAdjoint (Vh l) : Matrix n n ℂ) else 0, by
        split_ifs with hl
        · exact htrace l hl
        · exact (tracelessSubmodule n).zero_mem⟩
  have hbn : ‖b‖ ≤ B := (pi_norm_le_iff_of_nonneg hB₀).2 fun l ↦ by
    change ‖(if hl : l ∈ doubleBlockLinks L N c then
      (Unitary.argSelfAdjoint (Vh l) : Matrix n n ℂ) else 0)‖ ≤ B
    by_cases hl : l ∈ doubleBlockLinks L N c
    · rw [dite_eq_left hl]
      exact (hcomb l hl).2
    · simpa only [dite_eq_right hl, norm_zero] using hB₀
  have hb : ‖b‖ < straighteningRadius (Fintype.card ι) L := hbn.trans_lt hBr
  let ah := fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
    tracelessConj n (h l.site : Matrix n n ℂ) (a l)
  have hahn : ‖ah‖ = ‖a‖ := norm_tracelessConj_form h a
  have hah : ‖ah‖ < straighteningRadius (Fintype.card ι) L := hahn.trans_lt ha
  have hlocal := straighteningStep_congr_field L
    (W := expField fun l ↦ (b l : Matrix n n ℂ))
    (W' := Unitary.toUnits ∘ Vh) (a := ah) (a' := ah) (c := c) (by
      intro l hl
      have hld : l ∈ doubleBlockLinks L N c := by
        exact mem_doubleBlockLinks.2 (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl)
      apply Units.ext
      simpa only [coe_expField, b, dite_eq_left hld, Function.comp_apply,
        Unitary.val_toUnits_apply] using (hcomb l hld).1) (fun _ _ ↦ rfl)
  have hdef := hlocal.2.mp ((oneStepStraightening_bounds L hb hah).1 c)
  have hmap : Unitary.toUnits ∘ Vh = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) W := by
    funext l
    simp only [Vh, gaugeTransform_apply, Function.comp_apply, map_mul, map_inv, W, V, φ]
  rw [hmap] at hdef
  have hback := straighteningStep_gaugeTransform L (fun x ↦ star (h x)) hdef
  have hfield : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ fun x ↦ star (h x))
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) W) = W := by
    funext l
    simp only [gaugeTransform_apply, Function.comp_apply, Unitary.star_eq_inv, map_inv]
    group
  have hform : (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
      tracelessConj n ((star (h l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (ah l)) = a := funext fun l ↦ tracelessConj_star_tracelessConj (h l.site) (a l)
  rw [hfield, hform] at hback
  refine ⟨hback.1, ?_⟩
  rw [hback.2, norm_tracelessConj_unitary, ← hmap, ← hlocal.1]
  have hstep := (norm_le_pi_norm _ c).trans (norm_straighteningStep_le_of_lt L hb hah)
  rw [hahn] at hstep
  refine hstep.trans ?_
  gcongr
  · unfold straighteningKernelConstant
    positivity

/-- A global plaquette bound gives the sharp quadratic estimate and a common holomorphic
ball at arbitrary special-unitary backgrounds. The radius is independent of the volume;
the restriction `4 ≤ N` is inherited from the local comb gauge. -/
theorem analyticOnNhd_straighteningStep_of_plaquette_le
    (hN : 4 ≤ N)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) <
      min (straighteningRadius (Fintype.card ι) L)
        (2 * Real.pi / (Fintype.card n + 1)))
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α) :
    let W := Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ U
    AnalyticOnNhd ℂ (straighteningStep L N W)
        (Metric.ball 0 (straighteningRadius (Fintype.card ι) L)) ∧
      ∀ a ∈ Metric.ball 0 (straighteningRadius (Fintype.card ι) L),
        ‖straighteningStep L N W a‖ ≤
          (L + straighteningKernelConstant (Fintype.card ι) L *
            (Real.pi / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α))) * ‖a‖ +
            straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  intro W
  have H (a : Form ι n (ι → ZMod (L * N)))
      (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
      (c : LatticeLink (ι → ZMod N) ι) :=
    straighteningStepDefined_and_norm_le_of_plaquette_le hN U c hα hsmall
      (fun p _ ↦ hU p) ha
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases isEmpty_or_nonempty n with hn | hn
    · have heq : straighteningStep L N W = fun _ ↦ 0 :=
        funext fun _ ↦ Subsingleton.elim _ _
      rw [heq]
      exact analyticAt_const
    refine analyticAt_pi_iff.2 fun c ↦ ?_
    apply analyticAt_straighteningStep L (fun _ ↦ W) id
      (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_apply l a)
    exact (H a (mem_ball_zero_iff.1 ha) c).1
  · apply (pi_norm_le_iff_of_nonneg ?_).2
    · exact fun c ↦ (H a (mem_ball_zero_iff.1 ha) c).2
    · unfold straighteningKernelConstant straighteningRemainderConstant
      positivity

section Uniform

/-- A fixed bound for the corrected step at arbitrary unitary backgrounds. The scalar
conditions control contour diameters, block loops, and the final relative logarithm;
they do not require a comb gauge or a lower bound on the coarse side. -/
theorem straighteningStepDefined_and_norm_le_of_twist_bounds
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ))
    {δ ρ d b s : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hd : d < 1 / 40)
    (hb : b < 1 / 2) (hs : s < 1 / 2)
    (hdiam : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ ≤ d)
    (hloop : Real.exp (4 * d + 2 * (Fintype.card ι * L + L : ℕ) * ρ) - 1 +
      ((Fintype.card ι + 1) * L : ℕ) ^ 2 * δ ≤ b)
    (hangle : Real.exp (4 * d + (Fintype.card ι * L : ℕ) * ρ) - 1 ≤ s)
    (hfinal : Real.exp (s / (1 - s)) *
        Real.exp (2 * (b / (1 - b)) + L * ρ) *
        (1 + Real.exp (2 * (b / (1 - b))) * (Real.exp (s / (1 - s)) - 1)) - 1 < 1 / 2)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    {a : Form ι n (ι → ZMod (L * N))} (ha : ‖a‖ ≤ ρ)
    (c : LatticeLink (ι → ZMod N) ι) :
    straighteningStepDefined L N (Unitary.toUnits ∘ U) a c ∧
      ‖straighteningStep L N (Unitary.toUnits ∘ U) a c‖ ≤ ‖toTraceless n‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hW : Unitary.toUnits ∘ U = 1 := Subsingleton.elim _ _
    have haz : a = 0 := Subsingleton.elim _ _
    rw [hW, haz]
    exact ⟨straighteningStepDefined_one_zero L N c, by
      rw [congrFun (straighteningStep_one_zero L N) c]
      simp only [Pi.zero_apply, norm_zero]
      exact norm_nonneg (toTraceless n)⟩
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  let Z := fun l ↦ (a l : Matrix n n ℂ)
  let W := Unitary.toUnits ∘ U
  have hZ (l : LatticeLink (ι → ZMod (L * N)) ι) : ‖Z l‖ ≤ ρ :=
    (norm_le_pi_norm a l).trans ha
  have htw : expField Z * W = twistedField 1 Z U := by
    funext l
    apply Units.ext
    simp only [Pi.mul_apply, coe_expField, W, Function.comp_apply, Units.val_mul,
      twistedField, coe_expUnit, Complex.ofReal_one, one_smul]
  have hd₀ : 0 ≤ d := by
    have he := Real.one_le_exp
      (by positivity : 0 ≤ 2 * (Fintype.card ι * L : ℕ) * ρ)
    have hn : 0 ≤ (Fintype.card ι * L : ℕ) ^ 2 * δ := by positivity
    linarith
  have hb₀ : 0 ≤ b := by
    have he := Real.one_le_exp
      (by positivity : 0 ≤ 4 * d + 2 * (Fintype.card ι * L + L : ℕ) * ρ)
    have hn : 0 ≤ ((Fintype.card ι + 1) * L : ℕ) ^ 2 * δ := by positivity
    linarith
  have hs₀ : 0 ≤ s := by
    have he := Real.one_le_exp
      (by positivity : 0 ≤ 4 * d + (Fintype.card ι * L : ℕ) * ρ)
    linarith
  have hdom := twistedField_mem_complexBlockAverageDomain_of_smallPlaquettes
    U Z hδ hρ hU hZ hd hdiam (hloop.trans_lt (hb.trans (by norm_num))) c
  have hdom₀ : W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
    simpa only [twistedField_zero] using
      twistedField_mem_complexBlockAverageDomain_of_smallPlaquettes
        U 0 hδ hρ hU (fun _ ↦ by simpa using hρ) hd hdiam
        (hloop.trans_lt (hb.trans (by norm_num))) c
  have hrel (y : ι → ZMod N) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexContourMean (Pi.single · 1) (expField Z * W)
          (torusBlockCenter L N y) m *
        Ring.inverse (complexContourMean (Pi.single · 1) W
          (torusBlockCenter L N y) m) - 1‖ ≤ s := by
    rw [htw]
    exact (norm_complexContourMean_twistedField_mul_inverse_sub_one_le
      (Pi.single · 1) U Z hδ hρ hU hZ hd.le hdiam hm _).trans hangle
  have hangle' (y : ι → ZMod N) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖straighteningAngle L N W a y m‖ ≤ s / (1 - s) := by
    have hr := hrel y m hm
    have hl := norm_seriesLog_le (𝕂 := ℂ) (hr.trans_lt (hs.trans (by norm_num)))
    change ‖(-Complex.I) • seriesLog ℂ _‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine hl.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hvert (y : ι → ZMod N) :
      ‖(straighteningVertex L N W a y : Matrix n n ℂ) - 1‖ ≤
          Real.exp (s / (1 - s)) - 1 ∧
        ‖(↑(straighteningVertex L N W a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
          Real.exp (s / (1 - s)) - 1 := by
    have hv : ‖Complex.I • ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ m ∈ blockOffsets L, straighteningAngle L N W a y m‖ ≤ s / (1 - s) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact norm_inv_pow_smul_sum_blockOffsets_le
        (div_nonneg hs₀ (by linarith)) (hangle' y)
    unfold straighteningVertex
    rw [coe_expUnit, coe_expUnit_inv]
    exact ⟨(norm_exp_sub_one_le _).trans
      (sub_le_sub_right (Real.exp_le_exp.2 hv) 1),
      (norm_exp_sub_one_le _).trans
        (by rw [norm_neg]; exact sub_le_sub_right (Real.exp_le_exp.2 hv) 1)⟩
  have hlo (Z' : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
      (hZ' : ∀ l, ‖Z' l‖ ≤ ρ) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexBlockLoop (Pi.single · 1) L (twistedField 1 Z' U)
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ b :=
    (norm_complexBlockLoop_twistedField_sub_one_le (Pi.single · 1) U Z' hδ hρ hU hZ'
      hd.le hdiam hm _ _).trans hloop
  have hlo₀ (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexBlockLoop (Pi.single · 1) L W
        (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ b := by
    simpa only [twistedField_zero] using hlo 0 (fun _ ↦ by simpa using hρ) m hm
  have hR := norm_complexBlockAverage_twistedField_mul_inv_sub_one_le_of_loops
    U Z hZ hb₀ (hb.trans (by norm_num)) c hlo₀ (hlo Z hZ)
  let F := ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ blockOffsets L,
    seriesLog ℂ (complexBlockLoop (Pi.single · 1) L W
      (torusBlockCenter L N c.site) c.dir m)
  have hF : ‖F‖ ≤ b / (1 - b) := by
    apply norm_inv_pow_smul_sum_blockOffsets_le (div_nonneg hb₀ (by linarith))
    intro m hm
    have hl := hlo₀ m hm
    refine (norm_seriesLog_le (𝕂 := ℂ) (hl.trans_lt (hb.trans (by norm_num)))).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  let M := complexBlockAverage L N W c
  have hMn : ‖(M : Matrix n n ℂ)‖ ≤ Real.exp (b / (1 - b)) ∧
      ‖(↑M⁻¹ : Matrix n n ℂ)‖ ≤ Real.exp (b / (1 - b)) := by
    have hp := map_pathHolonomy (e := (Pi.single · 1)) U
      (Unitary.toUnits : unitary (Matrix n n ℂ) →* (Matrix n n ℂ)ˣ)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
    change ‖((expUnit F * _ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ _ ∧ _
    constructor
    · change ‖(expUnit F : Matrix n n ℂ) * _‖ ≤ _
      rw [← hp, Unitary.val_toUnits_apply, CStarRing.norm_mul_coe_unitary, coe_expUnit]
      exact (norm_exp_le_exp_norm' F).trans (Real.exp_le_exp.2 hF)
    · change ‖(↑(expUnit F * _)⁻¹ : Matrix n n ℂ)‖ ≤ _
      rw [mul_inv_rev, Units.val_mul, ← hp, Unitary.val_inv_toUnits_apply,
        CStarRing.norm_coe_unitary_mul, coe_expUnit_inv]
      exact (norm_exp_le_exp_norm' (-F)).trans (by
        rw [norm_neg]; exact Real.exp_le_exp.2 hF)
  let v := straighteningVertex L N W a (c.site + Pi.single c.dir 1)
  have hconj : ‖((M * v * M⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      Real.exp (2 * (b / (1 - b))) * (Real.exp (s / (1 - s)) - 1) := by
    have heq : ((M * v * M⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1 =
        (M : Matrix n n ℂ) * ((v : Matrix n n ℂ) - 1) * (↑M⁻¹ : Matrix n n ℂ) := by
      have hm : (M : Matrix n n ℂ) * (↑M⁻¹ : Matrix n n ℂ) = 1 := M.mul_inv
      simp only [Units.val_mul, mul_sub, sub_mul, mul_one, hm]
    rw [heq]
    refine norm_mul₃_le.trans ((mul_le_mul
      (mul_le_mul hMn.1 (hvert _).1 (norm_nonneg _) (Real.exp_pos _).le)
      hMn.2 (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le
          ((norm_nonneg _).trans (hvert (c.site + Pi.single c.dir 1)).1))).trans_eq ?_)
    rw [two_mul, Real.exp_add]
    ring
  have harg : ‖(((straighteningVertex L N W a c.site)⁻¹ *
      complexBlockAverage L N (expField Z * W) c * v * M⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ < 1 / 2 := by
    have heq : (straighteningVertex L N W a c.site)⁻¹ *
        complexBlockAverage L N (expField Z * W) c * v * M⁻¹ =
        (straighteningVertex L N W a c.site)⁻¹ *
          (complexBlockAverage L N (twistedField 1 Z U) c * M⁻¹) * (M * v * M⁻¹) := by
      rw [htw]
      group
    rw [heq, Units.val_mul, Units.val_mul]
    exact (norm_mul_sub_one_le_mul_one_add
      (norm_mul_sub_one_le_mul_one_add (hvert _).2 hR) hconj).trans_lt (by
        simpa only [add_sub_cancel] using hfinal)
  refine ⟨⟨hdom₀, htw.symm ▸ hdom,
    fun y _ m hm ↦ (hrel y m hm).trans_lt (hs.trans (by norm_num)),
    harg.trans (by norm_num)⟩, ?_⟩
  change ‖toTraceless n ((-Complex.I) • seriesLog ℂ _)‖ ≤ _
  refine ((toTraceless n).le_opNorm _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hl := norm_seriesLog_le (𝕂 := ℂ) (harg.trans (by norm_num))
  have hl₁ : ‖seriesLog ℂ
      (((straighteningVertex L N W a c.site)⁻¹ *
        complexBlockAverage L N (expField Z * W) c * v * M⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ)‖ ≤ 1 := hl.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  exact (mul_le_mul_of_nonneg_left hl₁ (norm_nonneg _)).trans_eq (mul_one _)

end Uniform

omit [NeZero N] in
/-- One fixed analytic radius and linear bound work at all small-plaquette unitary
backgrounds, including the step onto the side-two torus. This bound is used only a
fixed number of times in a depth independent composition. -/
theorem exists_analyticOnNhd_straighteningStep_of_plaquette_le :
    ∃ δ > 0, ∃ r > 0, ∃ C ≥ 1, ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ ≤ δ) →
        AnalyticOnNhd ℂ (straighteningStep L N (Unitary.toUnits ∘ U)) (Metric.ball 0 r) ∧
          ∀ a ∈ Metric.ball 0 r,
            (∀ c, straighteningStepDefined L N (Unitary.toUnits ∘ U) a c) ∧
              ‖straighteningStep L N (Unitary.toUnits ∘ U) a‖ ≤ C * ‖a‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, fun N _ U _ ↦ ?_⟩
    have hW : Unitary.toUnits ∘ U = 1 := Subsingleton.elim _ _
    rw [hW]
    have hf : straighteningStep (ι := ι) (n := n) L N 1 = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hf]
    refine ⟨analyticOnNhd_const, fun a _ ↦ ⟨?_, by simp⟩⟩
    rw [show a = 0 from Subsingleton.elim _ _]
    exact fun c ↦ straighteningStepDefined_one_zero L N c
  let d : ℝ → ℝ := fun t ↦ Real.exp (2 * (Fintype.card ι * L : ℕ) * t) - 1 +
    (Fintype.card ι * L : ℕ) ^ 2 * t
  let b : ℝ → ℝ := fun t ↦
    Real.exp (4 * d t + 2 * (Fintype.card ι * L + L : ℕ) * t) - 1 +
      ((Fintype.card ι + 1) * L : ℕ) ^ 2 * t
  let s : ℝ → ℝ := fun t ↦
    Real.exp (4 * d t + (Fintype.card ι * L : ℕ) * t) - 1
  let q := fun t ↦ b t / (1 - b t)
  let v := fun t ↦ s t / (1 - s t)
  let F := fun t ↦ Real.exp (v t) * Real.exp (2 * q t + L * t) *
    (1 + Real.exp (2 * q t) * (Real.exp (v t) - 1)) - 1
  have hd : Continuous d := by dsimp only [d]; fun_prop
  have hb : Continuous b := by dsimp only [b]; fun_prop
  have hs : Continuous s := by dsimp only [s]; fun_prop
  have hd0 : d 0 = 0 := by simp [d]
  have hb0 : b 0 = 0 := by simp [b, hd0]
  have hs0 : s 0 = 0 := by simp [s, hd0]
  have hq : ContinuousAt q 0 := hb.continuousAt.div
    (continuousAt_const.sub hb.continuousAt) (by rw [hb0]; norm_num)
  have hv : ContinuousAt v 0 := hs.continuousAt.div
    (continuousAt_const.sub hs.continuousAt) (by rw [hs0]; norm_num)
  have hF : ContinuousAt F 0 := by dsimp only [F]; fun_prop
  have hF0 : F 0 = 0 := by simp [F, q, v, hb0, hs0]
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t < 1 / 40 :=
    (hd.continuousAt.eventually (gt_mem_nhds
      (by rw [hd0]; norm_num : d 0 < 1 / 40))).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t < 1 / 2 :=
    (hb.continuousAt.eventually (gt_mem_nhds
      (by rw [hb0]; norm_num : b 0 < 1 / 2))).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t < 1 / 2 :=
    (hs.continuousAt.eventually (gt_mem_nhds
      (by rw [hs0]; norm_num : s 0 < 1 / 2))).filter_mono nhdsWithin_le_nhds
  have h₄ : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t < 1 / 2 :=
    (hF.eventually (gt_mem_nhds
      (by rw [hF0]; norm_num : F 0 < 1 / 2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨ht₁, ht₂⟩, ht₃⟩, ht₄⟩, ht⟩ :=
    ((((h₁.and h₂).and h₃).and h₄).and self_mem_nhdsWithin).exists
  refine ⟨t, ht, t, ht, 1 + ‖toTraceless n‖ / t,
    le_add_of_nonneg_right (div_nonneg (norm_nonneg (toTraceless n)) ht.le), fun N _ U hU ↦ ?_⟩
  have H (a : Form ι n (ι → ZMod (L * N))) (ha : a ∈ Metric.ball 0 t)
      (c : LatticeLink (ι → ZMod N) ι) :=
    straighteningStepDefined_and_norm_le_of_twist_bounds U ht.le ht.le ht₁ ht₂ ht₃
      le_rfl le_rfl le_rfl ht₄ hU (mem_ball_zero_iff.1 ha).le c
  have han : AnalyticOnNhd ℂ (straighteningStep L N (Unitary.toUnits ∘ U))
      (Metric.ball 0 t) := fun a ha ↦ analyticAt_pi_iff.2 fun c ↦
    analyticAt_straighteningStep L (fun _ ↦ Unitary.toUnits ∘ U) id
      (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_apply l a) (H a ha c).1
  refine ⟨han, fun a ha ↦ ⟨fun c ↦ (H a ha c).1, ?_⟩⟩
  have hzero : straighteningStep L N (Unitary.toUnits ∘ U) 0 = 0 :=
    funext fun c ↦ straighteningStep_zero L _ c
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (R₂ := ‖toTraceless n‖) han.differentiableOn
    (fun z hz ↦ by
      rw [Metric.mem_closedBall, hzero, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg (toTraceless n))).2
        fun c ↦ (H z hz c).2) ha
  simp only [hzero, dist_zero_right] at hschwarz
  exact hschwarz.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg a))

end LatticeGauge.LargeField
