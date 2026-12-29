/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.FluctuationForm

/-!
# The contour potential in the straightened linearisation

The contour potential is the block average of the existing contour derivatives. It is the
derivative of the endpoint straightening angle, at every background on the mean's domain.
-/

@[expose] public section

open NormedSpace Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- At every background the straightening angle is the existing contour logarithm. -/
theorem straighteningAngle_eq_contourLog
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (q : ι → ℤ) :
    straighteningAngle L N W a y q = contourLog L N W a y q := rfl

omit [NeZero L] [NeZero N] in
/-- The contour logarithm vanishes at zero at every background of units. -/
@[simp]
theorem contourLog_zero
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod N) (q : ι → ℤ) : contourLog L N W 0 y q = 0 := by
  rw [← straighteningAngle_eq_contourLog]
  exact straighteningAngle_zero_of_isUnit L W y q
    (isUnit_complexContourMean_of_units _ _ _ _)

/-- On the strict diameter domain of the contour mean, its relative logarithm is
holomorphic at zero. The premise is witnessed by the flat field. -/
theorem analyticAt_contourLog_zero_of_diameter
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod N) (q : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    AnalyticAt ℂ (fun a ↦ contourLog L N W a y q) 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : (fun a ↦ contourLog L N W a y q) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact analyticAt_const
  let V : Form ι n (ι → ZMod (L * N)) →
      LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun a ↦ expField (fun l ↦ (a l : Matrix n n ℂ)) * W
  have hV : V 0 = W := expField_zero_form_mul L W
  have ha (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun a ↦ (V a l : Matrix n n ℂ)) 0 :=
    (analyticAt_coe_expField_of (fun (a : Form ι n (ι → ZMod (L * N))) l ↦
      (a l : Matrix n n ℂ)) (fun l ↦ analyticAt_coe_apply l 0) l).mul analyticAt_const
  have hm := analyticAt_complexContourMean (Pi.single · 1) V ha
    (torusBlockCenter L N y) q (by simpa only [hV] using hd)
  have hr := hm.mul (analyticAt_const (v := Ring.inverse
    (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) q)))
  have h1 : complexContourMean (Pi.single · 1) (V 0) (torusBlockCenter L N y) q *
      Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) q) = 1 := by
    rw [hV, Ring.mul_inverse_cancel _ (isUnit_complexContourMean_of_units _ _ _ _)]
  have hl := (analyticOnNhd_seriesLog ℂ (𝔸 := Matrix n n ℂ) 1
    (Metric.mem_ball_self zero_lt_one)).comp_of_eq hr h1
  exact hl.fun_const_smul (c := -Complex.I)

omit [NeZero L] [NeZero N] in
/-- The diameter premise for the contour logarithm is satisfied at the intended flat field. -/
theorem contourLog_diameter_one (y : ι → ZMod N) (q : ι → ℤ) :
    ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      ‖((pathHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) 1 (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40 := by
  intros
  norm_num [pathHolonomy_one]

/-- The derivative of the averaged angle is the contour potential. This statement
uses the native contour derivative and the actual mean's strict diameter domain. -/
theorem hasFDerivAt_straighteningAngle_average
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (y : ι → ZMod N)
    (hd : ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
          (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    HasFDerivAt (fun a : Form ι n (ι → ZMod (L * N)) ↦
      ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a y q)
      (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q) 0 := by
  have hq (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      HasFDerivAt (fun a ↦ straighteningAngle L N W a y q)
        (contourDerivative L N W y q) 0 :=
    (analyticAt_contourLog_zero_of_diameter W y q (hd q hq)).differentiableAt.hasFDerivAt
  exact (HasFDerivAt.fun_sum fun q hq' ↦ hq q hq').fun_const_smul
    (((L : ℝ) ^ Fintype.card ι)⁻¹)

/-- The derivative of the endpoint straightening factor is `i` times the contour potential.
No determinant, rank restriction, or coordinate frame is assumed. -/
theorem hasFDerivAt_coe_straighteningVertex
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (y : ι → ZMod N)
    (hd : ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
          (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
    HasFDerivAt (fun a : Form ι n (ι → ZMod (L * N)) ↦
      (straighteningVertex L N W a y : Matrix n n ℂ))
      (Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q)) 0 := by
  have ha := (hasFDerivAt_straighteningAngle_average W y hd).fun_const_smul Complex.I
  have h0 : Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W 0 y q) = 0 := by
    simp only [straighteningAngle_eq_contourLog, contourLog_zero, sum_const_zero, smul_zero]
  have he : HasFDerivAt (exp : Matrix n n ℂ → Matrix n n ℂ)
      (ContinuousLinearMap.id ℂ (Matrix n n ℂ))
      (Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W 0 y q)) := by
    rw [h0]
    exact hasFDerivAt_exp_zero
  simpa only [straighteningVertex, coe_expUnit, ContinuousLinearMap.id_comp,
    Function.comp_def] using he.comp 0 ha

/-- The one-step bridge (L3) at the averaged contour variable: the corrected derivative
is the root derivative minus the endpoint covariant difference of the contour potential.
The projection is the one already present in both source charts. -/
theorem fderiv_straighteningStep_eq_sub
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ c, W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (a : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) :
    let Λ := fun y ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q a
    fderiv ℂ (straighteningStep L N W) 0 a c = oneStepDerivative L N W a c -
      toTraceless n (Λ c.site - (complexBlockAverage L N W c : Matrix n n ℂ) *
        Λ (c.site + Pi.single c.dir 1) *
          (↑(complexBlockAverage L N W c)⁻¹ : Matrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  let Λ := fun y ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q a
  let V := fun t : ℂ ↦ expField (fun l ↦ ((t • a) l : Matrix n n ℂ)) * W
  let C := complexBlockAverage L N W c
  have hline : HasDerivAt (fun t : ℂ ↦ t • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  have hv0 (y : ι → ZMod N) : straighteningVertex L N W ((0 : ℂ) • a) y = 1 := by
    rw [zero_smul]
    exact straighteningVertex_zero_of_isUnit L W y fun q _ ↦
      isUnit_complexContourMean_of_units _ _ _ _
  have hv (y : ι → ZMod N) : HasDerivAt
      (fun t : ℂ ↦ (straighteningVertex L N W (t • a) y : Matrix n n ℂ))
      (Complex.I • Λ y) 0 := by
    have hd := hasFDerivAt_coe_straighteningVertex W y fun q hq ↦ (hW ⟨y, c.dir⟩ q hq).1
    simpa only [Λ, smul_apply, _root_.sum_apply,
      Function.comp_def] using
      hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hvi : HasDerivAt
      (fun t : ℂ ↦ (↑(straighteningVertex L N W (t • a) c.site)⁻¹ : Matrix n n ℂ))
      (-(Complex.I • Λ c.site)) 0 := by
    simpa only [Ring.inverse_unit] using
      hasDerivAt_ringInverse_of_eq_one (hv c.site) (by rw [hv0, Units.val_one])
  have hV0 : V 0 = W := by simp only [V, zero_smul, expField_zero_form_mul]
  have hM : DifferentiableAt ℂ (fun t : ℂ ↦ (complexBlockAverage L N (V t) c :
      Matrix n n ℂ)) 0 := by
    refine (analyticAt_coe_complexBlockAverage V (fun l ↦ ?_) ?_).differentiableAt
    · exact (analyticAt_coe_expField_of
        (fun t : ℂ ↦ fun l ↦ ((t • a) l : Matrix n n ℂ))
        (fun l ↦ (analyticAt_id.smul analyticAt_const)) l).mul analyticAt_const
    · rw [hV0]
      exact hW c
  let M' := deriv (fun t : ℂ ↦ (complexBlockAverage L N (V t) c : Matrix n n ℂ)) 0
  have hMz : (complexBlockAverage L N (V 0) c : Matrix n n ℂ) = C := by rw [hV0]
  have hP := (((hvi.fun_mul hM.hasDerivAt).fun_mul
    (hv (c.site + Pi.single c.dir 1))).mul_const (↑C⁻¹ : Matrix n n ℂ))
  simp only [hv0, inv_one, Units.val_one, hMz, one_mul, mul_one] at hP
  have hP0 : (↑(straighteningVertex L N W ((0 : ℂ) • a) c.site)⁻¹ : Matrix n n ℂ) *
      (complexBlockAverage L N (V 0) c : Matrix n n ℂ) *
      (straighteningVertex L N W ((0 : ℂ) • a) (c.site + Pi.single c.dir 1) : Matrix n n ℂ) *
      (↑C⁻¹ : Matrix n n ℂ) = 1 := by
    simp only [hv0, inv_one, Units.val_one, hMz, one_mul, mul_one]
    exact Units.mul_inv C
  have hS := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0
    ((hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hP hP0.symm).const_smul (-Complex.I))
  have hR := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0
    ((hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0
      (hM.hasDerivAt.mul_const (↑C⁻¹ : Matrix n n ℂ))
      (by rw [hMz]; exact (Units.mul_inv C).symm)).const_smul (-Complex.I))
  have hroot : oneStepDerivative L N W a c =
      toTraceless n ((-Complex.I) • (M' * (↑C⁻¹ : Matrix n n ℂ))) := by
    have hr : HasDerivAt (fun t : ℂ ↦ oneStepConstraint L N W (t • a) c)
        (toTraceless n ((-Complex.I) • (M' * (↑C⁻¹ : Matrix n n ℂ)))) 0 := by
      exact (hR.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
    have ha := differentiableAt_pi.1 (analyticAt_oneStepConstraint W (B := 0)
      (fun b ↦ by simpa only [Pi.zero_apply, Submodule.coe_zero, smul_zero,
        expUnit_zero, one_mul] using hW b)
      (fun b ↦ by simp [oneStepRatio, expUnit_zero])).differentiableAt c
    exact (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique hr
  have hd : DifferentiableAt ℂ (straighteningStep L N W) 0 :=
    differentiableAt_pi.2 fun b ↦ (analyticAt_straighteningStep L
      (fun _ : Form ι n (ι → ZMod (L * N)) ↦ W) id (fun _ ↦ analyticAt_const)
      (fun l ↦ analyticAt_coe_apply l 0) ((straighteningStepDefined_zero_iff W b).2
        (hW b))).differentiableAt
  have hs : HasDerivAt (fun t : ℂ ↦ straighteningStep L N W (t • a) c)
      (toTraceless n ((-Complex.I) •
        ((-(Complex.I • Λ c.site) * C + M' +
          (C : Matrix n n ℂ) * (Complex.I • Λ (c.site + Pi.single c.dir 1))) *
            (↑C⁻¹ : Matrix n n ℂ)))) 0 := by
    simpa only [straighteningStep, Function.comp_def, Pi.smul_apply, ContinuousLinearMap.id_apply,
      Units.val_mul, V, C, M'] using hS
  have hrow := (ContinuousLinearMap.proj c).hasFDerivAt.comp 0 hd.hasFDerivAt
  have hs' := hrow.comp_hasDerivAt_of_eq 0 hline (by simp)
  dsimp only
  rw [show fderiv ℂ (straighteningStep L N W) 0 a c = _ from hs'.unique hs, hroot]
  change toTraceless n _ = toTraceless n _ - toTraceless n (Λ c.site -
    (C : Matrix n n ℂ) * Λ (c.site + Pi.single c.dir 1) * (↑C⁻¹ : Matrix n n ℂ))
  rw [← map_sub]
  congr 1
  simp only [smul_add, smul_neg, smul_smul, smul_mul_assoc, mul_smul_comm,
    neg_mul, Complex.I_mul_I, neg_neg, neg_smul, one_smul, add_mul]
  rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  abel

end LatticeGauge.LargeField
