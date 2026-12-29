/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTowerFactorization

/-!
# The tower bridge between the plain and straightened derivatives

The plain derivative uses the actual iterated complex average. The correction is the
covariant difference of the derivative of the existing accumulated straightening gauge.
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The tower bridge (L3), at the actual averaged-contour straightening and the actual
plain complex tower, at every matrix rank and every background on the plain tower domain. -/
theorem straightenedLinearization_eq_root_sub_gauge (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (hU : ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c)
    (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    let Λ := fun y ↦ (-Complex.I) • fderiv ℂ
      (fun b : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        (straighteningGauge L N m k b 1 y U : Matrix n n ℂ)) 0 a
    straightenedLinearization L N m k U a c =
      fderiv ℂ (fun b : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        toTraceless n ((-Complex.I) • seriesLog ℂ
          ((complexLevelAverage L N m k (expField (fun l ↦ (b l : Matrix n n ℂ)) * U) c *
            (complexLevelAverage L N m k U c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) 0 a -
      toTraceless n (Λ c.site - (complexLevelAverage L N m k U c : Matrix n n ℂ) *
        Λ (c.site + Pi.single c.dir 1) *
          (↑(complexLevelAverage L N m k U c)⁻¹ : Matrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  let G := fun b : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
    fun y ↦ straighteningGauge L N m k b 1 y U
  let B := straightenedIterate L N m k U
  let V := fun b : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
    expField (fun l ↦ (b l : Matrix n n ℂ)) * U
  let C := complexLevelAverage L N m k U c
  let dG := fun y ↦ fderiv ℂ (fun b ↦ (G b y : Matrix n n ℂ)) 0 a
  let Λ := fun y ↦ (-Complex.I) • dG y
  have hB₀ : B 0 = 0 := straightenedIterate_zero m k U
  have hG₀ (y : ι → ZMod (towerSize L N m)) : G 0 y = 1 :=
    straighteningGauge_zero_one_of_background m k U y
  have hV₀ : V 0 = U := by
    funext l
    simp only [V, Pi.mul_apply, expField, Pi.zero_apply, Submodule.coe_zero,
      smul_zero, expUnit_zero, one_mul]
  have hG (y : ι → ZMod (towerSize L N m)) :
      AnalyticAt ℂ (fun b ↦ (G b y : Matrix n n ℂ)) 0 :=
    analyticAt_coe_straighteningGauge m k U id (fun _ ↦ 1)
      analyticAt_id (fun _ ↦ analyticAt_const) rfl hU y
  have hB := hasFDerivAt_straightenedIterate m k U
    (fun c ↦ (straightenedIterateDefined_zero_iff m k U c).2 (hU c))
  have hfactor : ∀ᶠ b : Form ι n (ι → ZMod (towerSize L N (m + k))) in 𝓝 0,
      complexLevelAverage L N m k (V b) c = G b c.site *
        expUnit (Complex.I • (B b c : Matrix n n ℂ)) * C *
          (G b (c.site + Pi.single c.dir 1))⁻¹ := by
    have hh := eventually_complexLevelAverage_eq_gaugeTransform_straightenedIterate
      m k U id (fun _ ↦ 1) continuousAt_id continuousAt_const rfl rfl hU
    filter_upwards [hh] with b hb
    have hr := congrFun hb c
    simp only [gaugeTransform_one, gaugeTransform, expField, Pi.mul_apply,
      LatticeLink.target, mul_assoc] at hr
    simp only [mul_assoc]
    exact hr
  have hline : HasDerivAt (fun t : ℂ ↦ t • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  have hg (y : ι → ZMod (towerSize L N m)) :
      HasDerivAt (fun t : ℂ ↦ (G (t • a) y : Matrix n n ℂ)) (dG y) 0 :=
    (hG y).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hgi (y : ι → ZMod (towerSize L N m)) :
      HasDerivAt (fun t : ℂ ↦ (↑(G (t • a) y)⁻¹ : Matrix n n ℂ)) (-(dG y)) 0 := by
    simpa only [Ring.inverse_unit] using hasDerivAt_ringInverse_of_eq_one (hg y)
      (by rw [zero_smul, hG₀, Units.val_one])
  have hb : HasDerivAt (fun t : ℂ ↦ (B (t • a) c : Matrix n n ℂ))
      (straightenedLinearization L N m k U a c : Matrix n n ℂ) 0 :=
    ((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        tracelessSubmodule n) c)).hasFDerivAt
      |>.comp_hasDerivAt 0 (hB.comp_hasDerivAt_of_eq 0 hline (by simp))
  have he : HasDerivAt (fun t : ℂ ↦ exp (Complex.I • (B (t • a) c : Matrix n n ℂ)))
      (Complex.I • (straightenedLinearization L N m k U a c : Matrix n n ℂ)) 0 := by
    exact hasFDerivAt_exp_zero.comp_hasDerivAt_of_eq 0 (hb.const_smul Complex.I)
      (by change 0 = Complex.I • (B (0 • a) c : Matrix n n ℂ)
          rw [zero_smul, hB₀]
          simp only [Pi.zero_apply, Submodule.coe_zero, smul_zero])
  have hp := ((((hg c.site).fun_mul he).mul_const (C : Matrix n n ℂ)).fun_mul
    (hgi (c.site + Pi.single c.dir 1))).mul_const (↑C⁻¹ : Matrix n n ℂ)
  simp only [zero_smul, hB₀, Pi.zero_apply, Submodule.coe_zero, smul_zero, exp_zero,
    hG₀, inv_one, Units.val_one, one_mul, mul_one] at hp
  have hp₀ : (G ((0 : ℂ) • a) c.site : Matrix n n ℂ) *
      exp (Complex.I • (B ((0 : ℂ) • a) c : Matrix n n ℂ)) * C *
        (↑(G ((0 : ℂ) • a) (c.site + Pi.single c.dir 1))⁻¹ : Matrix n n ℂ) *
          (↑C⁻¹ : Matrix n n ℂ) = 1 := by
    simp only [zero_smul, hB₀, Pi.zero_apply, Submodule.coe_zero, smul_zero, exp_zero,
      hG₀, inv_one, Units.val_one, one_mul, mul_one]
    exact Units.mul_inv C
  have hr := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0
    ((hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hp hp₀.symm).const_smul (-Complex.I))
  have hactual : HasDerivAt
      (fun t : ℂ ↦ toTraceless n ((-Complex.I) • seriesLog ℂ
        ((complexLevelAverage L N m k (V (t • a)) c * C⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)))
      (toTraceless n ((-Complex.I) •
        (((dG c.site + Complex.I • (straightenedLinearization L N m k U a c :
          Matrix n n ℂ)) * C + (C : Matrix n n ℂ) * (-dG (c.site + Pi.single c.dir 1))) *
            (↑C⁻¹ : Matrix n n ℂ)))) 0 := by
    apply hr.congr_of_eventuallyEq
    have hlim : Tendsto (fun t : ℂ ↦ t • a) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto
    filter_upwards [hlim.eventually hfactor] with t ht
    simp only [ht, Units.val_mul, coe_expUnit, Function.comp_def, Pi.smul_apply]
  have hVa (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
      AnalyticAt ℂ (fun b ↦ (V b l : Matrix n n ℂ)) 0 :=
    (analyticAt_coe_expField_of
      (fun (b : Form ι n (ι → ZMod (towerSize L N (m + k)))) l ↦
        (b l : Matrix n n ℂ)) (fun l ↦ analyticAt_coe_apply l 0) l).mul analyticAt_const
  have hm := analyticAt_coe_complexLevelAverage m k V hVa (by rw [hV₀]; exact hU) c
  have hrel₀ : (complexLevelAverage L N m k (V 0) c : Matrix n n ℂ) *
      (↑C⁻¹ : Matrix n n ℂ) = 1 := by
    rw [hV₀]
    exact Units.mul_inv C
  have hlog : AnalyticAt ℂ (fun b ↦ seriesLog ℂ
      ((complexLevelAverage L N m k (V b) c : Matrix n n ℂ) *
        (↑C⁻¹ : Matrix n n ℂ))) 0 :=
    (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ)
      (Metric.mem_ball_self zero_lt_one)).comp_of_eq (hm.mul analyticAt_const) hrel₀
  have hroot := ((toTraceless n).analyticAt _).comp
    (hlog.fun_const_smul (c := -Complex.I))
  have hrow := (hroot.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)).unique hactual
  dsimp only
  change straightenedLinearization L N m k U a c =
    fderiv ℂ ((toTraceless n) ∘ fun b ↦ (-Complex.I) • seriesLog ℂ
      ((complexLevelAverage L N m k (V b) c : Matrix n n ℂ) *
        (↑C⁻¹ : Matrix n n ℂ))) 0 a -
    toTraceless n (Λ c.site - (C : Matrix n n ℂ) * Λ (c.site + Pi.single c.dir 1) *
      (↑C⁻¹ : Matrix n n ℂ))
  rw [hrow]
  have halg : (-Complex.I) •
      (((dG c.site + Complex.I • (straightenedLinearization L N m k U a c :
        Matrix n n ℂ)) * C + (C : Matrix n n ℂ) * (-dG (c.site + Pi.single c.dir 1))) *
          (↑C⁻¹ : Matrix n n ℂ)) =
      (straightenedLinearization L N m k U a c : Matrix n n ℂ) +
        (Λ c.site - (C : Matrix n n ℂ) * Λ (c.site + Pi.single c.dir 1) *
          (↑C⁻¹ : Matrix n n ℂ)) := by
    simp only [Λ, smul_add, smul_neg, smul_smul, smul_mul_assoc, mul_smul_comm,
      add_mul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, neg_smul, one_smul, mul_assoc,
      Units.mul_inv, mul_one]
    abel_nf
  rw [halg, map_add, toTraceless_coe, add_sub_cancel_right]

end LatticeGauge.LargeField
