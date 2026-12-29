/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningFactorizationGerm

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningZero

/-!
# The accumulated straightening gauge at an arbitrary background

The existing accumulated gauge follows the plain background averages. Its germ relates
the native straightened tower to the plain complex tower.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The endpoint straightening factor and its inverse are holomorphic at zero on the
plain average domain, including the empty direction and colour types. -/
theorem analyticAt_straighteningVertex_zero
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ c, W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) (y : ι → ZMod N) :
    AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦
      (straighteningVertex L N W a y : Matrix n n ℂ)) 0 ∧
      AnalyticAt ℂ (fun a : Form ι n (ι → ZMod (L * N)) ↦
        (↑(straighteningVertex L N W a y)⁻¹ : Matrix n n ℂ)) 0 := by
  apply analyticAt_straighteningVertex L (fun _ ↦ W) id y
  intro m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · have he : (fun a : Form ι n (ι → ZMod (L * N)) ↦
        straighteningAngle L N W a y m) = fun _ ↦ 0 := by
      funext a
      have ha : a = 0 := funext fun l ↦ isEmptyElim l.dir
      rw [ha]
      exact straighteningAngle_zero_of_isUnit L W y m
        (isUnit_complexContourMean_of_units _ _ _ _)
    change AnalyticAt ℂ (fun a ↦ straighteningAngle L N W a y m) 0
    rw [he]
    exact analyticAt_const
  · exact analyticAt_contourLog_zero_of_diameter W y m
      (hW ⟨y, Classical.choice hι⟩ m hm).1

omit [NeZero L] [NeZero N] in
/-- The accumulated gauge at zero perturbation and identity initial gauge is the identity
at every background. -/
theorem straighteningGauge_zero_one_of_background (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod (towerSize L N m)), straighteningGauge L N m k 0 1 y U = 1
  | 0, _, _ => rfl
  | k + 1, U, y => by
    have hstep : straighteningStep L (towerSize L N (m + k)) U 0 = 0 :=
      funext fun b ↦ straighteningStep_zero L U b
    have hv : (fun z ↦ (1 : (Matrix n n ℂ)ˣ) *
        straighteningVertex L (towerSize L N (m + k)) U 0 z) = 1 := by
      funext z
      rw [one_mul]
      exact straighteningVertex_zero_of_isUnit L U z fun q _ ↦
        isUnit_complexContourMean_of_units _ _ _ _
    change straighteningGauge L N m k _ _ y
      (complexBlockAverage L (towerSize L N (m + k)) U) = 1
    exact (congrArg₂ (fun b v ↦ straighteningGauge L N m k b v y
      (complexBlockAverage L (towerSize L N (m + k)) U)) hstep hv).trans
        (straighteningGauge_zero_one_of_background m k _ y)

/-- Along holomorphic forms vanishing at the base point and arbitrary holomorphic initial
gauges, the existing accumulated gauge is holomorphic on the plain tower domain. -/
theorem analyticAt_coe_straighteningGauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (towerSize L N (m + k))))
    (v : E → (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ) {p : E},
    AnalyticAt ℂ a p → (∀ z, AnalyticAt ℂ (fun q ↦ (v q z : Matrix n n ℂ)) p) →
    a p = 0 → (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c) →
    ∀ y, AnalyticAt ℂ (fun q ↦ (straighteningGauge L N m k (a q) (v q) y U : Matrix n n ℂ)) p
  | 0, _, _, _, _, _, hv, _, _, y => hv y
  | k + 1, U, a, v, p, ha, hv, ha₀, hU, y => by
    rcases isEmpty_or_nonempty n with hn | hn
    · have he : (fun q ↦ (straighteningGauge L N m (k + 1) (a q) (v q) y U :
          Matrix n n ℂ)) = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [he]
      exact analyticAt_const
    have hfirst (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        U ∈ complexBlockAverageDomain (Matrix n n ℂ) L (towerSize L N (m + k)) b :=
      ((complexLevelAverageDefined_succ m k _ _).1
        (hU ⟨towerIndex L N (m + k) m b.site, b.dir⟩)).1 b
          (mem_determiningLinks_towerIndex m k b)
    have hstep : AnalyticAt ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 :=
      analyticAt_pi_iff.2 fun b ↦ analyticAt_straighteningStep L
        (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
        (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_apply l 0)
        ((straighteningStepDefined_zero_iff U b).2 (hfirst b))
    have hs₀ : straighteningStep L (towerSize L N (m + k)) U (a p) = 0 := by
      rw [ha₀]
      exact funext fun b ↦ straighteningStep_zero L U b
    exact analyticAt_coe_straighteningGauge m k
      (complexBlockAverage L (towerSize L N (m + k)) U)
      (fun q ↦ straighteningStep L (towerSize L N (m + k)) U (a q))
      (fun q z ↦ v q (torusBlockCenter L (towerSize L N (m + k)) z) *
        straighteningVertex L (towerSize L N (m + k)) U (a q) z)
      (hstep.comp_of_eq ha ha₀)
      (fun z ↦ (hv _).mul ((analyticAt_straighteningVertex_zero U hfirst z).1.comp_of_eq
        ha ha₀)) hs₀
      (fun c ↦ ((complexLevelAverageDefined_succ m k _ _).1 (hU c)).2) y

/-- The full plain tower is the straightened tower transformed by the existing accumulated
gauge, locally along every continuous form and gauge through zero and the identity. -/
theorem eventually_complexLevelAverage_eq_gaugeTransform_straightenedIterate
    {P : Type*} [TopologicalSpace P] (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (a : P → Form ι n (ι → ZMod (towerSize L N (m + k))))
    (v : P → (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ) {p : P},
    ContinuousAt a p → ContinuousAt v p → a p = 0 → v p = 1 →
    (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m k U c) →
    ∀ᶠ q in 𝓝 p,
      complexLevelAverage L N m k
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v q)
            (expField (fun l ↦ (a q l : Matrix n n ℂ)) * U)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ straighteningGauge L N m k (a q) (v q) y U)
          (expField (fun c ↦ (straightenedIterate L N m k U (a q) c : Matrix n n ℂ)) *
            complexLevelAverage L N m k U)
  | 0, _, _, _, _, _, _, _, _, _ => Eventually.of_forall fun _ ↦ rfl
  | k + 1, U, a, v, p, ha, hv, ha₀, hv₀, hU => by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Eventually.of_forall fun _ ↦ Subsingleton.elim _ _
    have hfirst (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        U ∈ complexBlockAverageDomain (Matrix n n ℂ) L (towerSize L N (m + k)) b :=
      ((complexLevelAverageDefined_succ m k _ _).1
        (hU ⟨towerIndex L N (m + k) m b.site, b.dir⟩)).1 b
          (mem_determiningLinks_towerIndex m k b)
    let V := fun b : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦
      expField (fun l ↦ (b l : Matrix n n ℂ)) * U
    have hV₀ : V 0 = U := expField_zero_form_mul L U
    have hV (l : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι) :
        AnalyticAt ℂ (fun b ↦ (V b l : Matrix n n ℂ)) 0 :=
      (analyticAt_coe_expField_of
        (fun (b : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) l ↦
          (b l : Matrix n n ℂ)) (fun l ↦ analyticAt_coe_apply l 0) l).mul analyticAt_const
    have hVc₀ : ContinuousAt V 0 := by
      apply continuousAt_pi.2
      intro l
      have hi := (analyticAt_inverse (𝕜 := ℂ) (V 0 l)).comp_of_eq (hV l) rfl
      exact Units.isInducing_embedProduct.continuousAt_iff.mpr
        ((hV l).continuousAt.prodMk (MulOpposite.continuous_op.continuousAt.comp
          (by simpa only [Function.comp_def, Ring.inverse_unit] using hi.continuousAt)))
    have hVc : ContinuousAt (fun q ↦ V (a q)) p := hVc₀.comp_of_eq ha ha₀
    have hcov : ∀ᶠ q in 𝓝 p,
        complexBlockAverage L (towerSize L N (m + k))
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (v q) (V (a q))) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun z ↦ v q (torusBlockCenter L (towerSize L N (m + k)) z))
            (complexBlockAverage L (towerSize L N (m + k)) (V (a q))) := by
      have hc (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :=
        eventually_complexBlockAverage_gaugeTransform_units_family v (fun q ↦ V (a q))
          b hv hVc hv₀ (by rw [ha₀, hV₀]; exact hfirst b)
      filter_upwards [eventually_all.2 hc] with q hq
      funext b
      have ht := congrArg (fun z ↦
        v q (torusBlockCenter L (towerSize L N (m + k)) b.site) *
          complexBlockAverage L (towerSize L N (m + k)) (V (a q)) b * (v q z)⁻¹)
        (torusBlockCenter_add_single (L := L) (N := towerSize L N (m + k)) b.site b.dir)
      exact (hq b).trans ht.symm
    have hfactor := (ha₀ ▸ ha.tendsto).eventually
      (eventually_straightening_factorization U hfirst)
    have hstep : AnalyticAt ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 :=
      analyticAt_pi_iff.2 fun b ↦ analyticAt_straighteningStep L
        (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
        (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_apply l 0)
        ((straighteningStepDefined_zero_iff U b).2 (hfirst b))
    have hvertex (z : ι → ZMod (towerSize L N (m + k))) :
        ContinuousAt (fun q ↦ straighteningVertex L (towerSize L N (m + k)) U (a q) z) p := by
      have hh := analyticAt_straighteningVertex_zero U hfirst z
      have hc : ContinuousAt
          (fun b ↦ straighteningVertex L (towerSize L N (m + k)) U b z) 0 :=
        Units.isInducing_embedProduct.continuousAt_iff.mpr
          (hh.1.continuousAt.prodMk
            (MulOpposite.continuous_op.continuousAt.comp hh.2.continuousAt))
      exact hc.comp_of_eq ha ha₀
    have hs₀ : straighteningStep L (towerSize L N (m + k)) U (a p) = 0 := by
      rw [ha₀]
      exact funext fun b ↦ straighteningStep_zero L U b
    have hvn₀ : (fun z ↦ v p (torusBlockCenter L (towerSize L N (m + k)) z) *
        straighteningVertex L (towerSize L N (m + k)) U (a p) z) = 1 := by
      funext z
      have hzero := straighteningVertex_zero_of_isUnit L U z fun q _ ↦
        isUnit_complexContourMean_of_units _ _ _ _
      exact (congrArg₂ (fun g b ↦ g (torusBlockCenter L (towerSize L N (m + k)) z) *
        straighteningVertex L (towerSize L N (m + k)) U b z) hv₀ ha₀).trans
          ((one_mul _).trans hzero)
    have ih := eventually_complexLevelAverage_eq_gaugeTransform_straightenedIterate m k
      (complexBlockAverage L (towerSize L N (m + k)) U)
      (fun q ↦ straighteningStep L (towerSize L N (m + k)) U (a q))
      (fun q z ↦ v q (torusBlockCenter L (towerSize L N (m + k)) z) *
        straighteningVertex L (towerSize L N (m + k)) U (a q) z)
      (hstep.continuousAt.comp_of_eq ha ha₀)
      (continuousAt_pi.2 fun z ↦
        ((continuous_apply _).continuousAt.comp hv).mul (hvertex z)) hs₀ hvn₀
      (fun c ↦ ((complexLevelAverageDefined_succ m k _ _).1 (hU c)).2)
    filter_upwards [hcov, hfactor, ih] with q hqc hqf hqi
    have hfirsteq : complexBlockAverage L (towerSize L N (m + k))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (v q) (V (a q))) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun z ↦ v q (torusBlockCenter L (towerSize L N (m + k)) z) *
            straighteningVertex L (towerSize L N (m + k)) U (a q) z)
          (expField (fun b ↦ (straighteningStep L (towerSize L N (m + k)) U (a q) b :
            Matrix n n ℂ)) * complexBlockAverage L (towerSize L N (m + k)) U) := by
      exact hqc.trans ((congrArg (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
          (fun z ↦ v q (torusBlockCenter L (towerSize L N (m + k)) z))) hqf).trans
            (gaugeTransform_mul _ _ _ _ _).symm)
    exact (congrArg (complexLevelAverage L N m k) hfirsteq).trans hqi

end LatticeGauge.LargeField
