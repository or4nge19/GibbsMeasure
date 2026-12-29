/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.Order.CompactSublevelInjOn
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverCoercive
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitUniqueness
public import GibbsMeasure.Model.LatticeGauge.LargeField.RootedFrame

/-!
# Critical orbits at small Wilson action on finite tori

Fix all the retained sites and choose a smooth representative by axial transport.
On the fibre of a flat configuration the Wilson action controls the squared
displacement of this representative. Local separation and compactness give one
action threshold for all data at fixed geometry.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
local notation "X" => ι → ZMod (towerSize L N K)
local notation "E" => LatticeLink (ι → ZMod (towerSize L N K)) ι
local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "J" => (fun (W : LevelField ι n L N K) (l : E) ↦ (W l : A))
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

/-- Every locally smooth gauge invariant observable has quadratic control on a
flat fibre. The bound is local in action and only needs the derivative at the
chosen flat configuration to be strict. -/
theorem exists_norm_sub_sq_le_levelWilsonAction_of_flat
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ)
    (U : LevelField ι n L N K) (hU : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1)
    {P : (E → A) → H} {D : (E → A) →L[ℝ] H} (hP : HasStrictFDerivAt P D (J U))
    (hinv : ∀ (u : (X) → SU), (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      u (towerLift L N K i z) = 1) → ∀ V, P (J (T u V)) = P (J V)) :
    ∃ B : ℝ, ∀ᶠ W in 𝓝 U, mixedData Ω W = mixedData Ω U →
      ‖P (J W) - P (J U)‖ ^ 2 ≤ B * levelWilsonAction W := by
  obtain ⟨a, C, ha, hC, Hax⟩ :=
    exists_gaugeTransform_norm_sub_le_of_flat (ι := ι) (n := n) hL
  obtain ⟨c, s, hs, hcs⟩ := hP.exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let d := levelSpacing L K ^ 2
  have hd : 0 < d := pow_pos (levelSpacing_pos (NeZero.pos L) K) _
  let f := fun W : LevelField ι n L N K ↦ 2 * Fintype.card n * levelWilsonAction W
  let e := fun W ↦ Real.sqrt (f W) / d
  have hf : Continuous f := continuous_const.mul (continuous_levelWilsonAction K)
  have hc : Continuous e := hf.sqrt.div_const _
  have h0 : e U = 0 := by simp [e, f, levelWilsonAction_eq_zero_of_forall hU]
  refine ⟨((c : ℝ) * C / d) ^ 2 * (2 * Fintype.card n), ?_⟩
  have ht := hc.tendsto U
  rw [h0] at ht
  filter_upwards [ht.eventually (gt_mem_nhds ha),
    ht.eventually (gt_mem_nhds (div_pos hr hC))] with W hWa hWr hw
  have hnonneg : 0 ≤ f W := mul_nonneg (by positivity) (levelWilsonAction_nonneg W)
  have he : 0 ≤ e W := div_nonneg (Real.sqrt_nonneg _) hd.le
  obtain ⟨u, hu, hdist⟩ := Hax hΩ hroot hϱ U W hU hw (e W) he (le_of_lt hWa) (fun q ↦ by
    change _ ≤ e W * d
    unfold e
    rw [div_mul_cancel₀ _ hd.ne']
    have hh := (norm_sub_one_sq_le_normalizedWilsonEnergy _).trans
      (mul_le_mul_of_nonneg_left (normalizedWilsonEnergy_le_levelWilsonAction W q)
        (by positivity))
    rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at hh
    exact Real.le_sqrt_of_sq_le hh)
  have hs' : J (T u W) ∈ s := hrs (by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [mul_comm C] at hdist
    exact hdist.trans_lt ((lt_div_iff₀ hC).mp hWr))
  have hlip := lipschitzOnWith_iff_norm_sub_le.mp hcs hs' (mem_of_mem_nhds hs)
  rw [hinv u hu] at hlip
  refine (pow_le_pow_left₀ (norm_nonneg _) (hlip.trans
    (mul_le_mul_of_nonneg_left hdist c.coe_nonneg)) 2).trans_eq ?_
  rw [show (c : ℝ) * (C * e W) = (c * C / d) * Real.sqrt (f W) by unfold e; ring,
    mul_pow, Real.sq_sqrt hnonneg]
  unfold f
  ring

/-- On any smooth slice given by a rooted gauge invariant retraction, the mixed
data separate critical configurations below some positive action. -/
theorem exists_injOn_mixedData_critical_of_flat (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    {P : (E → A) → E → A} (hP : ContDiff ℝ 1 P)
    (hinv : ∀ (u : (X) → SU), (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      u (towerLift L N K i z) = 1) → ∀ V, P (J (T u V)) = P (J V)) :
    ∃ b > 0, Set.InjOn (fun (W : LevelField ι n L N K) i l ↦ mixedData Ω W i l)
      {W | (J W = P (J W) ∧ IsCriticalConfiguration J (domainWilsonAction Set.univ)
        (mixedData Ω) Set.univ (mixedData Ω W) W) ∧ levelWilsonAction W < b} := by
  let s := {W : LevelField ι n L N K | J W = P (J W) ∧ IsCriticalConfiguration J
    (domainWilsonAction Set.univ) (mixedData Ω) Set.univ (mixedData Ω W) W}
  have hj : Continuous J := continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l)
  have hcl : ∀ ⦃W⦄, W ∈ closure s → J W = P (J W) :=
    closure_minimal (t := {W | J W = P (J W)}) (fun _ hw ↦ hw.1)
      (isClosed_eq hj (hP.continuous.comp hj))
  apply (continuous_levelWilsonAction K).exists_gt_injOn_inter_sublevel (s := s)
  · intro U _ hu
    obtain ⟨a, ha, H⟩ := exists_continuousAt_mixedData (ι := ι) (n := n) hL
    apply ContinuousAt.continuousWithinAt
    apply H hΩ hsep U
    intro p
    rw [plaquetteHolonomy_toUnitaryLevelField,
      plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hu p, map_one, OneMemClass.coe_one,
      sub_self, norm_zero]
    exact mul_nonneg ha.le (sq_nonneg _)
  · rintro U ⟨us, hu⟩ V ⟨vs, hv⟩ h
    obtain ⟨u, hfix, he⟩ := exists_gaugeTransform_eq_of_mixedData_eq_of_flat hΩ hϱ
      (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hu)
      (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hv) h
    have e : V = T u U := funext fun l ↦ he l (Or.inl (by simp [hroot]))
    have eq : J V = J U := (hcl vs).trans ((congrArg (fun W ↦ P (J W)) e).trans
      ((hinv u hfix U).trans (hcl us).symm))
    exact funext fun l ↦ Subtype.ext (congrFun eq.symm l)
  · intro U _ hu
    have hU := plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hu
    obtain ⟨B, hB⟩ := exists_norm_sub_sq_le_levelWilsonAction_of_flat hL hΩ hroot hϱ U hU
      (hP.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero) hinv
    obtain ⟨t, ht, h⟩ := exists_unique_critical_near_flat hL hΩ hsep U hU hP.contDiffAt hB
    refine ⟨t, ht, ?_⟩
    rintro V ⟨⟨ev, hv⟩, vt⟩ W ⟨⟨ew, hw⟩, wt⟩ e
    have he : (fun i l ↦ mixedData Ω V i l) = mixedData Ω W := e
    rw [he] at hv
    exact h V vt W wt (mixedData Ω W) ev ew hv hw

/-- At fixed geometry every pair of critical fields with the same data and small
total Wilson action belong to a single rooted gauge orbit. The threshold is chosen
before the data, with no curvature assumption on them. -/
theorem exists_gaugeTransform_eq_of_critical_of_levelWilsonAction (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) :
    ∃ b > 0, ∀ (Φ : MixedField ι n L N K Ω) (U V : LevelField ι n L N K),
      levelWilsonAction U < b → levelWilsonAction V < b →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ V →
      ∃ u : (X) → SU, (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        V = T u U := by
  classical
  let B : Set (X) := {y | ∃ i ≤ K, ∃ z ∈ levelSites L N K Ω i, towerLift L N K i z = y}
  obtain ⟨i, hi, hz⟩ := exists_towerIndex_mem_levelSites hΩ (x := 0) (by simp [hroot])
  let y : X := towerLift L N K i (towerIndex L N K i 0)
  have hy : y ∈ B := ⟨i, hi, _, hz, rfl⟩
  let r := fun x : X ↦ if x ∈ B then x else y
  have hr (x : X) : r x ∈ B := by unfold r; split <;> assumption
  let g := fun (U : LevelField ι n L N K) x ↦ baseFrame U (r x) x
  have hg (U) : ∀ j ≤ K, ∀ z ∈ levelSites L N K Ω j, g U (towerLift L N K j z) = 1 := by
    intro j hj z hz
    have hm : towerLift L N K j z ∈ B := ⟨j, hj, z, hz, rfl⟩
    simp [g, r, hm, baseFrame_self]
  obtain ⟨P, hP, hp⟩ := exists_contDiff_gaugeTransform_baseFrame
    (Matrix.specialUnitaryGroup.toUnitary (n := n)) r
  have hPW (U) : P (J U) = J (T (g U) U) := hp U
  have hinv (u : (X) → SU) (hu : ∀ j ≤ K, ∀ z ∈ levelSites L N K Ω j,
      u (towerLift L N K j z) = 1) (U) : P (J (T u U)) = P (J U) := by
    rw [hPW, hPW]
    exact congrArg J (gaugeTransform_baseFrame_of_eq_one r u (fun x ↦ by
      obtain ⟨j, hj, z, hz, e⟩ := hr x
      rw [← e, hu j hj z hz]) U)
  obtain ⟨b, hb, H⟩ := exists_injOn_mixedData_critical_of_flat hL hΩ hroot hϱ hsep
    (hP.of_le le_top) hinv
  refine ⟨b, hb, ?_⟩
  intro Φ U V hu hv hU hV
  let F := fun W ↦ T (g W) W
  have he (W : LevelField ι n L N K) :
      (fun i l ↦ mixedData Ω (F W) i l) = mixedData Ω W :=
    mixedData_gaugeTransform_eq_of_towerLift_eq_one hΩ hroot hsep _ W (hg W)
  have hm (W) (hw : levelWilsonAction W < b)
      (hc : IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ W) :
      (J (F W) = P (J (F W)) ∧ IsCriticalConfiguration J (domainWilsonAction Set.univ)
        (mixedData Ω) Set.univ (mixedData Ω (F W)) (F W)) ∧ levelWilsonAction (F W) < b := by
    refine ⟨⟨(hPW W).symm.trans (hinv _ (hg W) W).symm, ?_⟩, ?_⟩
    · have hdata := (he W).trans hc.2.1
      rw [hdata]
      exact (isCriticalConfiguration_gaugeTransform_iff_of_forall LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (j := J) (S := domainWilsonAction Set.univ) (M := mixedData Ω) (R := Set.univ)
        (P := fun v : (X) → SU ↦ ∀ j ≤ K, ∀ z ∈ levelSites L N K Ω j,
          v (towerLift L N K j z) = 1)
        (fun v hv j hj z hz ↦ by rw [Pi.inv_apply, hv j hj z hz, inv_one])
        (fun v W _ ↦ domainWilsonAction_gaugeTransform _ v W)
        (fun _ _ _ ↦ Iff.rfl)
        (fun v W hv ↦ mixedData_gaugeTransform_eq_of_towerLift_eq_one hΩ hroot hsep v W hv)
        (fun v γ _ hγ ↦ differentiableAt_coe_gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v hγ) (hg W) W).mpr hc
    · unfold F
      rw [← domainWilsonAction_univ, domainWilsonAction_gaugeTransform, domainWilsonAction_univ]
      exact hw
  have hUV : F U = F V := H (hm U hu hU) (hm V hv hV)
    (((he U).trans hU.2.1).trans ((he V).trans hV.2.1).symm)
  refine ⟨(g V)⁻¹ * g U, fun j hj z hz ↦ ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, hg _ j hj z hz, inv_one, mul_one]
  · rw [gaugeTransform_mul]
    change V = T (g V)⁻¹ (F U)
    rw [hUV]
    exact (gaugeTransform_inv_gaugeTransform _ _ _ _).symm

/-- Below a fixed-geometry action threshold every critical field is a global
minimum on its full mixed fibre. Even a competitor outside the small-field
window tying its action must belong to its rooted orbit. -/
theorem exists_isMinimalConfiguration_of_critical_of_levelWilsonAction (hL : 2 ≤ L)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ) (hsep : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) :
    ∃ b > 0, ∀ (Φ : MixedField ι n L N K Ω) (U : LevelField ι n L N K),
      levelWilsonAction U < b →
      IsCriticalConfiguration J (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U →
      IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U ∧
        ∀ V, mixedData Ω V = Φ → levelWilsonAction V ≤ levelWilsonAction U →
          ∃ u : (X) → SU, (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
            u (towerLift L N K i z) = 1) ∧ V = T u U := by
  obtain ⟨b, hb, H⟩ := exists_gaugeTransform_eq_of_critical_of_levelWilsonAction
    (n := n) hL hΩ hroot hϱ hsep
  obtain ⟨a, ha, G⟩ := exists_continuousAt_mixedData (ι := ι) (n := n) hL
  let c := 2 * (Fintype.card n : ℝ)
  let d := a * levelSpacing L K ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := mul_pos ha (pow_pos (levelSpacing_pos (NeZero.pos L) K) _)
  refine ⟨min b (d ^ 2 / c), lt_min hb (div_pos (pow_pos hd 2) hc), ?_⟩
  intro Φ U hU hcrit
  obtain ⟨hu, hu'⟩ := lt_min_iff.mp hU
  have hS := continuous_domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  have hM : ContinuousOn (fun (W : LevelField ι n L N K) i l ↦ mixedData Ω W i l)
      {W ∈ Set.univ | domainWilsonAction Set.univ W ≤ domainWilsonAction Set.univ U} := by
    intro W hW
    have hwu := hW.2
    rw [domainWilsonAction_univ, domainWilsonAction_univ] at hwu
    have hsmall : c * levelWilsonAction W ≤ d ^ 2 :=
      (mul_comm _ _).trans_le ((lt_div_iff₀ hc).mp (hwu.trans_lt hu')).le
    refine (G hΩ hsep W fun p ↦ ?_).continuousWithinAt
    have hh := le_of_sq_le_sq ((norm_sub_one_sq_le_normalizedWilsonEnergy _).trans
      ((mul_le_mul_of_nonneg_left (normalizedWilsonEnergy_le_levelWilsonAction W p)
        hc.le).trans hsmall)) hd.le
    exact hh.trans (antitone_const_mul_levelSpacing_pow NeZero.one_le ha.le 2
      (plaquetteLayer_le _ _ _ _))
  obtain ⟨V, hV⟩ := exists_isMinimalConfiguration_of_sublevel (M := mixedData Ω)
    (Set.mem_univ U) hcrit.2.1 (isClosed_univ.inter
      (isClosed_le hS continuous_const)).isCompact hS.continuousOn hM
  obtain ⟨F, hF, heq⟩ := exists_differentiable_domainWilsonAction
    (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
  have hv := hV.2.2 U trivial hcrit.2.1
  rw [domainWilsonAction_univ, domainWilsonAction_univ] at hv
  obtain ⟨u, -, e⟩ := H Φ U V hu (hv.trans_lt hu) hcrit
    (hV.isCriticalConfiguration heq hF.differentiableAt)
  have he : domainWilsonAction Set.univ V = domainWilsonAction Set.univ U := by
    rw [e, domainWilsonAction_gaugeTransform]
  have hm : IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ U :=
    ⟨trivial, hcrit.2.1, fun W _ hw ↦ he.symm.trans_le (hV.2.2 W trivial hw)⟩
  refine ⟨hm, fun W hw hwu ↦ H Φ U W hu (hwu.trans_lt hu) hcrit ?_⟩
  have hw' : domainWilsonAction Set.univ W ≤ domainWilsonAction Set.univ U := by
    rwa [domainWilsonAction_univ, domainWilsonAction_univ]
  have hm' : IsMinimalConfiguration (domainWilsonAction Set.univ) (mixedData Ω) Set.univ Φ W :=
    ⟨trivial, hw, fun Z _ hz ↦ hw'.trans (hm.2.2 Z trivial hz)⟩
  exact hm'.isCriticalConfiguration heq hF.differentiableAt

end LatticeGauge.LargeField
