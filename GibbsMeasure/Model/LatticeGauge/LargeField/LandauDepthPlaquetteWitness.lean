/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContourWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetraction

/-!
# Curved Pauli data for the absorbed depth estimate

Run through one step with arbitrarily small regular fields. The second
domain is empty, so the normaliser residual vanishes on the whole ball.
-/

@[expose] public section

open Filter Topology Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Pauli trace coordinates intertwine the real basis and the unitary adjoint action
on the entire complex colour space. -/
theorem exists_pauliTracelessBasis_intertwiner :
    let b := Matrix.pauliTracelessBasis
    let E := EuclideanSpace ℂ (Fin 3)
    ∃ (p : Fin 3 → M →L[ℂ] ℂ) (σ : unitary M →* unitary (E →L[ℂ] E)) (C : ℝ), 0 ≤ C ∧
      (∀ i y, p i (star y) = star (p i y)) ∧
      (∀ i j, p i (b j : M) = if i = j then 1 else 0) ∧
      (∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ C * ‖(u : M) - 1‖) ∧
      ∀ u i j, (σ u : E →L[ℂ] E) (EuclideanSpace.single j 1) i =
        p i (unitaryConj u (b j : M)) := by
  exact ⟨_, _, _, tracelessAdjointColour_trace_coordinates Matrix.pauliTracelessBasis
    trace_coe_pauliTracelessBasis_mul two_ne_zero⟩

/-- info:
'LatticeGauge.LargeField.exists_pauliTracelessBasis_intertwiner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_pauliTracelessBasis_intertwiner

/-- A common positive tolerance for the induction, the normaliser ball
and the principal logarithm branch. -/
theorem exists_pos_landauDepth_tolerances {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 2 ≤ m)
    {B₀ γ a η ε P q : ℝ} (hB₀ : 1 ≤ B₀) (hγ : 0 < γ) (ha : 0 < a) (hη : 0 < η)
    (hε : 0 < ε) (hP : 0 ≤ P) (hq : 0 ≤ q) :
    let d := (Fintype.card ι : ℝ)
    let L := (m : ℝ)
    let c := 2 + ((m + Fintype.card ι * m : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      L ^ 3 / (1 - (L ^ 2)⁻¹)
    ∃ α > 0, α ≤ ε ∧ α + α ≤ γ ∧
      let t := 5 * d * L * (2 * B₀) * (α + c * (α + α))
      let x := L ^ 2 * t
      t ≤ min ε 1 ∧ (d * x + 2 * P * (q * x)) / η ≤ a := by
  intro d L c
  let T := 5 * d * L * (2 * B₀) * (1 + 2 * c)
  let C := (d * (L ^ 2 * T) + 2 * P * (q * (L ^ 2 * T))) / η
  have hL : 1 < L := by unfold L; exact_mod_cast (show 1 < m by omega)
  have hc : 0 ≤ c := by
    have hg : 0 < 1 - (L ^ 2)⁻¹ := sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hL two_ne_zero))
    unfold c L d
    unfold L at hg
    positivity
  have hT : 1 ≤ T := by
    have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hL.le)
        (one_le_mul_of_one_le_of_one_le one_le_two hB₀))
      (le_add_of_nonneg_right (by positivity))
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let α := min (γ / 2) (min (a / (C + 1)) (min ε 1 / T))
  have hC : 0 ≤ C := by unfold C L d; positivity
  have hα : 0 < α := by unfold α; positivity
  have hαγ : α + α ≤ γ := by
    have h : α ≤ γ / 2 := min_le_left _ _
    linarith only [h]
  have hCa : C * α ≤ a := by
    have h : α ≤ a / (C + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hα]
  have hεt : T * α ≤ min ε 1 := by
    rw [mul_comm, ← le_div_iff₀ hT']
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hαε : α ≤ ε := (le_mul_of_one_le_left hα.le hT).trans (hεt.trans (min_le_left _ _))
  let β := c * (α + α)
  let t := 5 * d * L * (2 * B₀) * (α + β)
  let x := L ^ 2 * t
  refine ⟨α, hα, hαε, hαγ, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hεt
    change t = _
    unfold t T β
    ring
  · refine le_trans (le_of_eq ?_) hCa
    change (d * x + 2 * P * (q * x)) / η = _
    unfold x t β C T
    ring

/-- info:
'LatticeGauge.LargeField.exists_pos_landauDepth_tolerances'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_pos_landauDepth_tolerances

/-- Curved, distinct regular fields with a nonzero chart displacement on arbitrarily
large tori. The induction runs through depth one with only finest sites retained. -/
theorem exists_gaugeTransform_twistField_of_regular_plaquette_witness {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (N₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
    ∃ (U V : LevelField (Fin 2) (Fin 2) m N 1) (Y : FineField (Fin 2) M m N 1),
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize m N 1)))) 0
      let reg := domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := M)
        (Pi.single · 1) 1) m (fun _ ↦ ε) (fun _ ↦ ε) Ω 1 Set.univ
      toUnitaryLevelField U ∈ reg ∧ toUnitaryLevelField V ∈ reg ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      V ≠ U ∧ mixedData Ω V ≠ mixedData Ω U ∧ Y ≠ 0 ∧
      toUnitaryLevelField V = twistField (toUnitaryLevelField U) Y ∧
      (∀ l, ‖(Y l : M)‖ ≤ ε ∧ (Y l : M) ∈ tracelessSelfAdjoint (Fin 2)) ∧
      let S := fun Z ↦ plaquetteAction (Pi.single · 1) (reTrace (Fin 2)) univ
        (twistField (toUnitaryLevelField U) Z)
      let Q := fun Z (i : Fin 2) (l : ↥(retainedBonds m N 1 Ω i)) ↦
        towerNewCoord contourFamily (toUnitaryLevelField U) i Z l.1
      IsCriticalConfiguration id S Q Set.univ (Q Y) Y ∧ IsLocalMinOn S {Z | Q Z = Q Y} Y := by
  let b := Matrix.pauliTracelessBasis
  let p := fun i ↦ (2 : ℂ)⁻¹ •
    ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : M)).toContinuousLinearMap
  let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have hpb := (tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul
    two_ne_zero).2.2.1
  obtain ⟨B₀, hB₀, η, hη, δ, hδ, γ, hγ, q, hq, ϱ, ν, H⟩ :=
    exists_gaugeTransform_twistField_of_regular_plaquette_traceless (ι := Fin 2)
      b trace_coe_pauliTracelessBasis_mul two_ne_zero (by omega : 2 ≤ m) (a := 1) one_pos
  obtain ⟨a, ha, unitRows⟩ := exists_normalizerResidual_eq_zero_of_layer_eq_zero b
    (fun _ hx ↦ hx.1) p hpb hδ
  let P := ∑ i, ‖p i‖
  let d := (Fintype.card (Fin 2) : ℝ)
  let L := (m : ℝ)
  let c := 2 + ((m + Fintype.card (Fin 2) * m : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
    L ^ 3 / (1 - (L ^ 2)⁻¹)
  obtain ⟨α, hα, hαε, hαγ, ht, hs⟩ := exists_pos_landauDepth_tolerances (ι := Fin 2)
    (show 2 ≤ m by omega) hB₀ hγ ha hη hε (show 0 ≤ P by unfold P; positivity) hq
  let N := ν + N₀ + 2
  have hN : 1 < N := by unfold N; omega
  let : NeZero N := ⟨by omega⟩
  let X := Fin 2 → ZMod (towerSize m N 1)
  let Ω := truncatedDomains (fun _ ↦ (univ : Finset X)) 0
  have hΩ : IsDomainSequence m N 1 1 ϱ Ω :=
    isDomainSequence_truncatedDomains (isDomainSequence_univ _ _ _) 0
  have hΔ (j) : truncatedDomains Ω j = Ω := by
    funext i
    simp only [Ω, truncatedDomains]
    split_ifs <;> first | rfl | omega
  have hsite (z : X) : z ∈ levelSites m N 1 Ω 1 :=
    mem_levelSites_truncatedDomains_univ le_rfl z
  have hbond (l : LatticeLink X (Fin 2)) : l ∈ retainedBonds m N 1 Ω ⟨1, by decide⟩ :=
    mem_retainedBonds_truncatedDomains_univ le_rfl l
  have hzero (z : X) : layer 1 Ω z = 0 := layer_truncatedDomains_univ (Nat.zero_le 1) z
  obtain ⟨U, V, hU, hV, hcurv, hmove, hdata⟩ :=
    exists_curved_pair_mem_domainRegularSet_of_pos (n := Fin 2)
      (hN.trans_le (le_towerSize 1)) Fin.zero_lt_one Ω hα hα
  let W := toUnitaryLevelField U
  have run := H N 1 1 ϱ (by unfold N; omega) le_rfl Ω 1 hΩ rfl le_rfl α α hα.le hα.le
    (add_pos hα hα) hαγ U V W rfl (by simpa only [hΔ] using hU) (by simpa only [hΔ] using hV)
    (by rw [hΔ]; exact hdata)
  let β := c * (α + α)
  let t := 5 * d * L * (2 * B₀) * (α + β)
  let x := L ^ 2 * t
  let s := (d * x + 2 * P * (q * x)) / η
  let jet := fun (Ω' : ℕ → Finset X) (Y : FineField (Fin 2) M m N 1) ↦
    let w := fun l ↦ L ^ linkLayer (Pi.single · 1) 1 Ω' l
    ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos m)) _)
      (fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : M))‖
  have hfix (v : X → SU) (Y : FineField (Fin 2) M m N 1)
      (hn : ∀ i ≤ 1, ∀ z ∈ levelSites m N 1 Ω i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift m N 1 i z)) *
          towerNewNormalizer contourFamily W (twistField W Y) i z = 1) :
      Matrix.specialUnitaryGroup.toUnitary ∘ v = 1 :=
    funext fun z ↦ eq_one_of_normaliser_truncatedDomains_zero contourFamily W (twistField W Y)
      (Ω := fun _ ↦ univ) (Matrix.specialUnitaryGroup.toUnitary ∘ v) hn (mem_univ z)
  refine (run ?_).elim (fun v hv ↦ hv.elim fun Y hY ↦ ?_)
  · intro j hj V' v Y _ _ _ hn _ _ Ω' D' Q' g' hg F Z u V₁ TN R₀ logU err re 𝒞 ball _ _ _
    have hΩ' : Ω' = Ω := hΔ _
    have hz (z) : layer 1 Ω' z = 0 := by rw [hΩ']; exact hzero z
    have hR (i) (hi : i ≤ 1) (z) (hz' : z ∈ levelSites m N 1 Ω' i) : R₀ i z = 1 := by
      rw [hΔ] at hn
      rw [hΩ'] at hz'
      exact hn i hi z hz'
    have hgeom : IsMultiscaleGeometry m 1 Ω' := by rw [hΩ']; exact hΩ.isMultiscaleGeometry
    have row (l) (hl : l ∈ ball) := unitRows Ω' contourFamily W V₁ σ hgeom hz F
      (fun _ ↦ pow_zero _) l ((mem_closedBall_zero_iff.mp hl).trans hs)
    constructor
    · intro l hl i hi z hzi
      have hr := hR i hi z hzi
      rw [hΩ'] at hzi
      obtain rfl := eq_of_mem_levelSites_truncatedDomains_zero hi hzi
      refine ⟨((row l hl).1 z).1, ?_⟩
      simp only [err, hr, logU, OneMemClass.coe_one, (localLog_spec ℂ M).2.1, smul_zero, sub_zero]
      exact ((row l hl).1 z).2
    · have hres (l) (hl : l ∈ ball) (z : CornerIndex m 1 Ω' univ (Fin 3)) :
          toFun (𝒞 l) z = 0 := by
        have hrow : p z.1.2 (logU (TN l 1 z.1.1)) = (Q' *ᵥ re l) z := (row l hl).2 z
        have hs' (x : X) : x ∈ levelSites m N 1 Ω' 1 := by rw [hΩ']; exact hsite x
        have hr := hR 1 le_rfl z.1.1 (hs' _)
        have he (i : ℕ) (hi : i = 1) :
            p z.1.2 (err l i (towerIndex m N 1 i z.1.1)) = (Q' *ᵥ re l) z := by
          subst i
          rw [towerIndex_self]
          simp only [err, hr, logU, OneMemClass.coe_one, (localLog_spec ℂ M).2.1, smul_zero,
            sub_zero]
          exact hrow
        have hw : Z.weight z = 1 := by
          change ((m : ℝ) ^ layer 1 Ω' z.1.1)⁻¹ ^ Fintype.card (Fin 2) = 1
          rw [hz, pow_zero, inv_one, one_pow]
        dsimp only [𝒞, toFun_ofFun]
        rw [hw, inv_one, one_smul]
        exact sub_eq_zero.mpr (he _ (by rw [hz, Nat.sub_zero]))
      intro l hl m hm
      have heq : 𝒞 l = 𝒞 m :=
        congrArg (ofFun Z) (funext fun z ↦ (hres l hl z).trans (hres m hm z).symm)
      rw [heq, sub_self, norm_zero]
      positivity
  · obtain ⟨heq, hn, _, hjet⟩ := hY
    change jet (truncatedDomains Ω 1) Y ≤ t at hjet
    rw [hΔ] at hn hjet
    rw [hfix v Y hn, gaugeTransform_one] at heq
    have hm : mixedData Ω V ≠ mixedData Ω U := by
      intro hh
      apply hmove
      funext l
      have := congrFun (congrFun hh ⟨1, by decide⟩) ⟨l, hbond l⟩
      simpa only [mixedData, finestAverage_self_apply] using this
    have hsmall (l) : ‖(Y l : M)‖ ≤ min ε 1 := by
      let w := fun l ↦ L ^ linkLayer (Pi.single · 1) 1 Ω l
      have h := (weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W
        (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos m)) _)
        (w' := fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun l ↦ (Y l : M)) l).trans
          (hjet.trans ht)
      simpa only [w, linkLayer, hzero, max_self, pow_zero, one_mul] using h
    refine ⟨N, inferInstance, by unfold N; omega, U, V, Y,
      domainRegularSet_mono (fun _ ↦ hαε) (fun _ ↦ hαε) _ hU,
      domainRegularSet_mono (fun _ ↦ hαε) (fun _ ↦ hαε) _ hV,
      hcurv, hmove, hm, ?_, heq, ?_, ?_⟩
    · intro hy
      rw [hy, twistField_zero] at heq
      exact hmove (funext fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun heq l))
    · intro l
      refine ⟨(hsmall l).trans (min_le_left _ _), ?_⟩
      refine mem_tracelessSelfAdjoint_of_gaugeTransform_twistField
        (Pi.single · 1) U V 1 Y l ?_ ?_
      · have h1 : Matrix.specialUnitaryGroup.toUnitary ∘ (1 : X → SU) = 1 :=
          funext fun _ ↦ map_one _
        rw [h1, gaugeTransform_one]
        exact congrFun heq l
      · rw [Fintype.card_fin, Nat.cast_ofNat]
        exact mul_lt_mul_of_pos_left
          (((hsmall l).trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three]))
          (by norm_num)
    · let E := FineField (Fin 2) M m N 1
      let S := fun Z : E ↦ plaquetteAction (Pi.single · 1) (reTrace (Fin 2)) univ (twistField W Z)
      let Q := fun (Z : E) (i : Fin 2) (l : ↥(retainedBonds m N 1 Ω i)) ↦
        towerNewCoord contourFamily W i Z l.1
      let B := {Z | Q Z = Q Y}
      have hdom : IsDomainSequence m N 1 1 (2 * Fintype.card (Fin 2) * m) Ω :=
        isDomainSequence_truncatedDomains (isDomainSequence_univ _ _ _) 0
      have hle : ‖Y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
        fun l ↦ (hsmall l).trans (min_le_right _ _)
      have hnorm : ‖Y‖ < Real.pi := hle.trans_lt (by linarith only [Real.pi_gt_three])
      have hf : ∀ᶠ Z in 𝓝[B] Y, Z = Y := by
        have hread (Z : E) (hZ : ‖Z‖ < Real.pi) (l) :
            Q Z ⟨1, by decide⟩ ⟨l, hbond l⟩ = Z l := by
          change towerNewCoord contourFamily W 1 Z l = Z l
          simp only [towerNewCoord, towerNewAverage_of_le contourFamily W _ le_rfl,
            levelFieldN_self, twistField, mul_inv_cancel_right]
          exact argSelfAdjoint_expUnitary ((norm_le_pi_norm Z l).trans_lt hZ)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (isOpen_lt continuous_norm continuous_const |>.mem_nhds hnorm)] with Z hZ hπ
        funext l
        rw [← hread Z hπ l, ← hread Y hnorm l, show Q Z = Q Y from hZ]
      have hr := isCriticalConfiguration_iff_of_relative_normaliser hdom rfl le_rfl
        isContourChoice_contourFamily W (reTrace (Fin 2)) reTrace_mul_comm univ
        (id : E → E) {Y} Y (fun _ ↦ Y) rfl (differentiableWithinAt_const _) (by
          filter_upwards [hf] with Z hZ
          subst Z
          refine ⟨rfl, 1, (gaugeTransform_one _ _ _).symm, fun i hi z _ ↦ ?_⟩
          rw [towerNormalizerQuotient, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply,
            Pi.inv_apply, levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel])
      refine ⟨hr.1.mp ⟨rfl, rfl, fun γ _ hev _ ↦ ?_⟩, hr.2.mp ?_⟩
      · exact (hasDerivAt_const (0 : ℝ) (S Y)).congr_of_eventuallyEq
          (hev.mono fun _ h ↦ congrArg S (Set.mem_singleton_iff.mp h.1))
      · have hmin : IsMinOn S ({Y} ∩ B) Y :=
          fun _ h ↦ le_of_eq (congrArg S (Set.mem_singleton_iff.mp h.1).symm)
        exact hmin.isLocalMinOn

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_regular_plaquette_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_regular_plaquette_witness

end LatticeGauge.LargeField
