/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialEstimateDomainStrictWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFinest
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthUnitRows
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerActionGradientWitness
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# A curved joint witness for the depth induction

On a one-step tower with empty second domain the step still solves the real
contour equation on a positive ball. All cells are singletons. A nonidentity
link gives curvature, and a gauge supported at the origin moves the mixed data.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

/-- On every nontrivial torus a single curved link and a gauge supported at its source
give distinct regular fields with arbitrarily close data on every retained bond. -/
theorem exists_curved_pair_mem_domainRegularSet_of_pos {ι n : Type*}
    [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nontrivial n]
    {L N K : ℕ} [NeZero L] [NeZero N] (hN : 1 < towerSize L N K) {μ ν : ι} (hμν : μ < ν)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {α e : ℝ} (hα : 0 < α) (he : 0 < e) :
    let reg := domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ
    ∃ U V : LevelField ι n L N K, toUnitaryLevelField U ∈ reg ∧ toUnitaryLevelField V ∈ reg ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ V ≠ U ∧
      ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
        ‖(mixedData Ω V i l : Matrix n n ℂ) - mixedData Ω U i l‖ ≤ e := by
  intro reg
  let : Nonempty ι := ⟨μ⟩
  let : Fact (1 < towerSize L N K) := ⟨hN⟩
  let X := ι → ZMod (towerSize L N K)
  have hne (i : ι) : (Pi.single i 1 : X) ≠ 0 := by
    intro h
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  let a := α * levelSpacing L K ^ 3 / (4 * Fintype.card ι)
  have ha : 0 < a := by
    have := levelSpacing_pos (NeZero.pos L) K
    unfold a
    positivity
  obtain ⟨g, hg, hg'⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial
    (n := n) (r := min (a / 4) (e / 2)) (by positivity)
  have hg1 : g ≠ 1 := by
    rintro rfl
    simp at hg
  rw [lt_min_iff] at hg'
  let U : LevelField ι n L N K := fun l ↦ if l = ⟨0, μ⟩ then g else 1
  let u : X → Matrix.specialUnitaryGroup n ℂ := fun z ↦ if z = 0 then g else 1
  let V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  have hU : toUnitaryLevelField U ∈ reg := by
    refine mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le hα Ω _ fun pl ↦ ?_
    rw [plaquetteHolonomy_toUnitaryLevelField]
    have h := norm_plaquetteHolonomy_ite_sub_one_le (Matrix.specialUnitaryGroup.toUnitary (n := n))
      (Pi.single · (1 : ZMod (towerSize L N K))) (⟨0, μ⟩ : LatticeLink X ι) g pl
    refine h.trans ?_
    change 4 * ‖(g : Matrix n n ℂ) - 1‖ ≤ a
    linarith only [hg'.1]
  refine ⟨U, V, hU, (toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff
    (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) u U).2 hU,
    (plaquetteHolonomy_ite_eq _ hμν (hne ν) 0 g).trans_ne hg1,
    gaugeTransform_ite_ne_self (Pi.single · 1) (μ := μ) (by rw [zero_add]; exact hne μ) hg1 U,
    fun i l ↦ ?_⟩
  have hu (z : X) : ‖(u z : Matrix n n ℂ) - 1‖ ≤ e / 2 := by
    unfold u
    split
    · exact hg'.2.le
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  exact (norm_mixedData_gaugeTransform_sub_le Ω U u hu i l).trans (by linarith)

/-- info:
'LatticeGauge.LargeField.exists_curved_pair_mem_domainRegularSet_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_pair_mem_domainRegularSet_of_pos

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Curved, distinct regular fields with a nonzero chart displacement on arbitrarily
large tori. The induction runs through depth one with only finest sites retained. -/
theorem exists_gaugeTransform_twistField_of_regular_mixedData_witness (N₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
    ∃ (U V : LevelField (Fin 2) (Fin 2) 2 N 1) (Y : FineField (Fin 2) M 2 N 1),
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 N 1)))) 0
      let reg := domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := M)
        (Pi.single · 1) 1) 2 (fun _ ↦ ε) (fun _ ↦ ε) Ω 1 Set.univ
      toUnitaryLevelField U ∈ reg ∧ toUnitaryLevelField V ∈ reg ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 ∧
      V ≠ U ∧ mixedData Ω V ≠ mixedData Ω U ∧ Y ≠ 0 ∧
      toUnitaryLevelField V = twistField (toUnitaryLevelField U) Y ∧
      ∀ l, ‖(Y l : M)‖ ≤ ε := by
  let b := Matrix.pauliTracelessBasis
  let p (i : Fin 3) : M →L[ℂ] ℂ := (2 : ℂ)⁻¹ •
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : M)).toContinuousLinearMap
  have he (i) (y : M) : p i y = (2 : ℂ)⁻¹ * ((b i : M) * y).trace := rfl
  have hp (i y) : p i (star y) = star (p i y) := by
    have hs : star (b i : M) = (b i : M) := (b i).2.1
    rw [he, he, star_mul, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
      star_mul, hs, Matrix.trace_mul_comm]
    simp [mul_comm]
  have hpb (i j) : p i (b j : M) = if i = j then 1 else 0 := by
    rw [he, show ((b i : M) * b j).trace = _ from trace_coe_pauliTracelessBasis_mul i j]
    split <;> norm_num
  have hβ : ∀ i j, ((b i : M) * b j).trace = if i = j then 2 else 0 :=
    trace_coe_pauliTracelessBasis_mul
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  let σ := Matrix.tracelessAdjointColour b hβ h2
  have hσ := Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ h2
  obtain ⟨η, hη, δ, hδ, γ, hγ, q, hq, ϱ, ν, H⟩ :=
    exists_gaugeTransform_twistField_of_regular_mixedData (ι := Fin 2) (L := 2)
      b le_rfl p hp hpb σ (by positivity) hσ
      (fun a i j ↦ by
        unfold σ
        rw [Matrix.tracelessAdjointColour_apply_single, Complex.conj_ofReal])
      le_rfl (a := 1) one_pos (B₀ := 1) le_rfl (C₂ := 0) le_rfl
  obtain ⟨a, ha, unitRows⟩ := exists_normalizerResidual_eq_zero_of_layer_eq_zero b
    (fun _ hx ↦ hx.1) p hpb hδ
  let P := ∑ i, ‖p i‖
  let d := (Fintype.card (Fin 2) : ℝ)
  let L := ((2 : ℕ) : ℝ)
  let c := 2 + ((2 + Fintype.card (Fin 2) * 2 : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
    L ^ 3 / (1 - (L ^ 2)⁻¹)
  let T := 5 * d * L * (2 * 1) * (1 + 2 * c)
  let C := (d * (L ^ 2 * T) + 2 * P * (q * (L ^ 2 * T))) / η
  have hc : 0 ≤ c := by norm_num [c, d, L]
  have hT : 1 ≤ T := by norm_num [T, d, L]; linarith
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let α := min (γ / 2) (min (a / (C + 1)) (ε / T))
  have hP : 0 ≤ P := by unfold P; positivity
  have hC : 0 ≤ C := by unfold C L d; positivity
  have hα : 0 < α := by unfold α; positivity
  have hαγ : α + α ≤ γ := by
    have h : α ≤ γ / 2 := min_le_left _ _
    linarith only [h]
  have hCa : C * α ≤ a := by
    have h : α ≤ a / (C + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hα]
  have hεt : T * α ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ hT']
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hαε : α ≤ ε := (le_mul_of_one_le_left hα.le hT).trans hεt
  let N := ν + N₀ + 2
  have hN : 1 < N := by unfold N; omega
  let : NeZero N := ⟨by omega⟩
  let X := Fin 2 → ZMod (towerSize 2 N 1)
  let Ω := truncatedDomains (fun _ ↦ (univ : Finset X)) 0
  have hΩ : IsDomainSequence 2 N 1 1 ϱ Ω :=
    isDomainSequence_truncatedDomains (isDomainSequence_univ _ _ _) 0
  have hΔ (j) : truncatedDomains Ω j = Ω := by
    funext i
    simp only [Ω, truncatedDomains]
    split_ifs <;> first | rfl | omega
  have hsite (z : X) : z ∈ levelSites 2 N 1 Ω 1 :=
    mem_levelSites_truncatedDomains_univ le_rfl z
  have hbond (l : LatticeLink X (Fin 2)) : l ∈ retainedBonds 2 N 1 Ω ⟨1, by decide⟩ :=
    mem_retainedBonds_truncatedDomains_univ le_rfl l
  have hzero (z : X) : layer 1 Ω z = 0 := layer_truncatedDomains_univ (Nat.zero_le 1) z
  obtain ⟨U, V, hU, hV, hcurv, hmove, hdata⟩ :=
    exists_curved_pair_mem_domainRegularSet_of_pos (n := Fin 2)
      (hN.trans_le (le_towerSize 1)) Fin.zero_lt_one Ω hα hα
  let W := toUnitaryLevelField U
  let D := plaquetteDivergence (A := M) (fun μ ↦ (Pi.single μ 1 : X)) 1
  have run := H N 1 1 ϱ (by unfold N; omega) le_rfl Ω 1 hΩ rfl le_rfl D
    (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) α α hα.le hα.le
    (by positivity) hαγ U V W rfl (by simpa only [hΔ] using hU) (by simpa only [hΔ] using hV)
    (by rw [hΔ]; exact hdata)
    (fun l _ hx ↦ Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) hx)
    (fun l i j ↦ by
      unfold σ
      rw [Matrix.tracelessAdjointColour_apply_single, LinearMap.toMatrix_apply, he]
      have h := Matrix.trace_basis_mul_eq_mul_repr b hβ (Matrix.tracelessUnitaryConj (W l) (b j)) i
      rw [unitaryConj_apply, ← Matrix.coe_tracelessUnitaryConj_apply, h, inv_mul_cancel_left₀ h2])
  let β := c * (α + α)
  let t := 5 * d * L * (2 * 1) * (α + β)
  let x := L ^ 2 * t
  let s := (d * x + 2 * P * (q * x)) / η
  let S := L * (2 * (d * x + (∑ i, ‖(b i : M)‖) * s))
  have hb : 0 ≤ β := by unfold β; positivity
  have ht : t ≤ ε := by
    refine le_trans (le_of_eq ?_) hεt
    unfold t T β
    ring
  have hs : s ≤ a := by
    refine le_trans (le_of_eq ?_) hCa
    unfold s x t β C T
    ring
  let jet := fun (Ω' : ℕ → Finset X) (Y : FineField (Fin 2) M 2 N 1) ↦
    let w := fun l ↦ L ^ linkLayer (Pi.single · 1) 1 Ω' l
    ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos 2)) _)
      (fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : M))‖
  have hfix (v : X → SU) (Y : FineField (Fin 2) M 2 N 1)
      (hn : ∀ i ≤ 1, ∀ z ∈ levelSites 2 N 1 Ω i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift 2 N 1 i z)) *
          towerNewNormalizer contourFamily W (twistField W Y) i z = 1) :
      Matrix.specialUnitaryGroup.toUnitary ∘ v = 1 :=
    funext fun z ↦ eq_one_of_normaliser_truncatedDomains_zero contourFamily W (twistField W Y)
      (Ω := fun _ ↦ univ) (Matrix.specialUnitaryGroup.toUnitary ∘ v) hn (mem_univ z)
  refine (run ?_ ?_).elim (fun v hv ↦ hv.elim fun Y hY ↦ ?_)
  · intro j hj V' v Y _ _ _ hn _ _ Ω' D' Q' g' hg F Z u V₁ TN R₀ logU err re 𝒞 ball _ _ _
    have hΩ' : Ω' = Ω := hΔ _
    have hz (z) : layer 1 Ω' z = 0 := by rw [hΩ']; exact hzero z
    have hR (i) (hi : i ≤ 1) (z) (hz' : z ∈ levelSites 2 N 1 Ω' i) : R₀ i z = 1 := by
      rw [hΔ] at hn
      rw [hΩ'] at hz'
      exact hn i hi z hz'
    have hgeom : IsMultiscaleGeometry 2 1 Ω' := by rw [hΩ']; exact hΩ.isMultiscaleGeometry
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
    · have hres (l) (hl : l ∈ ball) (z : CornerIndex 2 1 Ω' univ (Fin 3)) :
          toFun (𝒞 l) z = 0 := by
        have hrow : p z.1.2 (logU (TN l 1 z.1.1)) = (Q' *ᵥ re l) z := (row l hl).2 z
        have hs' (x : X) : x ∈ levelSites 2 N 1 Ω' 1 := by rw [hΩ']; exact hsite x
        have hr := hR 1 le_rfl z.1.1 (hs' _)
        have he (i : ℕ) (hi : i = 1) :
            p z.1.2 (err l i (towerIndex 2 N 1 i z.1.1)) = (Q' *ᵥ re l) z := by
          subst i
          rw [towerIndex_self]
          simp only [err, hr, logU, OneMemClass.coe_one, (localLog_spec ℂ M).2.1, smul_zero,
            sub_zero]
          exact hrow
        have hw : Z.weight z = 1 := by
          change ((2 : ℝ) ^ layer 1 Ω' z.1.1)⁻¹ ^ Fintype.card (Fin 2) = 1
          rw [hz, pow_zero, inv_one, one_pow]
        dsimp only [𝒞, toFun_ofFun]
        rw [hw, inv_one, one_smul]
        exact sub_eq_zero.mpr (he _ (by rw [hz, Nat.sub_zero]))
      intro l hl m hm
      have heq : 𝒞 l = 𝒞 m :=
        congrArg (ofFun Z) (funext fun z ↦ (hres l hl z).trans (hres m hm z).symm)
      rw [heq, sub_self, norm_zero]
      positivity
  · intro j hj _ V' v Y _ hclose heq hn _ hval _ h50
    rw [hΔ] at hn hclose
    rw [hfix v Y hn, gaugeTransform_one] at heq
    have hdist (l) : ‖((twistField W Y l : unitary M) : M) - W l‖ ≤ β := by
      rw [← heq]
      change ‖(V' l : M) - U l‖ ≤ β
      have h := hclose ⟨1, by decide⟩ ⟨l, hbond l⟩
      simpa only [mixedData, finestAverage_self_apply] using h.le
    have hv (l) : ‖(Y l : M)‖ ≤ S := by
      have h := hval l
      simpa only [hΔ, linkLayer, hzero, max_self, pow_zero, one_mul] using h
    have hS : 0 ≤ S := (norm_nonneg _).trans (hv ⟨0, 0⟩)
    have hS1 : S ≤ 1 := by
      change 50 * (d * L ^ 3) * S ≤ 1 at h50
      norm_num [d, L] at h50
      linarith only [h50]
    change jet (truncatedDomains Ω (j + 1)) Y ≤
      1 * (4 * α + 2 * (2 * d * L * β) + 2 * (1 + 0) * S ^ 2 + 20 * (d * L ^ 3) * α * S)
    rw [hΔ]
    have bound : jet Ω Y ≤ 4 * β :=
      norm_ofFun_covariantGradScaling_le_of_truncatedDomains_zero
        (fun _ ↦ univ) W Y hb (fun l ↦ (hv l).trans hS1) hdist
    refine bound.trans ?_
    norm_num [d, L]
    linarith only [hb, hα, mul_nonneg hα.le hS, sq_nonneg S]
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
    refine ⟨N, inferInstance, by unfold N; omega, U, V, Y,
      domainRegularSet_mono (fun _ ↦ hαε) (fun _ ↦ hαε) _ hU,
      domainRegularSet_mono (fun _ ↦ hαε) (fun _ ↦ hαε) _ hV,
      hcurv, hmove, hm, ?_, heq, ?_⟩
    · intro hy
      rw [hy, twistField_zero] at heq
      exact hmove (funext fun l ↦
        Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun heq l))
    · intro l
      let w := fun l ↦ L ^ linkLayer (Pi.single · 1) 1 Ω l
      have h := (weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W
        (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos 2)) _)
        (w' := fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun l ↦ (Y l : M)) l).trans
          (hjet.trans ht)
      simpa only [w, linkLayer, hzero, max_self, pow_zero, one_mul] using h

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_regular_mixedData_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_regular_mixedData_witness

end LatticeGauge.LargeField
