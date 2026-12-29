/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthComparison
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthForcingWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContourWitness
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinReal

/-!
# Boundary forcing on a curved regular fibre

A non-corner site supplies a real forcing of prescribed norm. At the outer
radius of the analytic chart the site parameter and the returned field
are both nonzero, while the retained logarithms and the action are unchanged.
-/

@[expose] public section

open Finset Matrix Filter Topology Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)

/-- The regular comparison and the uniform retraction apply at the same
nonflat background on every sufficiently large tower of positive depth. -/
theorem exists_curved_relativeLandauRetraction {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let b := Matrix.pauliTracelessBasis
    let p := fun i ↦ (2 : ℂ)⁻¹ • ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    ∃ c > 0, ∃ α > 0, ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N → 1 ≤ K →
    let X := Fin 2 → ZMod (towerSize L N K)
    let Ω := truncatedDomains (fun _ ↦ (univ : Finset X)) K
    let G := FineField (Fin 2) A L N K
    let H : (LatticeLink X (Fin 2) → unitary A) → LatticeLink X (Fin 2) → A :=
      plaquetteDivergence (Pi.single · 1) 1
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ
    ∃ U V : LevelField (Fin 2) (Fin 2) L N K,
    let W := toUnitaryLevelField U
    let Q := cellKernelMatrix L K Ω (fun j z ↦ gaugeAverageKernel L N K contourFamily K Ω W j z σ)
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω (fun j ↦ σ (W j)) Q 1
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ layerScale L K Ω q.1.1) (fun _ ↦ layerScale_pos (NeZero.pos L) _)
      2 0 (fun _ ↦ le_rfl) 0 0
    let div := fun y : G ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : G) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    let act := fun y ↦ plaquetteAction (Pi.single · 1) (reTrace (Fin 2)) univ (twistField W y)
    let T := {f : J → ℂ | R *ᵥ f = f ∧ star f = f ∧ ‖ofFun Y f‖ ≤ c}
    W ∈ reg ∧ toUnitaryLevelField V ∈ reg ∧ V ≠ U ∧
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
    (∃ z, div z = 0 ∧ domainWilsonAction Set.univ V = (Fintype.card (Fin 2) : ℝ)⁻¹ * act z) ∧
    ∃ (f : J → ℂ) (l : (J → ℂ) → J → ℂ) (r : (J → ℂ) → G),
      f ∈ T ∧ ‖ofFun Y f‖ = c ∧ f ≠ 0 ∧ l f ≠ 0 ∧ r f ≠ 0 ∧
      ∀ g ∈ T, AnalyticWithinAt ℝ l T g ∧ AnalyticWithinAt ℝ r T g ∧
        div (r g) = g ∧ data (r g) = data 0 ∧ act (r g) = act 0 ∧
        ∀ j, (r g j : A) ∈ tracelessSelfAdjoint (Fin 2) := by
  intro b p σ
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have hreal (v i j) :
      starRingEnd ℂ ((σ v : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ v : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (b j).2.1
    unfold σ
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, ε, hε, ρ, hρ, ϱ, ν, run⟩ :=
    exists_relativeLandauRetraction_on_jetBall_of_regular (ι := Fin 2)
      b le_rfl le_rfl p hp hpb σ hCσ hσ hU (by omega : 2 ≤ L) (a := 1) one_pos
  obtain ⟨_, _, γ, hγ, _, _, _, ϱ', ν', depth⟩ :=
    exists_landauGauge_and_variational_of_mixedData (ι := Fin 2)
      b le_rfl le_rfl p hp hpb σ hCσ hσ hU hL (a := 1) one_pos
  let c := η * ρ / (4 * (Fintype.card (Fin 2) : ℝ))
  let α := min ε (γ / 2)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨c, by unfold c; positivity, α, hα, max ν ν', ?_⟩
  intro N K _ hN hK X Ω G H reg
  have hpow : 1 < L ^ K := one_lt_pow₀ (by omega : 1 < L) (Nat.ne_of_gt hK)
  have hsize : 1 < towerSize L N K := by
    rw [towerSize_eq]
    exact hpow.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  obtain ⟨U, V, hu, hv, hcurve, hne, hdata⟩ :=
    exists_curved_pair_mem_domainRegularSet_of_pos (n := Fin 2) hsize
      (by decide : (0 : Fin 2) < 1) Ω hα hα
  let Ω₀ := fun _ : ℕ ↦ (univ : Finset X)
  have hΩ (a) : IsDomainSequence L N K 1 a Ω₀ := isDomainSequence_univ _ _ _
  have hα₂ : α + α ≤ γ := by linarith only [show α ≤ γ / 2 from min_le_right _ _]
  obtain ⟨_, z, -, hz, -, -, -, -, hact, -⟩ := depth (le_of_max_le_right hN) le_rfl
    (hΩ ϱ') rfl K le_rfl α α hα.le hα.le (add_pos hα hα) hα₂ U V hu hv hdata
  refine ⟨U, V, ?_⟩
  intro W Q J R Y div data act T
  refine ⟨hu, hv, hne, hcurve, ⟨z, hz, hact⟩, ?_⟩
  obtain ⟨hc, hπ, l, r, realStep, analytic⟩ := run (le_of_max_le_left hN) le_rfl
    (isDomainSequence_truncatedDomains (hΩ ϱ) K)
    ((truncatedDomains_of_le (Nat.zero_le K)).trans rfl)
    U H α hα.le (min_le_left _ _) hu ρ hρ le_rfl
  change 0 < c at hc
  have hn : R ≠ 0 := by
    apply multiscaleLandauProjection_ne_zero_of_layerCorner_ne univ
      (x := (fun _ ↦ 1 : X)) (mem_univ _)
    intro he
    have hh := val_layerCorner_eq he (0 : Fin 2)
    simp only [Ω, layer_truncatedDomains_self, layer_univ_eq, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hsize, Nat.div_eq_of_lt hpow, zero_mul] at hh
    exact one_ne_zero hh
  have hQ : Q.map (starRingEnd ℂ) = Q := map_starRingEnd_cellKernelMatrix L K Ω fun c z ↦
    starRingEnd_gaugeAverageKernel_apply_single_eq contourFamily K Ω W c z hreal
  have hr : R.map (starRingEnd ℂ) = R :=
    map_starRingEnd_multiscaleLandauProjection univ (U := fun j ↦ σ (W j))
      (fun l ↦ hreal (W l)) hQ 1
  have hproj : IsStarProjection R := isStarProjection_multiscaleLandauProjection' univ _ _ _
  obtain ⟨f, hf, hfs, hnorm⟩ := Matrix.exists_star_mulVec_eq_self_of_isIdempotentElem
    hproj.isIdempotentElem hn hr Y hc
  have hf₀ : f ≠ 0 := by
    intro he
    rw [he, show ofFun Y 0 = 0 from rfl, norm_zero] at hnorm
    exact hc.ne hnorm
  let v := fun j ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω j
  let S := covariantGradScaling (Pi.single · 1) W v
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ v z.1 ^ 2)
    (fun _ ↦ sq_nonneg _)
  let inputs := {y : G | (∀ j, (y j : A) ∈ tracelessSelfAdjoint (Fin 2)) ∧
    ‖ofFun S (fun j ↦ (y j : A))‖ ≤ 2 * c}
  have hzero : (0 : G) ∈ inputs := by
    refine ⟨fun _ ↦ Submodule.zero_mem _, ?_⟩
    change ‖(0 : ScaledSup S)‖ ≤ 2 * c
    rw [norm_zero]
    positivity
  have hft : f ∈ T := ⟨hf, hfs, hnorm.le⟩
  obtain ⟨⟨-, -, ho, hv', hd, -, -⟩, -⟩ := realStep (0, f) ⟨hzero, hft⟩
  let u := fun (l : J → ℂ) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))
  let l₀ := l (0, f)
  let y := r (0, f)
  change twistField W y = gaugeTransform _ _ (u l₀) (twistField W 0) at hv'
  change div y = f at hd
  have hy : y ≠ 0 := by
    intro he
    apply hf₀
    rw [← hd, he]
    simp only [backgroundDivergence_apply, sum_sub_distrib, map_sub, map_sum, Pi.zero_apply,
      ZeroMemClass.coe_zero, map_zero, sum_const_zero, sub_self, div]
    exact Matrix.mulVec_zero R
  have hl₀ : l₀ ≠ 0 := by
    intro he
    have hu₀ : u l₀ = 1 := by
      rw [he]
      funext z
      simp only [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Pi.zero_apply, zero_re, zero_smul, sum_const_zero, Pi.one_apply, u]
      change selfAdjoint.expUnitary (-(0 : selfAdjoint A)) = 1
      rw [neg_zero, selfAdjoint.expUnitary_zero]
    rw [hu₀, gaugeTransform_one] at hv'
    apply hy
    funext j
    have he' : selfAdjoint.expUnitary (y j) = selfAdjoint.expUnitary (0 : selfAdjoint A) :=
      mul_right_cancel (show selfAdjoint.expUnitary (y j) * W j =
        selfAdjoint.expUnitary (0 : selfAdjoint A) * W j from congrFun hv' j)
    rw [← argSelfAdjoint_expUnitary (x := y j) ((ho j).trans_lt hπ), he']
    exact argSelfAdjoint_expUnitary (x := (0 : selfAdjoint A)) (by simp [Real.pi_pos])
  let i := fun g : J → ℂ ↦ ((0 : G), g)
  refine ⟨f, l ∘ i, r ∘ i, hft, hnorm, hf₀, hl₀, hy, ?_⟩
  intro g hg
  have hm : Set.MapsTo i T (inputs ×ˢ T) := fun _ h ↦ ⟨hzero, h⟩
  have hi : AnalyticWithinAt ℝ i T g :=
    (analyticAt_const.prod analyticAt_id).analyticWithinAt
  obtain ⟨hl, hr', -⟩ := analytic (i g) (hm hg)
  obtain ⟨⟨-, -, -, -, hd', -, -⟩, hC, -, -, -, -, he, ha⟩ := realStep (i g) (hm hg)
  exact ⟨hl.comp hi hm, hr'.comp hi hm, hd', he, ha _ reTrace_mul_comm univ, hC⟩

/-- info:
'LatticeGauge.LargeField.exists_curved_relativeLandauRetraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_relativeLandauRetraction

end LatticeGauge.LargeField
