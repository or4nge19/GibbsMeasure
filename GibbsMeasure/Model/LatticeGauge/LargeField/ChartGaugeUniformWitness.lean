/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUniform
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlatWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContourWitness
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinReal

/-!
# Three independent Pauli parameters

At every positive depth the projected forcing admits a nonzero real direction.
The links and coarse target move independently of it on a full weighted ball.
-/

@[expose] public section

open Finset Matrix Filter Topology Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)
local notation "P" => ℝ × ℝ × ℝ

/-- All three directions can move simultaneously. The same weighted radius works
for every positive depth, including for dyadic blocks. -/
theorem exists_analyticStep_pauli {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let b := Matrix.pauliTracelessBasis
    let B : selfAdjoint A := ⟨b 0, (b 0).2.1⟩
    let p := fun i ↦ (2 : ℂ)⁻¹ • ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    ∃ c > 0, ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N → 1 ≤ K →
    let X := Fin 2 → ZMod (towerSize L N K)
    let Ω := fun _ : ℕ ↦ (univ : Finset X)
    let W := toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K)
    let Q := cellKernelMatrix L K Ω (fun j z ↦ gaugeAverageKernel L N K contourFamily K Ω W j z σ)
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω (fun j ↦ σ (W j)) Q 1
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ layerScale L K Ω q.1.1) (fun _ ↦ layerScale_pos (NeZero.pos L) _)
      2 0 (fun _ ↦ le_rfl) 0 0
    let Z := fun t : P ↦ fun _ : LatticeLink X (Fin 2) ↦ t.1 • B
    let T := fun t : P ↦ selfAdjoint.expUnitary (-(t.2.1 • B))
    let u := fun (l : J → ℂ) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))
    ∃ f : J → ℂ, f ≠ 0 ∧ R *ᵥ f = f ∧ star f = f ∧
      let S := {t : P | (L : ℝ) ^ K * ‖t.1 • B‖ + ‖t.2.1 • B‖ + ‖ofFun Y (t.2.2 • f)‖ ≤ c}
      S ∈ 𝓝 0 ∧ ∃ (l : P → J → ℂ) (V : P → FineField (Fin 2) A L N K), ∀ t ∈ S,
        AnalyticWithinAt ℝ l S t ∧ AnalyticWithinAt ℝ V S t ∧
        twistField W (V t) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u (l t)) (twistField W (Z t)) ∧
        R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V t) q.1.1)) =
          t.2.2 • f ∧
        ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          towerNormalizerQuotient contourFamily W (u (l t)) (twistField W (Z t)) i z = T t := by
  intro b B p σ
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have hreal (v i j) :
      starRingEnd ℂ ((σ v : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ v : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (b j).2.1
    unfold σ
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨c, hc, _, _, _, _, ε, hε, ϱ, ν, run⟩ :=
    exists_analyticWithinAt_normalisedLandauStep_uniform (ι := Fin 2)
      b le_rfl le_rfl p hp hpb σ hCσ hσ hU hL (a := 1) one_pos
  refine ⟨c, hc, ν, ?_⟩
  intro N K _ hN hK X Ω W Q J R Y Z T u
  have hΩ : IsDomainSequence L N K 1 ϱ Ω := isDomainSequence_univ _ _ _
  have hn : R ≠ 0 := by
    apply multiscaleLandauProjection_ne_zero_of_layerCorner_ne univ
      (x := (fun _ ↦ 1 : X)) (mem_univ _)
    intro he
    have hh := val_layerCorner_eq he (0 : Fin 2)
    have hpow : 1 < L ^ K := one_lt_pow₀ hL (Nat.ne_of_gt hK)
    have hsize : 1 < towerSize L N K := by
      rw [towerSize_eq]
      exact hpow.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos N))
    simp only [Ω, layer_univ_eq, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hsize,
      Nat.div_eq_of_lt hpow, zero_mul] at hh
    exact one_ne_zero hh
  have hQ : Q.map (starRingEnd ℂ) = Q := map_starRingEnd_cellKernelMatrix L K Ω fun c z ↦
    starRingEnd_gaugeAverageKernel_apply_single_eq contourFamily K Ω W c z hreal
  have hr : R.map (starRingEnd ℂ) = R :=
    map_starRingEnd_multiscaleLandauProjection univ (U := fun j ↦ σ (W j))
      (fun l ↦ hreal (W l)) hQ 1
  have hproj : IsStarProjection R := isStarProjection_multiscaleLandauProjection' univ _ _ _
  obtain ⟨j, hj⟩ : ∃ j, R.col j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j ↦ congrFun (h j) i)
  let f := R.col j
  have hf : R *ᵥ f = f := by
    unfold f
    rw [← col_mul_eq_mulVec_col, show R * R = R from hproj.isIdempotentElem]
  have hs : star f = f := funext fun i ↦ congrArg (fun M : Matrix J J ℂ ↦ M i j) hr
  refine ⟨f, hj, hf, hs, ?_⟩
  intro S
  constructor
  · have hcont : Continuous (fun t : P ↦ ofFun Y (t.2.2 • f)) :=
      (equiv Y).symm.continuous.comp (by fun_prop : Continuous (fun t : P ↦ t.2.2 • f))
    have h : Continuous (fun t : P ↦
        (L : ℝ) ^ K * ‖t.1 • B‖ + ‖t.2.1 • B‖ + ‖ofFun Y (t.2.2 • f)‖) :=
      Continuous.add (by fun_prop) hcont.norm
    have hy : ofFun Y 0 = 0 := rfl
    exact (h.continuousAt.eventually (gt_mem_nhds (by simpa [hy] using hc))).mono fun _ h ↦ h.le
  have hreg : W ∈ domainRegularSet (Pi.single · 1) 0 L (fun _ ↦ ε) (fun _ ↦ ε) Ω K Set.univ := by
    unfold W
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (fun _ ↦ rfl) (NeZero.pos L) Ω K _
      (fun _ _ ↦ hε) (fun _ _ ↦ hε)
  have htrace (x : ℝ) := (tracelessSelfAdjoint (Fin 2)).smul_mem x (b 0).2
  obtain ⟨l, V, hsol⟩ := run hN le_rfl hΩ rfl 1 0 ε hε.le le_rfl hreg
    Z (fun t ↦ t.2.2 • f) (fun t _ _ ↦ T t)
    (fun t ↦ (L : ℝ) ^ K * ‖t.1 • B‖) (fun t ↦ ‖t.2.1 • B‖) S (by
      intro t ht
      refine ⟨by positivity, norm_nonneg _, ht, fun _ ↦ htrace _, fun e ↦ ?_, fun x ↦ ?_,
        by rw [mulVec_smul, hf], by rw [star_smul, star_trivial, hs], fun _ _ _ _ ↦
          Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary
            (-(⟨t.2.1 • B, htrace _⟩ : tracelessSelfAdjoint (Fin 2))), fun _ _ _ _ ↦ ?_⟩
      · simp only [layerScale, Ω, layer_univ_eq]
        exact le_rfl
      · have hzero : backgroundDivergence (Pi.single · 1) W (Z t) x = 0 := by
          simp [W, toUnitaryLevelField_one, backgroundDivergence_one, Z]
        rw [hzero, norm_zero, mul_zero]
        positivity
      · exact (Unitary.norm_expUnitary_sub_one_le _).trans_eq (norm_neg _))
  refine ⟨l, V, ?_⟩
  intro t ht
  obtain ⟨⟨_, _, hq, hd⟩, _, _, he, _, hw, _, han⟩ := hsol t ht
  have hT : AnalyticAt ℝ (fun d ↦ (T d : A)) t := by
    have h : AnalyticAt ℝ (fun d : P ↦ d.2.1 • (B : A)) t :=
      (analyticAt_fst.comp analyticAt_snd).smul analyticAt_const
    exact (exp_analytic (𝕂 := ℝ) _).comp (h.fun_neg.fun_const_smul (c := I))
  obtain ⟨hl, hv⟩ := han (analyticAt_pi_iff.mpr fun _ ↦ analyticAt_fst.smul analyticAt_const)
    ((analyticAt_snd.comp analyticAt_snd).smul analyticAt_const) (fun _ _ _ _ ↦ hT)
  refine ⟨hl, hv, hw, ?_, hq⟩
  rw [he]
  exact hd

/-- info:
'LatticeGauge.LargeField.exists_analyticStep_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_analyticStep_pauli

end LatticeGauge.LargeField
