/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeGerm
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContourWitness
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# Curved analytic Landau steps on a full tower

Use the same regular background for the full-depth induction and for the
analytic step. The incoming links and every retained target move in a Pauli
direction. A nonidentity target forces a nonzero solution.
-/

@[expose] public section

open Finset Matrix Filter Topology Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
/-- The background has nontrivial plaquette holonomy and the two fine fields are distinct.
The construction uses regular fields with identical retained data precisely at positive
depth. At depth zero the retained data determine the fine field.

In the separate analytic family, the solution moves for every sufficiently small nonzero
parameter and any real forcing direction in the projected range. -/
theorem exists_landauGauge_and_analyticStep_curved (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν) :
    let b := Matrix.pauliTracelessBasis
    let B : selfAdjoint A := ⟨b 0, (b 0).2.1⟩
    let F := contourFamily (ι := ι)
    let p := fun i ↦ (2 : ℂ)⁻¹ • ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := Matrix.tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    ∃ N₀ : ℕ, ∀ {N K : ℕ} [NeZero N], N₀ ≤ N →
    let X := ι → ZMod (towerSize L N K)
    let Ω := truncatedDomains (fun _ ↦ (univ : Finset X)) K
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let u := fun (l : J → ℂ) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))
    ∃ U V : LevelField ι (Fin 2) L N K,
    let W := toUnitaryLevelField U
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun e ↦ σ (W e)) Q 1
    let div := fun Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W Y q.1.1)
    plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ V ≠ U ∧
    (∃ (v : X → specialUnitaryGroup (Fin 2) ℂ) (Y : FineField ι A L N K),
      toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y) ∧ div Y = 0 ∧
      ∀ z, Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K 0 z)) *
        towerNewNormalizer F W (twistField W Y) 0 z = 1) ∧
    ∀ f : J → ℂ, R *ᵥ f = f → star f = f →
    ∃ (l : ℝ → J → ℂ) (Y : ℝ → FineField ι A L N K), l 0 = 0 ∧ Y 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, AnalyticAt ℝ l t ∧ AnalyticAt ℝ Y t ∧ (t ≠ 0 → l t ≠ 0) ∧
        let V₁ := twistField W (fun _ ↦ t • B)
        twistField W (Y t) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u (l t)) V₁ ∧ div (Y t) = t • f ∧
        ∀ z, towerNormalizerQuotient F W (u (l t)) V₁ 0 z =
          selfAdjoint.expUnitary (-(t • B)) := by
  intro b B F p σ
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  obtain ⟨_, _, γ, hγ, ϱ₁, ν₁, depth⟩ :=
    exists_landauGauge_of_regular_plaquette_traceless (ι := ι)
      b trace_coe_pauliTracelessBasis_mul two_ne_zero hL (a := 1) one_pos
  obtain ⟨ε, hε, ϱ₂, ν₂, germ⟩ := exists_analyticWithinAt_normalisedLandauStep_of_regular
    (ι := ι) b le_rfl le_rfl p hp hpb σ hCσ hσ hU (show 2 ≤ L by omega) (a := 1) one_pos
  refine ⟨max 2 (max ν₁ ν₂), ?_⟩
  intro N K _ hN X Ω J u
  have hn := le_of_max_le_right hN
  have hsize : 1 < towerSize L N K := by
    rw [towerSize_eq]
    exact (le_of_max_le_left hN).trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  let α := min ε (γ / 2)
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨U, V, hu, hv, hcurve, hne, hdata⟩ :=
    exists_curved_pair_mem_domainRegularSet_of_pos (n := Fin 2) hsize hμν Ω hα hα
  let Ω₀ := fun _ : ℕ ↦ (univ : Finset X)
  have hΩ (a) : IsDomainSequence L N K 1 a Ω₀ := isDomainSequence_univ _ _ _
  have hα₂ : α + α ≤ γ := by linarith only [show α ≤ γ / 2 from min_le_right _ _]
  obtain ⟨v, Y, he, hc, hd, _⟩ := depth N K 1 ϱ₁ (le_of_max_le_left hn) le_rfl
    Ω₀ K (hΩ ϱ₁) rfl le_rfl α α hα.le hα.le (add_pos hα hα) hα₂ U V _ rfl hu hv hdata
  refine ⟨U, V, ?_⟩
  intro W Q R div
  have hsite (z) : z ∈ levelSites L N K Ω 0 :=
    mem_levelSites_truncatedDomains_univ (Nat.zero_le K) z
  refine ⟨hcurve, hne, ⟨v, Y, he, hd, fun z ↦ hc 0 (Nat.zero_le _) z (hsite z)⟩, ?_⟩
  intro f hf hfr
  let T (t : ℝ) := selfAdjoint.expUnitary (-(t • B))
  have hT : AnalyticAt ℝ (fun t ↦ (T t : A)) 0 := by
    have h : AnalyticAt ℝ (fun t : ℝ ↦ t • (B : A)) 0 := analyticAt_id.smul analyticAt_const
    exact (exp_analytic (𝕂 := ℝ) _).comp (h.fun_neg.fun_const_smul (c := I))
  have htrace (t : ℝ) := (tracelessSelfAdjoint (Fin 2)).smul_mem t (b 0).2
  obtain ⟨l, Y', hl, hY, hs⟩ := germ (le_of_max_le_right hn) le_rfl
    (isDomainSequence_truncatedDomains (hΩ ϱ₂) K)
    ((truncatedDomains_of_le (Nat.zero_le K)).trans rfl)
    U (plaquetteDivergence (Pi.single · 1) 1) α hα.le (min_le_left _ _) hu
    (fun t : ℝ ↦ fun _ ↦ t • B) (fun t ↦ t • f) (fun t _ _ ↦ T t)
    (analyticAt_pi_iff.mpr fun _ ↦ analyticAt_id.smul analyticAt_const)
    (funext fun _ ↦ zero_smul _ _) (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
    (fun _ _ _ _ ↦ ⟨hT, by simp [T]⟩) Set.univ (Eventually.of_forall fun t ↦
      ⟨fun _ ↦ htrace t, by rw [mulVec_smul, hf], by rw [star_smul, star_trivial, hfr],
        fun _ _ _ _ ↦ Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary
          (-(⟨t • B, htrace t⟩ : tracelessSelfAdjoint (Fin 2)))⟩)
  rw [nhdsWithin_univ] at hs
  have ht : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ ↦ t • B) by fun_prop).tendsto 0
  refine ⟨l, Y', hl, hY, ?_⟩
  filter_upwards [hs, ht.eventually eventually_localLog_expUnitary_inv] with t hs' hlog
  obtain ⟨hl', hY', _, _, hv', hd', hq⟩ := hs'
  have hq₀ (z) := hq 0 (Nat.zero_le K) z (hsite z)
  refine ⟨analyticWithinAt_univ.mp hl', analyticWithinAt_univ.mp hY', ?_, hv', hd', hq₀⟩
  intro ht₀ heq
  have hu₀ : u 0 = 1 := by
    funext x
    have hx : b.equivFun.symm (fun i ↦ ((0 : J → ℂ) ⟨(x, i), mem_univ x⟩).re) = 0 :=
      map_zero _
    dsimp only [u]
    rw [hx]
    change selfAdjoint.expUnitary (-(0 : selfAdjoint A)) = 1
    rw [neg_zero, selfAdjoint.expUnitary_zero]
  have h := hq₀ 0
  change towerNormalizerQuotient F W (u (l t)) _ 0 0 = T t at h
  rw [heq, hu₀, towerNormalizerQuotient, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply,
    Pi.inv_apply, levelGaugeN_eq _ (Nat.zero_le K), Pi.one_apply, mul_one, inv_mul_cancel] at h
  rw [expUnitary_inv, ← show (1 : unitary A) = selfAdjoint.expUnitary (-(t • B)) from h,
    OneMemClass.coe_one, (localLog_spec ℂ A).2.1] at hlog
  have hz : t • (B : A) = 0 := by
    simpa [smul_smul] using (congrArg (fun y : A ↦ I • y) hlog.symm)
  exact b.ne_zero 0 (Subtype.ext (show (b 0 : A) = 0 from (smul_eq_zero.mp hz).resolve_left ht₀))

/-- info:
'LatticeGauge.LargeField.exists_landauGauge_and_analyticStep_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_landauGauge_and_analyticStep_curved

end LatticeGauge.LargeField
