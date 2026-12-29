/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftChartWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthCurvedFibreWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRecentreRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# The recentring at a nonconstant pure gauge

The premises of `exists_isCriticalConfiguration_zero_of_recentred` hold together for the
Pauli colour data on the whole torus. The data are the flat background, `y₁ = 0` and a pure
gauge `W₁ = g · 1` with any special unitary `g`, at the trace action on all plaquettes.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge.LargeField

open Multiscale

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ

/-- **The recentring premises hold together at a nonconstant pure gauge.** Past the threshold
for the Pauli colour data, on the whole torus, every premise holds for the flat background,
`y₁ = 0`, any special unitary gauge `g` and `W₁ = g · 1`, with the trace action on all
plaquettes. The flat field is minimal, hence critical, and the recentring makes `0` critical at
`W₁` with the new data at `W₁`. Since `W₁` is flat, this also follows directly. -/
theorem exists_isCriticalConfiguration_zero_of_recentred_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    let τ := reCLM ∘L ((PositiveContinuousLinearMap.ofClass
      (tracePositiveLinearMap (Fin 2) ℂ ℂ) : A →L[ℂ] ℂ).restrictScalars ℝ)
    ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N →
    let X := Fin 2 → ZMod (towerSize L N K)
    ∀ g : X → Matrix.specialUnitaryGroup (Fin 2) ℂ,
    let W₁ := toUnitaryLevelField (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) g (1 : LevelField (Fin 2) (Fin 2) L N K))
    IsCriticalConfiguration id
      (fun y ↦ plaquetteAction (Pi.single · 1) τ univ (twistField W₁ y))
      (fun y (i : Fin (K + 1)) (c : retainedBonds L N K (fun _ ↦ univ) i) ↦
        towerNewCoord contourFamily W₁ i y c.1)
      {y : FineField (Fin 2) A L N K | ∀ l, (y l : A) ∈ tracelessSelfAdjoint (Fin 2)}
      (fun (i : Fin (K + 1)) (c : retainedBonds L N K (fun _ ↦ univ) i) ↦
        towerNewCoord contourFamily W₁ i 0 c.1) 0 := by
  intro τ
  let b := Matrix.pauliTracelessBasis
  let p := fun i ↦ (2 : ℂ)⁻¹ • ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
    LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
  let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  obtain ⟨x₀, hx₀, ε, hε, ϱ₀, ν, h⟩ :=
    exists_isCriticalConfiguration_zero_of_recentred (ι := Fin 2) b le_rfl le_rfl p hp hpb σ
      hCσ hσ hU hL (a := 1) one_pos
  refine ⟨ν, ?_⟩
  intro N K _ hN X g W₁
  let Ω := fun _ : ℕ ↦ (univ : Finset X)
  let U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
    (1 : LevelField (Fin 2) (Fin 2) L N K)
  have hreg : toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K) ∈
      domainRegularSet (Pi.single · 1) 0 L (fun _ ↦ ε) (fun _ ↦ ε) Ω K Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (fun _ ↦ rfl) (NeZero.pos L) Ω K _
      (fun _ _ ↦ hε) (fun _ _ ↦ hε)
  have hreg₁ : toUnitaryLevelField U₁ ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ ε) (fun _ ↦ ε) Ω K Set.univ :=
    gaugeTransform_one_mem_preimage_domainRegularSet g hε Ω K Set.univ
  have hC0 : (0 : FineField (Fin 2) A L N K) ∈
      {y : FineField (Fin 2) A L N K | ∀ l, (y l : A) ∈ tracelessSelfAdjoint (Fin 2)} :=
    fun l ↦ by simp
  have hm : IsMinimalConfiguration
      (fun y ↦ plaquetteAction (Pi.single · 1) τ univ
        (twistField (toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K)) y))
      (fun y (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦ towerNewCoord contourFamily
        (toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K)) i y c.1)
      {y : FineField (Fin 2) A L N K | ∀ l, (y l : A) ∈ tracelessSelfAdjoint (Fin 2)}
      (fun (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦ towerNewCoord contourFamily
        (toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K)) i 0 c.1) 0 :=
    isMinimalConfiguration_twistField_of_holonomy_eq_one (Pi.single · 1) univ _ _ hC0
      (by intro q _; rw [twistField_zero, toUnitaryLevelField_one]
          simp [plaquetteHolonomy, squareHolonomy])
  have hcrit := hm.isCriticalConfiguration (j := id) (fun _ ↦ rfl)
    (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ univ
      (toUnitaryLevelField (1 : LevelField (Fin 2) (Fin 2) L N K)) 0).differentiableAt
  exact h (M := 1) (Ω := Ω) hN le_rfl (isDomainSequence_univ K 1 ϱ₀) rfl 1 0 ε hε.le le_rfl
    hreg 0 hC0 (fun l ↦ by simp [hx₀.le])
    (fun x ↦ by simp [backgroundDivergence_apply, unitaryConj_apply, hx₀.le])
    (by simp [backgroundDivergence_apply, unitaryConj_apply, ← Pi.zero_def]) g U₁ _ ε
    (by rw [toUnitaryLevelField_gaugeTransform, twistField_zero]) hε.le le_rfl hreg₁ τ
    (fun x y ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)) univ hcrit

/-- info:
'LatticeGauge.LargeField.exists_isCriticalConfiguration_zero_of_recentred_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isCriticalConfiguration_zero_of_recentred_witness

end LatticeGauge.LargeField
