/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeVolumeWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant

/-!
# The two normalisations on the same positive-depth torus

With Pauli colour, every positive depth and sufficiently large base size admit a
positive ball with arbitrarily small Lipschitz constant for the volume-scaled
residual. On that same ball the unscaled inequality fails below one half.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)

/-- The scaled bound and failure of the unscaled bound at the very same data,
including the branch and colour conditions for all real parts in the ball. -/
theorem exists_normalisedLandauStep_corner_bounds_witness (hL : 2 ≤ L)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη' : η < 1 / 2) :
    let b := Matrix.pauliTracelessBasis
    let p := fun i ↦ (2 : ℂ)⁻¹ • ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := Matrix.tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    let F := contourFamily (ι := ι)
    ∃ ν : ℕ, ∃ α > 0, ∀ {N K : ℕ} [NeZero N], ν ≤ N → 1 ≤ K →
    let X := ι → ZMod (towerSize L N K)
    let Ω := fun _ : ℕ ↦ (univ : Finset X)
    let R₀ := fun i (_ : ι → ZMod (towerSize L N i)) ↦ (1 : unitary A)
    let W := (1 : LatticeLink X ι → unitary A)
    let w := layerScale L K Ω
    let J := {x : X × (Fin 3) // x.1 ∈ (univ : Finset X)}
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let D := (torusDiffMatrix (fun l ↦ σ (W l))).submatrix id (Subtype.val : J → X × (Fin 3))
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ (Fin 3)) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    let u := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) (twistField W 0)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun (d : CornerIndex L K Ω univ (Fin 3) → ℝ) l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      let z := towerIndex L N K i q.1.1
      d q • p q.1.2 (r (TN l i z) - r (R₀ i z)) - (averageOn univ L K Ω Q *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α
    let lip := fun d ↦ ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 d l - 𝒞 d m‖ ≤ η * ‖l - m‖
    (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      ‖(TN l i z : A) - 1‖ < δ ∧ r (TN l i z) - r (R₀ i z) ∈ tracelessSelfAdjoint (Fin 2)) ∧
    lip (fun q ↦ (Z.weight q)⁻¹) ∧ ¬lip (fun _ ↦ 1) := by
  intro b p σ F
  have he (i) (y : A) : p i y = (2 : ℂ)⁻¹ * ((b i : A) * y).trace := rfl
  obtain ⟨_, _, hp, _, hσ⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have h𝔤 : tracelessSelfAdjoint (Fin 2) ≤ selfAdjoint.submodule ℝ A := fun _ hx ↦ hx.1
  let τ := (2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have hτ (y z : A) : τ (y * z) = τ (z * y) :=
    congrArg (fun x ↦ (2 : ℂ)⁻¹ * x) (Matrix.trace_mul_comm y z)
  have hstable (u : unitary A) : tracelessSelfAdjoint (Fin 2) ≤
      (tracelessSelfAdjoint (Fin 2)).comap (Unitary.conjRep ℝ A u) :=
    Submodule.IsUnitaryConjInvariant.le_comap u
  obtain ⟨ν, ϱ, ε, hε, α, hα, δ₀, hδ₀, H⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b le_rfl p hp σ
      ⟨p, fun _ _ _ ↦ rfl, fun u y ↦
        tracialCoordinates_unitaryConj b h𝔤 τ hτ p he hp σ u (hstable _) (hσ _) y⟩
      (fun u i j ↦ by
        unfold σ
        rw [Matrix.tracelessAdjointColour_apply_single, Complex.conj_ofReal]) hL hδ hη
  refine ⟨ν, α, hα, ?_⟩
  intro N K _ hN hK X Ω R₀ W w J Q D hw E Z u TN r re 𝒞 ball lip
  have hg : IsDomainSequence L N K 1 ϱ Ω := isDomainSequence_univ _ _ _
  have hreg : W ∈ domainRegularSet (Pi.single · 1) 0 L (fun _ ↦ ε) (fun _ ↦ ε) Ω K Set.univ :=
    one_mem_domainRegularSet _ (fun _ ↦ rfl) (NeZero.pos L) Ω K _ (fun _ _ ↦ hε) (fun _ _ ↦ hε)
  have hh := H hN le_rfl hg rfl 0 ε 1 1 W 0 1 α hε.le le_rfl toUnitaryLevelField_one
    hreg (by simp [toUnitaryLevelField_one, W, twistField_zero, Function.comp_def,
      ← Pi.one_def]) (fun _ ↦ hstable _) (by simpa using fun _ ↦ hα.le) le_rfl
  obtain ⟨hbranch, hlip⟩ :=
    hh.2 R₀ (fun _ _ _ _ ↦ one_mem _) (fun _ _ _ _ ↦ by simpa [R₀] using hδ₀)
  refine ⟨hbranch, hlip, fun hl ↦ ?_⟩
  have g := hg.isMultiscaleGeometry
  let q : CornerIndex L K Ω univ (Fin 3) :=
    ⟨(layerCorner L K Ω 0, 0), layerCorner_layerCorner (NeZero.pos L) g.nested g.block 0,
      mem_univ _⟩
  have h := normalisedLandauStep_lipschitz_lower b h𝔤 p hp σ isContourChoice_contourFamily
    g R₀ (fun _ ↦ 1) hα hη.le hl q
  have h₂ : (2 : ℝ) ≤ w q.1.1 ^ Fintype.card ι := by
    have hl : layer K Ω q.1.1 = K := Nat.findGreatest_eq (mem_univ _)
    have h₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
    unfold w layerScale
    rw [hl, ← pow_mul]
    exact h₂.trans (le_self_pow₀ (by linarith) (Nat.mul_pos hK Fintype.card_pos).ne')
  have hv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂
  linarith [le_abs_self (1 - 1 / w q.1.1 ^ Fintype.card ι)]

/-- info:
'LatticeGauge.LargeField.exists_normalisedLandauStep_corner_bounds_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_normalisedLandauStep_corner_bounds_witness

end LatticeGauge.LargeField
