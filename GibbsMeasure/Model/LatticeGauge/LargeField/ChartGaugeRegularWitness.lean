/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContourWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSlice
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant

/-!
# Real and relative Landau steps on the Pauli frame

The prescribed quotient can be a nonidentity special unitary at every retained
site. For the relative problem, constant link fields form a positive dimensional
family of points fixed by the identity gauge.
-/

@[expose] public section

open Finset Matrix ScaledSup Filter Topology Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)

/-- A nonzero retained displacement and a relative analytic choice in the same
colour frame, in arbitrary dimension and at every depth. -/
theorem exists_normalisedLandauStep_truncatedDomains_witness (hL : 2 ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N →
    let X := ι → ZMod (towerSize L N K)
    let W := (1 : LatticeLink X ι → unitary A)
    let F := contourFamily (ι := ι)
    let Y := FineField ι A L N K
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let H := J → ℂ
    (∃ (z : unitary A) (u : X → unitary A) (V : Y),
      (z : A) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ z ≠ 1 ∧ ‖(z : A) - 1‖ < δ ∧
      twistField W V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W ∧
      ∀ y, towerNormalizerQuotient F W u W 0 y = z) ∧
    ∃ C : Set Y, 0 ∈ C ∧ (∀ y ∈ C, ∀ e e', y e = y e') ∧
      (∀ B : selfAdjoint A, ∀ᶠ t : ℝ in 𝓝 0, (fun _ ↦ t • B) ∈ C) ∧
      ∃ (l : Y × H → H) (r : Y × H → Y),
        AnalyticWithinAt ℝ l (C ×ˢ {0}) 0 ∧ AnalyticWithinAt ℝ r (C ×ˢ {0}) 0 ∧
        ∀ y ∈ C, l (y, 0) = 0 ∧ r (y, 0) = y := by
  let b := Matrix.pauliTracelessBasis
  let F := contourFamily (ι := ι)
  let p := fun i ↦ (2 : ℂ)⁻¹ • ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
    LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
  let σ := Matrix.tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have he (i) (y : A) : p i y = (2 : ℂ)⁻¹ * ((b i : A) * y).trace := rfl
  obtain ⟨hCσ, hstar, hp, hσ', hσ⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have h𝔤 : tracelessSelfAdjoint (Fin 2) ≤ selfAdjoint.submodule ℝ A := fun _ hx ↦ hx.1
  let τ := (2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have hτ (y z : A) : τ (y * z) = τ (z * y) :=
    congrArg (fun x ↦ (2 : ℂ)⁻¹ * x) (Matrix.trace_mul_comm y z)
  have hstable (u : unitary A) : tracelessSelfAdjoint (Fin 2) ≤
      (tracelessSelfAdjoint (Fin 2)).comap (Unitary.conjRep ℝ A u) :=
    Submodule.IsUnitaryConjInvariant.le_comap u
  obtain ⟨η, hη, ν, ϱ, ε, hε, s, hs, δ₀, hδ₀, step⟩ :=
    existsUnique_normalisedLandauStep_truncatedDomains (ι := ι) b le_rfl le_rfl p
      hstar hp σ hCσ hσ' hσ hL (a := 1) one_pos
  obtain ⟨ν', ϱ', α, hα, slice⟩ :=
    analyticWithinAt_relativeLandauStep_of_regular b h𝔤 p hp σ hCσ hσ'
      ⟨p, hp, fun u y ↦ tracialCoordinates_unitaryConj b h𝔤 τ hτ p he hp σ u
        (hstable _) (hσ _) y⟩ hL (a := 1) one_pos (F := F) isContourChoice_contourFamily
  refine ⟨max ν ν', ?_⟩
  intro N K _ hN X W F' Y J H
  let Ω := fun _ : ℕ ↦ (univ : Finset X)
  have hg (a) : IsDomainSequence L N K 1 a Ω := isDomainSequence_univ _ _ _
  have reg (Ω' : ℕ → Finset X) (a : ℝ) (ha : 0 < a) :
      W ∈ domainRegularSet (Pi.single · 1) 0 L (fun _ ↦ a) (fun _ ↦ a) Ω' K Set.univ :=
    one_mem_domainRegularSet _ (fun _ ↦ rfl) (NeZero.pos L) Ω' K _ (fun _ _ ↦ ha) (fun _ _ ↦ ha)
  constructor
  · let P := ∑ i, ‖p i‖
    have hP : 0 ≤ P := by unfold P; positivity
    obtain ⟨_, _, _, w, _, hw, hw₀, hwδ, _⟩ :=
      existsUnique_normalisedLandauStep_witness (Classical.ofNonempty : ι) 0
        (ε := min (min δ δ₀) (η * s / (2 * P + 1))) (by positivity)
    let z := w 0
    let v : X → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun _ ↦ ⟨z, hw 0⟩
    let r := ‖(z : A) - 1‖
    obtain ⟨hδ', hsmall⟩ := lt_min_iff.mp hwδ
    have hv : toUnitaryLevelField (1 : LevelField ι (Fin 2) L N K) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W 0) := by
      rw [toUnitaryLevelField_one, twistField_zero]
      funext e
      change 1 = z * 1 * z⁻¹
      simp
    have hbound : 2 * P * r ≤ η * s := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * P + 1)).mp hsmall
      change r * (2 * P + 1) < η * s at h
      linarith [show 0 ≤ r from norm_nonneg _]
    have run := step (le_of_max_le_left hN) le_rfl (hg ϱ) rfl 0 ε 1 W K hε.le le_rfl
      toUnitaryLevelField_one (reg _ ε hε) 0 s r le_rfl hs.le hs.le le_rfl (norm_nonneg _)
      (hδ'.trans_le (min_le_right _ _)) K le_rfl 1 v 0 hv
    have h := run (by
      change ‖(0 : ScaledSup _)‖ ≤ (0 : ℝ)
      exact norm_zero.le) 0 (Matrix.mulVec_zero _) (star_zero _)
      (by simpa only [mul_zero, zero_add, norm_zero, add_zero] using hbound)
    obtain ⟨l, ⟨_, _, _, hq, V, hV, _⟩, _⟩ := h.2 _ h.1 (fun i _ y _ ↦ by
      rw [twistField_zero, towerNewNormalizer_self, Pi.one_apply, mul_one]
      exact le_rfl)
    rw [twistField_zero] at hV hq
    refine ⟨z, _, V, hw 0, hw₀, hδ'.trans_le (min_le_left _ _), hV, fun y ↦ ?_⟩
    have hh := hq 0 (Nat.zero_le K) y (mem_levelSites_truncatedDomains_univ (Nat.zero_le K) y)
    rw [towerNewNormalizer_self, Pi.one_apply, mul_one] at hh
    exact hh
  · obtain ⟨a, ha, run⟩ := slice (le_of_max_le_right hN) le_rfl (hg ϱ') rfl W 0 α
      (fun _ ↦ hstable _) hα.le le_rfl (reg Ω α hα)
    let C : Set Y := {y | (∀ e e', y e = y e') ∧ ∀ e, ‖(y e : A)‖ < a}
    have h0 : (0 : Y) ∈ C := ⟨fun _ _ ↦ rfl,
      fun _ ↦ by change ‖(0 : A)‖ < a; simpa using ha⟩
    refine ⟨C, h0, fun _ h ↦ h.1, ?_, fun _ ↦ 0, Prod.fst, ?_⟩
    · intro B
      have h : ∀ᶠ t : ℝ in 𝓝 0, ‖t • (B : A)‖ < a :=
        (show Continuous (fun t : ℝ ↦ ‖t • (B : A)‖) by fun_prop).continuousAt.eventually
          (gt_mem_nhds (by simpa using ha))
      exact h.mono fun _ ht ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ ht⟩
    · suffices AnalyticWithinAt ℝ (fun _ : Y × H ↦ (0 : H)) (C ×ˢ {0}) 0 ∧
          AnalyticWithinAt ℝ (Prod.fst : Y × H → Y) (C ×ˢ {0}) 0 from
        ⟨this.1, this.2, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      refine run.self_of_nhds C C {0} {0} h0 rfl (by simp [ha]) (fun _ h ↦ h.2)
        (fun _ ↦ 0) Prod.fst ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hd (x) : backgroundDivergence (Pi.single · 1) W t.1 x = 0 := by
        rw [backgroundDivergence_apply]
        refine sum_eq_zero fun μ _ ↦ ?_
        rw [ht.1.1 _ (⟨x, μ⟩ : LatticeLink X ι)]
        simp [W, unitaryConj_apply]
      have hu : (fun z : X ↦
          let y := b.equivFun.symm (fun i ↦ ((0 : H) ⟨(z, i), mem_univ z⟩).re)
          selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))) = 1 := by
        funext z
        have hz : b.equivFun.symm (fun i ↦ ((0 : H) ⟨(z, i), mem_univ z⟩).re) = 0 :=
          map_zero _
        dsimp only
        rw [hz]
        change selfAdjoint.expUnitary (-(0 : selfAdjoint A)) = 1
        simp
      refine ⟨rfl, star_zero _, ht.1, ?_, ?_, ?_, fun z hz ↦ (hz (mem_univ z)).elim⟩
      · rw [hu, gaugeTransform_one]
      · simp [hd, ← Pi.zero_def, show t.2 = 0 from ht.2]
      · intro i hi y _
        rw [hu, towerNormalizerQuotient, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply,
          Pi.inv_apply, levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel]

/-- info:
'LatticeGauge.LargeField.exists_normalisedLandauStep_truncatedDomains_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_normalisedLandauStep_truncatedDomains_witness

end LatticeGauge.LargeField
