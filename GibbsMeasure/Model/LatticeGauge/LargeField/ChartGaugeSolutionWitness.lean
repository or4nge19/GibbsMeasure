/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSolution
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Model.LatticeGauge.TowerStep

/-!
# An analytic special unitary displacement at positive depth

A nonzero Pauli generator gives a moving retained target. The same constant
gauge solves the fine equation on the flat torus at every depth. Apply the
solution theorem with both multiscale inverses supplied by the contour frame.
-/

@[expose] public section

open Finset Matrix Filter Topology Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin 3)

/-- A real analytic solution with a nonzero site coordinate for every nonzero
parameter and an exponential Pauli target on every retained layer. -/
theorem exists_analyticAt_normalisedLandauStep_witness (hL : 2 ≤ L) :
    let b := Matrix.pauliTracelessBasis
    let B : selfAdjoint A := ⟨b 0, (b 0).2.1⟩
    let F := contourFamily (ι := ι)
    ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N →
    let X := ι → ZMod (towerSize L N K)
    let J := {x : X × Fin 3 // x.1 ∈ (univ : Finset X)}
    let W := (1 : LatticeLink X ι → unitary A)
    let u := fun (l : J → ℂ) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, y.2.1⟩ : selfAdjoint A))
    ∃ l : ℝ → J → ℂ, AnalyticAt ℝ l 0 ∧ ∀ t,
      l t ⟨(0, 0), mem_univ _⟩ = t ∧
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u (l t)) W = W ∧
      ∀ i ≤ K, ∀ z, towerNormalizerQuotient F W (u (l t)) W i z =
        selfAdjoint.expUnitary (-(t • B)) := by
  intro b B F
  let p := fun i ↦ (2 : ℂ)⁻¹ • ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
    LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
  let σ := Matrix.tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have he (i) (y : A) : p i y = (2 : ℂ)⁻¹ * ((b i : A) * y).trace := rfl
  obtain ⟨hCσ, _, hp, hσ', hσ⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  have h𝔤 : tracelessSelfAdjoint (Fin 2) ≤ selfAdjoint.submodule ℝ A := fun _ hx ↦ hx.1
  let τ := (2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ
  have hτ (y z : A) : τ (y * z) = τ (z * y) :=
    congrArg (fun x ↦ (2 : ℂ)⁻¹ * x) (Matrix.trace_mul_comm y z)
  have hstable (u : unitary A) : tracelessSelfAdjoint (Fin 2) ≤
      (tracelessSelfAdjoint (Fin 2)).comap (Unitary.conjRep ℝ A u) :=
    Submodule.IsUnitaryConjInvariant.le_comap u
  obtain ⟨_, _, _, _, ε, ν, _, _, _, hε, frame⟩ :=
    exists_norm_multiscaleLandauOperators_contourFrame_le (ι := ι) σ
      hCσ hσ' hL (a := 1) one_pos
  refine ⟨ν, ?_⟩
  intro N K _ hN X J W u
  let Ω := fun _ : ℕ ↦ (univ : Finset X)
  have hg : IsDomainSequence L N K 1 1 Ω := isDomainSequence_univ _ _ _
  obtain ⟨_, hB, hK, _⟩ := frame N K K Ω hg.isMultiscaleGeometry le_rfl hN
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) (univ : Finset ι).toList (nodup_toList _)
    (fun i ↦ mem_toList.mpr (mem_univ i)) F isContourChoice_contourFamily W 0 le_rfl hε.le
    (fun pl ↦ by simp [W, plaquetteHolonomy, squareHolonomy])
  obtain ⟨r, hr, run⟩ := analyticAt_normalisedLandauStep (N := N) (K := K) (E := ℝ)
    (L := L) b h𝔤 p hp σ (fun u y ↦ tracialCoordinates_unitaryConj b h𝔤 τ hτ p he hp σ u
      (hstable _) (hσ _) y) (F := F) isContourChoice_contourFamily
  let l := fun (t : ℝ) (q : J) ↦ if q.1.2 = 0 then (t : ℂ) else 0
  let v := fun t : ℝ ↦ selfAdjoint.expUnitary (-(t • B))
  have hu (t : ℝ) : u (l t) = fun _ ↦ v t := by
    funext x
    apply congrArg selfAdjoint.expUnitary
    apply congrArg Neg.neg
    apply Subtype.ext
    have h : b.equivFun.symm (fun i ↦ (l t ⟨(x, i), mem_univ x⟩).re) = t • b 0 := by
      rw [Module.Basis.equivFun_symm_apply, sum_eq_single 0]
      · simp [l]
      · intro j _ hj
        simp [l, hj]
      · simp
    exact congrArg (fun y : tracelessSelfAdjoint (Fin 2) ↦ (y : A)) h
  have hw (t : ℝ) : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u (l t)) W = W := by
    funext e
    simp [gaugeTransform, hu, W]
  have hq (t) (i) (hi : i ≤ K) (z) :
      towerNormalizerQuotient F W (u (l t)) W i z = v t := by
    unfold towerNormalizerQuotient
    rw [hw, towerNewNormalizer_self, inv_one, one_mul, mul_one, levelGaugeN_eq _ hi, hu]
  refine ⟨l, ?_, fun t ↦ ⟨by simp [l], hw t, hq t⟩⟩
  have hv : AnalyticAt ℝ (fun t ↦ (v t : A)) 0 := by
    have h : AnalyticAt ℝ (fun t : ℝ ↦ t • (B : A)) 0 := analyticAt_id.smul analyticAt_const
    exact (exp_analytic (𝕂 := ℝ) _).comp (h.fun_neg.fun_const_smul (c := I))
  have hl : Tendsto l (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun q ↦ ?_
    by_cases h : q.1.2 = 0
    · simpa [l, h] using (continuous_ofReal.tendsto 0)
    · simp [l, h]
  obtain ⟨ε, hε', step⟩ := run hg.isMultiscaleGeometry rfl W (fun _ ↦ hstable _) 1 hB hK
    (by
      intro i _ z _ j _ _ c _ _ t _
      rw [show W = 1 from rfl, levelFieldN_one]
      change ‖((pathHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * towerSize L N j)) ι → unitary A)
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r
      simpa [pathHolonomy_one] using hr)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun t _ _ ↦ v t)
    analyticAt_const rfl analyticAt_const rfl
    (fun _ _ _ _ ↦ ⟨hv, by simp [v]⟩)
  refine (step l (fun _ ↦ 0) ?_).1
  filter_upwards [hl.eventually (Metric.ball_mem_nhds _ hε')] with t ht
  refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using ht,
    fun _ ↦ by simpa using hε', ?_, ?_, ?_, ?_⟩
  · funext q
    by_cases h : q.1.2 = 0 <;> simp [l, h]
  · rw [twistField_zero, hw]
  · simp [backgroundDivergence_apply, ← Pi.zero_def]
  · intro i hi z _
    rw [twistField_zero]
    exact hq _ _ hi _

/-- info:
'LatticeGauge.LargeField.exists_analyticAt_normalisedLandauStep_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_analyticAt_normalisedLandauStep_witness

end LatticeGauge.LargeField
