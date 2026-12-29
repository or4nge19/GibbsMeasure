/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# A positive definite quadratic form on a finite-dimensional space is coercive

A quadratic map whose values are the diagonal `B x x` of a bounded bilinear map is temperate,
hence continuous; in finite dimensions `associated Q` is such a `B`
(`QuadraticMap.toContinuousBilinearMap`), so every quadratic map is continuous
(`QuadraticMap.continuous`). Compactness of the unit sphere then upgrades pointwise positivity:
a positive definite quadratic form satisfies `c ‖v‖² ≤ Q v` for some `c > 0`
(`QuadraticMap.PosDef.exists_pos_mul_norm_sq_le`); this is false in infinite dimensions.

Restaged from AxiomaticX/QuantumlibCore `minlos-v4.34.1` `f88be7e8`,
`QuantumlibCore/ToMathlib/Analysis/Normed/QuadraticForm.lean`: the import closure of
`QuadraticMap.PosDef.exists_pos_mul_norm_sq_le`, at its names and with its attribution; delete
when QuantumlibCore is a public dependency at this pin.
-/

@[expose] public section

noncomputable section

@[fun_prop]
theorem ContinuousLinearMap.hasTemperateGrowth_diag {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V →L[ℝ] V →L[ℝ] F) :
    Function.HasTemperateGrowth (fun v => B v v) :=
  B.bilinear_hasTemperateGrowth (Function.HasTemperateGrowth.id' (E := V))
    (Function.HasTemperateGrowth.id' (E := V))

namespace QuadraticMap

section Polar

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup N] [NormedSpace ℝ N] {Q : QuadraticMap ℝ V N}

theorem hasTemperateGrowth_of_eq_diag (B : V →L[ℝ] V →L[ℝ] N) (hB : ∀ x, Q x = B x x) :
    Function.HasTemperateGrowth (Q : V → N) := by
  rw [show (Q : V → N) = fun v => B v v from funext hB]
  exact B.hasTemperateGrowth_diag

end Polar

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable (Q : QuadraticMap ℝ V N)

/-- `associated Q` as a continuous bilinear map. Finite-dimensionality of `V` is
`LinearMap.toContinuousBilinearMap` -/
def toContinuousBilinearMap : V →L[ℝ] V →L[ℝ] N :=
  (associated (R := ℝ) Q).toContinuousBilinearMap

@[simp]
theorem toContinuousBilinearMap_apply (x y : V) :
    Q.toContinuousBilinearMap x y = associated (R := ℝ) Q x y := rfl

theorem apply_eq_toContinuousBilinearMap_diag (x : V) :
    Q x = Q.toContinuousBilinearMap x x :=
  (associated_eq_self_apply ℝ Q x).symm

@[fun_prop]
theorem hasTemperateGrowth : Function.HasTemperateGrowth (Q : V → N) :=
  hasTemperateGrowth_of_eq_diag _ Q.apply_eq_toContinuousBilinearMap_diag

@[continuity, fun_prop]
theorem continuous : Continuous (Q : V → N) := Q.hasTemperateGrowth.1.continuous

end QuadraticMap

namespace QuadraticMap.PosDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Compactness of the unit sphere upgrades pointwise positivity. False in infinite dimensions. -/
theorem exists_pos_mul_norm_sq_le {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ Q v := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (by
      obtain ⟨x, hx⟩ := exists_norm_eq V zero_le_one
      exact ⟨x, by simpa [Metric.mem_sphere] using hx⟩)
    Q.continuous.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  refine ⟨Q u, hQ u (fun h => by simp [h] at hu_norm), fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    simp [norm_smul, hvn.ne']
  have hle : Q u ≤ Q (‖v‖⁻¹ • v) := hmin hmem
  rw [Q.map_smul, smul_eq_mul] at hle
  calc Q u * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * ‖v‖⁻¹ * Q v) * ‖v‖ ^ 2 := by gcongr
    _ = Q v := by field_simp

end QuadraticMap.PosDef

end

/-- info:
'ContinuousLinearMap.hasTemperateGrowth_diag' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.hasTemperateGrowth_diag

/-- info:
'QuadraticMap.hasTemperateGrowth_of_eq_diag' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.hasTemperateGrowth_of_eq_diag

/-- info:
'QuadraticMap.toContinuousBilinearMap' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.toContinuousBilinearMap

/-- info:
'QuadraticMap.toContinuousBilinearMap_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.toContinuousBilinearMap_apply

/-- info:
'QuadraticMap.apply_eq_toContinuousBilinearMap_diag' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.apply_eq_toContinuousBilinearMap_diag

/-- info:
'QuadraticMap.hasTemperateGrowth' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.hasTemperateGrowth

/-- info:
'QuadraticMap.continuous' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.continuous

/-- info:
'QuadraticMap.PosDef.exists_pos_mul_norm_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticMap.PosDef.exists_pos_mul_norm_sq_le
