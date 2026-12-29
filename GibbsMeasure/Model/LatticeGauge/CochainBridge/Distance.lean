/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The torus coordinate distance is the Cayley graph distance

The coordinate distance changes by at most one on each edge. The general graph-distance
bound for integer-valued functions supplies the reverse inequality to the existing walk
construction, identifying both coordinate distances with the native graph distance.
-/

@[expose] public section

open SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The natural-valued torus distance is the distance in its nearest-neighbour Cayley graph. -/
theorem torusNatDist_eq_dist (x y : ι → ZMod n) :
    torusNatDist x y = (cubeWallGraph ι (ZMod n)).dist x y := by
  let F : (ι → ZMod n) → ℤ := fun z ↦ torusNatDist z y
  have hF : ∀ z w, (cubeWallGraph ι (ZMod n)).Adj z w → (F z - F w).natAbs ≤ 1 := by
    intro z w hzw
    have hedge : torusDist z w ≤ 1 := by
      obtain ⟨_, j, hj | hj⟩ := cubeWallGraph_adj_iff.1 hzw
      · rw [← hj]
        exact torusDist_add_single_le z j
      · rw [hj, torusDist_comm]
        exact torusDist_add_single_le w j
    have hz := (torusDist_triangle z w y).trans (add_le_add hedge (le_refl (torusDist w y)))
    have hw := torusDist_triangle w z y
    rw [torusDist_comm w z] at hw
    have hw' := hw.trans (add_le_add hedge (le_refl (torusDist z y)))
    simp only [torusDist_eq_torusNatDist] at hz hw'
    have hz' : F z ≤ 1 + F w := by
      dsimp [F]
      exact_mod_cast hz
    have hw'' : F w ≤ 1 + F z := by
      dsimp [F]
      exact_mod_cast hw'
    omega
  apply Nat.le_antisymm _ (dist_le_torusNatDist x y)
  have h := natAbs_sub_le_edist hF x y
  have hr : (cubeWallGraph ι (ZMod n)).Reachable x y := torus_connected.preconnected x y
  rw [← hr.coe_dist_eq_edist] at h
  have hy : torusNatDist y y = 0 := torusNatDist_eq_zero_iff.2 rfl
  simp only [F, hy, Nat.cast_zero, sub_zero, Int.natAbs_natCast] at h
  exact_mod_cast h

/-- The real-valued torus distance is the cast of the native Cayley graph distance. -/
theorem torusDist_eq_dist (x y : ι → ZMod n) :
    torusDist x y = ((cubeWallGraph ι (ZMod n)).dist x y : ℝ) := by
  rw [torusDist_eq_torusNatDist, torusNatDist_eq_dist]

end LatticeGauge.Multiscale
