/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Multiscale

/-!
# The layer distance of a tower with a top layer

With no layer above `q` no bond costs less than `L^{-q}`, so the layer distance dominates `L^{-q}`
times the graph distance (T. Bałaban, CMP 102 (1985) 277, §F: the outer sources of a cube tower).
-/

@[expose] public section

open SimpleGraph

namespace LatticeGauge.Multiscale

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {L : ℝ} {k : ℕ} {Ω : ℕ → Finset V}

/-- `pow_mul_dist_le_layerDist` for a tower with layers at most `q`. -/
theorem pow_mul_dist_le_layerDist_of_layer_le (hL : 1 ≤ L) {q : ℕ}
    (hq : ∀ x, layer k Ω x ≤ q) (x y : V) :
    L⁻¹ ^ q * G.dist x y ≤ layerDist G L k Ω x y := by
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.2 (by linarith)
  refine mul_dist_le_weightedDist (c := layerCost L k Ω) (m := L⁻¹ ^ q) (pow_nonneg hLi q)
    (fun u v _ ↦ ?_) x y
  exact pow_le_pow_of_le_one hLi (inv_le_one_of_one_le₀ hL) (max_le (hq u) (hq v))

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.pow_mul_dist_le_layerDist_of_layer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_mul_dist_le_layerDist_of_layer_le
