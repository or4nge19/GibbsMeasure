/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Torus
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The massive Green's function of the discrete torus

The discrete torus `ι → ZMod N` with its nearest-neighbour graph, the Cayley graph of the unit
steps `Pi.single i 1` (connected: `SimpleGraph.addCayley_connected`,
`CubicalCochain.closure_range_single_zmod`;
degree at most `2 #ι`: `SimpleGraph.degree_addCayley_range_single_le`), is an instance of the
graph theorems of `Mathlib/Combinatorics/SimpleGraph/LapMatrix`. With `L` its Laplacian
(`L = -Δ` for `N ≥ 3`), `μ = m² > 0` and `2d e^α < 2d + μ`, `d = #ι`:

`|(L + μ)⁻¹ x y| ≤ (2d + μ) / (μ (2d + μ - 2d e^α)) · exp (-α d_N(x, y))`

for every side `N` (`SimpleGraph.abs_inv_lapMatrix_torus_add_smul_one_apply_le`), where `d_N` is
the graph distance of the torus. This is the volume-uniform exponential decay of the massive
lattice propagator obtained from the random-walk expansion with unit cubes: the simplest case
of the `H₀` bounds of Bałaban (CMP99b) and Dimock (I, §2.4).
-/

@[expose] public section

namespace SimpleGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **Exponential decay of the massive lattice Green's function on the discrete torus, uniformly
in the side `N`.** -/
theorem abs_inv_lapMatrix_torus_add_smul_one_apply_le {μ α : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (hq : 2 * Fintype.card ι * Real.exp α < 2 * Fintype.card ι + μ) (x y : ι → ZMod N) :
    |((addCayley (Set.range fun i : ι ↦ (Pi.single i 1 : ι → ZMod N))).lapMatrix ℝ +
        μ • 1)⁻¹ x y| ≤
      (2 * Fintype.card ι + μ) /
          (μ * (2 * Fintype.card ι + μ - 2 * Fintype.card ι * Real.exp α)) *
        Real.exp (-(α *
          (addCayley (Set.range fun i : ι ↦ (Pi.single i 1 : ι → ZMod N))).dist x y)) := by
  have h := abs_inv_lapMatrix_add_smul_one_apply_le
    (addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ ↦ N))
    (Δ := 2 * Fintype.card ι)
    (fun v ↦ by convert degree_addCayley_range_single_le v) hμ hα (by exact_mod_cast hq) x y
  simpa using h

end SimpleGraph
