/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Multilinear maps on copies of a coordinate space are continuous

A multilinear map `f` on copies of the coordinate space `κ → R`, with `ι` and `κ` finite, is in
the coordinates of its arguments the polynomial
`f m = ∑_r (∏_i m i (r i)) • f (fun i ↦ Pi.single (r i) 1)`, hence continuous for any topological
semiring `R` and topological module `M` (`MultilinearMap.continuous_of_pi`).

## Searches

Mathlib states the linear case (`LinearMap.continuous_of_finiteDimensional`); no declaration
states the continuity of a multilinear map on finite-dimensional or coordinate spaces (search
`continuous_of_finiteDimensional` and `MultilinearMap` in `Topology/Algebra/Module` and
`Analysis/Normed/Module`).
-/

@[expose] public section

open Finset

namespace MultilinearMap

variable {R ι κ M : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
  [Finite ι] [Finite κ]

/-- **A multilinear map on copies of a coordinate space is continuous**: in the coordinates of
its arguments it is the polynomial `f m = ∑_r (∏_i m i (r i)) • f (fun i ↦ Pi.single (r i) 1)`
over the maps `r : ι → κ`. -/
theorem continuous_of_pi (f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ κ → R) M) :
    Continuous f := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have h : ⇑f = fun m ↦ ∑ r : ι → κ, (∏ i, m i (r i)) • f fun i ↦ Pi.single (r i) 1 := by
    funext m
    calc f m = f fun i ↦ ∑ k, m i k • Pi.single k (1 : R) := by
          congr 1
          funext i
          exact pi_eq_sum_univ' (m i)
      _ = ∑ r : ι → κ, f fun i ↦ m i (r i) • Pi.single (r i) 1 :=
          f.map_sum fun i k ↦ m i k • Pi.single k (1 : R)
      _ = _ := sum_congr rfl fun r _ ↦ f.map_smul_univ _ _
  rw [h]
  exact continuous_finsetSum _ fun r _ ↦
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply (r i)).comp (continuous_apply i)).smul
      continuous_const

end MultilinearMap
