/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition

/-!
# The lattice symmetries of the cube cutoffs

FBM1 §6 (Proposition 6.1) proves the local determinants covariant under the lattice step group:
"a lattice symmetry permutes cubes and walks". On the fine torus `(ℤ/sK)^ι` the symmetries of the
cubes of side `s` are `blockSymm s r a : x ↦ r (x - z₀) + z₀ + s a` ([RN1, §2.1–2.2]); they send
the centre of the cube `k` to the centre of the cube `r k + a` (`blockSymm_smul_torusBlockCenter`).
The cutoffs `cosCubePartition` are centred there, so the symmetries permute them:

* `cosCubePartition_blockSymm_smul`: `h_{r k + a}(g x) = h_k(x)` for `g = blockSymm s r a`, every
  side `s` (no parity condition: the centres `s k + ⌊s/2⌋` are moved to centres for every `s`).
* `blockSymm_smul_mem_cubeNeighbours_iff`: the label action `blockSymm 1 r a` permutes the
  neighbouring cubes `□^{~1}` (the walk cubes `X'_k = cubeNeighbours k`).

This is the first step of the lattice covariance of `E^d` (lgt `docs/ym/Divergences.md` row 455
(ii)); the intertwining of the blocked operators, the means and the fold chart with `blockSymm`
is owed there.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3 (the cutoffs `h_□` with centre
  `z_□`) and §6, Proposition 6.1.
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), §2.1–2.2.
-/

@[expose] public section

open Finset AffineSignedPerm

namespace LatticeGauge

variable {ι : Type*} [Fintype ι]

/-- The cutoff of the cube `c` on `(ℤ/sK)^ι` read at the block centre `torusBlockCenter s K c`. -/
theorem cosCubePartition_eq_prod_torusBlockCenter {s K : ℕ} (c : ι → ZMod K)
    (y : ι → ZMod (s * K)) :
    cosCubePartition s c y =
      ∏ μ, cosCutoff ((circleDist (y μ - torusBlockCenter s K c μ) : ℝ) / s) := by
  unfold cosCubePartition
  exact prod_congr rfl fun μ _ ↦ by rw [cubeCorner_add_eq_torusBlockCenter]

/-- **The cube symmetries permute the cutoffs** (FBM1 Proposition 6.1, "a lattice symmetry
permutes cubes"; [RN1, §2.2]): for `g = blockSymm s r a` on `(ℤ/sK)^ι`,
`h_{r k + a}(g x) = h_k(x)`. -/
theorem cosCubePartition_blockSymm_smul {s K : ℕ} [NeZero K] (r : SignedPerm ι) (a : ι → ℤ)
    (k : ι → ZMod K) (x : ι → ZMod (s * K)) :
    cosCubePartition s (blockSymm 1 r a • k) (blockSymm s r a • x) = cosCubePartition s k x := by
  rw [cosCubePartition_eq_prod_torusBlockCenter, cosCubePartition_eq_prod_torusBlockCenter,
    ← blockSymm_smul_torusBlockCenter]
  have hd : ∀ μ, circleDist ((blockSymm s r a • x) μ -
      (blockSymm s r a • torusBlockCenter s K k) μ) =
      circleDist (x (r.right⁻¹ μ) - torusBlockCenter s K k (r.right⁻¹ μ)) := fun μ ↦ by
    rw [AffineSignedPerm.smul_apply, AffineSignedPerm.smul_apply, add_sub_add_left_eq_sub,
      SignedPerm.smul_apply, SignedPerm.smul_apply, ← smul_sub, blockSymm_right]
    rcases Int.units_eq_one_or (r.left μ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, circleDist_neg]
  simp only [hd]
  exact Fintype.prod_equiv r.right.symm _ _ fun μ ↦ rfl

/-- **The cube symmetries permute the neighbouring cubes** (FBM1 §6, "a lattice symmetry permutes
cubes and walks": the walk cubes `□^{~1}`): for `g = blockSymm 1 r a` on the cube labels,
`g k' ∈ □_{g k}^{~1}` iff `k' ∈ □_k^{~1}`. -/
theorem blockSymm_smul_mem_cubeNeighbours_iff [DecidableEq ι] {K : ℕ} (r : SignedPerm ι)
    (a : ι → ℤ) (k k' : ι → ZMod K) :
    blockSymm 1 r a • k' ∈ cubeNeighbours (blockSymm 1 r a • k) ↔ k' ∈ cubeNeighbours k := by
  have h1 : ∀ x y : ZMod K, x ∈ ({y - 1, y, y + 1} : Finset (ZMod K)) ↔
      x - y ∈ ({-1, 0, 1} : Finset (ZMod K)) := fun x y ↦ by
    simp only [mem_insert, mem_singleton]
    refine or_congr ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination h⟩
      (or_congr ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination h⟩
        ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination h⟩)
  have h2 : ∀ (u : ℤˣ) (d : ZMod K), ((u : ℤ) : ZMod K) * d ∈ ({-1, 0, 1} : Finset (ZMod K)) ↔
      d ∈ ({-1, 0, 1} : Finset (ZMod K)) := fun u d ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        mem_insert, mem_singleton, neg_eq_iff_eq_neg, neg_neg, neg_zero]
      tauto
  have e : ∀ μ, ((r.left μ : ℤ) : ZMod K) * k' (r.right⁻¹ μ) + (a μ : ZMod K) -
      (((r.left μ : ℤ) : ZMod K) * k (r.right⁻¹ μ) + (a μ : ZMod K)) =
      ((r.left μ : ℤ) : ZMod K) * (k' (r.right⁻¹ μ) - k (r.right⁻¹ μ)) := fun μ ↦ by ring
  simp only [cubeNeighbours, Fintype.mem_piFinset, blockSymm_one_smul_apply, h1, e, h2]
  exact ⟨fun h μ ↦ by simpa using h (r.right μ), fun h μ ↦ h _⟩

end LatticeGauge
