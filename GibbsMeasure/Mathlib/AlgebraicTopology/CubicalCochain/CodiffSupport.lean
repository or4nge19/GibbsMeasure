/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge

/-!
# Locality of the adjoint coboundary

The adjoint coboundary `d* : C^{k+1} → C^k` of a cubical lattice is local in every degree:
`d* v` at a `k`-cell `c` reads `v` only at the `(k + 1)`-cells having `c` as a face, namely the
cells `c.site + [0,1]^{insert j c.dirs}` and `c.site - e j + [0,1]^{insert j c.dirs}` for the
directions `j ∉ c.dirs` (`exists_ne_zero_of_codiff_apply_ne_zero`). In degree `0` this is the
formula `codiff_zero_apply`; on links it says that `d* v` at a link reads only the plaquettes
through the link, based at its site or one step back along a transverse direction.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X ι R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [AddCommGroup R]
  {e : ι → X} {k : ℕ}

/-- **`d*` is local**: if `d* v` does not vanish at the `k`-cell `c`, then `v` does not vanish at a
`(k + 1)`-cell having `c` as a face, based at `c.site` or at `c.site - e j` for a direction
`j ∉ c.dirs` of the cell. -/
theorem exists_ne_zero_of_codiff_apply_ne_zero {v : CubicalCell X ι (k + 1) → R}
    {c : CubicalCell X ι k} (h : codiff e k v c ≠ 0) :
    ∃ c' : CubicalCell X ι (k + 1), v c' ≠ 0 ∧ (c.dirs : Finset ι) ⊆ c'.dirs ∧
      (c'.site = c.site ∨ ∃ j ∉ (c.dirs : Finset ι), j ∈ (c'.dirs : Finset ι) ∧
        c'.site = c.site - e j) := by
  by_contra hc
  refine h ?_
  have key : ∀ j ∉ (c.dirs : Finset ι), ∀ y : X, (y = c.site ∨ y = c.site - e j) →
      extend (k + 1) v y (insert j c.dirs) = 0 := by
    intro j hj y hy
    rw [extend_apply]
    split_ifs with hcard
    · by_contra hv
      refine hc ⟨⟨y, Set.powersetCard.ofCard hcard⟩, hv, subset_insert j _, ?_⟩
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, mem_insert_self j _, rfl⟩
    · rfl
  change totalCodiff e (extend (k + 1) v) c.site c.dirs = 0
  rw [totalCodiff_apply_zsmul]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj' : j ∉ (c.dirs : Finset ι) := (mem_filter.1 hj).2
  rw [key j hj' _ (Or.inr rfl), key j hj' _ (Or.inl rfl), sub_self, smul_zero]

/-- **`d*` on a link reads only the plaquettes through the link**: if `d* v` does not vanish at the
link `x → x + e ν`, then `v` does not vanish at a `2`-cell containing the direction `ν`, based at
`x` or at `x - e j` for a direction `j ≠ ν` of the cell. -/
theorem exists_ne_zero_of_codiff_one_apply_ne_zero {v : CubicalCell X ι 2 → R} {x : X} {ν : ι}
    (h : codiff e 1 v (linkEquiv (x, ν)) ≠ 0) :
    ∃ c' : CubicalCell X ι 2, v c' ≠ 0 ∧ ν ∈ (c'.dirs : Finset ι) ∧
      (c'.site = x ∨ ∃ j ≠ ν, j ∈ (c'.dirs : Finset ι) ∧ c'.site = x - e j) := by
  obtain ⟨c', hv, hsub, hsite⟩ := exists_ne_zero_of_codiff_apply_ne_zero h
  refine ⟨c', hv, hsub (mem_singleton_self ν), ?_⟩
  rcases hsite with hs | ⟨j, hj, hjc, hs⟩
  · exact Or.inl hs
  · exact Or.inr ⟨j, fun h' ↦ hj (h' ▸ mem_singleton_self ν), hjc, hs⟩

end CubicalCochain
