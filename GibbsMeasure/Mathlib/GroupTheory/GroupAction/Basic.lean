/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# An infinite group acting with finite stabilisers moves finite sets off finite sets

`MulAction.exists_smul_disjoint_of_finite_stabilizer`: if an infinite group `G` acts on `α` with
finite stabilisers, then for finite `s`, `t ⊆ α` some `g` has `g • s` disjoint from `t`. The
elements `g` with `g • a = b` form a left coset of the stabiliser of `a` or are none, so the `g`
with `g • s ∩ t ≠ ∅` are finitely many. The additive form is
`AddAction.exists_vadd_disjoint_of_finite_stabilizer`; the shifts of an infinite group of sites
(`MeasureTheory.GibbsMeasure.shiftGroup_exists_disjoint_sites_preimage`, the right translations,
the action of the opposite group) are an instance.

Searched: pinned Mathlib `d13f23b7` and master `2e9cd836` `GroupTheory/GroupAction/` (`Defs`,
`Basic`, `Pointwise`, `Quotient`) and `Algebra/Group/Pointwise/Set/`: stabilisers, orbits and the
pointwise action on sets, `ProperlyDiscontinuousSMul.finite_stabilizer`; no statement that a
finite set is moved off a finite set (declaration grep of `exists_smul_disjoint`,
`exists_vadd_disjoint`, `finite_stabilizer`; open Mathlib PRs searched: none; physlib,
QuantumlibCore, DeSitterObservers: none).

## Provenance

The statement and proof of lgt `EuclideanQFT/ToMathlib/GroupTheory/GroupAction/Basic.lean`
(Matteo Cipollina), placed at the carrier's Mathlib path.
-/

public section

open scoped Pointwise

/-- **An action with finite stabilisers of an infinite group moves every finite set off every
finite set**: for finite `s`, `t` there is `g` with `g • s` disjoint from `t`. -/
@[to_additive /-- **An action with finite stabilisers of an infinite additive group moves every
finite set off every finite set**: for finite `s`, `t` there is `g` with `g +ᵥ s` disjoint from
`t`. -/]
theorem MulAction.exists_smul_disjoint_of_finite_stabilizer {G α : Type*} [Group G]
    [MulAction G α] [Infinite G] (h : ∀ a : α, (MulAction.stabilizer G a : Set G).Finite)
    {s t : Set α} (hs : s.Finite) (ht : t.Finite) : ∃ g : G, Disjoint (g • s) t := by
  have hB : {g : G | ∃ a ∈ s, g • a ∈ t}.Finite := by
    have e : {g : G | ∃ a ∈ s, g • a ∈ t} = ⋃ a ∈ s, ⋃ b ∈ t, {g : G | g • a = b} := by
      ext g
      simp
    rw [e]
    refine hs.biUnion fun a _ ↦ ht.biUnion fun b _ ↦ ?_
    rcases Set.eq_empty_or_nonempty {g : G | g • a = b} with h0 | ⟨g₀, hg₀⟩
    · rw [h0]
      exact Set.finite_empty
    · refine ((h a).image (g₀ * ·)).subset fun g hg ↦ ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩
      have hg' : g • a = b := hg
      have hg₀' : g₀ • a = b := hg₀
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, hg', ← hg₀', inv_smul_smul]
  obtain ⟨g, hg⟩ := hB.infinite_compl.nonempty
  refine ⟨g, Set.disjoint_left.2 fun x hx hxt ↦ hg ?_⟩
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hx
  exact ⟨a, ha, hxt⟩
