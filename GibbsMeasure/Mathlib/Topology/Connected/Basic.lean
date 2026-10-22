/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite closed covers of a preconnected set are chained

`IsPreconnected.reflTransGen_inter_nonempty`: if the union of finitely many nonempty closed sets
is preconnected, any two of them are joined by a chain of members in which consecutive ones meet.
-/

@[expose] public section

open Set

/-- **The members of a finite closed cover of a preconnected set are chained**: if the union of
finitely many nonempty closed sets `s i` is preconnected, then any two indices are related by the
reflexive-transitive closure of `(s i ∩ s j).Nonempty`. -/
theorem IsPreconnected.reflTransGen_inter_nonempty {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {s : ι → Set X} (hU : IsPreconnected (⋃ i, s i)) (hs : ∀ i, IsClosed (s i))
    (hne : ∀ i, (s i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun i j ↦ (s i ∩ s j).Nonempty) i j := by
  classical
  set R := fun i j ↦ (s i ∩ s j).Nonempty
  by_contra hj
  set C : Set ι := {g | Relation.ReflTransGen R i g}
  set t : Set X := ⋃ g ∈ C, s g
  set t' : Set X := ⋃ g ∈ Cᶜ, s g
  have ht : IsClosed t := (Set.toFinite C).isClosed_biUnion fun g _ ↦ hs g
  have ht' : IsClosed t' := (Set.toFinite Cᶜ).isClosed_biUnion fun g _ ↦ hs g
  have hcover : (⋃ g, s g) ⊆ t ∪ t' := by
    intro x hx
    obtain ⟨g, hx⟩ := mem_iUnion.1 hx
    by_cases hgC : g ∈ C
    · exact .inl (mem_iUnion₂.2 ⟨g, hgC, hx⟩)
    · exact .inr (mem_iUnion₂.2 ⟨g, hgC, hx⟩)
  obtain ⟨xi, hxi⟩ := hne i
  obtain ⟨xj, hxj⟩ := hne j
  obtain ⟨x, -, hxt, hxt'⟩ := (isPreconnected_closed_iff.1 hU) t t' ht ht' hcover
    ⟨xi, mem_iUnion.2 ⟨i, hxi⟩, mem_iUnion₂.2 ⟨i, Relation.ReflTransGen.refl, hxi⟩⟩
    ⟨xj, mem_iUnion.2 ⟨j, hxj⟩, mem_iUnion₂.2 ⟨j, hj, hxj⟩⟩
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hxt
  obtain ⟨g', hg', hxg'⟩ := mem_iUnion₂.1 hxt'
  exact hg' (Relation.ReflTransGen.tail hg ⟨x, hxg, hxg'⟩)
