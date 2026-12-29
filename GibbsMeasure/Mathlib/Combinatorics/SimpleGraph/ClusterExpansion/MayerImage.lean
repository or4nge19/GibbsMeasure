/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.LocalImage

/-!
# Local cluster sums and Mayer activities under partial transports

A local cluster sum at `Y` reads only gas members supported in `Y`. A Mayer activity at `Y`
reads only terms supported in `Y`. Thus a transport need only cover the terms supported in the
selected target set, even when the ambient finite term types have different cardinalities.
The transport uses the existing contact graph of the terms and the existing support map.

## References

* R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*,
  Comm. Math. Phys. 103 (1986), 491–498.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

section RestrictGas

variable {α B : Type*} [DecidableEq B] (G : SimpleGraph α) (supp : α → Finset B)

/-- A local cluster term is unchanged after removing gas members not supported in `Y`. -/
theorem localClusterTerm_filter_subset {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸]
    (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterTerm supp w (Λ.filter fun x ↦ supp x ⊆ Y) Y n =
      G.localClusterTerm supp w Λ Y n := by
  classical
  unfold localClusterTerm
  congr 2
  ext X
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ ⟨fun i ↦ (h.1 i).1, h.2⟩
  · rintro ⟨hX, hY⟩
    refine ⟨fun i ↦ ⟨hX i, ?_⟩, hY⟩
    rw [← hY]
    exact subset_biUnion_of_mem (fun i ↦ supp (X i)) (mem_univ i)

/-- A local cluster sum is unchanged after removing gas members not supported in `Y`. -/
theorem localClusterSum_filter_subset {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) :
    G.localClusterSum supp w (Λ.filter fun x ↦ supp x ⊆ Y) Y =
      G.localClusterSum supp w Λ Y :=
  tsum_congr fun n ↦ localClusterTerm_filter_subset G supp w Λ Y n

/-- Two gases with the same members supported in `Y` have the same local cluster sum there. -/
theorem localClusterSum_congr_gas {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (w : α → 𝔸) {Λ Λ' : Finset α} (Y : Finset B)
    (hΛ : ∀ x, supp x ⊆ Y → (x ∈ Λ ↔ x ∈ Λ')) :
    G.localClusterSum supp w Λ Y = G.localClusterSum supp w Λ' Y := by
  rw [← localClusterSum_filter_subset G supp w Λ Y,
    ← localClusterSum_filter_subset G supp w Λ' Y]
  congr 1
  ext x
  simp only [mem_filter]
  exact and_congr_left fun hx ↦ hΛ x hx

end RestrictGas

section Mayer

variable {B B' T T' : Type*} [DecidableEq B] [DecidableEq B'] [Fintype T] [Fintype T']
  {H : SimpleGraph B} {H' : SimpleGraph B'} {sup : T → Finset B} {sup' : T' → Finset B'}

/-- A Mayer activity is preserved by a transport of the terms whose contact graph is embedded,
whose supports are carried by `τ`, and whose image contains every target term supported in
`τ(Y)`. Terms outside that set need no preimage. -/
theorem mayerActivity_image
    (e : H.overlapGraph.clusterGraph sup ↪g H'.overlapGraph.clusterGraph sup')
    {τ : B → B'} {Y : Finset B} (hτ : Set.InjOn τ ↑(Y ∪ univ.biUnion sup))
    (hsup : ∀ t, sup' (e t) = (sup t).image τ)
    (hcover : ∀ t', sup' t' ⊆ Y.image τ → t' ∈ Set.range e)
    {R : Type*} [CommSemiring R] (f : T' → R) :
    H'.mayerActivity sup' f (Y.image τ) = H.mayerActivity sup (fun t ↦ f (e t)) Y := by
  classical
  have hconn (C : Finset T) :
      ((H'.overlapGraph.clusterGraph sup').induce (C.image e : Set T')).Connected ↔
        ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected := by
    let ec : (C : Set T) ≃ (C.image e : Set T') := Equiv.ofBijective
      (fun t ↦ ⟨e t, mem_image_of_mem e t.2⟩)
      ⟨fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), by
        rintro ⟨t', ht'⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
        exact ⟨⟨t, ht⟩, rfl⟩⟩
    let ei : ((H.overlapGraph.clusterGraph sup).induce (C : Set T)) ≃g
        ((H'.overlapGraph.clusterGraph sup').induce (C.image e : Set T')) :=
      { toEquiv := ec
        map_rel_iff' := fun {a b} ↦ e.map_adj_iff }
    exact ei.connected_iff.symm
  have hunion (C : Finset T) :
      (C.image e).biUnion sup' = (C.biUnion sup).image τ := by
    rw [image_biUnion, biUnion_image]
    exact biUnion_congr rfl fun t _ ↦ hsup t
  have hset (C : Finset T) :
      (C.image e).biUnion sup' = Y.image τ ↔ C.biUnion sup = Y := by
    rw [hunion, ← coe_inj, coe_image, coe_image,
      hτ.image_eq_image_iff (by
        exact_mod_cast subset_union_right.trans' (biUnion_subset.2 fun t _ ↦
          subset_biUnion_of_mem sup (mem_univ t))) (by
        exact_mod_cast subset_union_left), coe_inj]
  unfold mayerActivity
  symm
  refine sum_bij (fun C _ ↦ C.image e) ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    exact ⟨(hconn C).2 hC.1, (hset C).2 hC.2⟩
  · intro C _ D _ h
    exact Finset.image_injective e.injective h
  · intro D hD
    simp only [mem_filter, mem_univ, true_and] at hD
    have hpre : ∀ t' ∈ D, t' ∈ Set.range e := fun t' ht' ↦
      hcover t' (hD.2 ▸ subset_biUnion_of_mem sup' ht')
    let C := univ.filter fun t ↦ e t ∈ D
    have hCD : C.image e = D := by
      ext t'
      constructor
      · rintro h
        obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        exact (mem_filter.1 ht).2
      · intro ht'
        obtain ⟨t, rfl⟩ := hpre t' ht'
        exact mem_image_of_mem e (mem_filter.2 ⟨mem_univ _, ht'⟩)
    refine ⟨C, ?_, hCD⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(hconn C).1 (hCD.symm ▸ hD.1), (hset C).1 (hCD.symm ▸ hD.2)⟩
  · intro C _
    exact (prod_image e.injective.injOn).symm

/-- A partial transport from one term to two terms: the unmatched term has support `{true}`,
so it does not change the Mayer activity at `{false}`. -/
theorem mayerActivity_image_witness (f : Bool → ℂ) :
    (⊥ : SimpleGraph Bool).mayerActivity (fun t ↦ ({t} : Finset Bool)) f {false} =
      (⊥ : SimpleGraph Bool).mayerActivity (fun _ : Fin 1 ↦ ({false} : Finset Bool))
        (fun _ ↦ f false) {false} := by
  classical
  let e : (⊥ : SimpleGraph Bool).overlapGraph.clusterGraph
        (fun _ : Fin 1 ↦ ({false} : Finset Bool)) ↪g
      (⊥ : SimpleGraph Bool).overlapGraph.clusterGraph (fun t ↦ ({t} : Finset Bool)) :=
    { toFun := fun _ ↦ false
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_rel_iff' := by
        intro a b
        have hab : a = b := Subsingleton.elim _ _
        subst b
        simp }
  have hcover : ∀ t : Bool, ({t} : Finset Bool) ⊆ ({false} : Finset Bool).image id →
      t ∈ Set.range e := by
    intro t ht
    simp only [image_id, singleton_subset_iff, mem_singleton] at ht
    subst t
    exact ⟨0, rfl⟩
  have h := mayerActivity_image e (τ := id) (Y := {false})
    (fun _ _ _ _ h ↦ h) (fun _ ↦ by rw [image_id]; rfl) hcover f
  have hfun : (fun t : Fin 1 ↦ f (e t)) = fun _ ↦ f false := by
    funext t
    rfl
  rw [image_id, hfun] at h
  exact h

end Mayer

end SimpleGraph
