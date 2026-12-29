/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Local
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer
public import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Maps and symmetries of Mayer activities and local cluster sums

**Maps of the values.**
* `SimpleGraph.map_mayerActivity`: a ring homomorphism maps the Mayer activity of `f` to that of
  its composite with `f`.
* `SimpleGraph.map_localClusterTerm`: the same for the local cluster terms, for a ring
  homomorphism `φ` that is semilinear over any ring endomorphism `σ` of `ℂ`,
  `φ (c • x) = σ c • φ x`. The coefficients `(n!)⁻¹` and the cluster coefficients are rational,
  so they are fixed. Complex-linear and antilinear (`σ = conj`) maps are both covered.
* `SimpleGraph.map_localClusterSum`: the same for the local cluster sums, for a continuous
  semilinear isomorphism that is multiplicative. Summability transfers both ways, so the two
  `tsum`s agree also for a divergent series. `SimpleGraph.map_localClusterSum_algEquiv` is the
  complex-linear case.

**Locality.** `SimpleGraph.mayerActivity_congr`: the Mayer activity of `Y` depends only on the
terms supported in `Y` (for the local cluster sums this is `SimpleGraph.localClusterSum_congr`).

**Symmetries of the index sets.**
* `SimpleGraph.clusterGraph_comp_iso`, `SimpleGraph.clusterCoeff_comp_iso`: a graph isomorphism
  of the polymers preserves the incompatibility graphs and the cluster coefficients.
* `SimpleGraph.localClusterTerm_map_iso`, `SimpleGraph.localClusterSum_map_iso`: a polymer
  isomorphism `e` carrying supports by a bijection `h` of the blocks,
  `supp' (e a) = h (supp a)`, maps the local term of the cluster series of `w' ∘ e` at
  `(Λ, Y)` to that of `w'` at `(e Λ, h Y)`.
* `SimpleGraph.overlapGraphIso`: a graph isomorphism `g` of the blocks induces the isomorphism
  `Y ↦ g Y` of their overlap graphs.
* `SimpleGraph.mayerActivity_map_iso`: a bijection `τ` of the terms with
  `sup' (τ t) = g (sup t)` maps the Mayer activity of `f ∘ τ` at `Y` to that of `f` at `g Y`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-- Mapping a union along an embedding maps each member. -/
theorem _root_.Finset.map_biUnion' {ι β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset ι) (t : ι → Finset β) (f : β ↪ γ) :
    (s.biUnion t).map f = s.biUnion fun i ↦ (t i).map f := by
  ext x
  simp only [mem_map, mem_biUnion]
  constructor
  · rintro ⟨b, ⟨i, hi, hb⟩, rfl⟩
    exact ⟨i, hi, b, hb, rfl⟩
  · rintro ⟨i, hi, b, hb, rfl⟩
    exact ⟨b, ⟨i, hi, hb⟩, rfl⟩

/-- A union over the image of an embedding is the union of the composite. -/
theorem _root_.Finset.biUnion_map' {ι ι' β : Type*} [DecidableEq β] (s : Finset ι) (f : ι ↪ ι')
    (t : ι' → Finset β) : (s.map f).biUnion t = s.biUnion fun i ↦ t (f i) := by
  ext x
  simp only [mem_biUnion, mem_map]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨f i, ⟨i, hi, rfl⟩, hx⟩

section Mayer

variable {B T : Type*} [DecidableEq B] (H : SimpleGraph B) (sup : T → Finset B) [Fintype T]

/-- **A ring homomorphism maps Mayer activities to Mayer activities.** -/
theorem map_mayerActivity {R S F : Type*} [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (φ : F) (f : T → R) (Y : Finset B) :
    φ (H.mayerActivity sup f Y) = H.mayerActivity sup (fun t ↦ φ (f t)) Y := by
  classical
  simp only [mayerActivity, map_sum, map_prod]

/-- **Locality of the Mayer activity**: the Mayer activity of `Y` depends only on the terms
supported in `Y`. -/
theorem mayerActivity_congr {R : Type*} [CommSemiring R] {f f' : T → R} (Y : Finset B)
    (h : ∀ t, sup t ⊆ Y → f t = f' t) : H.mayerActivity sup f Y = H.mayerActivity sup f' Y := by
  classical
  unfold mayerActivity
  refine sum_congr rfl fun C hC ↦ prod_congr rfl fun t ht ↦ h t ?_
  rw [← (mem_filter.1 hC).2.2]
  exact subset_biUnion_of_mem sup ht

end Mayer

section Local

variable {α B : Type*} [DecidableEq B] (G : SimpleGraph α) (supp : α → Finset B)

/-- **A semilinear ring homomorphism maps the local cluster terms**: `φ (c • x) = σ c • φ x` for
a ring endomorphism `σ` of `ℂ` (complex-linear or antilinear maps). -/
theorem map_localClusterTerm {𝔸 𝔹 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] [CommRing 𝔹]
    [Algebra ℂ 𝔹] (σ : ℂ →+* ℂ) (φ : 𝔸 →+* 𝔹) (hφ : ∀ (c : ℂ) x, φ (c • x) = σ c • φ x)
    (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    φ (G.localClusterTerm supp w Λ Y n) = G.localClusterTerm supp (fun a ↦ φ (w a)) Λ Y n := by
  simp only [localClusterTerm, hφ, map_sum, map_mul, map_intCast, map_prod, map_inv₀,
    map_natCast]

/-- **A continuous semilinear multiplicative isomorphism maps the local cluster sums**: the local
term `P(Y)` of the cluster series of `w` goes to that of `φ ∘ w`. -/
theorem map_localClusterSum {𝔸 𝔹 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (φ : 𝔸 ≃SL[σ] 𝔹) (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hone : φ 1 = 1) (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) :
    φ (G.localClusterSum supp w Λ Y) = G.localClusterSum supp (fun a ↦ φ (w a)) Λ Y := by
  rw [localClusterSum, localClusterSum, ContinuousLinearEquiv.map_tsum]
  congr 1
  funext n
  let f : 𝔸 →+* 𝔹 :=
    { toFun := φ, map_one' := hone, map_mul' := hmul, map_zero' := map_zero φ,
      map_add' := map_add φ }
  exact map_localClusterTerm G supp σ f (fun c x ↦ φ.map_smulₛₗ c x) w Λ Y n

/-- **A continuous algebra isomorphism maps the local cluster sums.** -/
theorem map_localClusterSum_algEquiv {𝔸 𝔹 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] (φ : 𝔸 ≃A[ℂ] 𝔹) (w : α → 𝔸) (Λ : Finset α)
    (Y : Finset B) :
    φ (G.localClusterSum supp w Λ Y) = G.localClusterSum supp (fun a ↦ φ (w a)) Λ Y :=
  map_localClusterSum G supp (φ : 𝔸 ≃L[ℂ] 𝔹) (map_mul φ) (map_one φ) w Λ Y

end Local

section Iso

variable {α α' : Type*} {G : SimpleGraph α} {G' : SimpleGraph α'}

/-- **A graph isomorphism preserves the incompatibility graphs.** -/
theorem clusterGraph_comp_iso (e : G ≃g G') {ι : Type*} (X : ι → α) :
    G'.clusterGraph (fun i ↦ e (X i)) = G.clusterGraph X := by
  ext i j
  simp only [clusterGraph_adj, e.injective.eq_iff, e.map_adj_iff]

/-- **A graph isomorphism preserves the cluster coefficients.** -/
theorem clusterCoeff_comp_iso (e : G ≃g G') {n : ℕ} (X : Fin n → α) :
    G'.clusterCoeff (fun i ↦ e (X i)) = G.clusterCoeff X := by
  unfold clusterCoeff
  congr 1
  exact clusterGraph_comp_iso e X

variable {B B' : Type*} [DecidableEq B] [DecidableEq B'] {supp : α → Finset B}
  {supp' : α' → Finset B'}

/-- **The local cluster terms are invariant under a polymer isomorphism** carrying the supports
by a bijection of the blocks. -/
theorem localClusterTerm_map_iso (e : G ≃g G') (h : B ≃ B')
    (hs : ∀ a, supp' (e a) = (supp a).map h.toEmbedding) {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸]
    (w' : α' → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G'.localClusterTerm supp' w' (Λ.map e.toEquiv.toEmbedding) (Y.map h.toEmbedding) n =
      G.localClusterTerm supp (fun a ↦ w' (e a)) Λ Y n := by
  unfold localClusterTerm
  congr 1
  symm
  refine Finset.sum_nbij' (fun X i ↦ e (X i)) (fun X i ↦ e.symm (X i)) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, Fintype.mem_piFinset] at hX ⊢
    refine ⟨fun i ↦ mem_map_of_mem _ (hX.1 i), ?_⟩
    rw [← hX.2, Finset.map_biUnion']
    simp only [hs]
  · intro X hX
    simp only [mem_filter, Fintype.mem_piFinset] at hX ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨a, ha, hXa⟩ := mem_map.1 (hX.1 i)
      rw [← hXa]
      simpa using ha
    · rw [← Finset.map_inj (f := h.toEmbedding), Finset.map_biUnion', ← hX.2]
      refine biUnion_congr rfl fun i _ ↦ ?_
      rw [← hs, RelIso.apply_symm_apply]
  · intro X _
    funext i
    simp
  · intro X _
    funext i
    simp
  · intro X _
    rw [clusterCoeff_comp_iso e X]

/-- **The local cluster sums are invariant under a polymer isomorphism** carrying the supports by
a bijection of the blocks. -/
theorem localClusterSum_map_iso (e : G ≃g G') (h : B ≃ B')
    (hs : ∀ a, supp' (e a) = (supp a).map h.toEmbedding) {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℂ 𝔸] (w' : α' → 𝔸) (Λ : Finset α) (Y : Finset B) :
    G'.localClusterSum supp' w' (Λ.map e.toEquiv.toEmbedding) (Y.map h.toEmbedding) =
      G.localClusterSum supp (fun a ↦ w' (e a)) Λ Y := by
  simp only [localClusterSum, localClusterTerm_map_iso e h hs]

end Iso

section Overlap

variable {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}

/-- **The overlap graphs of isomorphic graphs are isomorphic**, by `Y ↦ g Y`. -/
def overlapGraphIso (g : H ≃g H') : H.overlapGraph ≃g H'.overlapGraph where
  toEquiv := g.toEquiv.finsetCongr
  map_rel_iff' {Y Z} := by
    simp only [overlapGraph_adj, Equiv.finsetCongr_apply, ne_eq, Finset.map_inj, mem_map,
      exists_exists_and_eq_and]
    refine and_congr_right fun _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, g.injective.eq_iff, g.map_adj_iff]

theorem overlapGraphIso_apply (g : H ≃g H') (Y : Finset V) :
    overlapGraphIso g Y = Y.map g.toEquiv.toEmbedding :=
  rfl

end Overlap

section MayerIso

variable {B B' T T' : Type*} [DecidableEq B] [DecidableEq B'] [Fintype T] [Fintype T']
  {H : SimpleGraph B} {H' : SimpleGraph B'} {sup : T → Finset B} {sup' : T' → Finset B'}

/-- **The contact graph of the terms is preserved** by a bijection of the terms carrying their
supports by a graph isomorphism of the blocks. -/
def clusterGraphIso (g : H ≃g H') (τ : T ≃ T')
    (hs : ∀ t, sup' (τ t) = (sup t).map g.toEquiv.toEmbedding) :
    H.overlapGraph.clusterGraph sup ≃g H'.overlapGraph.clusterGraph sup' where
  toEquiv := τ
  map_rel_iff' {t s} := by
    simp only [clusterGraph_adj, hs]
    refine and_congr (not_congr τ.apply_eq_iff_eq) (or_congr Finset.map_inj ?_)
    have h := (overlapGraphIso g).map_adj_iff (v := sup t) (w := sup s)
    simpa only [overlapGraphIso_apply] using h

omit [DecidableEq B] [DecidableEq B'] [Fintype T] [Fintype T'] in
theorem clusterGraphIso_apply (g : H ≃g H') (τ : T ≃ T')
    (hs : ∀ t, sup' (τ t) = (sup t).map g.toEquiv.toEmbedding) (t : T) :
    clusterGraphIso g τ hs t = τ t :=
  rfl

/-- **The Mayer activities are invariant under a bijection of the terms** carrying their supports
by a graph isomorphism `g` of the blocks: the activity of `f` at `g Y` is that of `f ∘ τ` at
`Y`. -/
theorem mayerActivity_map_iso (g : H ≃g H') (τ : T ≃ T')
    (hs : ∀ t, sup' (τ t) = (sup t).map g.toEquiv.toEmbedding) {R : Type*} [CommSemiring R]
    (f : T' → R) (Y : Finset B) :
    H'.mayerActivity sup' f (Y.map g.toEquiv.toEmbedding) =
      H.mayerActivity sup (fun t ↦ f (τ t)) Y := by
  classical
  unfold mayerActivity
  symm
  refine Finset.sum_nbij' (fun C ↦ C.map τ.toEmbedding) (fun C ↦ C.map τ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    refine ⟨?_, ?_⟩
    · have e : ((H.overlapGraph.clusterGraph sup).induce (C : Set T)) ≃g
          ((H'.overlapGraph.clusterGraph sup').induce ((C.map τ.toEmbedding : Finset T') :
            Set T')) :=
        { toEquiv := τ.subtypeEquiv fun t ↦ by simp
          map_rel_iff' := fun {a b} ↦ by
            simp only [comap_adj, Function.Embedding.coe_subtype, Equiv.subtypeEquiv_apply]
            rw [← clusterGraphIso_apply g τ hs, ← clusterGraphIso_apply g τ hs]
            exact (clusterGraphIso g τ hs).map_adj_iff }
      exact e.connected_iff.1 hC.1
    · rw [← hC.2, Finset.map_biUnion']
      simp only [Finset.biUnion_map', Equiv.coe_toEmbedding, hs]
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    refine ⟨?_, ?_⟩
    · have e : ((H.overlapGraph.clusterGraph sup).induce
          ((C.map τ.symm.toEmbedding : Finset T) : Set T)) ≃g
          ((H'.overlapGraph.clusterGraph sup').induce (C : Set T')) :=
        { toEquiv := τ.subtypeEquiv fun t ↦ by simp
          map_rel_iff' := fun {a b} ↦ by
            simp only [comap_adj, Function.Embedding.coe_subtype, Equiv.subtypeEquiv_apply]
            rw [← clusterGraphIso_apply g τ hs, ← clusterGraphIso_apply g τ hs]
            exact (clusterGraphIso g τ hs).map_adj_iff }
      exact e.connected_iff.2 hC.1
    · rw [← Finset.map_inj (f := g.toEquiv.toEmbedding), Finset.map_biUnion', ← hC.2,
        Finset.biUnion_map']
      refine biUnion_congr rfl fun t _ ↦ ?_
      rw [Equiv.coe_toEmbedding, ← hs, Equiv.apply_symm_apply]
  · intro C _
    simp [Finset.map_map]
  · intro C _
    simp [Finset.map_map]
  · intro C _
    simp [Finset.prod_map]

end MayerIso

end SimpleGraph
