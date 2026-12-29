/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.InfiniteVolume
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Map

/-!
# Local cluster sums along an isometric embedding and a transport of the gas

The local term `P(Y) = ∑ₙ (n!)⁻¹ ∑_{⋃ supp Xᵢ = Y} φᵀ(X) ∏ᵢ w(Xᵢ)` of the cluster series of a
finite gas, for activities in a normed commutative `ℂ`-algebra:

* `SimpleGraph.map_localClusterSum_of_norm_map`: an algebra homomorphism `φ` between complete
  normed commutative `ℂ`-algebras that preserves the norm maps `P(Y)` to the local term of `φ ∘ w`.
  The local terms of each order are mapped termwise (`map_localClusterTerm`); summability of the
  series passes back along `φ` through the vanishing norms of its finite partial sums, so the
  identity also holds for a divergent series. `map_localClusterSum` is the case of an isomorphism.
* `SimpleGraph.localClusterTerm_image`: the local terms of each order are invariant under a
  transport of the gas by a map `f` injective on `Λ` that preserves incompatibility there, with the
  supports carried by a map `τ` injective on the blocks involved (the algebra-valued form of
  `localClusterSum_image`).
* `SimpleGraph.localClusterSum_image_map`: both together: for activities `w' (f x) = φ (w x)`, the
  local term of `f(Λ)` at `τ(Y)` is `φ` of the local term of `Λ` at `Y`.

Two gases that are transports of one gas, with isometric maps `φ₁`, `φ₂` of the activities, have
the local terms `φ₁ P` and `φ₂ P` of one element `P`: their connected logarithms agree on the
transported supports.

## References

* R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*,
  Comm. Math. Phys. 103 (1986), 491–498.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α B : Type*} (G : SimpleGraph α) [DecidableEq B] (supp : α → Finset B)

/-- **An isometric algebra homomorphism maps the local cluster sums**: for `φ : 𝔸 →ₐ[ℂ] 𝔹` with
`‖φ x‖ = ‖x‖` between complete normed commutative `ℂ`-algebras, `φ (P_w(Y)) = P_{φ ∘ w}(Y)`. -/
theorem map_localClusterSum_of_norm_map {𝔸 𝔹 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹] (φ : 𝔸 →ₐ[ℂ] 𝔹)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) :
    φ (G.localClusterSum supp w Λ Y) = G.localClusterSum supp (fun a ↦ φ (w a)) Λ Y := by
  have hterm : ∀ n, φ (G.localClusterTerm supp w Λ Y n) =
      G.localClusterTerm supp (fun a ↦ φ (w a)) Λ Y n := fun n ↦
    map_localClusterTerm G supp (RingHom.id ℂ) φ.toRingHom (fun c x ↦ map_smul φ c x) w Λ Y n
  rw [localClusterSum, localClusterSum]
  by_cases hs : Summable fun n ↦ G.localClusterTerm supp w Λ Y n
  · have h := ContinuousLinearMap.map_tsum
      (φ.toLinearMap.mkContinuous 1 fun x ↦ by simp [hφ]) hs
    simp only [LinearMap.mkContinuous_apply, AlgHom.toLinearMap_apply] at h
    rw [h]
    exact tsum_congr hterm
  · have hs' : ¬Summable fun n ↦ G.localClusterTerm supp (fun a ↦ φ (w a)) Λ Y n := by
      intro h
      refine hs (summable_iff_vanishing_norm.2 fun e he ↦ ?_)
      obtain ⟨s, hsv⟩ := summable_iff_vanishing_norm.1 h e he
      refine ⟨s, fun t ht ↦ ?_⟩
      have h' := hsv t ht
      simp only [← hterm] at h'
      rwa [← map_sum, hφ] at h'
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

variable {G supp}

section Covariance

variable {α' B' : Type*} [DecidableEq B'] {G' : SimpleGraph α'} {supp' : α' → Finset B'}

/-- **The local terms of each order along a transport of the gas** (algebra-valued form of
`localClusterSum_image`): for `f` injective on `Λ` and preserving incompatibility there, supports
carried by `τ`, injective on the blocks of `Y` and of the supports of `Λ`, and activities with
`w' (f x) = w x` on `Λ`, the local term of order `n` of `f(Λ)` at `τ(Y)` is that of `Λ` at `Y`. -/
theorem localClusterTerm_image {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] [DecidableEq α']
    {Λ : Finset α} {f : α → α'} (hf : Set.InjOn f Λ)
    (hadj : ∀ x ∈ Λ, ∀ y ∈ Λ, G'.Adj (f x) (f y) ↔ G.Adj x y) {τ : B → B'} {Y : Finset B}
    (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion supp)) (hsupp : ∀ x ∈ Λ, supp' (f x) = (supp x).image τ)
    {w : α → 𝔸} {w' : α' → 𝔸} (hw : ∀ x ∈ Λ, w' (f x) = w x) (n : ℕ) :
    G'.localClusterTerm supp' w' (Λ.image f) (Y.image τ) n = G.localClusterTerm supp w Λ Y n := by
  unfold localClusterTerm
  congr 1
  rw [sum_filter, sum_filter]
  symm
  refine sum_bij (fun X _ i => f (X i)) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ h => ?_)
    (fun X' hX' => ?_) (fun X hX => ?_)
  · rw [Fintype.mem_piFinset] at hX ⊢
    exact fun i => mem_image_of_mem f (hX i)
  · rw [Fintype.mem_piFinset] at hX₁ hX₂
    funext i
    exact hf (hX₁ i) (hX₂ i) (congrFun h i)
  · rw [Fintype.mem_piFinset] at hX'
    choose X hXΛ hXf using fun i => mem_image.1 (hX' i)
    exact ⟨X, Fintype.mem_piFinset.2 hXΛ, funext hXf⟩
  · rw [Fintype.mem_piFinset] at hX
    have hunion : (univ.biUnion fun i => supp' (f (X i))) =
        (univ.biUnion fun i => supp (X i)).image τ := by
      rw [biUnion_image]
      exact biUnion_congr rfl fun i _ => hsupp _ (hX i)
    have hsub : (univ.biUnion fun i => supp (X i)) ⊆ Y ∪ Λ.biUnion supp :=
      biUnion_subset.2 fun i _ => subset_union_right.trans' (subset_biUnion_of_mem supp (hX i))
    have hiff : (univ.biUnion fun i => supp' (f (X i))) = Y.image τ ↔
        (univ.biUnion fun i => supp (X i)) = Y := by
      rw [hunion, ← coe_inj, coe_image, coe_image, hτ.image_eq_image_iff (by exact_mod_cast hsub)
        (by exact_mod_cast subset_union_left), coe_inj]
    by_cases hXY : (univ.biUnion fun i => supp (X i)) = Y
    · rw [ite_eq_left hXY, ite_eq_left (hiff.2 hXY),
        clusterCoeff_comp_of_injOn hf hadj (fun i => mem_coe.2 (hX i))]
      exact congrArg _ (prod_congr rfl fun i _ => (hw _ (hX i)).symm)
    · rw [ite_eq_right hXY, ite_eq_right (mt hiff.1 hXY)]

/-- **The local cluster sums along a transport of the gas and an isometric algebra
homomorphism**: with `f`, `τ` as in `localClusterTerm_image` and activities
`w' (f x) = φ (w x)` on `Λ` for `φ : 𝔸 →ₐ[ℂ] 𝔹` preserving the norm, the local term of `f(Λ)` at
`τ(Y)` is `φ` of the local term of `Λ` at `Y`. -/
theorem localClusterSum_image_map {𝔸 𝔹 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] [NormedCommRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹] (φ : 𝔸 →ₐ[ℂ] 𝔹)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) [DecidableEq α'] {Λ : Finset α} {f : α → α'}
    (hf : Set.InjOn f Λ) (hadj : ∀ x ∈ Λ, ∀ y ∈ Λ, G'.Adj (f x) (f y) ↔ G.Adj x y) {τ : B → B'}
    {Y : Finset B} (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion supp))
    (hsupp : ∀ x ∈ Λ, supp' (f x) = (supp x).image τ) {w : α → 𝔸} {w' : α' → 𝔹}
    (hw : ∀ x ∈ Λ, w' (f x) = φ (w x)) :
    G'.localClusterSum supp' w' (Λ.image f) (Y.image τ) = φ (G.localClusterSum supp w Λ Y) := by
  rw [map_localClusterSum_of_norm_map G supp φ hφ]
  exact tsum_congr fun n ↦ localClusterTerm_image hf hadj hτ hsupp hw n

end Covariance

end SimpleGraph
