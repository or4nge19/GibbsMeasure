/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerCorrespondence

/-!
# A witness of the correspondence of the covering polymers with the polymers of a torus

At two adjacent covering cubes `X̃ = {0, e₀}` and the torus `(ℤ/5)³` the span hypothesis of
`Renormalization/CoverPolymerCorrespondence` holds, the covering gas inside `X̃` contains the two
single cubes and `X̃` itself (three distinct polymers, two of them in contact with the third),
and the conclusions of `OddCover.filter_connectedPolymers_subset_image_latticeProj` and
`OddCover.exists_embedding_clusterGraph_connectedPolymers` hold for it. Nothing here is a claim
about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian SimpleGraph EuclideanSpace

namespace AbelianGauge

namespace OddCover

/-- **The span hypothesis at two adjacent cubes on the torus of side `5`.** -/
theorem abs_sub_add_one_lt_five_of_mem_pair :
    ∀ x ∈ ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ)),
      ∀ y ∈ ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ)), ∀ μ, |x μ - y μ| + 1 < ((5 : ℕ) : ℤ) := by
  have key : ∀ x ∈ ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ)), ∀ μ, x μ = 0 ∨ x μ = 1 := by
    intro x hx μ
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl rfl
    · rw [mem_singleton.1 hx, Pi.single_apply]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  intro x hx y hy μ
  rcases key x hx μ with h1 | h1 <;> rcases key y hy μ with h2 | h2 <;> rw [h1, h2] <;>
    norm_num

/-- **A joint witness at two adjacent cubes** (QED3.tex 31a47c5 l.13276–13277): on `(ℤ/5)³` and
`X̃ = {0, e₀}` there is a covering gas `Λ` (the wall-connected sets inside `X̃`) containing `{0}`,
`{e₀}` and `X̃`, the polymers of the torus inside the reduction of `X̃` are the reductions of the
members of `Λ`, and the reduction is an embedding of the contact graph of `Λ` into that of the
polymers of the torus whose range contains every polymer inside the reduction of a member. -/
theorem exists_coverGas_pair :
    ∃ Λ : Finset (Finset (Fin 3 → ℤ)),
      ({0} : Finset (Fin 3 → ℤ)) ∈ Λ ∧ ({Pi.single 0 1} : Finset (Fin 3 → ℤ)) ∈ Λ ∧
      (connectedPolymers 5).filter
          (· ⊆ ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ)).image (latticeProj 5)) =
        Λ.image (fun t ↦ t.image (latticeProj 5)) ∧
      ∃ e : (cubeWallGraph (Fin 3) ℤ).overlapGraph.clusterGraph
            (Subtype.val : ↥Λ → Finset (Fin 3 → ℤ)) ↪g
          (cubeWallGraph (Fin 3) (ZMod 5)).overlapGraph.clusterGraph
            (Subtype.val : ↥(connectedPolymers 5) → Finset (Fin 3 → ZMod 5)),
        (∀ t, (e t : Finset (Fin 3 → ZMod 5)) =
          (t : Finset (Fin 3 → ℤ)).image (latticeProj 5)) ∧
        ∀ X₀ ∈ Λ, ∀ t' : ↥(connectedPolymers 5),
          (t' : Finset (Fin 3 → ZMod 5)) ⊆ X₀.image (latticeProj 5) → t' ∈ Set.range e := by
  obtain ⟨Λ, hΛ⟩ := exists_finset_forall_mem_iff_subset_connected
    ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ))
  have hsingle : ∀ a : Fin 3 → ℤ, ((cubeWallGraph (Fin 3) ℤ).induce
      (({a} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ))).Connected := by
    intro a
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact connected_top
  refine ⟨Λ, (hΛ _).2 ⟨by simp, hsingle 0⟩, (hΛ _).2 ⟨by simp, hsingle _⟩,
    filter_connectedPolymers_subset_image_latticeProj abs_sub_add_one_lt_five_of_mem_pair hΛ,
    exists_embedding_clusterGraph_connectedPolymers abs_sub_add_one_lt_five_of_mem_pair hΛ⟩

end OddCover

end AbelianGauge
