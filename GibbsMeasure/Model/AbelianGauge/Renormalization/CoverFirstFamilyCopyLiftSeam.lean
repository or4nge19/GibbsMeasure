/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPhaseCopyAgreement

/-!
# A polymer inside the reduction of a set of covering cubes, and its cube lift

The two-torus statements of the chain are at the polymers `p X̃`, `copy of X̃` of a set `X̃ ⊆ Ỹ`
of covering cubes; the ingredient `hV` of `map_chamberFiniteActivity_copyLift_seam` reads a
polymer `X` of the smaller cube torus inside the reduction of `Ỹ` and its cube lift
`copyLift '' X`.

* `Extraction.exists_subset_image_latticeProj_eq_image_copyLift`: a polymer inside the reduction
  of `Ỹ` is the reduction of a subset `X̃ ⊆ Ỹ`, whose reduction to the top cube torus is the
  cube lift of the polymer. It is used by
  `copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree`
  (`Renormalization/CoverFirstFamilyCopyLiftAgree`).

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  AffineSignedPerm
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover

/-- PREMISES, said first: the reduction of `Ỹ` to `(ℤ/K₁)³` is injective; `X` lies in it.
**A polymer inside the reduction of `Ỹ` and its cube lift are the two reductions of one subset of
`Ỹ`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13088; `copyLift_latticeProj`). -/
theorem exists_subset_image_latticeProj_eq_image_copyLift {K₁ K₂ : ℕ} [NeZero K₁]
    (hK : K₁ ∣ K₂) {Yt : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ZMod K₁)}
    (hX : X ⊆ Yt.image (latticeProj K₁)) :
    ∃ Xt ⊆ Yt, Xt.image (latticeProj K₁) = X ∧
      Xt.image (latticeProj K₂) = X.image (copyLift hK Yt) := by
  classical
  refine ⟨Yt.filter fun y ↦ latticeProj K₁ y ∈ X, Finset.filter_subset _ _, ?_, ?_⟩
  · ext c
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hc
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hX hc)
      exact ⟨y, ⟨hy, hc⟩, rfl⟩
  · ext c
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hyX⟩, rfl⟩
      exact ⟨latticeProj K₁ y, hyX, copyLift_latticeProj hK hinj hy⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hX ha)
      exact ⟨y, ⟨hy, ha⟩, (copyLift_latticeProj hK hinj hy).symm⟩

end AbelianGauge.Extraction
