/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.InfiniteVolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLift

/-!
# The covering polymers inside a flat polymer and the polymers of a torus

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13277 ("Common lifts preserve the
subpolymers, ... and incompatibility"), in the cover form of the local calculus
(`val_fluctuationLogarithm_image_eq_map_of_localTerms`): for a finite set `X̃` of covering cubes
whose coordinate differences are below `n - 1`, the reduction `ℤ³ → (ℤ/n)³` identifies the
wall-connected covering polymers inside `X̃` with the wall-connected polymers of the torus inside
the reduction of `X̃`, with their contacts.

* `OddCover.injOn_latticeProj_of_abs_sub_add_one_lt`: the reduction is injective on `X̃`.
* `OddCover.overlapGraph_adj_image_latticeProj_iff`: two sets inside `X̃` are in contact
  (`SimpleGraph.overlapGraph`) exactly when their reductions are.
* `OddCover.connected_induce_image_latticeProj_iff`: a set inside `X̃` is wall-connected exactly
  when its reduction is.
* `OddCover.exists_finset_forall_mem_iff_subset_connected`: the finite set of the wall-connected
  covering polymers inside `X̃` (the covering gas).
* `OddCover.filter_connectedPolymers_subset_image_latticeProj`: the polymers of the torus inside
  the reduction of `X̃` are the reductions of the covering gas.
* `OddCover.exists_embedding_clusterGraph_connectedPolymers`: the reduction is an embedding of
  the contact graph of the covering gas into the contact graph of the polymers of the torus, and
  every polymer of the torus inside the reduction of a member of the covering gas is in its range.
* `OddCover.image_image_copyLift_latticeProj`: the lift into the copy of `X̃` carries the
  reduction of a set inside `X̃` to its reduction on the larger torus.

The hypotheses are the span bound only. A witness at two adjacent cubes is
`Renormalization/CoverPolymerCorrespondenceWitness`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian SimpleGraph EuclideanSpace

namespace AbelianGauge

namespace OddCover

/-- **The reduction is injective on a set of covering cubes of span below `n - 1`.** -/
theorem injOn_latticeProj_of_abs_sub_add_one_lt {n : ℕ} {X : Finset (Fin 3 → ℤ)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ)) :
    Set.InjOn (latticeProj n) (X : Set (Fin 3 → ℤ)) :=
  injOn_intCast_of_abs_sub_lt fun y hy z hz i ↦ by
    have h := hX y (mem_coe.1 hy) z (mem_coe.1 hz) i
    linarith

/-- **Two sets of covering cubes inside `X̃` are in contact exactly when their reductions are**
(QED3.tex 31a47c5 l.13276–13277, "Common lifts preserve ... incompatibility"): for `X̃` of span
below `n - 1`, the reduction is injective on `X̃` and preserves the walls both ways
(`EuclideanSpace.cubeWallGraph_adj_intCast_iff`, `SimpleGraph.overlapGraph_adj_image_iff`). -/
theorem overlapGraph_adj_image_latticeProj_iff {n : ℕ} {X : Finset (Fin 3 → ℤ)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ)) {t t' : Finset (Fin 3 → ℤ)}
    (ht : t ⊆ X) (ht' : t' ⊆ X) :
    (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph.Adj (t.image (latticeProj n))
        (t'.image (latticeProj n)) ↔ (cubeWallGraph (Fin 3) ℤ).overlapGraph.Adj t t' :=
  overlapGraph_adj_image_iff (s := (X : Set (Fin 3 → ℤ)))
    (injOn_latticeProj_of_abs_sub_add_one_lt hX)
    (fun y hy z hz ↦ cubeWallGraph_adj_intCast_iff (hX y (mem_coe.1 hy) z (mem_coe.1 hz)))
    (coe_subset.2 ht) (coe_subset.2 ht')

/-- **A set of covering cubes inside `X̃` is wall-connected exactly when its reduction is**
(QED3.tex 31a47c5 l.13276, "Common lifts preserve the subpolymers";
`EuclideanSpace.connected_induce_image_intCast_iff`). -/
theorem connected_induce_image_latticeProj_iff {n : ℕ} {X : Finset (Fin 3 → ℤ)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ)) {t : Finset (Fin 3 → ℤ)}
    (ht : t ⊆ X) :
    ((cubeWallGraph (Fin 3) (ZMod n)).induce
        ((t.image (latticeProj n) : Finset (Fin 3 → ZMod n)) : Set (Fin 3 → ZMod n))).Connected ↔
      ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected :=
  (connected_induce_image_intCast_iff fun y hy z hz i ↦ hX y (ht hy) z (ht hz) i).symm

/-- **Two sets inside `X̃` with the same reduction are equal.** -/
theorem image_latticeProj_eq_image_latticeProj_iff {n : ℕ} {X : Finset (Fin 3 → ℤ)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ)) {t t' : Finset (Fin 3 → ℤ)}
    (ht : t ⊆ X) (ht' : t' ⊆ X) :
    t.image (latticeProj n) = t'.image (latticeProj n) ↔ t = t' := by
  rw [← coe_inj, coe_image, coe_image,
    (injOn_latticeProj_of_abs_sub_add_one_lt hX).image_eq_image_iff (coe_subset.2 ht)
      (coe_subset.2 ht'), coe_inj]

/-- **The covering gas inside `X̃`**: the wall-connected sets of covering cubes inside a finite
set form a finite set. -/
theorem exists_finset_forall_mem_iff_subset_connected (X : Finset (Fin 3 → ℤ)) :
    ∃ Λ : Finset (Finset (Fin 3 → ℤ)), ∀ t, t ∈ Λ ↔
      t ⊆ X ∧ ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected := by
  classical
  exact ⟨X.powerset.filter fun t ↦
    ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected,
    fun t ↦ by rw [mem_filter, mem_powerset]⟩

/-- **The polymers of the torus inside the reduction of `X̃` are the reductions of the covering
polymers inside `X̃`** (QED3.tex 31a47c5 l.13276, "Common lifts preserve the subpolymers"; the
premise `hΛ` of `val_fluctuationLogarithm_image_eq_map_of_localTerms` at the polymer set
`connectedPolymers n`): for `X̃` of span below `n - 1` and `Λ` the set of the wall-connected sets
inside `X̃`. -/
theorem filter_connectedPolymers_subset_image_latticeProj {n : ℕ} [NeZero n]
    {X : Finset (Fin 3 → ℤ)} (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ))
    {Λ : Finset (Finset (Fin 3 → ℤ))}
    (hΛ : ∀ t, t ∈ Λ ↔
      t ⊆ X ∧ ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected) :
    (connectedPolymers n).filter (· ⊆ X.image (latticeProj n)) =
      Λ.image (fun t ↦ t.image (latticeProj n)) := by
  ext Y
  simp only [mem_filter, mem_image, mem_connectedPolymers]
  constructor
  · rintro ⟨hc, hsub⟩
    obtain ⟨t, ht, rfl⟩ := subset_image_iff.1 hsub
    exact ⟨t, (hΛ t).2 ⟨ht, (connected_induce_image_latticeProj_iff hX ht).1 hc⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(connected_induce_image_latticeProj_iff hX ((hΛ t).1 ht).1).2 ((hΛ t).1 ht).2,
      image_subset_image ((hΛ t).1 ht).1⟩

/-- **The reduction embeds the contact graph of the covering gas into that of the polymers of the
torus** (QED3.tex 31a47c5 l.13276–13277, "Common lifts preserve the subpolymers, ... and
incompatibility"; the embedding `e` of `val_fluctuationLogarithm_image_eq_map_of_localTerms` with
its premises `hsup` and `hcover`, at the terms indexed by `connectedPolymers n`): for `X̃` of span
below `n - 1` and `Λ` the set of the wall-connected sets inside `X̃`, there is an embedding of the
contact graph of the members of `Λ` into the contact graph of the polymers of `(ℤ/n)³` that sends
a covering polymer to its reduction, and every polymer of the torus inside the reduction of a
member of `Λ` is in its range. -/
theorem exists_embedding_clusterGraph_connectedPolymers {n : ℕ} [NeZero n]
    {X : Finset (Fin 3 → ℤ)} (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < (n : ℤ))
    {Λ : Finset (Finset (Fin 3 → ℤ))}
    (hΛ : ∀ t, t ∈ Λ ↔
      t ⊆ X ∧ ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected) :
    ∃ e : (cubeWallGraph (Fin 3) ℤ).overlapGraph.clusterGraph
          (Subtype.val : ↥Λ → Finset (Fin 3 → ℤ)) ↪g
        (cubeWallGraph (Fin 3) (ZMod n)).overlapGraph.clusterGraph
          (Subtype.val : ↥(connectedPolymers n) → Finset (Fin 3 → ZMod n)),
      (∀ t, (e t : Finset (Fin 3 → ZMod n)) =
        (t : Finset (Fin 3 → ℤ)).image (latticeProj n)) ∧
      ∀ X₀ ∈ Λ, ∀ t' : ↥(connectedPolymers n),
        (t' : Finset (Fin 3 → ZMod n)) ⊆ X₀.image (latticeProj n) → t' ∈ Set.range e := by
  have hsub : ∀ t : ↥Λ, (t : Finset (Fin 3 → ℤ)) ⊆ X := fun t ↦ ((hΛ t.1).1 t.2).1
  have hmem : ∀ t : ↥Λ,
      (t : Finset (Fin 3 → ℤ)).image (latticeProj n) ∈ connectedPolymers n := fun t ↦
    mem_connectedPolymers.2
      ((connected_induce_image_latticeProj_iff hX (hsub t)).2 ((hΛ t.1).1 t.2).2)
  have hinj : Function.Injective
      (fun t : ↥Λ ↦ (⟨_, hmem t⟩ : ↥(connectedPolymers n))) := fun t t' h ↦
    Subtype.ext ((image_latticeProj_eq_image_latticeProj_iff hX (hsub t) (hsub t')).1
      (congrArg Subtype.val h))
  refine ⟨⟨⟨fun t : ↥Λ ↦ (⟨_, hmem t⟩ : ↥(connectedPolymers n)), hinj⟩, ?_⟩, fun _ ↦ rfl, ?_⟩
  · intro t t'
    exact and_congr (not_congr hinj.eq_iff)
      (or_congr (image_latticeProj_eq_image_latticeProj_iff hX (hsub t) (hsub t'))
        (overlapGraph_adj_image_latticeProj_iff hX (hsub t) (hsub t')))
  · intro X₀ hX₀ t' ht'
    obtain ⟨t, ht, hteq⟩ := subset_image_iff.1 ht'
    have htX : t ⊆ X := ht.trans ((hΛ X₀).1 hX₀).1
    have hc : ((cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected := by
      refine (connected_induce_image_latticeProj_iff hX htX).1 ?_
      rw [hteq]
      exact mem_connectedPolymers.1 t'.2
    exact ⟨⟨t, (hΛ t).2 ⟨htX, hc⟩⟩, Subtype.ext hteq⟩

/-- **The lift into the copy of `X̃` carries the reduction of a set inside `X̃` to its reduction
on the larger torus** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13088; `pr₂ t` is the
cube lift of `pr₁ t`, `copyLift_latticeProj`). -/
theorem image_image_copyLift_latticeProj {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K)
    {X t : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (X : Set (Fin 3 → ℤ))) (ht : t ⊆ X) :
    (t.image (latticeProj K₁)).image (copyLift hK X) = t.image (latticeProj K) := by
  rw [image_image]
  exact image_congr fun y hy ↦ copyLift_latticeProj hK hinj (ht (mem_coe.1 hy))

end OddCover

end AbelianGauge
