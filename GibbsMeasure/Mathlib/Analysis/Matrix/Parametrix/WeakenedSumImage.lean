/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WeakenedSumVertex
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weakened sums pulled back along a map of the cubes: injective supports and weighted images

A weakened sum `S(s) = ∑_Z s^Z S(Z)` (`Parametrix.weakenedSum`) pulled back along a map
`pr : κ' → κ` of the cubes is the weakened sum of the image family `Z ↦ ∑_{pr Z' = Z} S(Z')` at
the vertices of the parameter cube (`Parametrix.weakenedSum_comp_of_vertex`), and not off them
(`Parametrix.exists_weakenedSum_comp_ne`). Off the vertices it still holds, at every parameter,
for families supported on the sets on which `pr` is injective: there `(t ∘ pr)^{Z'} = t^{pr Z'}`.
With a weighted image of the image family at each polymer, the weakened sums are weighted images.

Abstract statements; not applied to a walk expansion here. The print's two projections
(QED3.tex 31a47c5, before prop:rgcov-projected-system): the polymer families
`Õ(X) = ∑_{p X' = X} O₂(X')`, l.12954–12958; the parameter families `Õ(s) = O₂(p^* s)`,
l.12953.

* `Parametrix.weakenedSum_comp_of_injOn`: `S(t ∘ pr) = ∑_Z t^Z ∑_{pr Z' = Z} S(Z')` for every `t`
  when `S` vanishes off the sets on which `pr` is injective;
* `Matrix.IsWeightedImage.weakenedSum_comp_of_vertex`: if every image polymer sum is the weighted
  image of `S₁(Z)`, the pulled-back weakened sum at a vertex `t` is the weighted image of `S₁(t)`;
* `Matrix.IsWeightedImage.weakenedSum_comp_of_injOn`: the same at every `t` for families supported
  where the map is injective;
* `Parametrix.weakenedSum_comp_of_injOn_witness`: two cubes over one, the singletons, the
  parameter `2`.
-/

@[expose] public section

open Finset

namespace Parametrix

variable {κ κ' M 𝕜 : Type*}

/-- **The weakened sum pulled back along a map of the cubes, on families supported where the map
is injective**: if `S Z' = 0` whenever `pr` is not injective on `Z'`, then
`S(t ∘ pr) = ∑_Z t^Z ∑_{pr Z' = Z} S(Z')` at every parameter `t` (not only at the vertices,
`weakenedSum_comp_of_vertex`). -/
theorem weakenedSum_comp_of_injOn [Fintype κ] [Fintype κ'] [DecidableEq κ] [CommMonoid 𝕜]
    [AddCommMonoid M] [DistribMulAction 𝕜 M] (pr : κ' → κ) {S : Finset κ' → M}
    (hS : ∀ Z' : Finset κ', ¬ Set.InjOn pr Z' → S Z' = 0) (t : κ → 𝕜) :
    weakenedSum S (t ∘ pr) =
      weakenedSum (fun Z ↦ ∑ Z' ∈ univ.filter fun Z' : Finset κ' ↦ Z'.image pr = Z, S Z') t := by
  simp only [weakenedSum, Finset.smul_sum]
  rw [← Finset.sum_fiberwise univ (fun Z' : Finset κ' ↦ Z'.image pr)]
  refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun Z' hZ' ↦ ?_
  by_cases hinj : Set.InjOn pr Z'
  · rw [← (Finset.mem_filter.1 hZ').2, Finset.prod_image hinj]
    rfl
  · rw [hS Z' hinj, smul_zero, smul_zero]

/-- **Witness of `weakenedSum_comp_of_injOn` off the vertices.** Label RV145-p: It does NOT show
(first): a set of two or more cubes on which the map is injective (over `Fin 2 → Unit` the only sets
with a non-zero term are the two singletons, where the product identity is trivial; what is
exercised is the regrouping of two polymers over one image and the vanishing on the pair); anything
about a torus, a cover or a walk expansion; values outside `ℕ`. Two cubes over one cube, the family
`S` equal to `1` on the singletons and `0` elsewhere (it vanishes on the pair, where the map is not
injective), and the parameter `2`, which is not a vertex: both sides are `4`. -/
theorem weakenedSum_comp_of_injOn_witness :
    let S : Finset (Fin 2) → ℕ := fun Z' ↦ if Z'.card = 1 then 1 else 0
    let t : Unit → ℕ := fun _ ↦ 2
    (∀ Z' : Finset (Fin 2), ¬ Set.InjOn (fun _ : Fin 2 ↦ ()) Z' → S Z' = 0) ∧
      weakenedSum S (t ∘ fun _ : Fin 2 ↦ ()) =
        weakenedSum (fun Z ↦ ∑ Z' ∈ univ.filter fun Z' : Finset (Fin 2) ↦
          Z'.image (fun _ : Fin 2 ↦ ()) = Z, S Z') t ∧
      weakenedSum S (t ∘ fun _ : Fin 2 ↦ ()) = 4 := by
  intro S t
  have hS : ∀ Z' : Finset (Fin 2), ¬ Set.InjOn (fun _ : Fin 2 ↦ ()) Z' → S Z' = 0 := by
    intro Z' hZ'
    change (if Z'.card = 1 then 1 else 0) = 0
    rw [ite_eq_right_iff]
    intro h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    exact (hZ' (by simp)).elim
  refine ⟨hS, weakenedSum_comp_of_injOn _ hS t, ?_⟩
  change weakenedSum (fun Z' : Finset (Fin 2) ↦ if Z'.card = 1 then 1 else 0)
    ((fun _ : Unit ↦ (2 : ℕ)) ∘ fun _ : Fin 2 ↦ ()) = 4
  decide

end Parametrix

namespace Matrix.IsWeightedImage

variable {ι ι' R κ κ₁ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
  [CommRing R] {π : ι' → ι} {w : ι' → R}

omit [Fintype ι] [DecidableEq ι'] in
/-- **The pulled-back weakened sum is a weighted image at the vertices**: if for every polymer
`Z₁` the image sum `∑_{q Z = Z₁} S(Z)` is the `w`-weighted image of `S₁(Z₁)` along `π`, then for
a parameter `t` with values in `{0, 1}` the weakened sum `S(t ∘ q)` is the weighted image of
`S₁(t)`. -/
theorem weakenedSum_comp_of_vertex [Finite ι] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    (q : κ → κ₁)
    {S : Finset κ → Matrix ι' ι' R} {S₁ : Finset κ₁ → Matrix ι ι R}
    (hS : ∀ Z₁, IsWeightedImage π w
      (∑ Z ∈ univ.filter fun Z : Finset κ ↦ Z.image q = Z₁, S Z) (S₁ Z₁))
    {t : κ₁ → R} (ht : ∀ c, t c = 0 ∨ t c = 1) :
    IsWeightedImage π w (Parametrix.weakenedSum S (t ∘ q)) (Parametrix.weakenedSum S₁ t) := by
  have := Fintype.ofFinite ι
  rw [Parametrix.weakenedSum_comp_of_vertex q S ht]
  exact IsWeightedImage.sum univ fun Z₁ _ ↦ (hS Z₁).smul _

omit [Fintype ι] [DecidableEq ι'] in
/-- **The pulled-back weakened sum is a weighted image at every parameter, on families supported
where the map is injective**: under the hypotheses of `weakenedSum_comp_of_vertex` with
`S Z = 0` whenever `q` is not injective on `Z`, at every `t`. -/
theorem weakenedSum_comp_of_injOn [Finite ι] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    (q : κ → κ₁)
    {S : Finset κ → Matrix ι' ι' R} {S₁ : Finset κ₁ → Matrix ι ι R}
    (hS : ∀ Z₁, IsWeightedImage π w
      (∑ Z ∈ univ.filter fun Z : Finset κ ↦ Z.image q = Z₁, S Z) (S₁ Z₁))
    (hinj : ∀ Z : Finset κ, ¬ Set.InjOn q Z → S Z = 0) (t : κ₁ → R) :
    IsWeightedImage π w (Parametrix.weakenedSum S (t ∘ q)) (Parametrix.weakenedSum S₁ t) := by
  have := Fintype.ofFinite ι
  rw [Parametrix.weakenedSum_comp_of_injOn q hinj t]
  exact IsWeightedImage.sum univ fun Z₁ _ ↦ (hS Z₁).smul _

end Matrix.IsWeightedImage
