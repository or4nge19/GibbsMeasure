/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Weakened sums pulled back along a map of the cubes, at the vertices

A weakened sum `S(s) = ∑_Z s^Z S(Z)` (`Parametrix.weakenedSum`) pulled back along a map
`pr : κ' → κ` of the cubes, `s ↦ s ∘ pr`, is the weakened sum of the image family
`Z ↦ ∑_{pr Z' = Z} S(Z')` when every parameter is `0` or `1` (a vertex of the parameter cube):
`(t ∘ pr)^{Z'} = t^{pr Z'}` there, since `t_c² = t_c`. Off the vertices this fails: two cubes
over one cube give `t_c²` against `t_c` (`exists_weakenedSum_comp_ne`).

This is the vertex half of the comparison of the weakened polymer families of a torus and of a
finite cover (QED3.tex 31a47c5 prop:rgcov-projected-system, the polymer families
`Õ(X) = ∑_{p X' = X} O₂(X')`, l.12954–12958), read at the vertices of the parameter cube as the
step reads them (eq:rgnl-finite-difference, l.11434–11442).

## Main results

* `Parametrix.prod_comp_eq_prod_image_of_vertex`: `∏_{c ∈ Z'} t (pr c) = ∏_{c ∈ pr Z'} t c` for
  `t` with values in `{0, 1}`.
* `Parametrix.weakenedSum_comp_of_vertex`: the weakened sum at `t ∘ pr` is the weakened sum of
  the image family at `t`.
* `Parametrix.exists_weakenedSum_comp_ne`: the identity fails at the constant parameter `2`.
-/

@[expose] public section

open Finset

namespace Parametrix

variable {κ κ' M 𝕜 : Type*}

/-- **The product of a vertex parameter along a map** is the product over the image:
`∏_{c ∈ Z'} t (pr c) = ∏_{c ∈ pr Z'} t c` when every `t c` is `0` or `1`. -/
theorem prod_comp_eq_prod_image_of_vertex [DecidableEq κ] [CommMonoidWithZero 𝕜]
    (pr : κ' → κ) {t : κ → 𝕜} (ht : ∀ c, t c = 0 ∨ t c = 1) (Z' : Finset κ') :
    ∏ c ∈ Z', t (pr c) = ∏ c ∈ Z'.image pr, t c := by
  rw [Finset.prod_comp]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
  have hpos : (Z'.filter fun x ↦ pr x = pr a).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  rcases ht (pr a) with h | h
  · rw [h, zero_pow hpos]
  · rw [h, one_pow]

/-- **The weakened sum pulled back along a map of the cubes, at a vertex**: for `t` with values
in `{0, 1}`, `S(t ∘ pr) = ∑_Z t^Z ∑_{pr Z' = Z} S(Z')`. -/
theorem weakenedSum_comp_of_vertex [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [CommMonoidWithZero 𝕜] [AddCommMonoid M] [DistribMulAction 𝕜 M] (pr : κ' → κ)
    (S : Finset κ' → M) {t : κ → 𝕜} (ht : ∀ c, t c = 0 ∨ t c = 1) :
    weakenedSum S (t ∘ pr) =
      weakenedSum (fun Z ↦ ∑ Z' ∈ univ.filter fun Z' : Finset κ' ↦ Z'.image pr = Z, S Z') t := by
  simp only [weakenedSum, Finset.smul_sum]
  rw [← Finset.sum_fiberwise univ (fun Z' : Finset κ' ↦ Z'.image pr)]
  refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun Z' hZ' ↦ ?_
  rw [← (Finset.mem_filter.1 hZ').2, ← prod_comp_eq_prod_image_of_vertex pr ht Z']
  rfl

/-- **Off the vertices the pulled-back weakened sum is not the image's**: two cubes over one cube,
`S` the indicator of the pair and the constant parameter `2` give `4` against `2`. Label RV145-o: A
counterexample to `S(t ∘ pr) = ∑_Z t^Z ∑_{pr Z' = Z} S(Z')` for an arbitrary family, map and
parameter, with values in `ℕ`: the set `univ` holds two cubes over one cube. Not a statement about
the walk expansion of a torus: no family of walk sums is shown here to be non-zero on a set with two
cubes over one cube. QED3.tex 31a47c5 does not assert the identity off the vertices: it sets
`Õ(s, A) = O₂(p^*s, p^*A)` for a parameter family (l.12953) and `Õ(X, A) = ∑_{pX' = X} O₂(X', p^*A)`
for a polymer family (l.12954–12958), and asserts 'At full strength its operators are the exact
smaller-torus operators' (l.12978–12979); the step reads the families at indicator parameters
(l.11434–11441). -/
theorem exists_weakenedSum_comp_ne :
    ∃ (S : Finset (Fin 2) → ℕ) (t : Unit → ℕ),
      weakenedSum S (t ∘ fun _ : Fin 2 ↦ ()) ≠
        weakenedSum (fun Z ↦ ∑ Z' ∈ univ.filter fun Z' : Finset (Fin 2) ↦
          Z'.image (fun _ : Fin 2 ↦ ()) = Z, S Z') t :=
  ⟨fun Z' ↦ if Z' = univ then 1 else 0, fun _ ↦ 2, by decide⟩

end Parametrix
