/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.LaplacianDeterminant

/-!
# The exact `1`-cochains of a finite lattice from vertex indicators

On a finite abelian group `X` with directions `e : ι → X`:

* `d` of a constant `0`-cochain vanishes (`CubicalCochain.coboundary_zero_const`);
* `d χ = ∑_{x ≠ 0} (χ x - χ 0) d 1_x` (`CubicalCochain.coboundary_zero_eq_sum_vertexIndicator`),
  so the coboundaries of the vertex indicators `1_x`, `x ≠ 0`, span the exact `1`-cochains;
* the coefficients of a combination of the `1_x`, `x ≠ 0`, are its values
  (`CubicalCochain.sum_smul_vertexIndicator_apply`), and it vanishes at `0`
  (`CubicalCochain.sum_smul_vertexIndicator_apply_zero`).
-/

@[expose] public section

namespace CubicalCochain

open CubicalCell

variable {X ι R : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι]
  [CommRing R]

omit [Fintype X] [DecidableEq X] in
/-- The coboundary of a constant `0`-cochain vanishes. -/
theorem coboundary_zero_const (e : ι → X) (a : R) :
    coboundary e 0 (fun _ : CubicalCell X ι 0 ↦ a) = 0 := by
  ext c
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective c
  rw [coboundary_zero_apply, sub_self, Pi.zero_apply]

/-- **The coboundaries of the vertex indicators `x ≠ 0` span the exact `1`-cochains**:
`d χ = ∑_{x ≠ 0} (χ x - χ 0) d 1_x`. -/
theorem coboundary_zero_eq_sum_vertexIndicator (e : ι → X) (χ : CubicalCell X ι 0 → R) :
    coboundary e 0 χ = ∑ x : ({0}ᶜ : Finset X),
      (χ (vertexEquiv x) - χ (vertexEquiv 0)) • coboundary e 0 (vertexIndicator R (x : X)) := by
  have hsum : ∀ g : X → CubicalCell X ι 1 → R, g 0 = 0 →
      ∑ x : ({0}ᶜ : Finset X), g x = ∑ x, g x := fun g hg ↦ by
    rw [Finset.sum_coe_sort ({0}ᶜ : Finset X) g, ← Finset.sum_compl_add_sum {0} g,
      Finset.sum_singleton, hg, add_zero]
  rw [hsum (fun x ↦ (χ (vertexEquiv x) - χ (vertexEquiv 0)) •
    coboundary e 0 (vertexIndicator R x)) (by simp)]
  have hχ : χ = ∑ x, χ (vertexEquiv x) • vertexIndicator (ι := ι) R x := by
    ext c
    obtain ⟨y, rfl⟩ := vertexEquiv.surjective c
    simp [vertexIndicator, Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ x : X, vertexIndicator (ι := ι) R x = fun _ ↦ 1 := by
    ext c
    obtain ⟨y, rfl⟩ := vertexEquiv.surjective c
    simp [vertexIndicator, Finset.sum_apply, Pi.single_apply]
  have h0 : ∑ x : X, χ (vertexEquiv 0) • coboundary e 0 (vertexIndicator (ι := ι) R x) = 0 :=
    by
    rw [← Finset.smul_sum, ← map_sum, h1, coboundary_zero_const, smul_zero]
  simp only [sub_smul, Finset.sum_sub_distrib, h0, sub_zero]
  conv_lhs => rw [hχ]
  simp only [map_sum, coboundary_smul]

omit [Fintype ι] in
/-- A combination of the vertex indicators `x ≠ 0` vanishes at the vertex `0`. -/
theorem sum_smul_vertexIndicator_apply_zero (c : ({0}ᶜ : Finset X) → R) :
    (∑ x : ({0}ᶜ : Finset X), c x • vertexIndicator (ι := ι) R (x : X)) (vertexEquiv 0) = 0 :=
    by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hx : (x : X) ≠ 0 := fun h ↦ (Finset.mem_compl.1 x.2) (Finset.mem_singleton.2 h)
  rw [Pi.smul_apply, vertexIndicator, Pi.single_eq_of_ne (vertexEquiv.injective.ne hx.symm),
    smul_zero]

omit [Fintype ι] in
/-- A combination of the vertex indicators `x ≠ 0` at the vertex `y ≠ 0` is its coefficient. -/
theorem sum_smul_vertexIndicator_apply (c : ({0}ᶜ : Finset X) → R) (y : ({0}ᶜ : Finset X)) :
    (∑ x : ({0}ᶜ : Finset X), c x • vertexIndicator (ι := ι) R (x : X)) (vertexEquiv y) =
      c y := by
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · rw [Pi.smul_apply, vertexIndicator, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro x _ hxy
    rw [Pi.smul_apply, vertexIndicator, Pi.single_eq_of_ne, smul_zero]
    exact vertexEquiv.injective.ne fun h ↦ hxy (Subtype.ext h.symm)
  · simp

end CubicalCochain
