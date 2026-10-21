/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Circulant

/-!
# The reduced determinant of the scalar Laplacian of a finite cubical torus

On a finite abelian group `X` with directions `e : ι → X`, the scalar Laplacian
`Δ₀ = d* d = hodgeLaplacian e 0` is the circulant matrix of the kernel
`∑ⱼ (2 δ₀ - δ_{e j} - δ_{-e j})`, and its eigenvalue at the character `ψ` is
`∑ⱼ |ψ(e j) - 1|²`. Its reduced determinant `det′Δ₀`, the product of the eigenvalues at the
nontrivial characters, is `|X|` times any principal minor of `Δ₀`; that minor is the Gram
determinant of the coboundaries `d 1_x`, `x ≠ x₀`, of the vertex indicators:

  `|X| · det (⟨d 1_x, d 1_y⟩)_{x, y ≠ x₀} = ∏_{ψ ≠ 0} ∑ⱼ |ψ(e j) - 1|²`
  (`CubicalCochain.card_mul_det_gram_coboundary_vertexIndicator`).

The Gram entries are the matrix of `Δ₀`
(`CubicalCochain.gram_coboundary_vertexIndicator_eq_circulant`), and the eigenvalues come from
the determinant of circulant matrices over a finite abelian group
(`Matrix.card_mul_det_submatrix_compl_circulant`).
-/

@[expose] public section

open Finset Matrix CubicalCell

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι]

/-- The vertex indicator `1_x`, a `0`-cochain. -/
def vertexIndicator (R : Type*) [CommRing R] (x : X) : CubicalCell X ι 0 → R :=
  Pi.single (vertexEquiv x) 1

/-- The convolution kernel `∑ⱼ (2 δ₀ - δ_{e j} - δ_{-e j})` of the scalar Laplacian. -/
def laplacianKernel (R : Type*) [CommRing R] (e : ι → X) (z : X) : R :=
  ∑ j, (2 * (if z = 0 then 1 else 0) - (if z = e j then 1 else 0) - (if z = -e j then 1 else 0))

omit [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι] in
theorem vertexEquiv_add (x y : X) :
    (⟨(vertexEquiv x : CubicalCell X ι 0).site + y, (vertexEquiv x : CubicalCell X ι 0).dirs⟩ :
      CubicalCell X ι 0) = vertexEquiv (x + y) := rfl

omit [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι] in
theorem vertexEquiv_sub (x y : X) :
    (⟨(vertexEquiv x : CubicalCell X ι 0).site - y, (vertexEquiv x : CubicalCell X ι 0).dirs⟩ :
      CubicalCell X ι 0) = vertexEquiv (x - y) := rfl

omit [Fintype X] in
/-- **The scalar Laplacian is the circulant matrix of `laplacianKernel`.** -/
theorem hodgeLaplacian_vertexIndicator_apply (R : Type*) [CommRing R] (e : ι → X) (x y : X) :
    hodgeLaplacian e 0 (vertexIndicator (ι := ι) R x) (vertexEquiv y) =
      laplacianKernel R e (y - x) := by
  have h1 : ∀ z, vertexIndicator (ι := ι) R x (vertexEquiv z) = if z - x = 0 then 1 else 0 :=
    fun z ↦ by simp [vertexIndicator, Pi.single_apply, sub_eq_zero]
  rw [hodgeLaplacian_apply, laplacianKernel]
  simp only [vertexEquiv_add, vertexEquiv_sub, h1]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [show y + e j - x = (y - x) - -e j by abel, show y - e j - x = (y - x) - e j by abel,
    sub_eq_zero]
  ring

omit [Fintype X] [LinearOrder ι] in
theorem laplacianKernel_neg (R : Type*) [CommRing R] (e : ι → X) (z : X) :
    laplacianKernel R e (-z) = laplacianKernel R e z := by
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [neg_eq_iff_eq_neg, neg_neg, neg_zero]
  ring

omit [LinearOrder ι] in
theorem sum_laplacianKernel (R : Type*) [CommRing R] (e : ι → X) :
    ∑ z, laplacianKernel R e z = 0 := by
  simp only [laplacianKernel]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
  ring

omit [LinearOrder ι] in
/-- The eigenvalue of the scalar Laplacian at the character `ψ`:
`∑_z (∑ⱼ (2 δ₀ - δ_{e j} - δ_{-e j}))(z) ψ(z) = ∑ⱼ (2 - ψ(e j) - ψ(-e j))`. -/
theorem sum_laplacianKernel_mul (e : ι → X) (ψ : AddChar X ℂ) :
    ∑ z, laplacianKernel ℂ e z * ψ z = ∑ j, (2 - ψ (e j) - ψ (-e j)) := by
  simp only [laplacianKernel, sum_mul, Finset.sum_comm (γ := X)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [sub_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum,
    sum_ite_eq', mem_univ, ite_true, AddChar.map_zero_eq_one, mul_one]

/-- On a finite group `‖ψ x - 1‖² = 2 - ψ x - ψ (-x)`. -/
theorem _root_.AddChar.ofReal_norm_sub_one_sq {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) : ((‖ψ x - 1‖ ^ 2 : ℝ) : ℂ) = 2 - ψ x - ψ (-x) := by
  push_cast
  rw [← Complex.mul_conj', map_sub, map_one, ← AddChar.map_neg_eq_conj, sub_mul, mul_sub,
    mul_sub, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  ring

/-- **The Gram matrix of the coboundaries of the vertex indicators is the scalar Laplacian**, the
circulant matrix of `laplacianKernel`. -/
theorem gram_coboundary_vertexIndicator_eq_circulant (R : Type*) [CommRing R] (e : ι → X) :
    (Matrix.of fun x y : X ↦ ∑ b, coboundary e 0 (vertexIndicator (ι := ι) R x) b *
        coboundary e 0 (vertexIndicator (ι := ι) R y) b) =
      circulant (laplacianKernel R e) := by
  ext x y
  rw [of_apply, ← sum_hodgeLaplacian_mul_zero, circulant_apply, ← laplacianKernel_neg, neg_sub,
    ← hodgeLaplacian_vertexIndicator_apply]
  rw [Fintype.sum_eq_single (vertexEquiv y) fun c hc ↦ by
    change _ * (Pi.single (vertexEquiv y) (1 : R) : CubicalCell X ι 0 → R) c = 0
    rw [Pi.single_eq_of_ne hc, mul_zero]]
  change _ * (Pi.single (vertexEquiv y) (1 : R) : CubicalCell X ι 0 → R) (vertexEquiv y) = _
  rw [Pi.single_eq_same, mul_one]

/-- **`det′Δ₀` as a Gram determinant**: for every vertex `x₀`,
`|X| · det (⟨d 1_x, d 1_y⟩)_{x, y ≠ x₀} = ∏_{ψ ≠ 0} ∑ⱼ ‖ψ(e j) - 1‖²`, the product of the
eigenvalues of the scalar Laplacian at the nontrivial characters. -/
theorem card_mul_det_gram_coboundary_vertexIndicator (e : ι → X) (x₀ : X) :
    (Fintype.card X : ℝ) * ((Matrix.of fun x y : X ↦
        ∑ b, coboundary e 0 (vertexIndicator (ι := ι) ℝ x) b *
          coboundary e 0 (vertexIndicator (ι := ι) ℝ y) b).submatrix
        (Subtype.val : ({x₀}ᶜ : Finset X) → X) Subtype.val).det =
      ∏ ψ ∈ univ.erase (0 : AddChar X ℂ), ∑ j, ‖ψ (e j) - 1‖ ^ 2 := by
  rw [gram_coboundary_vertexIndicator_eq_circulant]
  apply Complex.ofReal_injective
  have hmap : ((circulant (laplacianKernel ℝ e)).submatrix
      (Subtype.val : ({x₀}ᶜ : Finset X) → X) (Subtype.val : ({x₀}ᶜ : Finset X) → X)).map
        Complex.ofRealHom =
      (circulant (laplacianKernel ℂ e)).submatrix
        (Subtype.val : ({x₀}ᶜ : Finset X) → X) (Subtype.val : ({x₀}ᶜ : Finset X) → X) := by
    ext x y
    simp only [map_apply, submatrix_apply, circulant_apply, laplacianKernel,
      Complex.ofRealHom_eq_coe]
    push_cast
    simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero]
  have h := card_mul_det_submatrix_compl_circulant (sum_laplacianKernel ℂ e) x₀
  push_cast
  rw [show ((det ((circulant (laplacianKernel ℝ e)).submatrix
      (Subtype.val : ({x₀}ᶜ : Finset X) → X) Subtype.val) : ℝ) : ℂ) =
      Complex.ofRealHom (det ((circulant (laplacianKernel ℝ e)).submatrix
      (Subtype.val : ({x₀}ᶜ : Finset X) → X) Subtype.val)) from rfl, RingHom.map_det,
    RingHom.mapMatrix_apply, hmap, h]
  refine prod_congr rfl fun ψ _ ↦ ?_
  rw [sum_laplacianKernel_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← AddChar.ofReal_norm_sub_one_sq]
  push_cast
  ring

end CubicalCochain
