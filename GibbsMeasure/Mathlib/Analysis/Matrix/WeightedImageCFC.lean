/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Weighted images under polynomials, the functional calculus and transposes

A weighted image (`Matrix.IsWeightedImage`: `A (w · π^* ψ) = w · π^* (A₁ ψ)`, the intertwining of
a covering operator with the periodic pullback) is preserved by products and linear combinations.
Hence it is preserved by every function of the matrix, and transposes are images when the fibre
sums (the pushforward, the adjoint of the pullback) are intertwined.

* `Matrix.IsWeightedImage.pow`, `Matrix.IsWeightedImage.aeval`: `A ^ n` and `p(A)` are the
  images of `A₁ ^ n` and `p(A₁)` for every polynomial `p`.
* `Matrix.IsWeightedImage.cfc`: for real symmetric `A` and `A₁`, `f(A)` is the image of `f(A₁)`
  for every `f : ℝ → ℝ` (continuous functional calculus). The two spectra are finite
  (`Matrix.finite_spectrum`), `f` agrees on their union with an interpolating polynomial
  (`Lagrange.interpolate`), and the calculus of a polynomial is the polynomial
  (`cfc_polynomial`). Resolvents, inverse square roots and their compressions of a covering form
  are thus images, without a resolvent integral.
* `Matrix.IsWeightedImage.of_orthogonalProjection`: orthogonal projections onto subspaces that
  correspond under the pullback and the fibre sum are images.
* `Matrix.transpose_mulVec_comp_of_fiberSum`: a matrix that intertwines the fibre sums has a
  transpose that intertwines the pullbacks; `Matrix.IsWeightedImage.transpose_of_fiberSum` is the
  square case at weight `1`.
-/

@[expose] public section

open Finset Polynomial

namespace Matrix

section Ring

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [CommRing R]
  {π : ι' → ι} {w : ι' → R} {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R}

namespace IsWeightedImage

/-- **The image of a power is the power of the image.** -/
theorem pow (h : IsWeightedImage π w A A₁) (n : ℕ) : IsWeightedImage π w (A ^ n) (A₁ ^ n) := by
  induction n with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero]
    exact IsWeightedImage.one
  | succ n ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact ih.mul h

/-- **The image of a polynomial in a matrix is the polynomial in the image.** -/
theorem aeval (h : IsWeightedImage π w A A₁) (p : R[X]) :
    IsWeightedImage π w (Polynomial.aeval A p) (Polynomial.aeval A₁ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (h.pow n).smul a

end IsWeightedImage

end Ring

section Real

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
  {π : ι' → ι} {w : ι' → ℝ} {A : Matrix ι' ι' ℝ} {A₁ : Matrix ι ι ℝ}

/-- **The functional calculus of a weighted image is the image of the functional calculus**: for
real symmetric `A`, `A₁` with `A` the `w`-weighted image of `A₁` along `π`, `f(A)` is the image of
`f(A₁)` for every `f : ℝ → ℝ`. Proof: `f` agrees on the union of the two (finite) spectra with
its Lagrange interpolation polynomial `p`, so `f(A) = p(A)` and `f(A₁) = p(A₁)`. -/
theorem IsWeightedImage.cfc (h : IsWeightedImage π w A A₁) (hA : IsSelfAdjoint A)
    (hA₁ : IsSelfAdjoint A₁) (f : ℝ → ℝ) :
    IsWeightedImage π w (_root_.cfc f A) (_root_.cfc f A₁) := by
  let s : Finset ℝ := A.finite_spectrum.toFinset ∪ A₁.finite_spectrum.toFinset
  let p : ℝ[X] := Lagrange.interpolate s id f
  have hp : ∀ x ∈ s, f x = p.eval x := fun x hx ↦
    (Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) hx).symm
  have e : _root_.cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    exact cfc_congr fun x hx ↦ hp x (mem_union_left _ ((Set.Finite.mem_toFinset _).2 hx))
  have e₁ : _root_.cfc f A₁ = Polynomial.aeval A₁ p := by
    rw [← cfc_polynomial p A₁ hA₁]
    exact cfc_congr fun x hx ↦ hp x (mem_union_right _ ((Set.Finite.mem_toFinset _).2 hx))
  rw [e, e₁]
  exact h.aeval p

omit [DecidableEq ι'] in
/-- **Orthogonal projections onto corresponding subspaces are images**: let `P'` and `P₁` be real
orthogonal projections (symmetric and idempotent). If the pullback along `π` maps the range of
`P₁` into the range of `P'`, and the fibre sum maps the range of `P'` into the range of `P₁`, then
`P'` is the image of weight `1` of `P₁`: `P' (f ∘ π) = (P₁ f) ∘ π`. Proof: `(P₁ f) ∘ π` lies in the
range of `P'`, and `(f - P₁ f) ∘ π` is orthogonal to it, since its pairing with `P' u` is the
pairing of `f - P₁ f` with the fibre sum of `P' u`, which lies in the range of `P₁`. -/
theorem IsWeightedImage.of_orthogonalProjection {P' : Matrix ι' ι' ℝ} {P₁ : Matrix ι ι ℝ}
    (hPt' : P'ᵀ = P') (hP' : P' * P' = P') (hPt₁ : P₁ᵀ = P₁) (hP₁ : P₁ * P₁ = P₁)
    (hpull : ∀ w, P₁ *ᵥ w = w → P' *ᵥ (fun t ↦ w (π t)) = fun t ↦ w (π t))
    (hpush : ∀ u, P₁ *ᵥ (fun j ↦ ∑ t ∈ univ.filter (π · = j), (P' *ᵥ u) t) =
      fun j ↦ ∑ t ∈ univ.filter (π · = j), (P' *ᵥ u) t) :
    IsWeightedImage π 1 P' P₁ := by
  refine IsWeightedImage.of_mulVec fun f ↦ ?_
  simp only [Pi.one_apply, one_mul]
  have hsym' : ∀ a b : ι' → ℝ, a ⬝ᵥ (P' *ᵥ b) = (P' *ᵥ a) ⬝ᵥ b := fun a b ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt']
  have hsym₁ : ∀ a b : ι → ℝ, a ⬝ᵥ (P₁ *ᵥ b) = (P₁ *ᵥ a) ⬝ᵥ b := fun a b ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt₁]
  have hpair : ∀ (F : ι → ℝ) (G : ι' → ℝ),
      (fun t ↦ F (π t)) ⬝ᵥ G = F ⬝ᵥ fun j ↦ ∑ t ∈ univ.filter (π · = j), G t := by
    intro F G
    simp only [dotProduct, mul_sum]
    rw [← Finset.sum_fiberwise univ π (fun t ↦ F (π t) * G t)]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2]
  have hgg : P₁ *ᵥ (P₁ *ᵥ f) = P₁ *ᵥ f := by rw [mulVec_mulVec, hP₁]
  have h1 := hpull (P₁ *ᵥ f) hgg
  have hperp : ∀ u, (fun t ↦ (f - P₁ *ᵥ f) (π t)) ⬝ᵥ (P' *ᵥ u) = 0 := by
    intro u
    rw [hpair (f - P₁ *ᵥ f) (P' *ᵥ u), ← hpush u, hsym₁, mulVec_sub, hgg, sub_self,
      zero_dotProduct]
  have hPv : P' *ᵥ (fun t ↦ (f - P₁ *ᵥ f) (π t)) = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    rw [← hsym', mulVec_mulVec, hP']
    exact hperp _
  have hsplit : (fun t ↦ f (π t)) =
      (fun t ↦ (P₁ *ᵥ f) (π t)) + fun t ↦ (f - P₁ *ᵥ f) (π t) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit, mulVec_add, h1, hPv, add_zero]

end Real

section Transpose

variable {R R' X X' α : Type*} [Fintype R] [Fintype R'] [Fintype X] [Fintype X'] [DecidableEq R]
  [DecidableEq X] [CommSemiring α]

/-- **A matrix intertwining the fibre sums has a transpose intertwining the pullbacks**: if
`π'_* (A' v) = A (π_* v)` for every `v`, the fibre sums being `(π_* v) x = ∑_{π x' = x} v x'`,
then `A'ᵀ (u ∘ π') = (Aᵀ u) ∘ π`. The fibre sum is the adjoint of the pullback. -/
theorem transpose_mulVec_comp_of_fiberSum {A' : Matrix R' X' α} {A : Matrix R X α}
    {π : X' → X} {π' : R' → R}
    (h : ∀ v : X' → α, (fun r ↦ ∑ s ∈ univ.filter (π' · = r), (A' *ᵥ v) s) =
      A *ᵥ fun x ↦ ∑ x' ∈ univ.filter (π · = x), v x') (u : R → α) :
    A'ᵀ *ᵥ (fun s ↦ u (π' s)) = fun x ↦ (Aᵀ *ᵥ u) (π x) := by
  classical
  funext x'
  have hr : ∀ r, ∑ s ∈ univ.filter (π' · = r), A' s x' = A r (π x') := by
    intro r
    have e := congrFun (h (Pi.single x' 1)) r
    have hfs : (fun x ↦ ∑ x'' ∈ univ.filter (π · = x), (Pi.single x' (1 : α) : X' → α) x'') =
        Pi.single (π x') 1 := by
      funext x
      by_cases hx : π x' = x
      · subst hx
        simp [Pi.single_apply]
      · simp [Pi.single_apply, hx, Ne.symm hx]
    rw [hfs] at e
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at e
    exact e
  simp only [mulVec, dotProduct, transpose_apply]
  rw [← Finset.sum_fiberwise univ π' (fun s ↦ A' s x' * u (π' s))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← hr r, sum_mul]
  exact sum_congr rfl fun s hs ↦ by rw [(mem_filter.1 hs).2]

/-- **The square case at weight `1`**: a matrix intertwining the fibre sums along `π` has a
transpose that is the image of the transpose. -/
theorem IsWeightedImage.transpose_of_fiberSum {ι ι' R : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [CommRing R] {π : ι' → ι} {A : Matrix ι' ι' R}
    {A₁ : Matrix ι ι R}
    (h : ∀ v : ι' → R, (fun j ↦ ∑ s ∈ univ.filter (π · = j), (A *ᵥ v) s) =
      A₁ *ᵥ fun j ↦ ∑ s ∈ univ.filter (π · = j), v s) :
    IsWeightedImage π 1 Aᵀ A₁ᵀ := by
  classical
  exact IsWeightedImage.of_mulVec fun ψ ↦ by
    simp only [Pi.one_apply, one_mul]
    exact transpose_mulVec_comp_of_fiberSum h ψ

end Transpose

end Matrix
