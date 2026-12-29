/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.Cofactor

/-!
# Determinants of circulant matrices over a finite abelian group

The characters of a finite abelian group `G` diagonalize every circulant matrix
`circulant v i j = v (i - j)`: `circulant v *ᵥ ψ = (∑_g v g ψ(-g)) • ψ`
(`Matrix.circulant_mulVec_addChar`). There are `|G|` of them and they are linearly independent,
so

  `det (circulant v) = ∏_ψ ∑_g v g ψ(g)` (`Matrix.det_circulant`),

over any commutative `ℂ`-algebra; hence `charpoly (circulant v) = ∏_ψ (X - ∑_g v g ψ(g))`
(`Matrix.charpoly_circulant`). If `∑ v = 0`, the principal minors of `circulant v` are
`|G|⁻¹ ∏_{ψ ≠ 0} ∑_g v g ψ(g)`, the product of the eigenvalues at nontrivial characters
(`Matrix.card_mul_det_submatrix_compl_circulant`).
-/

@[expose] public section

open Finset Polynomial

namespace Matrix

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : Type*} [CommRing A] [Algebra ℂ A]

omit [DecidableEq G] in
/-- **Characters are eigenvectors of circulant matrices.** -/
theorem circulant_mulVec_addChar (v : G → A) (ψ : AddChar G ℂ) :
    circulant v *ᵥ (fun g ↦ algebraMap ℂ A (ψ g)) =
      (∑ g, v g * algebraMap ℂ A (ψ (-g))) • fun g ↦ algebraMap ℂ A (ψ g) := by
  funext i
  simp only [mulVec, dotProduct, circulant_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
  rw [Equiv.subLeft_apply, mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul,
    show -(i - j) + i = j by abel]

/-- The matrix whose columns are the characters, indexed through a bijection `G ≃ AddChar G ℂ`,
is invertible: its product with the matrix of inverse characters is `|G| • 1`. -/
theorem isUnit_det_addChar (e : G ≃ AddChar G ℂ) :
    IsUnit (Matrix.of fun g h ↦ algebraMap ℂ A (e h g)).det := by
  set P₀ : Matrix G G ℂ := Matrix.of fun g h ↦ e h g
  set Q₀ : Matrix G G ℂ := Matrix.of fun h g ↦ e h (-g)
  have hQP : Q₀ * P₀ = (Fintype.card G : ℂ) • 1 := by
    ext h h'
    simp only [Q₀, P₀, Matrix.mul_apply, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    have : ∑ g, e h (-g) * e h' g = ∑ g, (e h' - e h) g :=
      sum_congr rfl fun g _ ↦ by rw [AddChar.sub_apply, mul_comm]
    rw [this, AddChar.sum_eq_ite]
    by_cases hh : h = h'
    · subst hh; simp
    · have hne : e h' - e h ≠ 0 := sub_ne_zero.2 fun h2 ↦ hh (e.injective h2).symm
      simp [hne, hh]
  have hP₀ : P₀.det ≠ 0 := by
    intro h
    have := congrArg det hQP
    rw [det_mul, h, mul_zero, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) this.symm
  change IsUnit ((algebraMap ℂ A).mapMatrix P₀).det
  rw [← RingHom.map_det]
  exact (isUnit_iff_ne_zero.2 hP₀).map _

/-- **The determinant of a circulant matrix over a finite abelian group** is the product of its
eigenvalues `∑_g v g ψ(g)` over the characters `ψ`. -/
theorem det_circulant (v : G → A) :
    (circulant v).det = ∏ ψ : AddChar G ℂ, ∑ g, v g * algebraMap ℂ A (ψ g) := by
  obtain ⟨e⟩ : Nonempty (G ≃ AddChar G ℂ) :=
    ⟨Fintype.equivOfCardEq (AddChar.card_eq (α := G)).symm⟩
  set P : Matrix G G A := Matrix.of fun g h ↦ algebraMap ℂ A (e h g)
  set lam : AddChar G ℂ → A := fun ψ ↦ ∑ g, v g * algebraMap ℂ A (ψ (-g))
  have hCP : circulant v * P = P * diagonal (fun h ↦ lam (e h)) := by
    ext i h
    have := congrFun (circulant_mulVec_addChar v (e h)) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, mul_diagonal]
    simp only [P, of_apply]
    rw [this, mul_comm]
  have hdet := congrArg det hCP
  rw [det_mul, det_mul, det_diagonal, mul_comm] at hdet
  have h1 := (isUnit_det_addChar (A := A) e).mul_left_cancel hdet
  rw [h1, Equiv.prod_comp e lam]
  exact Fintype.prod_equiv (Equiv.inv _) _ _ fun ψ ↦ by simp [lam]

/-- **The characteristic polynomial of a circulant matrix**:
`charpoly (circulant v) = ∏_ψ (X - ∑_g v g ψ(g))`. -/
theorem charpoly_circulant (v : G → ℂ) :
    (circulant v).charpoly = ∏ ψ : AddChar G ℂ, (X - C (∑ g, v g * ψ g)) := by
  have h : charmatrix (circulant v) =
      circulant fun g ↦ (if g = 0 then (X : ℂ[X]) else 0) - C (v g) := by
    ext i j : 1
    by_cases hij : i = j
    · subst hij; simp [charmatrix_apply_eq, circulant_apply]
    · simp [charmatrix_apply_ne _ _ _ hij, circulant_apply, sub_ne_zero.2 hij]
  rw [charpoly, h, det_circulant]
  refine prod_congr rfl fun ψ _ ↦ ?_
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    AddChar.map_zero_eq_one, map_one, mul_one, Polynomial.algebraMap_apply, ← C_mul, ← map_sum]
  rfl

/-- **Principal minors of a circulant matrix with zero sum**: if `∑ v = 0`, then
`|G| · det (circulant v without row and column i) = ∏_{ψ ≠ 0} ∑_g v g ψ(g)`. -/
theorem card_mul_det_submatrix_compl_circulant {v : G → ℂ} (hv : ∑ g, v g = 0) (i : G) :
    (Fintype.card G : ℂ) *
        ((circulant v).submatrix (Subtype.val : ({i}ᶜ : Finset G) → G) Subtype.val).det =
      ∏ ψ ∈ univ.erase (0 : AddChar G ℂ), ∑ g, v g * ψ g := by
  have hrow : ∀ j, ∑ k, circulant v j k = 0 := fun j ↦ by
    rw [← hv]; exact Fintype.sum_equiv (Equiv.subLeft j) _ _ fun k ↦ by simp [circulant_apply]
  have hcol : ∀ k, ∑ j, circulant v j k = 0 := fun k ↦ by
    rw [← hv]; exact Fintype.sum_equiv (Equiv.subRight k) _ _ fun j ↦ by simp [circulant_apply]
  have h := charpoly_coeff_one_eq_card_mul_det_submatrix_compl hrow hcol i
  rw [charpoly_circulant, ← mul_prod_erase univ _ (mem_univ (0 : AddChar G ℂ))] at h
  simp only [AddChar.zero_apply, mul_one, hv, map_zero, sub_zero] at h
  rw [coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod] at h
  simp only [eval_sub, eval_X, eval_C, zero_sub] at h
  rw [prod_neg, card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq] at h
  have hpow : ((-1 : ℂ) ^ (Fintype.card G - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc (Fintype.card G : ℂ) * _ = (-1) ^ (Fintype.card G - 1) * ((-1) ^ (Fintype.card G - 1) *
        (Fintype.card G : ℂ) * ((circulant v).submatrix (Subtype.val : ({i}ᶜ : Finset G) → G)
          Subtype.val).det) := by rw [← mul_assoc, ← mul_assoc, ← sq, hpow, one_mul]
    _ = _ := by rw [← h, ← mul_assoc, ← sq, hpow, one_mul]

end Matrix
