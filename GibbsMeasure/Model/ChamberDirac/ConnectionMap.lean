/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.DeterminantSymmetry
public import GibbsMeasure.Model.ChamberDirac.SymmetrizedDeterminant

/-!
# Link fields, phases and coarse block maps of a complex connection

FBM1 §1 and §4.2: at a complex connection `A` the external transports are `e^{i q A}` and the
averaging phases are `φ_A(z, c) = e^{i q (τ_k A)(z, c)}`, `τ_k` the path averages along the nested
block centres, a real linear map of the connection. This file realizes the link fields and phases
as functions of a complex connection and the algebra of the block maps that FBM1's symmetries of
the coarse determinant use.

* `expLinkC`, `expPhaseC`: the link field `z(A) = e^{i q A}` and the phases `ψ_A = e^{i q τ(A)}` of
  a linear phase map `τ`; `z(-A) = z(A)⁻¹`, `z(Ā) = conj(z(A))⁻¹`, and likewise for `ψ` when `τ`
  is real (`τ(Ā) = conj τ(A)`).
* The block maps `𝒬 = Q(ψ)`, `𝒬♯ = Q♯(ψ)` (`blockAverageUnits`, `blockLiftUnits`) as Kronecker
  products, their commutation with the spin matrices, and their transposes and conjugates
  (`transpose_blockLiftUnits_mul_mul_blockAverageUnits`, `map_conj_blockLiftUnits`,
  `map_conj_blockAverageUnits`, `kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits`).

FBM1's coarse determinant `δZ_k(A)` at FBM1's phases `τ_k = nestedPhaseMap`, with
`δZ(-A) = δZ(A)`, `conj δZ(Ā) = δZ(A)` and the signed quotient, is `coarseDetC` of
`Model/ChamberDirac/NestedPhase`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the averages), §4.2, §6.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Link fields and phases of a complex connection -/

section Exp

variable {L V : Type*} (q : ℝ)

/-- **The link field of a complex connection** `A`: `z(A) = e^{i q A}`. -/
def expLinkC (A : L → ℂ) : L → ℂ :=
  fun l ↦ Complex.exp (I * q * A l)

theorem expLinkC_ne_zero (A : L → ℂ) (l : L) : expLinkC q A l ≠ 0 :=
  Complex.exp_ne_zero _

theorem expLinkC_neg (A : L → ℂ) : expLinkC q (-A) = (expLinkC q A)⁻¹ := by
  funext l
  simp only [expLinkC, Pi.neg_apply, Pi.inv_apply, ← Complex.exp_neg]
  ring_nf

/-- The link field of `Ā` is `conj(z(A))⁻¹`. -/
theorem expLinkC_star (A : L → ℂ) :
    expLinkC q (star A) = fun l ↦ (starRingEnd ℂ (expLinkC q A l))⁻¹ := by
  funext l
  simp only [expLinkC, Pi.star_apply, ← Complex.exp_conj, ← Complex.exp_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, RCLike.star_def]
  ring_nf

/-- **The phases of a complex connection** `ψ_A = e^{i q τ(A)}` for a phase map `τ`. -/
def expPhaseC (τ : (L → ℂ) → V → ℂ) (A : L → ℂ) : V → ℂˣ :=
  fun v ↦ Units.mk0 (Complex.exp (I * q * τ A v)) (Complex.exp_ne_zero _)

theorem coe_expPhaseC (τ : (L → ℂ) → V → ℂ) (A : L → ℂ) (v : V) :
    (expPhaseC q τ A v : ℂ) = Complex.exp (I * q * τ A v) :=
  rfl

theorem expPhaseC_neg (τ : (L → ℂ) →ₗ[ℂ] (V → ℂ)) (A : L → ℂ) :
    expPhaseC q τ (-A) = fun v ↦ (expPhaseC q τ A v)⁻¹ := by
  funext v
  ext
  simp only [coe_expPhaseC, map_neg, Pi.neg_apply, Units.val_inv_eq_inv_val, ← Complex.exp_neg]
  ring_nf

/-- For a real phase map, the phases of `Ā` are `conj(ψ_A)⁻¹`. -/
theorem coe_expPhaseC_star (τ : (L → ℂ) → V → ℂ) (hτ : ∀ A, τ (star A) = star (τ A))
    (A : L → ℂ) (v : V) :
    (expPhaseC q τ (star A) v : ℂ) = (starRingEnd ℂ (expPhaseC q τ A v))⁻¹ := by
  simp only [coe_expPhaseC, hτ, Pi.star_apply, ← Complex.exp_conj, ← Complex.exp_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, RCLike.star_def]
  ring_nf

end Exp

/-! ### The block maps at `-A` and `Ā` -/

section Blocks

variable {V B s : Type*} [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq s] [Fintype s]
  (β : V → B)

omit [Fintype V] [Fintype B] [Fintype s] in
theorem blockLiftUnits_eq_kronecker (ψ : V → ℂˣ) :
    blockLiftUnits (s := s) β ψ =
      (of fun v e ↦ if β v = e then (((ψ v)⁻¹ : ℂˣ) : ℂ) else 0) ⊗ₖ (1 : Matrix s s ℂ) := by
  ext a b
  rw [blockLiftUnits_apply, kroneckerMap_apply, of_apply, Matrix.one_apply]
  by_cases h1 : β a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]

omit [Fintype B] [Fintype s] in
theorem blockAverageUnits_eq_kronecker (ψ : V → ℂˣ) :
    blockAverageUnits (s := s) β ψ =
      (of fun e v ↦ if β v = e then (ψ v : ℂ) * ((#{v' | β v' = e} : ℕ) : ℂ)⁻¹ else 0) ⊗ₖ
        (1 : Matrix s s ℂ) := by
  ext a b
  rw [blockAverageUnits_apply, kroneckerMap_apply, of_apply, Matrix.one_apply]
  by_cases h1 : β b.1 = a.1 <;> by_cases h2 : a.2 = b.2 <;>
    simp [h1, h2, eq_comm (a := b.2)]

/-- The reverse of the average with complex phases commutes with the spin matrices. -/
theorem kronecker_one_mul_blockLiftUnits [DecidableEq V] (ψ : V → ℂˣ) (Γ : Matrix s s ℂ) :
    ((1 : Matrix V V ℂ) ⊗ₖ Γ) * blockLiftUnits β ψ =
      blockLiftUnits β ψ * ((1 : Matrix B B ℂ) ⊗ₖ Γ) := by
  rw [blockLiftUnits_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- The average with complex phases commutes with the spin matrices. -/
theorem blockAverageUnits_mul_kronecker_one [DecidableEq V] (ψ : V → ℂˣ) (Γ : Matrix s s ℂ) :
    blockAverageUnits β ψ * ((1 : Matrix V V ℂ) ⊗ₖ Γ) =
      ((1 : Matrix B B ℂ) ⊗ₖ Γ) * blockAverageUnits β ψ := by
  rw [blockAverageUnits_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- **The coarse sandwich of the block maps transposes to that of the inverse phases**: for
blocks of `N` sites and a symmetric coarse matrix `P`, `(Q♯(ψ) P Q(ψ))ᵀ = Q♯(ψ⁻¹) P Q(ψ⁻¹)`. -/
theorem transpose_blockLiftUnits_mul_mul_blockAverageUnits (ψ : V → ℂˣ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {P : Matrix (B × s) (B × s) ℂ} (hP : Pᵀ = P) :
    (blockLiftUnits (s := s) β ψ * P * blockAverageUnits β ψ)ᵀ =
      blockLiftUnits β (fun v ↦ (ψ v)⁻¹) * P * blockAverageUnits β (fun v ↦ (ψ v)⁻¹) := by
  have h1 := transpose_blockAverageUnits_inv (s := s) β ψ hN
  have h2 := transpose_blockAverageUnits_inv (s := s) β (fun v ↦ (ψ v)⁻¹) hN
  simp only [inv_inv] at h2
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hL' : blockLiftUnits (s := s) β ψ =
      (N : ℂ) • (blockAverageUnits (s := s) β (fun v ↦ (ψ v)⁻¹))ᵀ := by
    rw [h1, smul_smul, mul_inv_cancel₀ hN', one_smul]
  have hL : (blockLiftUnits (s := s) β ψ)ᵀ =
      (N : ℂ) • blockAverageUnits β (fun v ↦ (ψ v)⁻¹) := by
    rw [hL', transpose_smul, transpose_transpose]
  rw [transpose_mul, transpose_mul, hP, h2, hL]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel₀ hN', one_smul, Matrix.mul_assoc]

omit [Fintype V] [Fintype B] [Fintype s] in
/-- The conjugate of the reverse of the average is the reverse of the conjugate phases. -/
theorem map_conj_blockLiftUnits {ψ ψ₂ : V → ℂˣ}
    (h : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    (blockLiftUnits (s := s) β ψ).map (starRingEnd ℂ) = blockLiftUnits β ψ₂ := by
  ext a b
  simp only [map_apply, blockLiftUnits_apply, Units.val_inv_eq_inv_val, h]
  split_ifs <;> simp

omit [Fintype B] [Fintype s] in
/-- The conjugate of the average is the average of the conjugate phases. -/
theorem map_conj_blockAverageUnits {ψ ψ₂ : V → ℂˣ}
    (h : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    (blockAverageUnits (s := s) β ψ).map (starRingEnd ℂ) = blockAverageUnits β ψ₂ := by
  ext a b
  simp only [map_apply, blockAverageUnits_apply, h]
  split_ifs <;> simp

end Blocks

/-! ### The coarse determinant at a complex connection -/

section CoarseDet

variable {n : ℕ} {X B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B]
  [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (β : X → B) (Γ : Matrix s s ℂ)
  (P₀ : Matrix (B × s) (B × s) ℂ) (b c a q : ℝ)

omit [AddCommGroup X] in
/-- The commutation of a coarse sandwich with the spin matrices. -/
theorem kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {G : Matrix s s ℂ}
    (hP : ((1 : Matrix B B ℂ) ⊗ₖ G) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ G)) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ G) *
        (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ * P₀ *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ) =
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ * P₀ *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ G) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits,
    Matrix.mul_assoc _ _ P₀, hP, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    ← blockAverageUnits_mul_kronecker_one]
  simp only [Matrix.mul_assoc]

omit [Fintype B] [Fintype s] in
/-- The conjugate of a coarse matrix with conjugation-invariant entries. -/
theorem map_conj_smul_one_add_smul {P : Matrix (B × s) (B × s) ℂ}
    (hPc : P.map (starRingEnd ℂ) = P) (b c : ℝ) :
    ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P).map (starRingEnd ℂ) =
      (b : ℂ) • 1 + (c : ℂ) • P := by
  conv_rhs => rw [← hPc]
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_ofReal]
  split_ifs <;> simp

end CoarseDet

end AffineSignedPerm
