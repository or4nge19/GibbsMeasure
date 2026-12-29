/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.ChamberDirac.Determinant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetries of the block determinant at complex connections

FBM1, proof of Proposition 6.1 (the symmetrized quotient): "The charge-conjugation transpose and
the complex-conjugation identity give `δZ_k(-A) = δZ_k(A) = conj δZ_k(Ā)`. For the latter, the
spin matrix `ϰ = γ₅ 𝖢` conjugates `conj K_k(Ā)` to `K_k(-A)`." Here
`δZ = det (b + b_L P_L - a b² 𝒬 F_∞⁻¹ 𝒬♯)` is the determinant of the coarse operator of the
blocked chamber operator `F` at a complex link field `z` (`blockedChamberDiracC`).

## Main results

* `det_coarse_eq_mul_div_blockedChamberDiracC` (the Schur reduction): `δZ` is
  `det (b + b_L P_L) · det F₀ / det F_∞`, with `F₀` the blocked operator of FBM1's penalty
  coefficients at `y = 0` (`Matrix.det_fromBlocks₁₁`, `Matrix.det_fromBlocks₂₂`, and
  `F_∞ - a b² 𝒬♯ (b + b_L P_L)⁻¹ 𝒬 = F₀`, `blockedChamberDiracC_sub_eq` at `y = 0`).
* `transpose_blockedChamberDiracC` (the transpose): `Fᵀ` is the blocked operator of the inverted
  link field `z⁻¹`, the transposed spin matrices `-γ_μᵀ` and the transposed means
  (`transpose_chamberDiracC`).
* `spinConj_blockedChamberDiracC` (the spin conjugation): conjugating by `1 ⊗ V`, `V V' = 1`, maps
  the spin matrices to `V γ_μ V'` and the involution to `V Γ V'`, the means being invariant when
  they commute with `1 ⊗ V`.
* `map_conj_blockedChamberDiracC` (complex conjugation): `conj F` is the blocked operator of
  `conj z`, `conj γ`, the conjugate means and the conjugate coefficients.
* `blockedChamberDiracC_neg`: reversing the involution `S ↦ -S` reverses the spin label of the
  penalty coefficients (`penaltyPiece_neg`); `det_blockedChamberDiracC_inv_transpose_of_neg` is
  the transpose identity for `V Γᵀ V' = -Γ`, and `det_blockedChamberDiracC_inv_transpose_of_not`
  the identity for `V Γᵀ V' = ±Γ` at coefficients that do not see the spin label.
* `det_coarse_inv_eq` (**charge conjugation**, `δZ(-A) = δZ(A)`): for a charge conjugation
  matrix `𝖢 = V` with `V (-γ_μᵀ) V' = γ_μ` and `V Γᵀ V' = ±Γ` (NLM1's `𝖢 = iγ₂` has `-`,
  `chamberChargeConj_spec`), the coarse determinant of the inverted link field `z⁻¹` with block
  maps whose means are the transposes of those of `z` is that of `z`.
* `conj_det_coarse_eq` (**reality**, `conj δZ(Ā) = δZ(A)`): with moreover `ϰ = W`,
  `W conj(γ_μ) W' = γ_μ`, `W conj(Γ) W' = ±Γ` (`ϰ = γ₅ 𝖢` for Hermitian `γ`, `Γ` with
  `Γ γ_μ Γ = -γ_μ`; NLM1's `ϰ = σ₂ ⊗ σ₂` has `-`), the conjugate of the coarse determinant of
  `conj(z)⁻¹` (the link field of `Ā` when `z = e^{iqA}`) with the conjugate transposed means is
  that of `z`.

The determinants of the fine operators are compared through `det F_∞` and `det F₀`; the
coefficients there (`a b` and FBM1's coefficients at `y = 0`, `conj_blockPenaltyCoeffs_zero`) are
real, which is what the complex conjugation needs. The hypotheses on the spin matrices are the
defining properties of `𝖢` and `ϰ`; on the block data, that the means commute with `1 ⊗ Γ`,
`1 ⊗ 𝖢`, `1 ⊗ ϰ` (block means act on sites only, `kronecker_one_mul_blockMeanUnits`) and that the
data of `-A`, `Ā` have the transposed, conjugate-transposed means
(`transpose_blockMeanUnits`).

The block data enter through their fine means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` and the coarse projection
`P_L`; their identification with FBM1's covariant phases at `-A` and `Ā` is the connection-level
map, not made here. The coarse projection enters the identities of `Model/ChamberDirac/
LocalDeterminant` only through `P_L² = P_L` here (Hermiticity is not used).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, proof of Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Conjugation of the penalty pieces -/

section Pieces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conjugating the penalty pieces** by an invertible `U` (`U U' = 1 = U' U`) conjugates the
involution and the means. -/
theorem penaltyPiece_conj_of_mul_eq_one {U U' : Matrix ι ι ℂ} (hU : U * U' = 1)
    (hU' : U' * U = 1) (S P₁ P_L : Matrix ι ι ℂ) (a : Bool × Bool) :
    penaltyPiece (U * S * U') (U * P₁ * U') (U * P_L * U') a =
      U * penaltyPiece S P₁ P_L a * U' := by
  have h1 : (1 : Matrix ι ι ℂ) = U * 1 * U' := by rw [Matrix.mul_one, hU]
  have hE : (1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • (U * S * U')) =
      U * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * U' := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc U S U']
  have hP : (if a.2 then U * P_L * U' else U * P₁ * U' - U * P_L * U') =
      U * (if a.2 then P_L else P₁ - P_L) * U' := by
    split_ifs
    · rfl
    · rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [penaltyPiece, penaltyPiece, hE, hP]
  calc U * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * U' *
        (U * (if a.2 then P_L else P₁ - P_L) * U') =
      U * ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) * (U' * U) *
        (if a.2 then P_L else P₁ - P_L) * U' := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU', Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- **The transpose of a penalty piece**: for means commuting with the involution, the transpose
is the piece of the transposes. -/
theorem transpose_penaltyPiece {S P₁ P_L : Matrix ι ι ℂ} (h₁ : S * P₁ = P₁ * S)
    (hL : S * P_L = P_L * S) (a : Bool × Bool) :
    (penaltyPiece S P₁ P_L a)ᵀ = penaltyPiece Sᵀ P₁ᵀ P_Lᵀ a := by
  have hY : S * (if a.2 then P_L else P₁ - P_L) = (if a.2 then P_L else P₁ - P_L) * S := by
    split_ifs
    · exact hL
    · rw [Matrix.mul_sub, Matrix.sub_mul, h₁, hL]
  have hE : ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
      (if a.2 then P_L else P₁ - P_L) = (if a.2 then P_L else P₁ - P_L) *
        ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hY]
  rw [penaltyPiece, hE, transpose_mul, penaltyPiece]
  congr 1
  · simp only [transpose_smul, transpose_add, transpose_one]
  · split_ifs
    · rfl
    · rw [transpose_sub]

/-- **The complex conjugate of a penalty piece** is the piece of the conjugates. -/
theorem map_conj_penaltyPiece (S P₁ P_L : Matrix ι ι ℂ) (a : Bool × Bool) :
    (penaltyPiece S P₁ P_L a).map (starRingEnd ℂ) =
      penaltyPiece (S.map (starRingEnd ℂ)) (P₁.map (starRingEnd ℂ)) (P_L.map (starRingEnd ℂ))
        a := by
  rw [penaltyPiece, penaltyPiece, Matrix.map_mul]
  congr 1
  · ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [map_ofNat]
  · split_ifs
    · rfl
    · exact Matrix.map_sub _ (map_sub _) _ _

/-- **Reversing the involution swaps the two spin pieces**: `E_σ(-S) = E_{-σ}(S)`. -/
theorem penaltyPiece_neg (S P₁ P_L : Matrix ι ι ℂ) (a : Bool × Bool) :
    penaltyPiece (-S) P₁ P_L a = penaltyPiece S P₁ P_L (!a.1, a.2) := by
  obtain ⟨a₁, a₂⟩ := a
  cases a₁ <;> simp [penaltyPiece]

/-- **Reversing the involution reverses the spin label of the coefficients**:
`∑_σ c_σ E_σ(-S) = ∑_σ c_{-σ} E_σ(S)`. -/
theorem sum_smul_penaltyPiece_neg (S P₁ P_L : Matrix ι ι ℂ) (c : Bool × Bool → ℂ) :
    ∑ a, c a • penaltyPiece (-S) P₁ P_L a = ∑ a, c (!a.1, a.2) • penaltyPiece S P₁ P_L a := by
  simp only [penaltyPiece_neg, Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_insert
    (show true ∉ ({false} : Finset Bool) by decide), Finset.sum_singleton, Bool.not_true,
    Bool.not_false]
  abel

/-- **FBM1's penalty coefficients at `y = 0` do not see the spin label.** -/
theorem blockPenaltyCoeffs_zero_not (a b c : ℝ) (x : Bool × Bool) :
    blockPenaltyCoeffs a b c 0 (!x.1, x.2) = blockPenaltyCoeffs a b c 0 x := by
  simp [blockPenaltyCoeffs]

/-- **The Kronecker product with a negated factor** is the negated product. -/
theorem _root_.Matrix.kronecker_neg {l m n p α : Type*} [Ring α] (A : Matrix l m α)
    (B : Matrix n p α) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp [kroneckerMap_apply]

end Pieces

/-! ### The blocked operator: transpose, spin conjugation, complex conjugation -/

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (w : Fin (n + 2) → ℝ) (ρ : ℝ) (p : (Fin (n + 1) → ℤ) →+ X)
  (M : ℝ)

/-- **Conjugating the spins of the complex chamber Dirac matrix**: for `V V' = 1`, the
spin-diagonal conjugation `(1 ⊗ V) 𝒟_γ(z) (1 ⊗ V')` is the chamber Dirac matrix with spin
matrices `V γ_μ V'`. -/
theorem hoppingMatrix_id_mul_chamberDiracC_mul (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {V V' : Matrix s s ℂ} (hV : V * V' = 1) :
    hoppingMatrix id (fun _ ↦ V) * chamberDiracC p γ w ρ M z * hoppingMatrix id (fun _ ↦ V') =
      chamberDiracC p (fun μ ↦ V * γ μ * V') w ρ M z := by
  rw [chamberDiracC, chamberDiracC, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [mul_smul_comm, mul_one, smul_mul_assoc, hoppingMatrix_mul_hoppingMatrix]
    simp only [Function.comp_id, hV, hoppingMatrix_id_one]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hoppingMatrix_mul_hoppingMatrix, hoppingMatrix_mul_hoppingMatrix]
    simp only [Function.comp_id, Function.id_comp, id_eq]
    congr 1
    funext x
    simp only [bondHopping, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, Finset.mul_sum,
      Finset.sum_mul, mul_one, hV]

omit [AddCommGroup X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- The constant spin-diagonal matrix `hoppingMatrix id (fun _ ↦ V)` is `1 ⊗ V`. -/
theorem hoppingMatrix_id_const_eq_kronecker (V : Matrix s s ℂ) :
    hoppingMatrix id (fun _ : X × SignedPerm (Fin (n + 1)) ↦ V) =
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V := by
  ext a b
  by_cases h : a.1 = b.1 <;> simp [h, hoppingMatrix_apply, Matrix.one_apply]

/-- **The transpose of the blocked operator** (charge-conjugation transpose): for means
commuting with the involution, `F_γ(z; S, P₁, P_L)ᵀ = F_{-γᵀ}(z⁻¹; Sᵀ, P₁ᵀ, P_Lᵀ)`. -/
theorem transpose_blockedChamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : S * P₁ = P₁ * S) (hL : S * P_L = P_L * S) (c : Bool × Bool → ℂ) :
    (blockedChamberDiracC γ w ρ p M z S P₁ P_L c)ᵀ =
      blockedChamberDiracC (fun μ ↦ -(γ μ)ᵀ) w ρ p M z⁻¹ Sᵀ P₁ᵀ P_Lᵀ c := by
  rw [blockedChamberDiracC, blockedChamberDiracC, transpose_add, transpose_chamberDiracC,
    transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [transpose_smul, transpose_penaltyPiece h₁ hL]

/-- **Spin conjugation of the blocked operator**: for `V V' = 1` and means commuting with
`1 ⊗ V`, `(1 ⊗ V) F_γ(z; 1 ⊗ Γ, P₁, P_L) (1 ⊗ V') = F_{V γ V'}(z; 1 ⊗ V Γ V', P₁, P_L)`. -/
theorem spinConj_blockedChamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : (1 ⊗ₖ V) * P₁ = P₁ * (1 ⊗ₖ V)) (hL : (1 ⊗ₖ V) * P_L = P_L * (1 ⊗ₖ V))
    (c : Bool × Bool → ℂ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      blockedChamberDiracC (fun μ ↦ V * γ μ * V') w ρ p M z (1 ⊗ₖ (V * Γ * V')) P₁ P_L c := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  set U := ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V)
  set U' := ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')
  have hUU : U * U' = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hUU' : U' * U = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have hfix : ∀ {P : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ}, U * P = P * U → U * P * U' = P := fun h ↦ by
    rw [h, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hS : U * (1 ⊗ₖ Γ) * U' = 1 ⊗ₖ (V * Γ * V') := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [blockedChamberDiracC, blockedChamberDiracC, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · have hU1 : U = hoppingMatrix id (fun _ ↦ V) := (hoppingMatrix_id_const_eq_kronecker V).symm
    have hU2 : U' = hoppingMatrix id (fun _ ↦ V') :=
      (hoppingMatrix_id_const_eq_kronecker V').symm
    rw [hU1, hU2]
    exact hoppingMatrix_id_mul_chamberDiracC_mul w ρ p M γ z hV
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← penaltyPiece_conj_of_mul_eq_one hUU hUU', hS,
      hfix h₁, hfix hL]

omit [Fintype X] [Fintype s] in
/-- **Complex conjugation of the complex chamber Dirac matrix** conjugates the spin matrices and
the link field. -/
theorem map_conj_chamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC p γ w ρ M z).map (starRingEnd ℂ) =
      chamberDiracC p (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ M (fun l ↦ starRingEnd ℂ (z l)) := by
  have hb : ∀ x i, starRingEnd ℂ (bondPhaseC p z x i) =
      bondPhaseC p (fun l ↦ starRingEnd ℂ (z l)) x i := fun x i ↦ by
    unfold bondPhaseC
    split_ifs <;> simp
  ext a b
  simp only [map_apply, chamberDiracC_apply, ← hb, bondHopping, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sub, map_sum, Matrix.one_apply,
    apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_ofReal]

/-- **Complex conjugation of the blocked operator**. -/
theorem map_conj_blockedChamberDiracC (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    (blockedChamberDiracC γ w ρ p M z S P₁ P_L c).map (starRingEnd ℂ) =
      blockedChamberDiracC (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p M
        (fun l ↦ starRingEnd ℂ (z l)) (S.map (starRingEnd ℂ)) (P₁.map (starRingEnd ℂ))
        (P_L.map (starRingEnd ℂ)) (fun a ↦ starRingEnd ℂ (c a)) := by
  rw [blockedChamberDiracC, blockedChamberDiracC, Matrix.map_add _ (map_add _),
    map_conj_chamberDiracC]
  congr 1
  rw [← (starRingEnd ℂ).mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RingHom.mapMatrix_apply, ← map_conj_penaltyPiece]
  ext i j
  simp [map_apply]

/-- **Reversing the involution of the blocked operator** reverses the spin label of its penalty
coefficients. -/
theorem blockedChamberDiracC_neg (γ : Fin (n + 1) → Matrix s s ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    blockedChamberDiracC γ w ρ p M z (-S) P₁ P_L c =
      blockedChamberDiracC γ w ρ p M z S P₁ P_L fun x ↦ c (!x.1, x.2) := by
  rw [blockedChamberDiracC, blockedChamberDiracC, sum_smul_penaltyPiece_neg]

end Operator

/-! ### The coarse determinant -/

section Schur

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Two Schur complements of one block matrix**: for invertible `A`, `D`,
`det D · det (A - B D⁻¹ C) = det A · det (D - C A⁻¹ B)`. -/
theorem _root_.Matrix.det_mul_det_sub_mul_inv_mul {A : Matrix m m ℂ} {B : Matrix m n ℂ}
    {C : Matrix n m ℂ} {D : Matrix n n ℂ} (hA : IsUnit A.det) (hD : IsUnit D.det) :
    D.det * (A - B * D⁻¹ * C).det = A.det * (D - C * A⁻¹ * B).det := by
  have iA := A.invertibleOfIsUnitDet hA
  have iD := D.invertibleOfIsUnitDet hD
  rw [← invOf_eq_nonsing_inv, ← invOf_eq_nonsing_inv, ← det_fromBlocks₁₁, ← det_fromBlocks₂₂]

end Schur

section Coarse

variable {n : ℕ} {X B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B]
  [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ)

/-- The coarse penalty `b + b_L P_L` is invertible with inverse `𝓑_{k,0}` for a projection
`P_L`, `b > 0`, `b_L ≥ 0`. -/
theorem mul_coarsePenaltyInverse_zero {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (Su : Matrix (B × s) (B × s) ℂ) :
    ((b : ℂ) • 1 + (c : ℂ) • P) * coarsePenaltyInverse Su P b c 0 = 1 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbc : ((b + c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b + c ≠ 0)
  rw [coarsePenaltyInverse_zero]
  have e1 : (b : ℂ)⁻¹ * b = 1 := inv_mul_cancel₀ hb0
  have e2 : ((b + c : ℝ) : ℂ)⁻¹ * ((b : ℂ) + c) = 1 := by
    rw [← Complex.ofReal_add]
    exact inv_mul_cancel₀ hbc
  have h1 : ((b : ℂ) • 1 + (c : ℂ) • P) * (1 - P) = (b : ℂ) • (1 - P) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hPP, sub_self, smul_zero, add_zero]
  have h2 : ((b : ℂ) • 1 + (c : ℂ) • P) * P = ((b : ℂ) + c) • P := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hPP, add_smul]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h1, h2, smul_smul, smul_smul, e1, e2,
    one_smul, one_smul, sub_add_cancel]

/-- **The Schur reduction of the coarse determinant**: `δZ = det (b + b_L P_L) · det F₀ / det F_∞`,
`F₀` the blocked operator of FBM1's penalty coefficients at `y = 0`. -/
theorem det_coarse_eq_mul_div_blockedChamberDiracC {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) {P : Matrix (B × s) (B × s) ℂ} (hPP : P * P = P)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P).det *
        (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
          (blockPenaltyCoeffs a b c 0)).det /
        (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
          (fun _ ↦ ((a * b : ℝ) : ℂ))).det := by
  set Finf := blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
    (fun _ ↦ ((a * b : ℝ) : ℂ)) with hFinfdef
  set Mc : Matrix (B × s) (B × s) ℂ := (b : ℂ) • 1 + (c : ℂ) • P with hMcdef
  have hMinv := mul_coarsePenaltyInverse_zero hPP hb hc Su (s := s)
  have hMc : IsUnit Mc.det := isUnit_det_of_right_inverse hMinv
  have hMi : Mc⁻¹ = coarsePenaltyInverse Su P b c 0 := inv_eq_right_inv hMinv
  have hF0 : Finf - (((a * b ^ 2 : ℝ) : ℂ) • Q') * Mc⁻¹ * Q =
      blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b c 0) := by
    have h := blockedChamberDiracC_sub_eq γ w ρ p M z hb hc a 0 (Q := Q) hS P
    rw [hMi, Matrix.smul_mul, Matrix.smul_mul, ← h]
    abel
  have hschur := Matrix.det_mul_det_sub_mul_inv_mul (A := Mc) (B := Q)
    (C := ((a * b ^ 2 : ℝ) : ℂ) • Q') (D := Finf) hMc hFinf
  rw [hF0] at hschur
  rw [eq_div_iff hFinf.ne_zero, mul_comm, hschur]

end Coarse

/-! ### Charge conjugation and reality -/

section Symmetry

variable {n : ℕ} {X B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B]
  [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ)

omit [AddCommGroup X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem transpose_one_kronecker (Γ : Matrix s s ℂ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)ᵀ =
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γᵀ := by
  rw [← kroneckerMap_transpose, transpose_one]

omit [AddCommGroup X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem map_conj_one_kronecker (Γ : Matrix s s ℂ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).map
        (starRingEnd ℂ) =
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        Γ.map (starRingEnd ℂ) := by
  ext a b
  simp only [map_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [AddCommGroup X] in
/-- The determinant is invariant under conjugation by `1 ⊗ V`, `V V' = 1`. -/
theorem det_one_kronecker_mul_mul {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * A *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')).det =
      A.det := by
  have h : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V).det * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        V').det = 1 := by
    rw [← det_mul, ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one, det_one]
  rw [det_mul, det_mul]
  linear_combination A.det * h

/-- **Charge conjugation of the blocked operator** (`det F(-A) = det F(A)`): for a charge
conjugation matrix `V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = Γ`) and means commuting with
`1 ⊗ Γ` whose transposes commute with `1 ⊗ V`, the blocked operator of the inverted link field
with the transposed means has the same determinant. -/
theorem det_blockedChamberDiracC_inv_transpose {Γ V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hΓ₁ : (1 ⊗ₖ Γ) * P₁ = P₁ * (1 ⊗ₖ Γ)) (hΓL : (1 ⊗ₖ Γ) * P_L = P_L * (1 ⊗ₖ Γ))
    (hV₁ : (1 ⊗ₖ V) * P₁ᵀ = P₁ᵀ * (1 ⊗ₖ V)) (hVL : (1 ⊗ₖ V) * P_Lᵀ = P_Lᵀ * (1 ⊗ₖ V))
    (c : Bool × Bool → ℂ) :
    (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) P₁ᵀ P_Lᵀ c).det =
      (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c).det := by
  rw [← det_transpose (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c),
    transpose_blockedChamberDiracC w ρ p M γ z hΓ₁ hΓL c, transpose_one_kronecker,
    ← det_one_kronecker_mul_mul hV (blockedChamberDiracC (fun μ ↦ -(γ μ)ᵀ) w ρ p M z⁻¹
      (1 ⊗ₖ Γᵀ) P₁ᵀ P_Lᵀ c), spinConj_blockedChamberDiracC w ρ p M _ _ hV _ hV₁ hVL c, hΓV]
  have hγ' : (fun μ ↦ V * (-(γ μ)ᵀ) * V') = γ := funext hγV
  rw [hγ']

/-- **Charge conjugation of the blocked operator for a charge conjugation that reverses the
involution** (`V Γᵀ V' = -Γ`, NLM1's `𝖢 = iγ₂` with `𝖢 γ₅ᵀ 𝖢⁻¹ = -γ₅`): as in
`det_blockedChamberDiracC_inv_transpose`, with the spin label of the penalty coefficients
reversed. -/
theorem det_blockedChamberDiracC_inv_transpose_of_neg {Γ V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = -Γ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hΓ₁ : (1 ⊗ₖ Γ) * P₁ = P₁ * (1 ⊗ₖ Γ)) (hΓL : (1 ⊗ₖ Γ) * P_L = P_L * (1 ⊗ₖ Γ))
    (hV₁ : (1 ⊗ₖ V) * P₁ᵀ = P₁ᵀ * (1 ⊗ₖ V)) (hVL : (1 ⊗ₖ V) * P_Lᵀ = P_Lᵀ * (1 ⊗ₖ V))
    (c : Bool × Bool → ℂ) :
    (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) P₁ᵀ P_Lᵀ fun x ↦ c (!x.1, x.2)).det =
      (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c).det := by
  rw [← det_transpose (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c),
    transpose_blockedChamberDiracC w ρ p M γ z hΓ₁ hΓL c, transpose_one_kronecker,
    ← det_one_kronecker_mul_mul hV (blockedChamberDiracC (fun μ ↦ -(γ μ)ᵀ) w ρ p M z⁻¹
      (1 ⊗ₖ Γᵀ) P₁ᵀ P_Lᵀ c), spinConj_blockedChamberDiracC w ρ p M _ _ hV _ hV₁ hVL c, hΓV,
    Matrix.kronecker_neg, blockedChamberDiracC_neg]
  have hγ' : (fun μ ↦ V * (-(γ μ)ᵀ) * V') = γ := funext hγV
  rw [hγ']

/-- **Charge conjugation of the blocked operator at spin-blind coefficients**: for a charge
conjugation with `V Γᵀ V' = ±Γ` and coefficients that do not see the spin label (`a b`, and
FBM1's coefficients at `y = 0`), `det F(-A) = det F(A)`. -/
theorem det_blockedChamberDiracC_inv_transpose_of_not {Γ V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hΓ₁ : (1 ⊗ₖ Γ) * P₁ = P₁ * (1 ⊗ₖ Γ)) (hΓL : (1 ⊗ₖ Γ) * P_L = P_L * (1 ⊗ₖ Γ))
    (hV₁ : (1 ⊗ₖ V) * P₁ᵀ = P₁ᵀ * (1 ⊗ₖ V)) (hVL : (1 ⊗ₖ V) * P_Lᵀ = P_Lᵀ * (1 ⊗ₖ V))
    {c : Bool × Bool → ℂ} (hc : ∀ x, c (!x.1, x.2) = c x) :
    (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) P₁ᵀ P_Lᵀ c).det =
      (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c).det := by
  rcases hΓV with hΓV | hΓV
  · exact det_blockedChamberDiracC_inv_transpose γ w ρ p M hV hγV hΓV z hΓ₁ hΓL hV₁ hVL c
  · have h := det_blockedChamberDiracC_inv_transpose_of_neg γ w ρ p M hV hγV hΓV z hΓ₁ hΓL hV₁
      hVL c
    rwa [show (fun x : Bool × Bool ↦ c (!x.1, x.2)) = c from funext hc] at h

/-- **Charge conjugation of the coarse determinant** (FBM1, `δZ(-A) = δZ(A)`): for a charge
conjugation matrix `V` with `V Γᵀ V' = ±Γ` (`det_blockedChamberDiracC_inv_transpose_of_not`; the
coefficients of `F_∞` and `F₀` do not see the spin label), block maps `𝒬₂, 𝒬₂♯` and
a coarse projection `P₂` whose fine means are the transposes of those of `𝒬, 𝒬♯, P`, with
`det (b + b_L P₂) = det (b + b_L P)`, the coarse determinant of the inverted link field `z⁻¹` is
that of `z`. -/
theorem det_coarse_inv_eq {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {Γ V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    {Q Q₂ : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' Q₂' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su P P₂ : Matrix (B × s) (B × s) ℂ}
    (hS : (1 ⊗ₖ Γ) * Q' = Q' * Su) (hS₂ : (1 ⊗ₖ Γ) * Q₂' = Q₂' * Su) (hPP : P * P = P)
    (hPP₂ : P₂ * P₂ = P₂) (h₁ : Q₂' * Q₂ = (Q' * Q)ᵀ) (hL : Q₂' * P₂ * Q₂ = (Q' * P * Q)ᵀ)
    (hΓ₁ : (1 ⊗ₖ Γ) * (Q' * Q) = (Q' * Q) * (1 ⊗ₖ Γ))
    (hΓL : (1 ⊗ₖ Γ) * (Q' * P * Q) = (Q' * P * Q) * (1 ⊗ₖ Γ))
    (hV₁ : (1 ⊗ₖ V) * (Q' * Q)ᵀ = (Q' * Q)ᵀ * (1 ⊗ₖ V))
    (hVL : (1 ⊗ₖ V) * (Q' * P * Q)ᵀ = (Q' * P * Q)ᵀ * (1 ⊗ₖ V))
    (hdet : ((b : ℂ) • 1 + (c : ℂ) • P₂).det = ((b : ℂ) • 1 + (c : ℂ) • P).det)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    ((b : ℂ) • 1 + (c : ℂ) • P₂ - Q₂ * (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) (Q₂' * Q₂)
        (Q₂' * P₂ * Q₂) (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q₂')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q)
        (Q' * P * Q) (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det := by
  have key : ∀ c' : Bool × Bool → ℂ, (∀ x, c' (!x.1, x.2) = c' x) →
      (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂) c').det =
        (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) c').det :=
    fun c' hc' ↦ by
      rw [h₁, hL]
      exact det_blockedChamberDiracC_inv_transpose_of_not γ w ρ p M hV hγV hΓV z hΓ₁ hΓL hV₁
        hVL hc'
  have hFinf₂ : IsUnit (blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det := by
    rw [key (fun _ ↦ ((a * b : ℝ) : ℂ)) fun _ ↦ rfl]
    exact hFinf
  rw [det_coarse_eq_mul_div_blockedChamberDiracC γ w ρ p M hb hc a z⁻¹ hS₂ hPP₂ hFinf₂,
    det_coarse_eq_mul_div_blockedChamberDiracC γ w ρ p M hb hc a z hS hPP hFinf, hdet,
    key (fun _ ↦ ((a * b : ℝ) : ℂ)) fun _ ↦ rfl,
    key (blockPenaltyCoeffs a b c 0) (blockPenaltyCoeffs_zero_not a b c)]

/-- FBM1's penalty coefficients at `y = 0` are real. -/
theorem conj_blockPenaltyCoeffs_zero (a b c : ℝ) (x : Bool × Bool) :
    starRingEnd ℂ (blockPenaltyCoeffs a b c 0 x) = blockPenaltyCoeffs a b c 0 x := by
  simp only [blockPenaltyCoeffs, penaltyLight, penaltySum, neg_zero, ite_self,
    Complex.ofReal_zero, zero_mul, add_zero, mul_zero, zero_div]
  split_ifs <;> simp [map_div₀]

/-- **Reality of the coarse determinant** (FBM1, `conj δZ(Ā) = δZ(A)`): with a charge
conjugation matrix `V` as in `det_coarse_inv_eq` and a matrix `ϰ = W` (`W W' = 1`,
`W conj(γ_μ) W' = γ_μ`, `W conj(Γ) W' = ±Γ`; FBM1's `ϰ = γ₅ 𝖢`) whose spin action commutes with
the transposed means, block maps `𝒬₃, 𝒬₃♯` and a coarse projection `P₃` whose fine means are the
conjugate transposes of those of `𝒬, 𝒬♯, P`, with `det (b + b_L P₃) = conj det (b + b_L P)`, the
conjugate of the coarse determinant at the link field `conj(z)⁻¹` (the field of `Ā`) is the
coarse determinant at `z`. -/
theorem conj_det_coarse_eq {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {Γ V V' W W' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ ∨ W * Γ.map (starRingEnd ℂ) * W' = -Γ)
    {Q Q₃ : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' Q₃' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su P P₃ : Matrix (B × s) (B × s) ℂ}
    (hS : (1 ⊗ₖ Γ) * Q' = Q' * Su) (hS₃ : (1 ⊗ₖ Γ) * Q₃' = Q₃' * Su) (hPP : P * P = P)
    (hPP₃ : P₃ * P₃ = P₃) (h₁ : Q₃' * Q₃ = ((Q' * Q)ᵀ).map (starRingEnd ℂ))
    (hL : Q₃' * P₃ * Q₃ = ((Q' * P * Q)ᵀ).map (starRingEnd ℂ))
    (hΓ₁ : (1 ⊗ₖ Γ) * (Q' * Q) = (Q' * Q) * (1 ⊗ₖ Γ))
    (hΓL : (1 ⊗ₖ Γ) * (Q' * P * Q) = (Q' * P * Q) * (1 ⊗ₖ Γ))
    (hV₁ : (1 ⊗ₖ V) * (Q' * Q)ᵀ = (Q' * Q)ᵀ * (1 ⊗ₖ V))
    (hVL : (1 ⊗ₖ V) * (Q' * P * Q)ᵀ = (Q' * P * Q)ᵀ * (1 ⊗ₖ V))
    (hW₁ : (1 ⊗ₖ W) * (Q' * Q)ᵀ = (Q' * Q)ᵀ * (1 ⊗ₖ W))
    (hWL : (1 ⊗ₖ W) * (Q' * P * Q)ᵀ = (Q' * P * Q)ᵀ * (1 ⊗ₖ W))
    (hdet : ((b : ℂ) • 1 + (c : ℂ) • P₃).det =
      starRingEnd ℂ ((b : ℂ) • 1 + (c : ℂ) • P).det)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    starRingEnd ℂ ((b : ℂ) • 1 + (c : ℂ) • P₃ - Q₃ * (blockedChamberDiracC γ w ρ p M
        (fun l ↦ (starRingEnd ℂ (z l))⁻¹) (1 ⊗ₖ Γ) (Q₃' * Q₃) (Q₃' * P₃ * Q₃)
          (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q₃')).det =
      ((b : ℂ) • 1 + (c : ℂ) • P - Q * (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q)
        (Q' * P * Q) (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')).det := by
  have hmm : ∀ A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
      (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := fun A ↦ by
    ext i j
    simp
  have hz : (fun l ↦ starRingEnd ℂ ((starRingEnd ℂ (z l))⁻¹)) = z⁻¹ := by
    funext l
    simp
  have key : ∀ c' : Bool × Bool → ℂ, (fun x ↦ starRingEnd ℂ (c' x)) = c' →
      (∀ x, c' (!x.1, x.2) = c' x) →
      starRingEnd ℂ (blockedChamberDiracC γ w ρ p M (fun l ↦ (starRingEnd ℂ (z l))⁻¹)
        (1 ⊗ₖ Γ) (Q₃' * Q₃) (Q₃' * P₃ * Q₃) c').det =
        (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) c').det := by
    intro c' hc' hn
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_conj_blockedChamberDiracC, hz,
      map_conj_one_kronecker, h₁, hL, hmm, hmm, hc',
      ← det_one_kronecker_mul_mul hW (blockedChamberDiracC (fun μ ↦ (γ μ).map (starRingEnd ℂ))
        w ρ p M z⁻¹ (1 ⊗ₖ Γ.map (starRingEnd ℂ)) (Q' * Q)ᵀ (Q' * P * Q)ᵀ c'),
      spinConj_blockedChamberDiracC w ρ p M _ _ hW _ hW₁ hWL c']
    have hγ' : (fun μ ↦ W * (γ μ).map (starRingEnd ℂ) * W') = γ := funext hγW
    have hΓ' : blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ (W * Γ.map (starRingEnd ℂ) * W'))
        (Q' * Q)ᵀ (Q' * P * Q)ᵀ c' =
        blockedChamberDiracC γ w ρ p M z⁻¹ (1 ⊗ₖ Γ) (Q' * Q)ᵀ (Q' * P * Q)ᵀ c' := by
      rcases hΓW with hΓW | hΓW
      · rw [hΓW]
      · rw [hΓW, Matrix.kronecker_neg, blockedChamberDiracC_neg,
          show (fun x : Bool × Bool ↦ c' (!x.1, x.2)) = c' from funext hn]
    rw [hγ', hΓ']
    exact det_blockedChamberDiracC_inv_transpose_of_not γ w ρ p M hV hγV hΓV z hΓ₁ hΓL hV₁ hVL
      hn
  have hcab : (fun _ : Bool × Bool ↦ starRingEnd ℂ ((a * b : ℝ) : ℂ)) =
      fun _ ↦ ((a * b : ℝ) : ℂ) := by
    funext _
    exact Complex.conj_ofReal _
  have hc0 : (fun x ↦ starRingEnd ℂ (blockPenaltyCoeffs a b c 0 x)) =
      blockPenaltyCoeffs a b c 0 := funext (conj_blockPenaltyCoeffs_zero a b c)
  have hFinf₃ : IsUnit (blockedChamberDiracC γ w ρ p M (fun l ↦ (starRingEnd ℂ (z l))⁻¹)
      (1 ⊗ₖ Γ) (Q₃' * Q₃) (Q₃' * P₃ * Q₃) (fun _ ↦ ((a * b : ℝ) : ℂ))).det := by
    have h := key _ hcab fun _ ↦ rfl
    rw [isUnit_iff_ne_zero, ← (starRingEnd ℂ).injective.ne_iff, map_zero, h]
    exact hFinf.ne_zero
  rw [det_coarse_eq_mul_div_blockedChamberDiracC γ w ρ p M hb hc a _ hS₃ hPP₃ hFinf₃,
    det_coarse_eq_mul_div_blockedChamberDiracC γ w ρ p M hb hc a z hS hPP hFinf, map_div₀,
    map_mul, hdet, Complex.conj_conj, key _ hcab fun _ ↦ rfl,
    key _ hc0 (blockPenaltyCoeffs_zero_not a b c)]

end Symmetry

end AffineSignedPerm
