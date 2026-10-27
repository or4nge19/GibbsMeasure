/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.DeterminantSymmetry
public import GibbsMeasure.Model.ChamberDirac.SymmetrizedDeterminant

/-!
# The block determinant as a function of the complex connection

FBM1 §1 and §4.2: at a complex connection `A` the external transports are `e^{i q A}` and the
averaging phases are `φ_A(z, c) = e^{i q (τ_k A)(z, c)}`, `τ_k` the path averages along the nested
block centres, a real linear map of the connection. This file realizes the block data as functions
of a complex connection and proves FBM1's symmetries of the coarse determinant there.

* `expLinkC`, `expPhaseC`: the link field `z(A) = e^{i q A}` and the phases `ψ_A = e^{i q τ(A)}` of
  a linear phase map `τ`; `z(-A) = z(A)⁻¹`, `z(Ā) = conj(z(A))⁻¹`, and likewise for `ψ` when `τ`
  is real (`τ(Ā) = conj τ(A)`).
* `coarseDetC`: FBM1's `δZ_k(A) = det (b + b_L P_L - a b² 𝒬(A) F_∞(A)⁻¹ 𝒬♯(A))` with
  `𝒬(A) = Q(ψ_A)`, `𝒬♯(A) = Q♯(ψ_A)` the block average and its reverse
  (`blockAverageUnits`, `blockLiftUnits`) and a fixed coarse projection `P₀`. FBM1's coarse mean
  `P_L(A) = D(A)⁻¹ P_L(0) D(A)` is a diagonal conjugate of the mean with trivial phases; the
  conjugation absorbs `D(A)` into the phases of `𝒬`, so the coarse phases are carried by `τ`.
* `coarseDetC_neg` (`δZ(-A) = δZ(A)`) and `conj_coarseDetC_star` (`conj δZ(Ā) = δZ(A)`), from
  `det_coarse_inv_eq` and `conj_det_coarse_eq`: the means of the block maps at `-A` and `Ā` are
  the transposes and conjugate transposes of those at `A` (`transpose_blockMeanUnits`,
  `transpose_blockLiftUnits_mul_mul_blockAverageUnits`).
* `coarseDetC_div_eq_exp` (**FBM1 (local-determinant-quotient), the signed quotient, on the chamber
  operator**): for local terms `Ẽ(X, ·)` with `δZ(A) = det (b + b_L P₀) exp (∑_X Ẽ(X, A))` on a
  star-shaped set closed under `A ↦ -A`, `A ↦ Ā` and continuous along the rays `t ↦ Ẽ(X, t A)`,
  `δZ(A) / δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))`.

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
  rw [blockLiftUnits_apply, kroneckerMap_apply, of_apply, one_apply]
  by_cases h1 : β a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]

omit [Fintype B] [Fintype s] in
theorem blockAverageUnits_eq_kronecker (ψ : V → ℂˣ) :
    blockAverageUnits (s := s) β ψ =
      (of fun e v ↦ if β v = e then (ψ v : ℂ) * ((#{v' | β v' = e} : ℕ) : ℂ)⁻¹ else 0) ⊗ₖ
        (1 : Matrix s s ℂ) := by
  ext a b
  rw [blockAverageUnits_apply, kroneckerMap_apply, of_apply, one_apply]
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

/-- **FBM1's `δZ_k(A)`** at a complex connection `A`: the determinant of the coarse operator
`b + b_L P₀ - a b² 𝒬(A) F_∞(A)⁻¹ 𝒬♯(A)`, `F_∞(A)` the blocked operator of the link field
`e^{i q A}` with the means of the block maps `𝒬(A) = Q(ψ_A)`, `𝒬♯(A) = Q♯(ψ_A)`,
`ψ_A = e^{i q τ(A)}`. -/
def coarseDetC (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → X × SignedPerm (Fin (n + 1)) → ℂ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) : ℂ :=
  ((b : ℂ) • 1 + (c : ℂ) • P₀ -
    blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) *
      (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
        (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
        (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) * P₀ *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
        (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ *
      (((a * b ^ 2 : ℝ) : ℂ) •
        blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))).det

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

/-- **FBM1 `δZ(-A) = δZ(A)`** for the coarse determinant at a complex connection: with a charge
conjugation matrix `V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = Γ`), a linear phase map
`τ`, blocks of `N` sites and a symmetric projection `P₀` commuting with the coarse spin matrices
`1 ⊗ Γ`, `1 ⊗ V`. -/
theorem coarseDetC_neg (hb : 0 < b) (hc : 0 ≤ c)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ)
    (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ] (X × SignedPerm (Fin (n + 1)) → ℂ))
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    coarseDetC γ w ρ p M β Γ P₀ b c a q τ (-A) = coarseDetC γ w ρ p M β Γ P₀ b c a q τ A := by
  set ψ := expPhaseC q τ A with hψ
  have hψn : expPhaseC q τ (-A) = fun v ↦ (ψ v)⁻¹ := expPhaseC_neg q τ A
  unfold coarseDetC
  rw [expLinkC_neg, hψn]
  refine det_coarse_inv_eq γ w ρ p M hb hc a (expLinkC q A) hV hγV hΓV
    (kronecker_one_mul_blockLiftUnits _ _ Γ) (kronecker_one_mul_blockLiftUnits _ _ Γ) hPP hPP ?_
    ?_ ?_ ?_ ?_ ?_ rfl hF
  · rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits,
      transpose_blockMeanUnits]
  · exact (transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt).symm
  · rw [blockLiftUnits_mul_blockAverageUnits]
    exact kronecker_one_mul_blockMeanUnits _ ψ Γ
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) ψ hPΓ
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ V
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPV

omit [Fintype B] [Fintype s] in
/-- The conjugate of a coarse matrix with conjugation-invariant entries. -/
theorem map_conj_smul_one_add_smul {P : Matrix (B × s) (B × s) ℂ}
    (hPc : P.map (starRingEnd ℂ) = P) (b c : ℝ) :
    ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P).map (starRingEnd ℂ) =
      (b : ℂ) • 1 + (c : ℂ) • P := by
  conv_rhs => rw [← hPc]
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_ofReal]
  split_ifs <;> simp

/-- **FBM1 `conj δZ(Ā) = δZ(A)`** for the coarse determinant at a complex connection: with the
charge conjugation `V` of `coarseDetC_neg` and FBM1's `ϰ = W` (`W W' = 1`,
`W conj(γ_μ) W' = γ_μ`, `W conj(Γ) W' = Γ`), a real linear phase map `τ`, and a real symmetric
projection `P₀` commuting with the coarse spin matrices `1 ⊗ Γ`, `1 ⊗ V`, `1 ⊗ W`. -/
theorem conj_coarseDetC_star (hb : 0 < b) (hc : 0 ≤ c)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ)
    (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → X × SignedPerm (Fin (n + 1)) → ℂ)
    (hτ : ∀ A, τ (star A) = star (τ A))
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀) (hPc : P₀.map (starRingEnd ℂ) = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (hPW : ((1 : Matrix B B ℂ) ⊗ₖ W) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ W))
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hF : IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det) :
    starRingEnd ℂ (coarseDetC γ w ρ p M β Γ P₀ b c a q τ (star A)) =
      coarseDetC γ w ρ p M β Γ P₀ b c a q τ A := by
  set ψ := expPhaseC q τ A with hψ
  set ψ₃ := expPhaseC q τ (star A) with hψ₃
  have h₃ : ∀ v, (ψ₃ v : ℂ) = starRingEnd ℂ (((ψ v)⁻¹ : ℂˣ) : ℂ) := fun v ↦ by
    rw [hψ₃, coe_expPhaseC_star q τ hτ A v, Units.val_inv_eq_inv_val, map_inv₀]
  have hQ' := map_conj_blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) h₃
  have hQ := map_conj_blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    h₃
  unfold coarseDetC
  rw [expLinkC_star]
  refine conj_det_coarse_eq γ w ρ p M hb hc a (expLinkC q A) hV hγV hΓV hW hγW hΓW
    (kronecker_one_mul_blockLiftUnits _ _ Γ) (kronecker_one_mul_blockLiftUnits _ _ Γ) hPP hPP ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF
  · have h1 : (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) ψ)ᵀ =
        blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ v)⁻¹) *
          blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ (ψ v)⁻¹) := by
      rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits,
        transpose_blockMeanUnits]
    rw [h1, Matrix.map_mul, hQ', hQ]
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt, Matrix.map_mul,
      Matrix.map_mul, hQ', hQ, hPc]
  · rw [blockLiftUnits_mul_blockAverageUnits]
    exact kronecker_one_mul_blockMeanUnits _ ψ Γ
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) ψ hPΓ
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ V
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPV
  · rw [blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits]
    exact kronecker_one_mul_blockMeanUnits _ _ W
  · rw [transpose_blockLiftUnits_mul_mul_blockAverageUnits _ ψ hN0 hN hPt]
    exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β) (P₀ := P₀) _ hPW
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_conj_smul_one_add_smul hPc]

/-- **FBM1 (local-determinant-quotient), the signed quotient, on the chamber operator**: for
the coarse determinant `δZ(A)` at complex connections (`coarseDetC`) with the hypotheses of
`coarseDetC_neg` and `conj_coarseDetC_star` on a star-shaped set `S` closed under `A ↦ -A`,
`A ↦ Ā` where the fine operators `F_∞(A)` are invertible, and local terms `Ẽ(X, ·)` with
`δZ(A) = det (b + b_L P₀) exp (∑_X Ẽ(X, A))` on `S`, continuous along the rays `t ↦ Ẽ(X, t A)`:
`δZ(A) / δZ(0) = exp (∑_X (E^d(X, A) - E^d(X, 0)))`, `E^d` the symmetrized terms. -/
theorem coarseDetC_div_eq_exp (hb : 0 < b) (hc : 0 ≤ c)
    {V V' W W' : Matrix s s ℂ} (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ) (hW : W * W' = 1)
    (hγW : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓW : W * Γ.map (starRingEnd ℂ) * W' = Γ)
    (τ : (CubicalCell X (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ] (X × SignedPerm (Fin (n + 1)) → ℂ))
    (hτ : ∀ A, τ (star A) = star (τ A))
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N)
    (hPP : P₀ * P₀ = P₀) (hPt : P₀ᵀ = P₀) (hPc : P₀.map (starRingEnd ℂ) = P₀)
    (hPΓ : ((1 : Matrix B B ℂ) ⊗ₖ Γ) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ Γ))
    (hPV : ((1 : Matrix B B ℂ) ⊗ₖ V) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ V))
    (hPW : ((1 : Matrix B B ℂ) ⊗ₖ W) * P₀ = P₀ * ((1 : Matrix B B ℂ) ⊗ₖ W))
    {S : Set (CubicalCell X (Fin (n + 1)) 1 → ℂ)}
    (hSseg : ∀ A ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • A ∈ S) (hSneg : ∀ A ∈ S, -A ∈ S)
    (hSstar : ∀ A ∈ S, star A ∈ S)
    (hF : ∀ A ∈ S, IsUnit (blockedChamberDiracC γ w ρ p M (expLinkC q A) (1 ⊗ₖ Γ)
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A) * P₀ *
        blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (expPhaseC q τ A))
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    {ι : Type*} (Zs : Finset ι) {e : ι → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ}
    (he : ∀ X ∈ Zs, ∀ A ∈ S, ContinuousOn (fun t : ℝ ↦ e X (t • A)) (Set.Icc 0 1))
    (hδZ : ∀ A ∈ S, coarseDetC γ w ρ p M β Γ P₀ b c a q τ A =
      ((b : ℂ) • 1 + (c : ℂ) • P₀).det * Complex.exp (∑ X ∈ Zs, e X A))
    {A : CubicalCell X (Fin (n + 1)) 1 → ℂ} (hA : A ∈ S) :
    coarseDetC γ w ρ p M β Γ P₀ b c a q τ A / coarseDetC γ w ρ p M β Γ P₀ b c a q τ 0 =
      Complex.exp (∑ X ∈ Zs, (symmetrizedTerm (e X) A - symmetrizedTerm (e X) 0)) := by
  have hc₀ : ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P₀).det ≠ 0 :=
    (isUnit_det_of_right_inverse (mul_coarsePenaltyInverse_zero hPP hb hc 1)).ne_zero
  have hc₀r : starRingEnd ℂ ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) + (c : ℂ) • P₀).det =
      ((b : ℂ) • 1 + (c : ℂ) • P₀).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_conj_smul_one_add_smul hPc]
  exact div_eq_exp_sum_symmetrizedTerm_sub_of_segment hSseg hSneg hSstar Zs he hc₀ hc₀r hδZ
    (fun A hA ↦ coarseDetC_neg γ w ρ p M β Γ P₀ b c a q hb hc hV hγV hΓV τ hN0 hN hPP hPt hPΓ hPV A
      (hF A hA))
    (fun A hA ↦ conj_coarseDetC_star γ w ρ p M β Γ P₀ b c a q hb hc hV hγV hΓV hW hγW hΓW τ hτ
      hN0 hN hPP hPt hPc hPΓ hPV hPW A (hF A hA)) hA

end CoarseDet

end AffineSignedPerm
