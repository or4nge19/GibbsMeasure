/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedInverse
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ResolventWoodbury

/-!
# The fine and coarse resolvents

FBM1 §4.2, Proposition 4.2 (`prop:fine-coarse-resolvents`). With the block average `𝒬 = Q_k J*`
(`blockAverage`), its reverse `𝒬♯` (`blockLift`), the mean `P_L` over the `L`-blocks of the
unit lattice and the spin involution `γ₅`, put on the unit spinors

  `𝓑_{k,y} = (b + i γ₅ y)⁻¹ (1 - P_L) + (b + b_L + i γ₅ y)⁻¹ P_L`  (`coarsePenaltyInverse`),

the inverse of `b + b_L P_L + i γ₅ y` (`coarsePenaltyInverse_mul`, `mul_coarsePenaltyInverse`,
`coarsePenalty_eq`). The blocked operators differ by (fine-resolvent-perturbation)

  `F_∞ - F_y = a b² 𝒬♯ 𝓑_{k,y} 𝒬`  (`blockedChamberDirac_sub_eq`),

(at mesh `a`, coefficients `a b` and `a v₁(σ y)`, `a v₂(σ y)`), and the Woodbury identity from
two resolvents (`Matrix.coarse_mul_resolvent_eq_one`) gives Proposition 4.2: the coarse operator
`b + b_L P_L + i γ₅ y - a b² 𝒬 F_∞⁻¹ 𝒬♯` is invertible with inverse
`Γ_{k,y} = 𝓑 + a b² 𝓑 𝒬 F_y⁻¹ 𝒬♯ 𝓑`, and `F_y⁻¹ = F_∞⁻¹ + a b² F_∞⁻¹ 𝒬♯ Γ_{k,y} 𝒬 F_∞⁻¹`
(`coarseResolvent`).

## Main results

* `kronecker_one_mul_blockLift`, `blockAverage_mul_kronecker_one`: `𝒬`, `𝒬♯` commute with `γ₅`.
* `blockLift_mul_penaltyPiece_mul_blockAverage`: the pieces of the unit penalty pull back to
  the pieces of the fine penalty, `𝒬♯ E_σ (1 - P_L) 𝒬 = E_σ (Π₁ - Π_L)`, `𝒬♯ E_σ P_L 𝒬 = E_σ Π_L`.
* `coarseResolvent`: Proposition 4.2, given the two fine inverses.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.2, Proposition 4.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex
open scoped Kronecker

namespace AffineSignedPerm

variable {V B B' s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [DecidableEq B'] [Fintype s] [DecidableEq s]

/-! ### The average commutes with the spin matrices -/

omit [Fintype V] [DecidableEq V] [Fintype B] [Fintype s] in
theorem blockLift_eq_kronecker (β : V → B) (φ : V → Circle) :
    blockLift (s := s) β φ =
      (of fun v e ↦ if β v = e then starRingEnd ℂ (φ v) else 0) ⊗ₖ (1 : Matrix s s ℂ) := by
  ext a b
  rw [blockLift_apply, kroneckerMap_apply, of_apply, one_apply]
  by_cases h1 : β a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]

omit [DecidableEq V] [Fintype B] [Fintype s] in
theorem blockAverage_eq_kronecker (β : V → B) (φ : V → Circle) :
    blockAverage (s := s) β φ =
      (of fun e v ↦ if β v = e then (φ v : ℂ) * ((#{v' | β v' = e} : ℕ) : ℂ)⁻¹ else 0) ⊗ₖ
        (1 : Matrix s s ℂ) := by
  ext a b
  rw [blockAverage_apply, kroneckerMap_apply, of_apply, one_apply]
  by_cases h1 : β b.1 = a.1 <;> by_cases h2 : a.2 = b.2 <;>
    simp [h1, h2, eq_comm (a := b.2)]

theorem kronecker_one_mul_blockLift (β : V → B) (φ : V → Circle) (Γ : Matrix s s ℂ) :
    ((1 : Matrix V V ℂ) ⊗ₖ Γ) * blockLift β φ =
      blockLift β φ * ((1 : Matrix B B ℂ) ⊗ₖ Γ) := by
  rw [blockLift_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

theorem blockAverage_mul_kronecker_one (β : V → B) (φ : V → Circle) (Γ : Matrix s s ℂ) :
    blockAverage β φ * ((1 : Matrix V V ℂ) ⊗ₖ Γ) =
      ((1 : Matrix B B ℂ) ⊗ₖ Γ) * blockAverage β φ := by
  rw [blockAverage_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-! ### Pulling back the penalty pieces -/

/-- **The pieces of the unit penalty pull back to the pieces of the fine penalty**: if `𝒬♯`
intertwines the spin involutions, `𝒬♯ E_σ Y 𝒬 = E_σ 𝒬♯ Y 𝒬` with `Y = 1 - P_L` or `P_L`. -/
theorem blockLift_mul_penaltyPiece_mul_blockAverage {Q : Matrix (B × s) (V × s) ℂ}
    {Q' : Matrix (V × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ} {Sf : Matrix (V × s) (V × s) ℂ} (hS : Sf * Q' = Q' * Su)
    (P : Matrix (B × s) (B × s) ℂ) (x : Bool × Bool) :
    Q' * penaltyPiece Su 1 P x * Q = penaltyPiece Sf (Q' * Q) (Q' * P * Q) x := by
  have hE : Q' * ((1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • Su)) =
      ((1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • Sf)) * Q' := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, hS]
  simp only [penaltyPiece]
  rw [← Matrix.mul_assoc, hE, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  split_ifs
  · rw [Matrix.mul_assoc]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]

/-! ### The coarse penalty and its inverse -/

/-- The eigenvalues `b + i σ y` (`c = false`) and `b + b_L + i σ y` (`c = true`) of the coarse
penalty `b + b_L P_L + i γ₅ y` on the pieces `E_σ (1 - P_L)`, `E_σ P_L`. -/
def coarsePenaltyCoeff (b c y : ℝ) (x : Bool × Bool) : ℂ :=
  (b : ℂ) + (if x.2 then (c : ℂ) else 0) + ((if x.1 then y else -y : ℝ) : ℂ) * I

/-- **FBM1's `𝓑_{k,y}`**: `(b + i γ₅ y)⁻¹ (1 - P_L) + (b + b_L + i γ₅ y)⁻¹ P_L`, through the
pieces `E_σ (1 - P_L)`, `E_σ P_L` (`penaltyPiece S 1 P`). -/
def coarsePenaltyInverse {ι : Type*} [Fintype ι] [DecidableEq ι] (S P : Matrix ι ι ℂ)
    (b c y : ℝ) : Matrix ι ι ℂ :=
  ∑ x, (coarsePenaltyCoeff b c y x)⁻¹ • penaltyPiece S 1 P x

theorem coarsePenaltyCoeff_ne_zero {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (y : ℝ)
    (x : Bool × Bool) : coarsePenaltyCoeff b c y x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [coarsePenaltyCoeff, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_zero, add_zero, zero_re] at this
  split_ifs at this <;> simp at this <;> linarith

section Coarse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S P : Matrix ι ι ℂ}

theorem sum_penaltyPiece_one (P : Matrix ι ι ℂ) (S : Matrix ι ι ℂ) :
    ∑ x, penaltyPiece S 1 P x = 1 := by
  simp only [penaltyPiece, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Matrix.mul_sub, Matrix.mul_one]
  module

/-- **The coarse penalty through its pieces**: `∑ μ_x Q_x = b + b_L P_L + i y γ₅`. -/
theorem sum_coarsePenaltyCoeff_smul (b c y : ℝ) :
    ∑ x, coarsePenaltyCoeff b c y x • penaltyPiece S 1 P x =
      (b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • S := by
  simp only [penaltyPiece, coarsePenaltyCoeff, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul]
  push_cast
  module

/-- **`𝓑_{k,0}`**: at `y = 0` the spin involution drops out,
`𝓑_{k,0} = b⁻¹ (1 - P_L) + (b + b_L)⁻¹ P_L`. -/
theorem coarsePenaltyInverse_zero (S P : Matrix ι ι ℂ) (b c : ℝ) :
    coarsePenaltyInverse S P b c 0 = (b : ℂ)⁻¹ • (1 - P) + ((b + c : ℝ) : ℂ)⁻¹ • P := by
  simp only [coarsePenaltyInverse, coarsePenaltyCoeff, penaltyPiece, Fintype.sum_prod_type,
    Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, neg_zero, ofReal_zero, zero_mul,
    add_zero, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, one_smul]
  push_cast
  module

theorem penaltyPiece_one_spec (hS : S.IsHermitian) (hSS : S * S = 1) (hP : P.IsHermitian)
    (hPP : P * P = P) (hSP : S * P = P * S) :
    ∀ x y, penaltyPiece S 1 P x * penaltyPiece S 1 P y =
      if x = y then penaltyPiece S 1 P x else 0 :=
  (penaltyPiece_spec hS hSS isHermitian_one (Matrix.mul_one 1) hP hPP (Matrix.mul_one P)
    (by rw [Matrix.mul_one, Matrix.one_mul]) hSP).2

/-- **`𝓑_{k,y} (b + b_L P_L + i γ₅ y) = 1`.** -/
theorem coarsePenaltyInverse_mul (hS : S.IsHermitian) (hSS : S * S = 1) (hP : P.IsHermitian)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (y : ℝ) :
    coarsePenaltyInverse S P b c y * ((b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • S) = 1 := by
  rw [← sum_coarsePenaltyCoeff_smul, coarsePenaltyInverse,
    sum_smul_mul_sum_smul (penaltyPiece_one_spec hS hSS hP hPP hSP)]
  simp only [inv_mul_cancel₀ (coarsePenaltyCoeff_ne_zero hb hc y _), one_smul]
  exact sum_penaltyPiece_one P S

/-- **`(b + b_L P_L + i γ₅ y) 𝓑_{k,y} = 1`.** -/
theorem mul_coarsePenaltyInverse (hS : S.IsHermitian) (hSS : S * S = 1) (hP : P.IsHermitian)
    (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (y : ℝ) :
    ((b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • S) * coarsePenaltyInverse S P b c y = 1 := by
  rw [← sum_coarsePenaltyCoeff_smul, coarsePenaltyInverse,
    sum_smul_mul_sum_smul (penaltyPiece_one_spec hS hSS hP hPP hSP)]
  simp only [mul_inv_cancel₀ (coarsePenaltyCoeff_ne_zero hb hc y _), one_smul]
  exact sum_penaltyPiece_one P S

end Coarse

/-! ### The fine resolvent perturbation and Proposition 4.2 -/

theorem ofReal_mul_sub_blockPenaltyCoeffs {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a y : ℝ)
    (x : Bool × Bool) :
    ((a * b : ℝ) : ℂ) - blockPenaltyCoeffs a b c y x =
      ((a * b ^ 2 : ℝ) : ℂ) * (coarsePenaltyCoeff b c y x)⁻¹ := by
  have h1 : ∀ t : ℝ, (b : ℂ) + (t : ℂ) * I ≠ 0 := fun t ↦ ofReal_add_mul_I_ne_zero hb t
  have h2 : ∀ t : ℝ, (b : ℂ) + (c : ℂ) + (t : ℂ) * I ≠ 0 := fun t ↦ by
    have := ofReal_add_mul_I_ne_zero (by linarith : 0 < b + c) t
    push_cast at this
    exact this
  obtain ⟨σ, d⟩ := x
  cases d
  · simp only [blockPenaltyCoeffs, coarsePenaltyCoeff, penaltyLight, Bool.false_eq_true,
      ite_false, add_zero]
    have h := h1 (if σ then y else -y)
    field_simp
    push_cast
    ring
  · simp only [blockPenaltyCoeffs, coarsePenaltyCoeff, penaltySum, ite_true]
    have h := h2 (if σ then y else -y)
    field_simp
    push_cast
    ring

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)

/-- **The blocked chamber operator at a complex connection** `z` (FBM1's `F_y(A)` at complex
`A`): the complex chamber Dirac matrix `chamberDiracC` plus the averaging penalty
`∑_{σ, c} c_{σ c} Q_{σ c}` of the fine means `P₁`, `P_L` (`penaltyPiece`). At a `U(1)` link field
it is `blockedChamberDirac` (`blockedChamberDiracC_coe`). -/
def blockedChamberDiracC
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDiracC p γ w ρ M z + ∑ a, c a • penaltyPiece S P₁ P_L a

theorem blockedChamberDiracC_coe
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (c : Bool × Bool → ℂ) :
    blockedChamberDiracC γ w ρ p M (fun b ↦ (u b : ℂ)) S P₁ P_L c =
      blockedChamberDirac γ w ρ p M u S P₁ P_L c := by
  rw [blockedChamberDiracC, chamberDiracC_coe]
  rfl

/-- **FBM1 (fine-resolvent-perturbation)** at a complex connection:
`F_∞ - F_y = a b² 𝒬♯ 𝓑_{k,y} 𝒬`, for fine means `Π₁ = 𝒬♯ 𝒬`, `Π_L = 𝒬♯ P_L 𝒬` and `𝒬♯`
intertwining the spin involutions. -/
theorem blockedChamberDiracC_sub_eq {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a y : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (P : Matrix (B × s) (B × s) ℂ) :
    blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q) (fun _ ↦ ((a * b : ℝ) : ℂ)) -
        blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b c y) =
      ((a * b ^ 2 : ℝ) : ℂ) • (Q' * coarsePenaltyInverse Su P b c y * Q) := by
  rw [blockedChamberDiracC, blockedChamberDiracC, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, coarsePenaltyInverse, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sub_smul, ofReal_mul_sub_blockPenaltyCoeffs hb hc, Matrix.mul_smul, Matrix.smul_mul,
    blockLift_mul_penaltyPiece_mul_blockAverage hS, smul_smul]

/-- **FBM1 (fine-resolvent-perturbation)**: `F_∞ - F_y = a b² 𝒬♯ 𝓑_{k,y} 𝒬`, for fine means
`Π₁ = 𝒬♯ 𝒬`, `Π_L = 𝒬♯ P_L 𝒬` and `𝒬♯` intertwining the spin involutions. -/
theorem blockedChamberDirac_sub_eq {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a y : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (P : Matrix (B × s) (B × s) ℂ) :
    blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q) (fun _ ↦ ((a * b : ℝ) : ℂ)) -
        blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b c y) =
      ((a * b ^ 2 : ℝ) : ℂ) • (Q' * coarsePenaltyInverse Su P b c y * Q) := by
  rw [← blockedChamberDiracC_coe, ← blockedChamberDiracC_coe]
  exact blockedChamberDiracC_sub_eq γ w ρ p M _ hb hc a y hS P

/-- **FBM1 Proposition 4.2** (`prop:fine-coarse-resolvents`), given the two fine inverses: the
coarse operator `D_{k,y} = b + b_L P_L + i γ₅ y - a b² 𝒬 F_∞⁻¹ 𝒬♯` has the two-sided inverse
`Γ_{k,y} = 𝓑 + a b² 𝓑 𝒬 F_y⁻¹ 𝒬♯ 𝓑`, and `F_y⁻¹ = F_∞⁻¹ + a b² F_∞⁻¹ 𝒬♯ Γ_{k,y} 𝒬 F_∞⁻¹`
(resolved-fine-covariance), with `F_∞`, `F_y` the blocked operators of coefficients `a b` and
`a v₁(σ y)`, `a v₂(σ y)`, at a complex connection `z`. No invertibility of the coarse operator
is assumed. -/
theorem coarseResolventC {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a y : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSu : Su.IsHermitian) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : IsUnit (blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det) :
    let Finf := blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))
    let Fy := blockedChamberDiracC γ w ρ p M z Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)
    let 𝓑 := coarsePenaltyInverse Su P b c y
    let Γ := 𝓑 + 𝓑 * Q * Fy⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') * 𝓑
    let D := ((b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • Su) -
      Q * Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')
    D * Γ = 1 ∧ Γ * D = 1 ∧ Fy⁻¹ = Finf⁻¹ + Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') * Γ * Q * Finf⁻¹
      := by
  intro Finf Fy 𝓑 Γ D
  have hy : Fy = Finf - (((a * b ^ 2 : ℝ) : ℂ) • Q') * 𝓑 * Q := by
    have hsub : Finf - Fy = ((a * b ^ 2 : ℝ) : ℂ) • (Q' * 𝓑 * Q) :=
      blockedChamberDiracC_sub_eq γ w ρ p M z hb hc a y hS P
    rw [Matrix.smul_mul, Matrix.smul_mul, ← hsub]
    abel
  have hA := nonsing_inv_mul Finf hFinf
  have hA' := mul_nonsing_inv Finf hFinf
  have hAy := mul_nonsing_inv Fy hFy
  have hAy' := nonsing_inv_mul Fy hFy
  have hC := coarsePenaltyInverse_mul hSu hSuSu hP hPP hSP hb hc y
  have hC' := mul_coarsePenaltyInverse hSu hSuSu hP hPP hSP hb hc y
  exact ⟨Matrix.coarse_mul_resolvent_eq_one hA hA' hAy hAy' hy hC',
    Matrix.resolvent_mul_coarse_eq_one hA hA' hAy hAy' hy hC,
    Matrix.resolvent_eq_add hA hA' hAy hAy' hy⟩

/-- **FBM1 Proposition 4.2** (`prop:fine-coarse-resolvents`), given the two fine inverses: the
coarse operator `D_{k,y} = b + b_L P_L + i γ₅ y - a b² 𝒬 F_∞⁻¹ 𝒬♯` has the two-sided inverse
`Γ_{k,y} = 𝓑 + a b² 𝓑 𝒬 F_y⁻¹ 𝒬♯ 𝓑`, and `F_y⁻¹ = F_∞⁻¹ + a b² F_∞⁻¹ 𝒬♯ Γ_{k,y} 𝒬 F_∞⁻¹`
(resolved-fine-covariance), with `F_∞`, `F_y` the blocked operators of coefficients `a b` and
`a v₁(σ y)`, `a v₂(σ y)`. No invertibility of the coarse operator is assumed. -/
theorem coarseResolvent {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (a y : ℝ)
    {Q : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {Su : Matrix (B × s) (B × s) ℂ}
    {Sf : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hS : Sf * Q' = Q' * Su) (hSu : Su.IsHermitian) (hSuSu : Su * Su = 1)
    {P : Matrix (B × s) (B × s) ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hSP : Su * P = P * Su)
    (hFinf : IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))).det)
    (hFy : IsUnit (blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)).det) :
    let Finf := blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (fun _ ↦ ((a * b : ℝ) : ℂ))
    let Fy := blockedChamberDirac γ w ρ p M u Sf (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b c y)
    let 𝓑 := coarsePenaltyInverse Su P b c y
    let Γ := 𝓑 + 𝓑 * Q * Fy⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') * 𝓑
    let D := ((b : ℂ) • 1 + (c : ℂ) • P + ((y : ℂ) * I) • Su) -
      Q * Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q')
    D * Γ = 1 ∧ Γ * D = 1 ∧ Fy⁻¹ = Finf⁻¹ + Finf⁻¹ * (((a * b ^ 2 : ℝ) : ℂ) • Q') * Γ * Q * Finf⁻¹
      := by
  have h := coarseResolventC γ w ρ p M (fun b ↦ (u b : ℂ)) hb hc a y hS hSu hSuSu hP hPP hSP
    (by rwa [blockedChamberDiracC_coe]) (by rwa [blockedChamberDiracC_coe])
  rw [blockedChamberDiracC_coe, blockedChamberDiracC_coe] at h
  exact h

end AffineSignedPerm
