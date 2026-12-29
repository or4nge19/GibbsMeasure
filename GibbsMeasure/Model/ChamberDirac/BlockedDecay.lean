/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-!
# The blocked chamber operator at zero field: the weighted `L²` bound

FBM1 Proposition 3.1 (`prop:zero-blocked-inverse`), (weighted-block-inverse): conjugation by an
exponential weight `e^ψ` of the photon sites changes the blocked operator only along the
external hops and inside the blocks, so that for slowly varying `ψ` the `L²` bound
`‖f‖ ≤ K ‖F f‖` survives with the constant `2K`:

  `‖e^ψ F⁻¹ f‖ ≤ 2 K ‖e^ψ f‖`,

if `K η ≤ 1/2`, `η = (e^δ - 1) (|w_{n+1}|/2) (|ρ| + 1) + 8 b (e^{δ_E} - 1)`, `δ` the largest
change of `ψ` along a photon link and `δ_E` within a block (unit or `L`-block).

## Main results

* `sqrt_sum_norm_mulVec_sq_le`, `sqrt_sum_norm_sq_le_two_mul_of_l2_opNorm_le`: the vector
  form of the `L²` operator norm, and stability of a lower bound under a perturbation of norm
  `η ≤ 1/(2K)`.
* `l2_opNorm_le_of_norm_apply_le_mul`: entrywise domination by a matrix with row and column sums
  at most one (Schur test).
* `l2_opNorm_exp_conj_chamberDirac_sub_le`, `l2_opNorm_exp_conj_blockMean_sub_le`: the
  conjugation errors of the chamber Dirac matrix and of the block means.
* `exists_weighted_blockedChamberDirac_inv_le`: the weighted bound.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, proof of Proposition 3.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `L²` operator norm bounds `A v` in the Euclidean norm of the coordinates. -/
theorem sqrt_sum_norm_mulVec_sq_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    √(∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ ‖A‖ * √(∑ i, ‖v i‖ ^ 2) := by
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 v)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa using h

/-- **Stability of a lower bound**: if `‖u‖ ≤ K ‖F u‖` for every `u` and `‖E‖ ≤ η` with
`K η ≤ 1/2`, then `‖u‖ ≤ 2 K ‖(F + E) u‖`. -/
theorem sqrt_sum_norm_sq_le_two_mul_of_l2_opNorm_le {F E : Matrix ι ι ℂ} {K η : ℝ}
    (hK : 0 ≤ K) (hF : ∀ u, √(∑ i, ‖u i‖ ^ 2) ≤ K * √(∑ i, ‖(F *ᵥ u) i‖ ^ 2))
    (hE : ‖E‖ ≤ η) (hKη : K * η ≤ 1 / 2) (u : ι → ℂ) :
    √(∑ i, ‖u i‖ ^ 2) ≤ 2 * K * √(∑ i, ‖((F + E) *ᵥ u) i‖ ^ 2) := by
  have hsplit : F *ᵥ u = (F + E) *ᵥ u + -(E *ᵥ u) := by
    rw [add_mulVec]
    abel
  have ht := sqrt_re_star_dotProduct_add_le ((F + E) *ᵥ u) (-(E *ᵥ u))
  rw [← hsplit] at ht
  simp only [re_star_dotProduct_self, Pi.neg_apply, norm_neg] at ht
  have hEu := (sqrt_sum_norm_mulVec_sq_le E u).trans
    (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _))
  have h0 := Real.sqrt_nonneg (∑ i, ‖u i‖ ^ 2)
  have h1 := hF u
  nlinarith [mul_le_mul_of_nonneg_left ht hK, mul_le_mul_of_nonneg_left hEu hK]

/-- **Entrywise domination** (Schur test): if `‖E x y‖ ≤ c ‖P x y‖` and the rows and columns of
`P` have `ℓ¹` norms at most one, then `‖E‖ ≤ c`. -/
theorem l2_opNorm_le_of_norm_apply_le_mul {E P : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hEP : ∀ x y, ‖E x y‖ ≤ c * ‖P x y‖) (hrow : ∀ x, ∑ y, ‖P x y‖ ≤ 1)
    (hcol : ∀ y, ∑ x, ‖P x y‖ ≤ 1) : ‖E‖ ≤ c := by
  have h := l2_opNorm_le_sqrt_mul_of_row_col_sum_le hc hc
    (fun x ↦ (Finset.sum_le_sum fun y _ ↦ hEP x y).trans (by
      rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hc (hrow x)))
    (fun y ↦ (Finset.sum_le_sum fun x _ ↦ hEP x y).trans (by
      rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hc (hcol y)))
  rwa [Real.sqrt_mul_self hc] at h

/-- The entries of the conjugate by `e^a`: `(e^a T e^{-a})(x, y) = e^{a x - a y} T(x, y)`. -/
theorem exp_conj_apply (T : Matrix ι ι ℂ) (a : ι → ℝ) (x y : ι) :
    (diagonal (fun z ↦ (Real.exp (a z) : ℂ)) * T * diagonal (fun z ↦ (Real.exp (-a z) : ℂ)))
      x y = (Real.exp (a x - a y) : ℂ) * T x y := by
  rw [mul_diagonal, diagonal_mul, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
  ring

/-- The norm of a Hermitian idempotent is at most one. -/
theorem l2_opNorm_le_one_of_isHermitian_of_mul_self {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hP.eq, hPP] at h
  nlinarith [norm_nonneg P]

end Matrix

namespace AffineSignedPerm

theorem norm_cexp_sub_one_le {t δ : ℝ} (h : |t| ≤ δ) :
    ‖(Real.exp t : ℂ) - 1‖ ≤ Real.exp δ - 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (Real.abs_exp_sub_one_le_exp_abs_sub_one t).trans (by
    linarith [Real.exp_le_exp.2 h])

section BlockMean

variable {V B s : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype s] [DecidableEq s]

omit [DecidableEq V] in
theorem sum_norm_blockMean_apply (β : V → B) (φ : V → Circle) (a : V × s) :
    ∑ b, ‖blockMean (s := s) β φ a b‖ = 1 := by
  have h : ∀ b, ‖blockMean (s := s) β φ a b‖ =
      if β b.1 = β a.1 ∧ b.2 = a.2 then ((#{v | β v = β a.1} : ℕ) : ℝ)⁻¹ else 0 := fun b ↦ by
    rw [blockMean_apply]
    by_cases hb : β a.1 = β b.1 ∧ a.2 = b.2
    · rw [ite_eq_left hb, ite_eq_left ⟨hb.1.symm, hb.2.symm⟩, norm_mul, norm_mul,
        Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, norm_inv, Complex.norm_natCast,
        one_mul, one_mul]
    · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero]
  rw [Finset.sum_congr rfl fun b _ ↦ h b, ← Finset.sum_filter, Finset.sum_const,
    card_filter_fst, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2
      (card_filter_pos β a.1).ne')]

omit [DecidableEq V] in
theorem sum_norm_blockMean_apply_left (β : V → B) (φ : V → Circle) (b : V × s) :
    ∑ a, ‖blockMean (s := s) β φ a b‖ = 1 := by
  have h : ∀ a, ‖blockMean (s := s) β φ a b‖ = ‖blockMean (s := s) β φ b a‖ := fun a ↦ by
    rw [← (isHermitian_blockMean β φ).apply b a, norm_star]
  rw [Finset.sum_congr rfl fun a _ ↦ h a, sum_norm_blockMean_apply]

/-- **Conjugating a block mean by a weight that varies by at most `δ` on the blocks** changes it
by at most `e^δ - 1` in norm. -/
theorem l2_opNorm_exp_conj_blockMean_sub_le (β : V → B) (φ : V → Circle) (a : V → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ v v', β v = β v' → |a v - a v'| ≤ δ) :
    ‖diagonal (fun z : V × s ↦ (Real.exp (a z.1) : ℂ)) * blockMean β φ *
        diagonal (fun z : V × s ↦ (Real.exp (-a z.1) : ℂ)) - blockMean β φ‖ ≤
      Real.exp δ - 1 := by
  refine l2_opNorm_le_of_norm_apply_le_mul (P := blockMean β φ)
    (by linarith [Real.add_one_le_exp δ]) (fun x y ↦ ?_)
    (fun x ↦ (sum_norm_blockMean_apply β φ x).le)
    (fun y ↦ (sum_norm_blockMean_apply_left β φ y).le)
  rw [Matrix.sub_apply, exp_conj_apply (blockMean β φ) (fun z : V × s ↦ a z.1), ← sub_one_mul,
    norm_mul]
  by_cases h : β x.1 = β y.1 ∧ x.2 = y.2
  · exact mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le (hδ _ _ h.1)) (norm_nonneg _)
  · rw [blockMean_apply, ite_eq_right h, norm_zero, mul_zero, mul_zero]

end BlockMean

section Dirac

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ}
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **Conjugating the chamber Dirac matrix by a weight of the photon sites** changes only the
external hops: if the weight changes by at most `δ` along every bond of type `n + 1`, the change
has norm at most `(e^δ - 1) (|w_{n+1}|/2) (|ρ| + 1)`. -/
theorem l2_opNorm_exp_conj_chamberDirac_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (a : X → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : ∀ x, |a (chamberNeighbor p x (Fin.last (n + 1))).1 - a x.1| ≤ δ) :
    ‖diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (a z.1.1) : ℂ)) *
        chamberDirac p γ w ρ M u *
        diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-a z.1.1) : ℂ)) -
        chamberDirac p γ w ρ M u‖ ≤
      (Real.exp δ - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) := by
  set W := diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (a z.1.1) : ℂ))
  set W' := diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-a z.1.1) : ℂ))
  set B : Fin (n + 2) → X × SignedPerm (Fin (n + 1)) → Matrix s s ℂ :=
    fun i x ↦ (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i
  set c : Fin (n + 2) → X × SignedPerm (Fin (n + 1)) → ℂ :=
    fun i x ↦ (Real.exp (a x.1) : ℂ) * (Real.exp (-a (chamberNeighbor p x i).1) : ℂ)
  have hWW : W * W' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hconj : ∀ i, W * hoppingMatrix (chamberNeighbor p · i) (B i) * W' =
      hoppingMatrix (chamberNeighbor p · i) fun x ↦ c i x • B i x := fun i ↦
    diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
      (Real.exp (a x.1) : ℂ)) (fun x ↦ (Real.exp (-a x.1) : ℂ)) _ (B i)
  have heq : W * chamberDirac p γ w ρ M u * W' - chamberDirac p γ w ρ M u =
      ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦ (1 - c i x) • B i x := by
    have hD : chamberDirac p γ w ρ M u =
        (M : ℂ) • 1 - ∑ i, hoppingMatrix (chamberNeighbor p · i) (B i) := rfl
    rw [hD]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Finset.mul_sum, Finset.sum_mul, hWW, hconj]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x y
    simp only [Matrix.sub_apply, hoppingMatrix_apply]
    split_ifs
    · simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    · simp
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_castSucc]
  have hint : ∀ j : Fin (n + 1), ‖hoppingMatrix (chamberNeighbor p · j.castSucc)
      fun x ↦ (1 - c j.castSucc x) • B j.castSucc x‖ = 0 := fun j ↦ by
    have h0 : (fun x ↦ (1 - c j.castSucc x) • B j.castSucc x) = fun _ ↦ 0 := by
      funext x
      have hx : (chamberNeighbor p x j.castSucc).1 = x.1 :=
        chamberNeighbor_fst_of_ne p x (Fin.castSucc_lt_last j).ne
      simp only [c, hx, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, sub_self, zero_smul]
    rw [h0]
    have : hoppingMatrix (s := s) (chamberNeighbor p · j.castSucc)
        (fun _ ↦ (0 : Matrix s s ℂ)) = 0 := by
      ext a b
      simp [hoppingMatrix_apply]
    rw [this, norm_zero]
  simp only [hint, Finset.sum_const_zero, zero_add]
  refine l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive p _).bijective _
    (mul_nonneg (by linarith [Real.add_one_le_exp δ]) (by positivity)) fun x ↦ ?_
  refine (norm_smul_le _ _).trans ?_
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by linarith [Real.add_one_le_exp δ])
  · simp only [c]
    rw [← Complex.ofReal_mul, ← Real.exp_add, norm_sub_rev]
    exact norm_cexp_sub_one_le (by rw [← sub_eq_add_neg, abs_sub_comm]; exact hδ x)
  · refine (norm_smul_le _ _).trans ?_
    rw [Circle.norm_coe, one_mul]
    exact l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 _

end Dirac

section Penalty

variable {V s : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

theorem diagonal_mul_kronecker_one (e : V → ℂ) (Γ : Matrix s s ℂ) :
    diagonal (fun z : V × s ↦ e z.1) * ((1 : Matrix V V ℂ) ⊗ₖ Γ) =
      ((1 : Matrix V V ℂ) ⊗ₖ Γ) * diagonal (fun z : V × s ↦ e z.1) := by
  ext a b
  rw [diagonal_mul, mul_diagonal, kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h
  · rw [h]
    ring
  · simp

/-- **The penalty under conjugation by a weight of the sites**: the spin projections commute
with the weight, so a change of at most `ε` in each block mean changes the penalty by at most
`8 b ε` for coefficients `‖c_a‖ ≤ b`. -/
theorem l2_opNorm_exp_conj_penalty_sub_le {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian)
    (hΓΓ : Γ * Γ = 1) (P₁ P_L : Matrix (V × s) (V × s) ℂ) (a : V → ℝ) {ε b : ℝ}
    (hb : 0 ≤ b)
    (h₁ : ‖diagonal (fun z : V × s ↦ (Real.exp (a z.1) : ℂ)) * P₁ *
      diagonal (fun z : V × s ↦ (Real.exp (-a z.1) : ℂ)) - P₁‖ ≤ ε)
    (hL : ‖diagonal (fun z : V × s ↦ (Real.exp (a z.1) : ℂ)) * P_L *
      diagonal (fun z : V × s ↦ (Real.exp (-a z.1) : ℂ)) - P_L‖ ≤ ε)
    (c : Bool × Bool → ℂ) (hc : ∀ x, ‖c x‖ ≤ b) :
    ‖diagonal (fun z : V × s ↦ (Real.exp (a z.1) : ℂ)) *
        (∑ x, c x • penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) P₁ P_L x) *
        diagonal (fun z : V × s ↦ (Real.exp (-a z.1) : ℂ)) -
        ∑ x, c x • penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) P₁ P_L x‖ ≤ 8 * b * ε := by
  set W := diagonal (fun z : V × s ↦ (Real.exp (a z.1) : ℂ))
  set W' := diagonal (fun z : V × s ↦ (Real.exp (-a z.1) : ℂ))
  set S : Matrix (V × s) (V × s) ℂ := (1 : Matrix V V ℂ) ⊗ₖ Γ
  have hε : 0 ≤ ε := (norm_nonneg _).trans h₁
  have hWW : W * W' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hWS : W * S = S * W := diagonal_mul_kronecker_one (fun v : V ↦ (Real.exp (a v) : ℂ)) Γ
  have hS1 : ‖S‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self S
    have hSH : Sᴴ = S := by
      simp only [S, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
    have hSS : S * S = 1 := by
      simp only [S, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
    rw [hSH, hSS] at h
    nlinarith [norm_nonneg S, l2_opNorm_one_le (n := V × s) (𝕜 := ℂ)]
  -- each piece
  have hpiece : ∀ x, ‖W * penaltyPiece S P₁ P_L x * W' - penaltyPiece S P₁ P_L x‖ ≤ 2 * ε := by
    intro x
    set E : Matrix (V × s) (V × s) ℂ := (1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • S)
    set Y := if x.2 then P_L else P₁ - P_L
    have hp : penaltyPiece S P₁ P_L x = E * Y := rfl
    have hWE : W * E = E * W := by
      simp only [E, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hWS]
    have hE : ‖E‖ ≤ 1 := by
      refine (norm_smul_le _ _).trans ?_
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h2]
      have : ‖1 + (if x.1 then (1 : ℂ) else -1) • S‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        have ht : ‖(if x.1 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
        linarith [norm_smul_le (if x.1 then (1 : ℂ) else -1) S,
          l2_opNorm_one_le (n := V × s) (𝕜 := ℂ), mul_le_mul_of_nonneg_left hS1 (norm_nonneg
            (if x.1 then (1 : ℂ) else -1)), ht]
      linarith
    have hY : ‖W * Y * W' - Y‖ ≤ 2 * ε := by
      simp only [Y]
      split_ifs
      · linarith
      · rw [Matrix.mul_sub, Matrix.sub_mul,
          show ∀ A B C D : Matrix (V × s) (V × s) ℂ, A - B - (C - D) = (A - C) - (B - D) from
            fun _ _ _ _ ↦ by abel]
        exact (norm_sub_le _ _).trans (by linarith)
    rw [hp, ← Matrix.mul_assoc, hWE, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub,
      ← Matrix.mul_assoc]
    calc ‖E * (W * Y * W' - Y)‖ ≤ ‖E‖ * ‖W * Y * W' - Y‖ := by
          rw [Matrix.mul_assoc W]
          exact l2_opNorm_mul _ _
      _ ≤ 1 * (2 * ε) := mul_le_mul hE hY (norm_nonneg _) zero_le_one
      _ = 2 * ε := one_mul _
  have hsum : W * (∑ x, c x • penaltyPiece S P₁ P_L x) * W' - ∑ x, c x • penaltyPiece S P₁ P_L x =
      ∑ x, c x • (W * penaltyPiece S P₁ P_L x * W' - penaltyPiece S P₁ P_L x) := by
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      Finset.sum_sub_distrib]
  rw [hsum]
  calc ‖∑ x, c x • (W * penaltyPiece S P₁ P_L x * W' - penaltyPiece S P₁ P_L x)‖
      ≤ ∑ x : Bool × Bool, b * (2 * ε) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦
        (norm_smul_le _ _).trans (mul_le_mul (hc x) (hpiece x) (norm_nonneg _) hb))
    _ = 8 * b * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
        simp only [nsmul_eq_mul]
        push_cast
        ring

end Penalty

section Weighted

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 3.1, the weighted bound** (weighted-block-inverse): in the setting of
`exists_isUnit_and_l2_opNorm_inv_le`, with fine means `Π₁ = blockMean (β₁ ∘ fst) φ₁`, for a
weight `ψ` of the photon sites changing by at most `δ` along the external bonds and by at most
`δ_E` on the unit blocks and on the `L`-blocks, if `K η ≤ 1/2`,
`η = (e^δ - 1) (|w_{n+1}|/2) (|ρ| + 1) + 8 b (e^{δ_E} - 1)`, `K` the `L²` constant, then
`‖e^ψ F⁻¹ f‖ ≤ 2 K ‖e^ψ f‖`. -/
theorem exists_weighted_blockedChamberDirac_inv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ cb > 0, ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ],
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁)
        (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ =
        blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 →
      ∀ (c : Bool × Bool → ℂ) (b κ : ℝ), 0 ≤ b → 0 < κ → (∀ a, ‖c a‖ ^ 2 ≤ b * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (ψ : (Fin (n + 1) → ZMod N) → ℝ) (δ δE : ℝ), 0 ≤ δ → 0 ≤ δE →
      (∀ x, |ψ (chamberNeighbor p x (Fin.last (n + 1))).1 - ψ x.1| ≤ δ) →
      (∀ x x', β₁ x = β₁ x' → |ψ x - ψ x'| ≤ δE) →
      (∀ x x', β x = β x' → |ψ x - ψ x'| ≤ δE) →
      blockedInverseConst w ℓ m b κ cb * ((Real.exp δ - 1) *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) + 8 * b * (Real.exp δE - 1)) ≤ 1 / 2 →
      ∀ f, √(∑ z, ‖(diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (Real.exp (ψ z.1.1) : ℂ)) *ᵥ ((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i)
            (fun _ ↦ 1) (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
            (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f)) z‖ ^ 2) ≤
        2 * blockedInverseConst w ℓ m b κ cb *
          √(∑ z, ‖(diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (Real.exp (ψ z.1.1) : ℂ)) *ᵥ f) z‖ ^ 2) := by
  obtain ⟨cb, hcb, hmain⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  refine ⟨cb, hcb, fun {B B₁} _ _ N _ p hp β ℓ _ hβ Γ hΓ hΓΓ β₁ φ₁ hL₁ c b κ hb hκ hdisk hfine
    hcoarse m hm ψ δ δE hδ0 hδE0 hδ hδ₁ hδL hsmall f ↦ ?_⟩
  set P₁ := blockMean (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
    β₁ v.1) φ₁
  set PL := blockMean (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
    β v.1) 1
  obtain ⟨hvec, hunit, hnorm⟩ := hmain N p hp β ℓ hβ Γ hΓ hΓΓ P₁ (isHermitian_blockMean _ _)
    (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ) c b κ hb hκ hdisk hfine
    hcoarse m hm
  set K := blockedInverseConst w ℓ m b κ cb
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ) P₁ PL c
  set W := diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    (Real.exp (ψ z.1.1) : ℂ))
  set W' := diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    (Real.exp (-ψ z.1.1) : ℂ))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hnorm
  have hW'W : W' * W = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  -- the conjugation error
  have hc : ∀ x, ‖c x‖ ≤ b := fun x ↦ by
    have h := hdisk x
    have h' : ‖c x‖ ^ 2 ≤ b * ‖c x‖ :=
      h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb)
    nlinarith [norm_nonneg (c x)]
  have hE : ‖W * F * W' - F‖ ≤ (Real.exp δ - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) +
      8 * b * (Real.exp δE - 1) := by
    have hsplit : W * F * W' - F = (W * chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i)
        (fun _ ↦ 1) * W' - chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)) +
        (W * (∑ x, c x • penaltyPiece (1 ⊗ₖ Γ) P₁ PL x) * W' -
          ∑ x, c x • penaltyPiece (1 ⊗ₖ Γ) P₁ PL x) := by
      simp only [F, blockedChamberDirac, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact l2_opNorm_exp_conj_chamberDirac_sub_le p w ρ _ (fun _ ↦ 1) hγ hγγ ψ hδ0 hδ
    · have h₁ : ‖W * P₁ * W' - P₁‖ ≤ Real.exp δE - 1 :=
        l2_opNorm_exp_conj_blockMean_sub_le (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁
          (fun v ↦ ψ v.1) hδE0 fun v v' h ↦ hδ₁ v.1 v'.1 h
      have hL : ‖W * PL * W' - PL‖ ≤ Real.exp δE - 1 :=
        l2_opNorm_exp_conj_blockMean_sub_le (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1
          (fun v ↦ ψ v.1) hδE0 fun v v' h ↦ hδL v.1 v'.1 h
      exact l2_opNorm_exp_conj_penalty_sub_le (V := (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1))) hΓ hΓΓ P₁ PL (fun v ↦ ψ v.1) hb h₁ hL c hc
  have h := sqrt_sum_norm_sq_le_two_mul_of_l2_opNorm_le hK0 hvec hE hsmall (W *ᵥ (F⁻¹ *ᵥ f))
  have hFW : (F + (W * F * W' - F)) *ᵥ (W *ᵥ (F⁻¹ *ᵥ f)) = W *ᵥ f := by
    rw [add_sub_cancel, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc W' W, hW'W, Matrix.one_mul, Matrix.mul_assoc W,
      mul_nonsing_inv F ((isUnit_iff_isUnit_det F).1 hunit), Matrix.mul_one]
  rwa [hFW] at h

end Weighted

end AffineSignedPerm

end
