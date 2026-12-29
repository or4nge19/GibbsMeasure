/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceTranspose

/-!
# Charge conjugation of the weakened coarse covariance

NLM1 §7, the transpose identities for the fermion kernels (QED3.tex:12461–12464 at 31a47c5), at
the coarse covariance `Γ_k(s'', B)` (`weakenedCovariance`): for a charge conjugation matrix
`𝖢 = V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`),
`Γ_k(s'', -B)ᵀ = 𝖢⁻¹ Γ_k(s'', B) 𝖢` (`transpose_weakenedCovariance_inv`), the covariance analogue
of the printed `M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢` (QED3.tex:12391–12395). The source uses it without
display, inside "the transpose identities for the fermion kernels give
`𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`" (12461–12464), which follows (`transpose_weakenedPairKernel_inv`).

* `spinConj_perturbedPolymerKernelLeft`, `spinConj_perturbedPolymerKernelSym`: spin conjugation of
  the left and symmetrized polymer propagators (the left one from the right one through
  `transpose_perturbedPolymerKernel`).
* `spinConj_coarsePenaltyInverse`, `spinConj_weakenedCovariance`:
  `(1 ⊗ V) Γ(t; γ, Γ) (1 ⊗ V') = Γ(t; V γ V', V Γ V')`.
* `coarsePenaltyInverse_neg_zero`, `weakenedCovariance_neg`: at `y = 0` the covariance does not see
  the sign of the spin involution.
* `transpose_weakenedCovariance_inv` and its three-dimensional chamber instance
  `transpose_weakenedCovariance_inv_chamber` (NLM1's `𝖢 = iγ₂`, `chamberChargeConj_spec`).
* `transpose_weakenedPairKernel_inv`, `transpose_weakenedPairKernel_inv_chamber`: the printed
  `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹` (12461–12464) for `𝒢 = H Γ H̄ᵀ`, at every `t`.
* `transpose_weakenedDiracPrimitive`, `spinConj_weakenedDiracPrimitive`,
  `weakenedDiracPrimitive_neg`, `transpose_weakenedDiracPrimitive_inv` (`_chamber`): the printed
  `M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢` (QED3.tex:12394) for the local Dirac primitives.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Spin conjugation of the polymer propagators -/

section Kernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ) {κ' : Type*} [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') {V V' : Matrix s s ℂ}

/-- **Spin conjugation of the left polymer propagators of a perturbation**: for `V V' = 1`,
`S'_L(Z; (1 ⊗ V) R (1 ⊗ V'), (1 ⊗ V) F' (1 ⊗ V')) = (1 ⊗ V) S'_L(Z; R, F') (1 ⊗ V')`, from the
right propagators through `transpose_perturbedPolymerKernel`. -/
theorem spinConj_perturbedPolymerKernelLeft (hV : V * V' = 1)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (Z : Finset κ') :
    perturbedPolymerKernelLeft L ℓ₁ J sc (fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          R k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'))
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * F' *
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have hT : ∀ (R₀ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (F₀ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
      perturbedPolymerKernelLeft L ℓ₁ J sc R₀ F₀ X' Z =
        (perturbedPolymerKernel L ℓ₁ J sc (fun k ↦ (R₀ k)ᵀ) F₀ᵀ X' Z)ᵀ := fun R₀ F₀ ↦ by
    rw [transpose_perturbedPolymerKernel]
    simp only [transpose_transpose]
  have hVt : V'ᵀ * Vᵀ = 1 := by rw [← transpose_mul, hV, transpose_one]
  rw [hT, hT]
  simp only [transpose_mul, transpose_one_kronecker, ← Matrix.mul_assoc]
  rw [spinConj_perturbedPolymerKernel L ℓ₁ J sc X' hVt (fun k ↦ (R k)ᵀ) F'ᵀ Z]
  simp only [transpose_mul, transpose_one_kronecker, transpose_transpose, ← Matrix.mul_assoc]

/-- **Spin conjugation of the symmetrized polymer propagators of a perturbation**: for `V V' = 1`,
`S'^{sy}(Z; (1 ⊗ V) R (1 ⊗ V'), (1 ⊗ V) F' (1 ⊗ V')) = (1 ⊗ V) S'^{sy}(Z; R, F') (1 ⊗ V')`. -/
theorem spinConj_perturbedPolymerKernelSym (hV : V * V' = 1)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (Z : Finset κ') :
    perturbedPolymerKernelSym L ℓ₁ J sc (fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          R k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'))
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * F' *
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) X' Z =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        perturbedPolymerKernelSym L ℓ₁ J sc R F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym,
    spinConj_perturbedPolymerKernel L ℓ₁ J sc X' hV,
    spinConj_perturbedPolymerKernelLeft L ℓ₁ J sc X' hV,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end Kernel

/-! ### The coarse penalty inverse -/

/-- **Conjugating the coarse penalty inverse**: for `U U' = 1` and `P` commuting with `U`,
`U 𝓑(S, P) U' = 𝓑(U S U', P)`. -/
theorem spinConj_coarsePenaltyInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U U' S P : Matrix ι ι ℂ} (hU : U * U' = 1) (hP : U * P = P * U) (b c y : ℝ) :
    U * coarsePenaltyInverse S P b c y * U' = coarsePenaltyInverse (U * S * U') P b c y := by
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hU
  have h1 : U * 1 * U' = 1 := by rw [Matrix.mul_one, hU]
  have hPf : U * P * U' = P := by rw [hP, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [coarsePenaltyInverse, coarsePenaltyInverse, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← penaltyPiece_conj_of_mul_eq_one hU hU', h1, hPf]

/-- **At `y = 0` the coarse penalty inverse does not see the sign of the involution.** -/
theorem coarsePenaltyInverse_neg_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S P : Matrix ι ι ℂ) (b c : ℝ) :
    coarsePenaltyInverse (-S) P b c 0 = coarsePenaltyInverse S P b c 0 := by
  rw [coarsePenaltyInverse, coarsePenaltyInverse]
  refine (sum_smul_penaltyPiece_neg S 1 P _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  congr 2
  simp [coarsePenaltyCoeff]

/-! ### The weakened coarse covariance -/

section Covariance

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {V V' : Matrix s s ℂ}

/-- **Spin covariance of the weakened coarse covariance** (NLM1's `Γ_k(s'', B)`): for `V V' = 1`,
`(1 ⊗ V) Γ(t; γ, Γ) (1 ⊗ V') = Γ(t; V γ V', V Γ V')` on the unit-block indices. -/
theorem spinConj_weakenedCovariance (hV : V * V' = 1) (t : κ' → ℂ) :
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') =
      weakenedCovariance (fun μ ↦ V * γ μ * V') w ρ p L ℓ₁ β₁ M sc (V * Γ * V') X' π ψL a b c z
        ψ t := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hUc : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hUc' : ∀ Y : Matrix (B₁ × s) (B₁ × s) ℂ,
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') * (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one,
      Matrix.one_mul]
  have hUf' : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one,
      Matrix.one_mul]
  have hQ : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * Y) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * (blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * Y) := fun Y ↦ by
    rw [← Matrix.mul_assoc, blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  have hQs : ∀ Y : Matrix (B₁ × s) (B₁ × s) ℂ,
      blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * Y) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * Y) := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc]
  have h𝓑 : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) *
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') =
      coarsePenaltyInverse (1 ⊗ₖ (V * Γ * V')) (blockMeanUnits (s := s) π ψL) b c 0 := by
    rw [spinConj_coarsePenaltyInverse hUc (kronecker_one_mul_blockMeanUnits π ψL V),
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hR : chartPenalizedOperatorC (K := K) (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ β₁ M
      (3 * (sc / (L * ℓ₁)) / 2) sc
      (V * Γ * V') π ψL z ψ (blockPenaltyCoeffs a b c 0) = fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0) k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') :=
    funext fun k ↦ (spinConj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hV _ k).symm
  have hK : weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc
        (V * Γ * V') π ψL z ψ (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ p β₁ M (V * Γ * V') π ψL z ψ
        (blockPenaltyCoeffs a b c 0)) X') t =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0))
          (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) X') t *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
    rw [← spinConj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hV, hR, ← weakenedSum_mul_mul]
    exact congrArg (weakenedSum · t)
      (funext fun Z ↦ spinConj_perturbedPolymerKernelSym L ℓ₁ _ sc X' hV _ _ Z)
  rw [weakenedCovariance, weakenedCovariance, hK, ← h𝓑]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    hQ, hQs, hUc', hUf']

/-- **At `y = 0` the weakened coarse covariance does not see the sign of the spin involution**:
`Γ(t; γ, -Γ) = Γ(t; γ, Γ)` (`blockPenaltyCoeffs_zero_not`, `coarsePenaltyInverse_neg_zero`). -/
theorem weakenedCovariance_neg (t : κ' → ℂ) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc (-Γ) X' π ψL a b c z ψ t =
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t := by
  have hc : (fun x : Bool × Bool ↦ blockPenaltyCoeffs a b c 0 (!x.1, x.2)) =
      blockPenaltyCoeffs a b c 0 := funext (blockPenaltyCoeffs_zero_not a b c)
  rw [weakenedCovariance, weakenedCovariance, chartPenalizedOperatorC_neg, penalizedOperatorC_neg,
    hc, kronecker_neg, coarsePenaltyInverse_neg_zero]

end Covariance

/-! ### The transpose identity of the coarse covariance -/

section Bar

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {V V' : Matrix s s ℂ}

/-- **The transpose identity of the coarse covariance** `Γ_k(s'', -B)ᵀ = 𝖢⁻¹ Γ_k(s'', B) 𝖢`
(NLM1 §7: the covariance case of "the transpose identities for the fermion kernels",
QED3.tex:12461–12464 at 31a47c5, used there without display; the analogue of the printed
`M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢`, 12391–12395): for a charge conjugation matrix `𝖢 = V`
(`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`) and blocks of `N₁ ≠ 0` chamber sites, with
`-B` acting by `ψ_L ↦ ψ_L⁻¹`, `z ↦ z⁻¹`, `ψ ↦ ψ⁻¹` (as in `barWeakenedMeanField`). -/
theorem transpose_weakenedCovariance_inv (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (t : κ' → ℂ) :
    (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ t)ᵀ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hback : ∀ A : Matrix s s ℂ, V' * (V * A * V') * V = A := fun A ↦ by
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hV', Matrix.mul_one]
  have hγ : (fun μ ↦ V' * γ μ * V) = fun μ ↦ -(γ μ)ᵀ := funext fun μ ↦ by
    conv_lhs => rw [← hγV μ]
    exact hback _
  rw [transpose_weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ hN0 hN, inv_inv,
    inv_inv, inv_inv,
    spinConj_weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ hV', hγ]
  rcases hΓV with hΓV | hΓV
  · have hΓ : V' * Γ * V = Γᵀ := by
      conv_lhs => rw [← hΓV]
      exact hback _
    rw [hΓ]
  · have hΓ : V' * Γ * V = -Γᵀ := by
      have h : Γ = -(V * Γᵀ * V') := by rw [hΓV, neg_neg]
      conv_lhs => rw [h]
      rw [Matrix.mul_neg, Matrix.neg_mul, hback]
    rw [hΓ, weakenedCovariance_neg]

/-- **NLM1's transpose identity of the fluctuation pair kernel** `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`
(QED3.tex:12461–12464 at 31a47c5) for `𝒢(t; B) = H(t; B) Γ(t; B) H̄(t; B)ᵀ` (12453–12455), at every
weakening parameter `t` (the source's `t = 1_U`): for a charge conjugation matrix `𝖢 = V` with
`V V' = 1`, `𝖢ᵀ = 𝖢⁻¹`, `𝖢² = -1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ` and blocks of `N₁ ≠ 0`
chamber sites. From `transpose_weakenedCovariance_inv`, `weakenedMeanField_inv_mul` and
`H̄(-B) = 𝖢⁻¹ H(B) 𝖢` (`barWeakenedMeanField`). -/
theorem transpose_weakenedPairKernel_inv (hV : V * V' = 1) (hVt : Vᵀ = V') (hVV : V * V = -1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (t : κ' → ℂ) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ t *
        (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ V V' t)ᵀ)ᵀ =
      -(((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
          weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t *
          (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t)ᵀ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) := by
  have hVt' : V'ᵀ = V := by rw [← hVt, transpose_transpose]
  have hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') := by
    rw [← weakenedMeanField_inv_mul γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hV t,
      Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one, Matrix.mul_one]
  have hHb : barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ V V' t =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) := by
    rw [barWeakenedMeanField]
    simp only [inv_inv]
  have hCC' : ∀ Y : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one,
      Matrix.one_mul]
  have hCC : ∀ Y : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * Y) = -Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hVV, kronecker_neg,
      one_kronecker_one, Matrix.neg_mul, Matrix.one_mul]
  rw [transpose_mul, transpose_mul, transpose_transpose,
    transpose_weakenedCovariance_inv γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ hV hγV hΓV hN0 hN t,
    hH, hHb]
  simp only [transpose_mul, ← kroneckerMap_transpose, transpose_one, hVt, hVt', Matrix.mul_assoc,
    hCC', hCC, Matrix.mul_neg]

end Bar

/-! ### The local Dirac primitives -/

section DiracPrimitive

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {V V' : Matrix s s ℂ}

/-- **The transpose of the local Dirac primitives** (NLM1's `M_k(X, B)`): for blocks of `N₁ ≠ 0`
chamber sites, `M(Z; γ, Γ; ψ_L, z, ψ)ᵀ = M(Z; -γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`. -/
theorem transpose_weakenedDiracPrimitive {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (Z : Finset κ') :
    (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z)ᵀ =
      weakenedDiracPrimitive (fun μ ↦ -(γ μ)ᵀ) w ρ p L ℓ₁ β₁ M sc Γᵀ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ Z := by
  have hR : (fun k : Fin (n + 1) → ZMod K ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M
      (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) k)ᵀ) =
        chartPenalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc
          Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹ (fun _ ↦ ((a * b : ℝ) : ℂ)) :=
    funext fun k ↦ transpose_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hN0 hN _ k
  rw [weakenedDiracPrimitive, weakenedDiracPrimitive, transpose_smul,
    transpose_blockAverageUnits_mul_mul_blockLiftUnits _ ψ hN0 hN,
    transpose_perturbedPolymerKernelSym, hR,
    transpose_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hN0 hN]
  rfl

/-- **Spin covariance of the local Dirac primitives**: for `V V' = 1`,
`(1 ⊗ V) M(Z; γ, Γ) (1 ⊗ V') = M(Z; V γ V', V Γ V')` on the unit-block indices. -/
theorem spinConj_weakenedDiracPrimitive (hV : V * V' = 1) (Z : Finset κ') :
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') =
      weakenedDiracPrimitive (fun μ ↦ V * γ μ * V') w ρ p L ℓ₁ β₁ M sc (V * Γ * V') X' π ψL a b
        z ψ Z := by
  have hQ : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ,
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * Y) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * (blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * Y) := fun Y ↦ by
    rw [← Matrix.mul_assoc, blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  have hR : chartPenalizedOperatorC (K := K) (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ β₁ M
      (3 * (sc / (L * ℓ₁)) / 2) sc
      (V * Γ * V') π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) = fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (fun _ ↦ ((a * b : ℝ) : ℂ)) k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') :=
    funext fun k ↦ (spinConj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hV _ k).symm
  rw [weakenedDiracPrimitive, weakenedDiracPrimitive,
    ← spinConj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hV, hR,
    spinConj_perturbedPolymerKernelSym L ℓ₁ _ sc X' hV]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hQ,
    kronecker_one_mul_blockLiftUnits]

/-- **The local Dirac primitives do not see the sign of the spin involution**:
`M(Z; γ, -Γ) = M(Z; γ, Γ)` (the coefficients `a b` are constant). -/
theorem weakenedDiracPrimitive_neg (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc (-Γ) X' π ψL a b z ψ Z =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z := by
  rw [weakenedDiracPrimitive, weakenedDiracPrimitive, chartPenalizedOperatorC_neg,
    penalizedOperatorC_neg]

/-- **[NL1, the first-localization symmetry], `M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢`** (QED3.tex:12394,
display :12390–12396 at 31a47c5) for the local Dirac primitives: for a charge conjugation matrix
`𝖢 = V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`) and blocks of `N₁ ≠ 0` chamber sites,
with `-B` acting by `ψ_L ↦ ψ_L⁻¹`, `z ↦ z⁻¹`, `ψ ↦ ψ⁻¹`. -/
theorem transpose_weakenedDiracPrimitive_inv (hV : V * V' = 1)
    (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ) (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ)
    {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (Z : Finset κ') :
    (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ Z)ᵀ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') *
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hback : ∀ A : Matrix s s ℂ, V' * (V * A * V') * V = A := fun A ↦ by
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hV', Matrix.mul_one]
  have hγ : (fun μ ↦ V' * γ μ * V) = fun μ ↦ -(γ μ)ᵀ := funext fun μ ↦ by
    conv_lhs => rw [← hγV μ]
    exact hback _
  rw [transpose_weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ hN0 hN, inv_inv,
    inv_inv, inv_inv,
    spinConj_weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hV', hγ]
  rcases hΓV with hΓV | hΓV
  · have hΓ : V' * Γ * V = Γᵀ := by
      conv_lhs => rw [← hΓV]
      exact hback _
    rw [hΓ]
  · have hΓ : V' * Γ * V = -Γᵀ := by
      have h : Γ = -(V * Γᵀ * V') := by rw [hΓV, neg_neg]
      conv_lhs => rw [h]
      rw [Matrix.mul_neg, Matrix.neg_mul, hback]
    rw [hΓ, weakenedDiracPrimitive_neg]

end DiracPrimitive

/-! ### Witness: the three-dimensional chamber spinors -/

section Witness

variable (w : Fin 4 → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₁ Bc : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin 3 → ZMod N) → B₁)
  (M : ℝ) (sc : ℕ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin 3 → ZMod K) → Finset κ')
  (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)
  (ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ)

/-- **The transpose identity of the coarse covariance of the three-dimensional chamber spinors**:
with `γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = [[0, 1], [1, 0]]` and NLM1's `𝖢 = iγ₂ = diag(iσ₂, -iσ₂)`,
`𝖢⁻¹ = -𝖢` (`chamberChargeConj_spec`), `Γ_k(s'', -B)ᵀ = 𝖢⁻¹ Γ_k(s'', B) 𝖢` for blocks of
`N₁ ≠ 0` chamber sites. -/
theorem transpose_weakenedCovariance_inv_chamber {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁) (t : κ' → ℂ) :
    (weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ t)ᵀ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (-fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))) *
        weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
          (fromBlocks 0 1 1 0) X' π ψL a b c z ψ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ
          fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) := by
  obtain ⟨-, -, -, -, -, -, hCC, -, hγC, hΓC, -⟩ := chamberChargeConj_spec
  exact transpose_weakenedCovariance_inv _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL a b c z ψ hCC hγC
    (Or.inr hΓC) hN0 hN t

/-- **The transpose identity of the fluctuation pair kernel of the three-dimensional chamber
spinors** `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹` (QED3.tex:12461–12464 at 31a47c5) with
`γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = [[0, 1], [1, 0]]` and NLM1's `𝖢 = iγ₂`, `𝖢⁻¹ = -𝖢`
(`chamberChargeConj_spec`), for blocks of `N₁ ≠ 0` chamber sites. -/
theorem transpose_weakenedPairKernel_inv_chamber {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁) (t : κ' → ℂ) :
    (weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t *
      weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ t *
      (barWeakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b z⁻¹ ψ⁻¹
        (fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))
        (-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))) t)ᵀ)ᵀ =
      -(((1 : Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3))
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
          (-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)))) *
        (weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
            (fromBlocks 0 1 1 0) X' π ψL a b z ψ t *
          weakenedCovariance (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
            (fromBlocks 0 1 1 0) X' π ψL a b c z ψ t *
          (barWeakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
            (fromBlocks 0 1 1 0) X' π ψL a b z ψ
            (fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))
            (-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))) t)ᵀ) *
        ((1 : Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3))
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
          (-(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))))) := by
  obtain ⟨-, -, -, -, -, hCt, hCC, hCC', hγC, hΓC, -⟩ := chamberChargeConj_spec
  exact transpose_weakenedPairKernel_inv _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL a b c z ψ hCC hCt hCC'
    hγC (Or.inr hΓC) hN0 hN t

omit [Fintype κ'] in
/-- **`M_k(X, -B)ᵀ = 𝖢⁻¹ M_k(X, B) 𝖢` for the three-dimensional chamber spinors** (QED3.tex:12394,
display :12390–12396 at 31a47c5): with `γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = [[0, 1], [1, 0]]` and NLM1's
`𝖢 = iγ₂ = diag(iσ₂, -iσ₂)`, `𝖢⁻¹ = -𝖢` (`chamberChargeConj_spec`), for blocks of `N₁ ≠ 0`
chamber sites. -/
theorem transpose_weakenedDiracPrimitive_inv_chamber {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁) (Z : Finset κ') :
    (weakenedDiracPrimitive (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ Z)ᵀ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (-fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))) *
        weakenedDiracPrimitive (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
          (fromBlocks 0 1 1 0) X' π ψL a b z ψ Z *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ
          fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) := by
  obtain ⟨-, -, -, -, -, -, hCC, -, hγC, hΓC, -⟩ := chamberChargeConj_spec
  exact transpose_weakenedDiracPrimitive_inv _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL a b z ψ hCC hγC
    (Or.inr hΓC) hN0 hN Z

end Witness

end AffineSignedPerm
