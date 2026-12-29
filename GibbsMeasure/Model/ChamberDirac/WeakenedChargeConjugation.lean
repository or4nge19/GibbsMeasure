/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex
public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge
public import GibbsMeasure.Model.ChamberDirac.FreeResponse

/-!
# The barred weakened mean field

NLM1 §5.2: the barred field map `H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢` of the weakened mean field
`H_k(s'', B)` (`weakenedMeanField`, FBM1 eq:local-coarse-families), `𝖢` the charge conjugation
matrix. The connection `-B` acts on the data of the weakened mean field by inversion: the complex
link field `z ↦ z⁻¹` and the complex phases `ψ ↦ ψ⁻¹`, `ψ_L ↦ ψ_L⁻¹` (`expLinkC_neg`,
`expPhaseC_neg`); the walk expansion has no other data (its local operators `F_y` are those of
the same connection, `chartPenalizedOperatorC`).

## Main results

* Spin covariance of the walk expansion: conjugation by `1 ⊗ V`, `V V' = 1`, fixes the cutoffs
  (`kronecker_one_mul_cutoffMatrix`), the block maps and the row restrictions to the cutoff
  supports (`Matrix.kronecker_one_mul_localOfRef_mul`), and carries the spin matrices `γ_μ`, `Γ`
  to `V γ_μ V'`, `V Γ V'` (`spinConj_localBlockedChamberDirac`, `spinConj_penalizedOperatorC`,
  `spinConj_chartBlockedChamberDiracC`, `spinConj_chartPenalizedOperatorC`; the polymer
  propagators with conjugated auxiliary operators: `spinConj_perturbedPolymerKernel`, with
  `Matrix.ringInverse_mul_mul_of_mul_eq_one`,
  `Matrix.polymerKernel_conj` and `Parametrix.weakenedSum_mul_mul`); hence
  `(1 ⊗ V) H(s''; γ, Γ) (1 ⊗ V') = H(s''; V γ V', V Γ V')` (`spinConj_weakenedMeanField`).
* `barWeakenedMeanField`: NLM1's `H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢`.
* `barWeakenedMeanField_eq` (**the barred family is a weakened mean field**): for a charge
  conjugation matrix (`𝖢 𝖢' = 1`, `𝖢 (-γ_μᵀ) 𝖢' = γ_μ`, `𝖢 Γᵀ 𝖢' = ±Γ`), `H̄_k(s'', B)` is the
  weakened mean field of the transposed representation `-γᵀ`, `Γᵀ` at the data of `-B`. Through
  this identity the bounds stated for weakened mean fields (FBM1 Propositions 4.1–4.3, the Hölder
  rows) apply to `H̄_k` at the constants of `-γᵀ`, again a Hermitian Clifford family
  (`isHermitian_neg_transpose`, `neg_transpose_mul_add_mul`).
* Reversing the spin involution (`penaltyPiece_neg`, `blockedChamberDiracC_neg` of
  `DeterminantSymmetry`): `Γ ↦ -Γ` reverses the spin label of the penalty coefficients
  (`localBlockedChamberDirac_neg`, `chartBlockedChamberDiracC_neg`, `penalizedOperatorC_neg`,
  `chartPenalizedOperatorC_neg`); the weakened mean field has constant coefficients, so
  `H(s''; γ, -Γ) = H(s''; γ, Γ)`
  (`weakenedMeanField_neg`). This is why both signs of `𝖢 Γᵀ 𝖢'` are admitted.
* `weakenedMeanField_inv_mul` and `barWeakenedMeanField_inv_mul` (NLM1 §7, charge conjugation):
  `H_k(s'', -B) 𝖢 = 𝖢 H̄_k(s'', B)` and, for `𝖢² = ±1`, `H̄_k(s'', -B) 𝖢 = 𝖢 H_k(s'', B)`.
* `chamberChargeConj_spec` (**witness**, NLM1 l.546–556): in three dimensions
  `γ_μ = σ₃ ⊗ σ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = σ₁ ⊗ 1 = [[0, 1], [1, 0]]` (Hermitian, `γ₅² = 1`,
  `γ₅ γ_μ γ₅ = -γ_μ`) and NLM1's `𝖢 = iγ₂ = diag(iσ₂, -iσ₂)`: `𝖢` is real, `𝖢ᵀ = 𝖢⁻¹ = -𝖢`,
  `𝖢 (-γ_μᵀ) 𝖢⁻¹ = γ_μ`, `𝖢 γ₅ᵀ 𝖢⁻¹ = -γ₅`, and `ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂` is a real symmetric
  involution; at these data `barWeakenedMeanField_chamber` gives both identities. (LP1's
  `C = σ₂ ⊕ σ₂` of `FreeResponse` is the complex-conjugation matrix of LP1 §3.1, a different
  object.)

## References

* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.2
  (`H_k^#`, `H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢`) and §7 (proof of Proposition 7.1).
* FBM1: *Chamber fermion locality and local integration*, §4.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace Parametrix

/-- **The weakened sum of conjugated polymer parts** is the conjugated weakened sum. -/
theorem weakenedSum_mul_mul {κ m : Type*} [Fintype κ] [Fintype m]
    (U U' : Matrix m m ℂ) (S : Finset κ → Matrix m m ℂ) (t : κ → ℂ) :
    weakenedSum (fun Z ↦ U * S Z * U') t = U * weakenedSum S t * U' := by
  simp only [weakenedSum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Parametrix

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The inverse of a conjugate** is the conjugate of the inverse: for `U U' = 1`,
`(U A U')⁻¹ = U A⁻¹ U'` (Mathlib's matrix inverse, `0` when `A` is singular). -/
theorem ringInverse_mul_mul_of_mul_eq_one {U U' : Matrix m m ℂ} (hU : U * U' = 1)
    (A : Matrix m m ℂ) : Ring.inverse (U * A * U') = U * Ring.inverse A * U' := by
  simp only [← nonsing_inv_eq_ringInverse]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU, inv_eq_right_inv hU,
    Matrix.mul_assoc]

variable {I s : Type*} [Fintype I] [DecidableEq I] [Fintype s] [DecidableEq s]

/-- **Row restrictions to spin-saturated sets commute with the spin conjugation**: if membership
in `S` depends on the site only, `(1 ⊗ V) (A|_S) (1 ⊗ V') = ((1 ⊗ V) A (1 ⊗ V'))|_S`. -/
theorem kronecker_one_mul_rowRestrict_mul {S : Finset (I × s)}
    (hS : ∀ a b : I × s, a.1 = b.1 → (a ∈ S ↔ b ∈ S)) (V V' : Matrix s s ℂ)
    (A : Matrix (I × s) (I × s) ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ V) * rowRestrict S A * ((1 : Matrix I I ℂ) ⊗ₖ V') =
      rowRestrict S (((1 : Matrix I I ℂ) ⊗ₖ V) * A * ((1 : Matrix I I ℂ) ⊗ₖ V')) := by
  have hD : ((1 : Matrix I I ℂ) ⊗ₖ V) * diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0) =
      diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0) * ((1 : Matrix I I ℂ) ⊗ₖ V) := by
    ext a b
    rw [mul_diagonal, diagonal_mul, kroneckerMap_apply, Matrix.one_apply]
    by_cases h : a.1 = b.1
    · simp only [h, ↓reduceIte, (hS a b h)]
      ring
    · simp [h]
  rw [rowRestrict_eq_diagonal_mul, rowRestrict_eq_diagonal_mul, ← Matrix.mul_assoc, hD]
  simp only [Matrix.mul_assoc]

/-- **The local operator of a reference conjugates with spin-saturated supports.** -/
theorem kronecker_one_mul_localOfRef_mul {S : Finset (I × s)}
    (hS : ∀ a b : I × s, a.1 = b.1 → (a ∈ S ↔ b ∈ S)) (V V' : Matrix s s ℂ)
    (A R : Matrix (I × s) (I × s) ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ V) * localOfRef S A R * ((1 : Matrix I I ℂ) ⊗ₖ V') =
      localOfRef S (((1 : Matrix I I ℂ) ⊗ₖ V) * A * ((1 : Matrix I I ℂ) ⊗ₖ V'))
        (((1 : Matrix I I ℂ) ⊗ₖ V) * R * ((1 : Matrix I I ℂ) ⊗ₖ V')) := by
  rw [localOfRef, localOfRef, Matrix.mul_add, Matrix.add_mul,
    kronecker_one_mul_rowRestrict_mul hS, Matrix.mul_sub, Matrix.sub_mul]

end Matrix

namespace AffineSignedPerm

/-! ### Spin covariance of the weakened walk expansion -/

section Spin

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {V V' : Matrix s s ℂ}

omit [NeZero K] in
/-- **The cutoffs act on the sites only**: they commute with the spin matrices `1 ⊗ V`. -/
theorem kronecker_one_mul_cutoffMatrix (V : Matrix s s ℂ) (k : Fin (n + 1) → ZMod K) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * cutoffMatrix sc k =
      cutoffMatrix sc k * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) := by
  ext x y
  rw [cutoffMatrix, mul_diagonal, diagonal_mul, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp only [h, ↓reduceIte]
    ring
  · simp [h]

omit [NeZero K] [Fintype B₁] in
/-- **Spin conjugation of the localized blocked operator**: for `V V' = 1`,
`(1 ⊗ V) F_k(γ, Γ) (1 ⊗ V') = F_k(V γ V', V Γ V')`, for any block maps. -/
theorem spinConj_localBlockedChamberDirac (hV : V * V' = 1) {B B' : Type*} [DecidableEq B]
    [DecidableEq B'] (β' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B)
    (β₁' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B')
    (W : (Fin (n + 1) → ZMod N) → Prop) [DecidablePred W] (g₀ : (Fin (n + 1) → ZMod N) → Circle)
    (φ₀ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        localBlockedChamberDirac p γ w ρ β' β₁' M W u g₀ Γ φ₁' φ₀ φL c *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      localBlockedChamberDirac p (fun μ ↦ V * γ μ * V') w ρ β' β₁' M W u g₀ (V * Γ * V') φ₁' φ₀
        φL c := by
  rw [localBlockedChamberDirac, localBlockedChamberDirac, ← blockedChamberDiracC_coe,
    ← blockedChamberDiracC_coe]
  exact spinConj_blockedChamberDiracC w ρ p M γ _ hV Γ (kronecker_one_mul_blockMean _ _ V)
    (kronecker_one_mul_blockMean _ _ V) c

omit [NeZero K] [Fintype B₁] in
/-- **Spin conjugation of the complex local operator of a corner** on the auxiliary torus: for
`V V' = 1` and means commuting with `1 ⊗ V`, `(1 ⊗ V) F_y(γ, Γ) (1 ⊗ V') = F_y(V γ V', V Γ V')`. -/
theorem spinConj_chartBlockedChamberDiracC (hV : V * V' = 1) (k : Fin (n + 1) → ZMod K)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * P₁ =
        P₁ * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V))
    (hL : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * P_L =
        P_L * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V))
    (c : Bool × Bool → ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      chartBlockedChamberDiracC (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ M J sc k z (V * Γ * V') P₁ P_L
        c := by
  rw [chartBlockedChamberDiracC, chartBlockedChamberDiracC]
  refine spinConj_blockedChamberDiracC w ρ _ M γ _ hV Γ ?_ ?_ c
  · rw [← blockPullback_kronecker_one_mul, h₁, blockPullback_mul_kronecker_one]
  · rw [← blockPullback_kronecker_one_mul, hL, blockPullback_mul_kronecker_one]

omit [NeZero K] [Fintype B₁] in
/-- **The chart acts on the sites only**: it intertwines the spin matrices `1 ⊗ V`. -/
theorem toMatrix_cornerChart_mul_kronecker_one (k : Fin (n + 1) → ZMod K) (V₀ : Matrix s s ℂ) :
    ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix : Matrix _ _ ℂ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix :=
  toMatrix_chartPEquiv_mul_kronecker_one V₀

omit [NeZero K] [Fintype B₁] in
/-- The restriction along the chart intertwines the spin matrices `1 ⊗ V`. -/
theorem kronecker_one_mul_toMatrix_symm_cornerChart (k : Fin (n + 1) → ZMod K)
    (V₀ : Matrix s s ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix : Matrix _ _ ℂ) =
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            V₀) :=
  kronecker_one_mul_toMatrix_symm_chartPEquiv V₀

omit [NeZero K] [Fintype B₁] in
/-- **Spin conjugation of a local inverse on the chart.** -/
theorem chartInverse_cornerChart_spinConj (hV : V * V' = 1) (k : Fin (n + 1) → ZMod K)
    (A : Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          A * ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k) A *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have h2 : ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
        1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  unfold chartInverse
  rw [Matrix.ringInverse_mul_mul_of_mul_eq_one h2]
  simp only [← Matrix.mul_assoc]
  rw [← kronecker_one_mul_toMatrix_symm_cornerChart, Matrix.mul_assoc _ _ (PEquiv.toMatrix _),
    ← toMatrix_cornerChart_mul_kronecker_one]
  simp only [← Matrix.mul_assoc]

omit [NeZero K] in
/-- **Spin conjugation of the penalized operator at a complex connection**: the fine means
commute with `1 ⊗ V`, so `(1 ⊗ V) F(γ, Γ) (1 ⊗ V') = F(V γ V', V Γ V')`. -/
theorem spinConj_penalizedOperatorC (hV : V * V' = 1) (cf : Bool × Bool → ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      penalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ p β₁ M (V * Γ * V') π ψL z ψ cf := by
  refine spinConj_blockedChamberDiracC w ρ p M γ z hV Γ ?_ ?_ cf
  · rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc,
      ← blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β₁)
      (P₀ := blockMeanUnits (s := s) π ψL) ψ (kronecker_one_mul_blockMeanUnits π ψL V)


omit [NeZero K] in
/-- **Spin conjugation of the local operators of the penalized operator**: the fine means
commute with `1 ⊗ V`, so `(1 ⊗ V) F_y(γ, Γ) (1 ⊗ V') = F_y(V γ V', V Γ V')`. -/
theorem spinConj_chartPenalizedOperatorC (hV : V * V' = 1) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      chartPenalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ β₁ M J sc (V * Γ * V') π ψL z ψ cf
        k := by
  refine spinConj_chartBlockedChamberDiracC γ w ρ L ℓ₁ M _ sc Γ z hV k ?_ ?_ cf
  · rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc,
      ← blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β₁)
      (P₀ := blockMeanUnits (s := s) π ψL) ψ (kronecker_one_mul_blockMeanUnits π ψL V)

omit [NeZero K] [Fintype B₁] in
/-- **Spin conjugation of the local operators of a perturbation**, with the auxiliary operators
conjugated on the auxiliary torus. -/
theorem spinConj_perturbedLocalOperator
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K) :
    perturbedLocalOperator L ℓ₁ J sc (fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          R k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'))
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * F' *
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) k =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        perturbedLocalOperator L ℓ₁ J sc R F' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            V') := by
  have ht : ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix : Matrix _ _ ℂ) *
      (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) *
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
          (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            V') := by
    simp only [← Matrix.mul_assoc]
    rw [toMatrix_cornerChart_mul_kronecker_one, Matrix.mul_assoc _ _ (PEquiv.toMatrix _),
      kronecker_one_mul_toMatrix_symm_cornerChart]
    simp only [← Matrix.mul_assoc]
  rw [perturbedLocalOperator, perturbedLocalOperator, ht, Matrix.kronecker_one_mul_localOfRef_mul]
  intro x y hxy
  simp only [mem_chartRows, hxy]

omit [Fintype B₁] [Fintype κ'] in
/-- **Spin conjugation of the polymer propagators of a perturbation**: for `V V' = 1`,
`S'(Z; (1 ⊗ V) R (1 ⊗ V'), (1 ⊗ V) F' (1 ⊗ V')) = (1 ⊗ V) S'(Z; R, F') (1 ⊗ V')`. -/
theorem spinConj_perturbedPolymerKernel (hV : V * V' = 1)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (Z : Finset κ') :
    perturbedPolymerKernel L ℓ₁ J sc (fun k ↦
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
        perturbedPolymerKernel L ℓ₁ J sc R F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  set U := ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) with hUdef
  set U' := ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') with hU'def
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have h1 : U' * U = 1 := by rw [hUdef, hU'def, ← mul_kronecker_mul, Matrix.one_mul, hV',
    one_kronecker_one]
  have h2 : U * U' = 1 := by rw [hUdef, hU'def, ← mul_kronecker_mul, Matrix.one_mul, hV,
    one_kronecker_one]
  have hh : ∀ k : Fin (n + 1) → ZMod K, U * cutoffMatrix (s := s) (N := N) sc k * U' =
      cutoffMatrix sc k := fun k ↦ by
    rw [hUdef, kronecker_one_mul_cutoffMatrix, Matrix.mul_assoc, ← hUdef, h2, Matrix.mul_one]
  have hP : perturbedParametrixPiece L ℓ₁ J sc (fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          R k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'))
      (U * F' * U') = fun k ↦ U * perturbedParametrixPiece L ℓ₁ J sc R F' k * U' := by
    funext k
    rw [perturbedParametrixPiece, perturbedParametrixPiece,
      spinConj_perturbedLocalOperator L ℓ₁ J sc (V := V) (V' := V'),
      chartInverse_cornerChart_spinConj L ℓ₁ _ sc hV]
    conv_lhs => rw [← hh k]
    rw [conj_mul_conj h1, conj_mul_conj h1]
  have hT : perturbedParametrixDefect L ℓ₁ J sc (fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          R k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'))
      (U * F' * U') = fun k ↦ U * perturbedParametrixDefect L ℓ₁ J sc R F' k * U' := by
    funext k
    rw [perturbedParametrixDefect, perturbedParametrixDefect,
      spinConj_perturbedLocalOperator L ℓ₁ J sc (V := V) (V' := V'),
      chartInverse_cornerChart_spinConj L ℓ₁ _ sc hV]
    conv_lhs => rw [← hh k]
    rw [Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1]
  rw [perturbedPolymerKernel, perturbedPolymerKernel, hP, hT]
  exact polymerKernel_conj h1 h2 _ _ _ Z

/-- **Spin covariance of the weakened mean field** (NLM1's `H_k(s'', B)`): for `V V' = 1`,
`(1 ⊗ V) H(s''; γ, Γ) (1 ⊗ V') = H(s''; V γ V', V Γ V')`, the spin matrices acting on the fine
chamber indices on the left and on the unit-block indices on the right. -/
theorem spinConj_weakenedMeanField (hV : V * V' = 1) (t : κ' → ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V') =
      weakenedMeanField (fun μ ↦ V * γ μ * V') w ρ p L ℓ₁ β₁ M sc (V * Γ * V') X' π ψL a b z ψ
        t := by
  have hR : chartPenalizedOperatorC (K := K) (fun μ ↦ V * γ μ * V') w ρ L ℓ₁ β₁ M
      (3 * (sc / (L * ℓ₁)) / 2) sc
      (V * Γ * V') π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) = fun k ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm
              (Fin (n + 1))) ℂ) ⊗ₖ V) *
          chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
              (fun _ ↦ ((a * b : ℝ) : ℂ)) k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm
              (Fin (n + 1))) ℂ) ⊗ₖ V') :=
    funext fun k ↦ (spinConj_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hV _ k).symm
  have hK : perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ
      L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc (V * Γ * V') π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ))
      (penalizedOperatorC (fun μ ↦ V * γ μ * V') w ρ p β₁ M (V * Γ * V') π ψL z ψ
        fun _ ↦ ((a * b : ℝ) : ℂ)) X' =
      fun Z ↦ ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
              ((a * b : ℝ) : ℂ))
          (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
    funext Z
    rw [← spinConj_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hV, hR]
    exact spinConj_perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc X' hV _ _ Z
  rw [weakenedMeanField, weakenedMeanField, hK, weakenedSum_mul_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc _ _ (blockLiftUnits _ _), kronecker_one_mul_blockLiftUnits]
  simp only [Matrix.mul_assoc]

end Spin

/-! ### Reversing the spin involution -/

section ReverseChamber

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [NeZero K] [Fintype B₁] in
/-- **Reversing the spin involution of the localized blocked operator** is the reversal of the
spin label of its penalty coefficients. -/
theorem localBlockedChamberDirac_neg {B B' : Type*} [DecidableEq B] [DecidableEq B']
    (β' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B)
    (β₁' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → B')
    (W : (Fin (n + 1) → ZMod N) → Prop) [DecidablePred W] (g₀ : (Fin (n + 1) → ZMod N) → Circle)
    (φ₀ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) :
    localBlockedChamberDirac p γ w ρ β' β₁' M W u g₀ (-Γ) φ₁' φ₀ φL c =
      localBlockedChamberDirac p γ w ρ β' β₁' M W u g₀ Γ φ₁' φ₀ φL fun x ↦ c (!x.1, x.2) := by
  simp only [localBlockedChamberDirac, blockedChamberDirac, kronecker_neg,
    sum_smul_penaltyPiece_neg]

omit [NeZero N] [NeZero K] [Fintype B₁] in
/-- **Reversing the spin involution of the complex local operator of a corner.** -/
theorem chartBlockedChamberDiracC_neg (k : Fin (n + 1) → ZMod K)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (c : Bool × Bool → ℂ) :
    chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z (-Γ) P₁ P_L c =
      chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L fun x ↦ c (!x.1, x.2) := by
  simp only [chartBlockedChamberDiracC, blockedChamberDiracC, kronecker_neg,
    sum_smul_penaltyPiece_neg]

omit [NeZero K] in
/-- **Reversing the spin involution of the penalized operator at a complex connection.** -/
theorem penalizedOperatorC_neg (cf : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ p β₁ M (-Γ) π ψL z ψ cf =
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun x ↦ cf (!x.1, x.2) := by
  simp only [penalizedOperatorC, blockedChamberDiracC, kronecker_neg, sum_smul_penaltyPiece_neg]

omit [NeZero K] in
/-- **Reversing the spin involution of the local operators of the penalized operator.** -/
theorem chartPenalizedOperatorC_neg (cf : Bool × Bool → ℂ) :
    chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ M J sc (-Γ) π ψL z ψ cf =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ fun x ↦ cf (!x.1, x.2) :=
  funext fun k ↦ chartBlockedChamberDiracC_neg γ w ρ L ℓ₁ M _ sc Γ z k _ _ cf

/-- **The weakened mean field does not see the sign of the spin involution**: its penalty
coefficients do not depend on the spin label, so `H(s''; γ, -Γ) = H(s''; γ, Γ)`. -/
theorem weakenedMeanField_neg (t : κ' → ℂ) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc (-Γ) X' π ψL a b z ψ t =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t := by
  rw [weakenedMeanField, weakenedMeanField, chartPenalizedOperatorC_neg, penalizedOperatorC_neg]

end ReverseChamber

/-! ### The barred weakened mean field -/

section Bar

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (V V' : Matrix s s ℂ)

/-- **NLM1's barred weakened mean field** `H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢` (§5.2), with
`𝖢 = V`, `𝖢⁻¹ = V'`, and `H_k(s'', -B)` the weakened mean field at the data of `-B`: the
inverted link field and phases. -/
def barWeakenedMeanField (t : κ' → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ :=
  ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t *
    ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)

variable {V V'}

/-- **The barred family is a weakened mean field**: for a charge conjugation matrix
`𝖢 = V` (`V V' = 1`, `V (-γ_μᵀ) V' = γ_μ`, `V Γᵀ V' = ±Γ`), `H̄_k(s'', B)` is the weakened mean
field of the transposed representation `-γᵀ` and involution `Γᵀ` at the data of `-B`. The sign
of `V Γᵀ V'` is invisible to the weakened mean field (`weakenedMeanField_neg`); NLM1's
`𝖢 = iγ₂` has `𝖢 γ₅ᵀ 𝖢⁻¹ = -γ₅` (`chamberChargeConj_spec`). -/
theorem barWeakenedMeanField_eq (hV : V * V' = 1) (hγV : ∀ μ, V * (-(γ μ)ᵀ) * V' = γ μ)
    (hΓV : V * Γᵀ * V' = Γ ∨ V * Γᵀ * V' = -Γ) (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t =
      weakenedMeanField (fun μ ↦ -(γ μ)ᵀ) w ρ p L ℓ₁ β₁ M sc Γᵀ X' π ψL⁻¹
        a b z⁻¹ ψ⁻¹ t := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hback : ∀ A : Matrix s s ℂ, V' * (V * A * V') * V = A := fun A ↦ by
    simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
    simp only [Matrix.mul_assoc, hV', Matrix.mul_one]
  have hγ : (fun μ ↦ V' * γ μ * V) = fun μ ↦ -(γ μ)ᵀ := funext fun μ ↦ by
    conv_lhs => rw [← hγV μ]
    exact hback _
  rw [barWeakenedMeanField, spinConj_weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹
    ψ⁻¹ hV', hγ]
  rcases hΓV with hΓV | hΓV
  · have hΓ : V' * Γ * V = Γᵀ := by
      conv_lhs => rw [← hΓV]
      exact hback _
    rw [hΓ]
  · have hΓ : V' * Γ * V = -Γᵀ := by
      have h : Γ = -(V * Γᵀ * V') := by rw [hΓV, neg_neg]
      conv_lhs => rw [h]
      rw [Matrix.mul_neg, Matrix.neg_mul, hback]
    rw [hΓ, weakenedMeanField_neg]

/-- **NLM1's first charge-conjugation identity** `H_k(s'', -B) 𝖢 = 𝖢 H̄_k(s'', B)`. -/
theorem weakenedMeanField_inv_mul (hV : V * V' = 1) (t : κ' → ℂ) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ V V' t := by
  rw [barWeakenedMeanField, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul, hV, one_kronecker_one, Matrix.one_mul]

/-- **NLM1's second charge-conjugation identity** `H̄_k(s'', -B) 𝖢 = 𝖢 H_k(s'', B)`, for a charge
conjugation matrix with `𝖢² = ±1` (then `𝖢⁻¹ = ±𝖢`; NLM1's `𝖢 = iγ₂` has `𝖢² = -1`). -/
theorem barWeakenedMeanField_inv_mul (hV : V * V' = 1) (hVV : V * V = 1 ∨ V * V = -1)
    (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ V V'
        t * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t := by
  rcases hVV with hVV | hVV
  · have hVV' : V' = V := by
      calc V' = V * V * V' := by rw [hVV, Matrix.one_mul]
        _ = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    subst hVV'
    rw [barWeakenedMeanField, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hVV,
      one_kronecker_one, Matrix.mul_one]
    simp only [inv_inv]
  · have hVV' : V' = -V := by
      calc V' = -(V * V) * V' := by rw [hVV, neg_neg, Matrix.one_mul]
        _ = -V := by rw [Matrix.neg_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
    subst hVV'
    rw [barWeakenedMeanField, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hVV,
      kronecker_neg _ (1 : Matrix s s ℂ), one_kronecker_one, Matrix.mul_neg, Matrix.mul_one,
      kronecker_neg, Matrix.neg_mul, neg_neg]
    simp only [inv_inv]

end Bar


/-! ### Witness: the three-dimensional chamber spinors -/

section Witness

/-- **NLM1's charge conjugation of the three-dimensional chamber spinors** (NLM1 l.546–556,
[RN1, §2.1]; the witness of the hypotheses of `barWeakenedMeanField_eq`,
`barWeakenedMeanField_inv_mul`): for `γ_μ = σ₃ ⊗ σ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = σ₁ ⊗ 1 =
[[0, 1], [1, 0]]` is a spin involution (Hermitian, `γ₅² = 1`, `γ₅ γ_μ γ₅ = -γ_μ`);
`𝖢 = iγ₂ = diag(iσ₂, -iσ₂)` is real with `𝖢ᵀ = 𝖢⁻¹ = -𝖢`, `𝖢 (-γ_μᵀ) 𝖢⁻¹ = γ_μ` and
`𝖢 γ₅ᵀ 𝖢⁻¹ = -γ₅`; and `ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂` is a real symmetric involution with
`ϰ γ̄_μ ϰ = γ_μ` and `ϰ γ̄₅ ϰ = -γ₅` (the hypotheses of `conj_det_coarse_eq`). -/
theorem chamberChargeConj_spec :
    let γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)
    let Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 0 1 1 0
    let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)
    Γ.IsHermitian ∧ Γ * Γ = 1 ∧ (∀ μ, Γ * γ μ * Γ = -γ μ) ∧
      C = Complex.I • γ 1 ∧ C.map star = C ∧ Cᵀ = -C ∧ C * -C = 1 ∧ C * C = -1 ∧
      (∀ μ, C * (-(γ μ)ᵀ) * -C = γ μ) ∧ C * Γᵀ * -C = -Γ ∧
      (Γ * C).map star = Γ * C ∧ (Γ * C)ᵀ = Γ * C ∧ Γ * C * (Γ * C) = 1 ∧
      (∀ μ, Γ * C * (γ μ).map star * (Γ * C) = γ μ) ∧ Γ * C * Γ.map star * (Γ * C) = -Γ := by
  intro γ Γ C
  have hC : C = Complex.I • γ 1 := by
    simp only [C, γ, fromBlocks_smul, smul_zero, smul_neg, neg_smul]
  have hT : ∀ μ, (γ μ)ᵀ = (γ μ).map star := fun μ ↦ by
    ext i j
    rw [transpose_apply, map_apply, (isHermitian_fromBlocks_pauli μ).apply j i]
  have h11 : γ 1 * γ 1 = 1 := by
    simp only [γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, pauli_one_mul_pauli_one, fromBlocks_one]
  have hΓT : Γᵀ = Γ := by
    simp only [Γ, fromBlocks_transpose, transpose_zero, transpose_one]
  have h1Γ1 : γ 1 * Γ * γ 1 = -Γ := by
    simp only [γ, Γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, pauli_one_mul_pauli_one,
      fromBlocks_neg]
  have hΓ1Γ1 : Γ * γ 1 * (Γ * γ 1) = -1 := by
    simp only [γ, Γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, pauli_one_mul_pauli_one]
    rw [← fromBlocks_one, fromBlocks_neg, neg_zero]
  have h1μ : ∀ μ, γ 1 * (γ μ).map star * γ 1 = -γ μ := fun μ ↦ by
    have h := pauli_one_mul_map_star_mul_pauli_one μ
    have hneg : (-pauli μ).map star = -(pauli μ).map star := by
      ext i j
      simp
    simp only [γ]
    rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, hneg]
    simp only [Matrix.map_zero _ (star_zero ℂ), Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, h, neg_zero]
  have hΓΓ : Γ * Γ = 1 := by
    simp only [Γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
      fromBlocks_one]
  have hCC : C * C = -1 := by
    rw [hC, Matrix.smul_mul, Matrix.mul_smul, h11, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hΓbar : Γ.map star = Γ := by
    simp only [Γ, fromBlocks_map, Matrix.map_zero _ (star_zero ℂ), Matrix.map_one _ (star_zero ℂ)
      (star_one ℂ)]
  have hΓμ : ∀ μ, Γ * (γ μ).map star = -((γ μ).map star * Γ) := fun μ ↦ by
    simp only [γ, Γ, fromBlocks_map, Matrix.map_zero _ (star_zero ℂ), fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
      fromBlocks_neg, neg_zero]
    congr 1
    ext i j
    simp
  have hκμ : ∀ μ, Γ * C * (γ μ).map star * (Γ * C) = γ μ := fun μ ↦ by
    have hΓ1 : γ 1 * Γ = -(Γ * γ 1) := by
      simp only [γ, Γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, add_zero, zero_add, fromBlocks_neg, neg_zero, neg_neg]
    have e1 : γ 1 * (γ μ).map star * Γ = Γ * (γ 1 * (γ μ).map star) := by
      rw [Matrix.mul_assoc, ← neg_neg ((γ μ).map star * Γ), ← hΓμ, Matrix.mul_neg,
        ← Matrix.mul_assoc, hΓ1, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have e2 : Γ * γ 1 * (γ μ).map star * (Γ * γ 1) = -γ μ :=
      calc Γ * γ 1 * (γ μ).map star * (Γ * γ 1) = Γ * (γ 1 * (γ μ).map star * Γ) * γ 1 := by
            simp only [Matrix.mul_assoc]
        _ = Γ * (Γ * (γ 1 * (γ μ).map star)) * γ 1 := by rw [e1]
        _ = Γ * Γ * (γ 1 * (γ μ).map star * γ 1) := by simp only [Matrix.mul_assoc]
        _ = -γ μ := by rw [hΓΓ, Matrix.one_mul, h1μ]
    rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, e2, smul_neg,
      smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hκΓ : Γ * C * Γ.map star * (Γ * C) = -Γ := by
    rw [hΓbar, Matrix.mul_assoc Γ C Γ, ← Matrix.mul_assoc (Γ * (C * Γ)), Matrix.mul_assoc Γ,
      Matrix.mul_assoc C, hΓΓ, Matrix.mul_one, Matrix.mul_assoc, hCC, Matrix.mul_neg,
      Matrix.mul_one]
  refine ⟨?_, hΓΓ, fun μ ↦ ?_, hC, ?_, ?_, ?_, hCC, fun μ ↦ ?_, ?_, ?_, ?_, ?_, hκμ, hκΓ⟩
  · simp only [Γ, IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
  · simp only [Γ, γ, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, fromBlocks_neg, neg_zero, neg_neg]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [C, pauli]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [C, pauli]
  · rw [Matrix.mul_neg, hCC, neg_neg]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hT, hC, Matrix.smul_mul, Matrix.mul_smul,
      h1μ, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
  · simp only [hΓT, hC, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, h1Γ1, smul_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [C, Γ, pauli, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [C, Γ, pauli, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp only [hC, Matrix.mul_smul, Matrix.smul_mul, hΓ1Γ1, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]


variable (w : Fin 4 → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N] [NeZero K]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₁ Bc : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin 3 → ZMod N) → B₁)
  (M : ℝ) (J sc : ℕ) {κ' : Type*} [Fintype κ']
  [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ') (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (a b : ℝ)
  (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) (ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ)

/-- **The barred weakened mean field of the three-dimensional chamber spinors**: with
`γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = [[0, 1], [1, 0]]` and NLM1's `𝖢 = iγ₂ = diag(iσ₂, -iσ₂)`,
`𝖢⁻¹ = -𝖢`, NLM1's `H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢` is the weakened mean field of `-γᵀ`,
`γ₅ᵀ` at the data of `-B`, and `H̄_k(s'', -B) 𝖢 = 𝖢 H_k(s'', B)`. -/
theorem barWeakenedMeanField_chamber (t : κ' → ℂ) :
    barWeakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL a b z ψ
        (fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))
        (-fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) t =
      weakenedMeanField (fun μ ↦ -(fromBlocks (pauli μ) 0 0 (-pauli μ))ᵀ) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0)ᵀ X' π ψL⁻¹ a b z⁻¹ ψ⁻¹ t ∧
    barWeakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
        (fromBlocks 0 1 1 0) X' π ψL⁻¹ a b z⁻¹ ψ⁻¹
        (fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1))
        (-fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) t *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) =
      ((1 : Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) ((Fin 3 → ZMod N) × SignedPerm (Fin 3))
        ℂ) ⊗ₖ fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1)) *
        weakenedMeanField (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ p L ℓ₁ β₁ M sc
          (fromBlocks 0 1 1 0) X' π ψL a b z ψ t := by
  obtain ⟨-, -, -, -, -, -, hCC, hCC', hγC, hΓC, -⟩ := chamberChargeConj_spec
  exact ⟨barWeakenedMeanField_eq _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL a b z ψ hCC hγC
      (Or.inr hΓC) t,
    barWeakenedMeanField_inv_mul _ w ρ p L ℓ₁ β₁ M sc _ X' π ψL a b z ψ hCC
      (Or.inr hCC') t⟩

end Witness

end AffineSignedPerm
