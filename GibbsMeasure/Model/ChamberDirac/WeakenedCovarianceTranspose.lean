/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedChargeConjugation
public import GibbsMeasure.Model.ChamberDirac.PerturbationTranspose

/-!
# Transposes of the weakened coarse covariance

NLM1 §7, the transpose identities for the fermion kernels (QED3.tex:12461–12464 at 31a47c5), at
the coarse covariance: transposition carries the weakened coarse covariance `Γ_k(s'', B)`
(`weakenedCovariance`, FBM1 eq:local-coarse-families) of the spin matrices `γ_μ`, `Γ` and the
complex data `z`, `ψ`, `ψ_L` to the one of `-γ_μᵀ`, `Γᵀ` at the inverted data `z⁻¹`, `ψ⁻¹`,
`ψ_L⁻¹` (the data of `-B`, as in `barWeakenedMeanField`).

* `transpose_blockLiftUnits_mul_mul_blockAverageUnits'`: `(Q♯(ψ) P Q(ψ))ᵀ = Q♯(ψ⁻¹) Pᵀ Q(ψ⁻¹)` for
  blocks of one size and any coarse `P`; `transpose_blockAverageUnits_mul_mul_blockLiftUnits`:
  `(Q(ψ) S Q♯(ψ))ᵀ = Q(ψ⁻¹) Sᵀ Q♯(ψ⁻¹)`.
* `transpose_blockPullback`, `chartFoldLinkField_inv`, `transpose_chartBlockedChamberDiracC`.
* `transpose_penalizedOperatorC`, `transpose_chartPenalizedOperatorC`:
  `F(γ, Γ; ψ_L, z, ψ)ᵀ = F(-γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`, and the same for the local operators `F_y`.
* `transpose_coarsePenaltyInverse`: `𝓑(S, P)ᵀ = 𝓑(Sᵀ, Pᵀ)` for commuting `S`, `P`.
* `transpose_weakenedCovariance`: `Γ(t; γ, Γ; ψ_L, z, ψ)ᵀ = Γ(t; -γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Block sandwiches -/

section Block

variable {V B s : Type*} [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq s] [Fintype s]
  (β : V → B)

/-- **The transpose of a fine block sandwich**: for blocks of `N ≠ 0` sites and any coarse `P`,
`(Q♯(ψ) P Q(ψ))ᵀ = Q♯(ψ⁻¹) Pᵀ Q(ψ⁻¹)` (`transpose_blockLiftUnits_mul_mul_blockAverageUnits` is
the case `Pᵀ = P`). -/
theorem transpose_blockLiftUnits_mul_mul_blockAverageUnits' (ψ : V → ℂˣ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (P : Matrix (B × s) (B × s) ℂ) :
    (blockLiftUnits (s := s) β ψ * P * blockAverageUnits β ψ)ᵀ =
      blockLiftUnits β (fun v ↦ (ψ v)⁻¹) * Pᵀ * blockAverageUnits β (fun v ↦ (ψ v)⁻¹) := by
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
  rw [transpose_mul, transpose_mul, h2, hL]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel₀ hN', one_smul, Matrix.mul_assoc]

omit [Fintype B] in
/-- **The transpose of a coarse block sandwich**: for blocks of `N ≠ 0` sites and any fine `S`,
`(Q(ψ) S Q♯(ψ))ᵀ = Q(ψ⁻¹) Sᵀ Q♯(ψ⁻¹)`. -/
theorem transpose_blockAverageUnits_mul_mul_blockLiftUnits (ψ : V → ℂˣ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (S : Matrix (V × s) (V × s) ℂ) :
    (blockAverageUnits (s := s) β ψ * S * blockLiftUnits β ψ)ᵀ =
      blockAverageUnits β (fun v ↦ (ψ v)⁻¹) * Sᵀ * blockLiftUnits β (fun v ↦ (ψ v)⁻¹) := by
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
  rw [transpose_mul, transpose_mul, h2, hL]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [inv_mul_cancel₀ hN', one_smul, Matrix.mul_assoc]

end Block

/-! ### Block pullbacks and the chart link field -/

section Pullback

variable {n : ℕ} {X Y s B : Type*} [DecidableEq B]

/-- **Block pullbacks commute with transposition.** -/
theorem transpose_blockPullback (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (blockPullback e β P)ᵀ = blockPullback e β Pᵀ := by
  ext i j
  simp only [transpose_apply, blockPullback_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

/-- **The pulled-back link field commutes with inversion.** -/
theorem chartFoldLinkField_inv {K : ℕ} {G : Type*} [DivisionMonoid G] [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (a J sc : ℕ) (k : Fin (n + 1) → ZMod K)
    (u : CubicalCell X (Fin (n + 1)) 1 → G) :
    chartFoldLinkField q a J sc k u⁻¹ = (chartFoldLinkField q a J sc k u)⁻¹ := by
  funext b
  simp only [chartFoldLinkField, Pi.inv_apply]
  split_ifs
  · rfl
  · rfl
  · exact inv_one.symm

end Pullback

/-! ### The penalized operators -/

section Penalized

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The transpose of the complex local operator of a corner** on the auxiliary torus: for means
commuting with the involution, `F_y(γ, Γ; z, P₁, P_L)ᵀ = F_y(-γᵀ, Γᵀ; z⁻¹, P₁ᵀ, P_Lᵀ)`. -/
theorem transpose_chartBlockedChamberDiracC (k : Fin (n + 1) → ZMod K)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * P₁ =
        P₁ * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ))
    (hL : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * P_L =
        P_L * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ))
    (c : Bool × Bool → ℂ) :
    (chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c)ᵀ =
      chartBlockedChamberDiracC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ M J sc k z⁻¹ Γᵀ P₁ᵀ P_Lᵀ c := by
  rw [chartBlockedChamberDiracC, chartBlockedChamberDiracC]
  refine (transpose_blockedChamberDiracC w ρ _ M γ _ ?_ ?_ c).trans ?_
  · rw [← blockPullback_kronecker_one_mul, h₁, blockPullback_mul_kronecker_one]
  · rw [← blockPullback_kronecker_one_mul, hL, blockPullback_mul_kronecker_one]
  · rw [transpose_one_kronecker, transpose_blockPullback, transpose_blockPullback,
      ← chartFoldLinkField_inv]

/-- **The transpose of the penalized operator at a complex connection**: for blocks of `N₁ ≠ 0`
chamber sites, `F(γ, Γ; ψ_L, z, ψ)ᵀ = F(-γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`. -/
theorem transpose_penalizedOperatorC {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (cf : Bool × Bool → ℂ) :
    (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf)ᵀ =
      penalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ p β₁ M Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹ cf := by
  change _ = penalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ p β₁ M Γᵀ π (fun e ↦ (ψL e)⁻¹) z⁻¹
    (fun v ↦ (ψ v)⁻¹) cf
  rw [penalizedOperatorC, penalizedOperatorC]
  refine (transpose_blockedChamberDiracC w ρ p M γ z ?_ ?_ cf).trans ?_
  · rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc,
      ← blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β₁)
      (P₀ := blockMeanUnits (s := s) π ψL) ψ (kronecker_one_mul_blockMeanUnits π ψL Γ)
  · rw [transpose_one_kronecker, blockLiftUnits_mul_blockAverageUnits,
      blockLiftUnits_mul_blockAverageUnits, transpose_blockMeanUnits,
      transpose_blockLiftUnits_mul_mul_blockAverageUnits' _ ψ hN0 hN, transpose_blockMeanUnits]

/-- **The transpose of the local operators of the penalized operator**: for blocks of `N₁ ≠ 0`
chamber sites, `F_y(γ, Γ; ψ_L, z, ψ)ᵀ = F_y(-γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`. -/
theorem transpose_chartPenalizedOperatorC {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (cf : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod K) :
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k)ᵀ =
      chartPenalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ β₁ M J sc Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹ cf k := by
  change _ = chartPenalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ β₁ M J sc Γᵀ π
    (fun e ↦ (ψL e)⁻¹) z⁻¹ (fun v ↦ (ψ v)⁻¹) cf k
  rw [chartPenalizedOperatorC, chartPenalizedOperatorC]
  refine (transpose_chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc Γ z k ?_ ?_ cf).trans ?_
  · rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc,
      ← blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc]
  · exact kronecker_one_mul_blockLiftUnits_mul_mul_blockAverageUnits (β := β₁)
      (P₀ := blockMeanUnits (s := s) π ψL) ψ (kronecker_one_mul_blockMeanUnits π ψL Γ)
  · rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits,
      transpose_blockMeanUnits, transpose_blockLiftUnits_mul_mul_blockAverageUnits' _ ψ hN0 hN,
      transpose_blockMeanUnits]

end Penalized

/-! ### The coarse penalty inverse -/

/-- **The transpose of the coarse penalty inverse**: for commuting `S`, `P`,
`𝓑(S, P)ᵀ = 𝓑(Sᵀ, Pᵀ)`. -/
theorem transpose_coarsePenaltyInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S P : Matrix ι ι ℂ} (hSP : S * P = P * S) (b c y : ℝ) :
    (coarsePenaltyInverse S P b c y)ᵀ = coarsePenaltyInverse Sᵀ Pᵀ b c y := by
  rw [coarsePenaltyInverse, coarsePenaltyInverse, transpose_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [transpose_smul, transpose_penaltyPiece (by rw [Matrix.mul_one, Matrix.one_mul]) hSP,
    transpose_one]

/-! ### The weakened coarse covariance -/

section Covariance

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The transpose of the weakened coarse covariance** (NLM1's `Γ_k(s'', B)`; toward the
transpose identities of NLM1 §7, QED3.tex:12461–12464 at 31a47c5): for blocks of `N₁ ≠ 0` chamber
sites, `Γ(t; γ, Γ; ψ_L, z, ψ)ᵀ = Γ(t; -γᵀ, Γᵀ; ψ_L⁻¹, z⁻¹, ψ⁻¹)`. -/
theorem transpose_weakenedCovariance {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v.1 = e} = N₁)
    (t : κ' → ℂ) :
    (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t)ᵀ =
      weakenedCovariance (fun μ ↦ -(γ μ)ᵀ) w ρ p L ℓ₁ β₁ M sc Γᵀ X' π ψL⁻¹ a b c z⁻¹ ψ⁻¹ t := by
  have hsand : ∀ S, (blockAverageUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * S *
        blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ)ᵀ =
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ⁻¹ * Sᵀ *
          blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            ψ⁻¹ :=
    transpose_blockAverageUnits_mul_mul_blockLiftUnits _ ψ hN0 hN
  have hP : (blockMeanUnits (s := s) π ψL)ᵀ = blockMeanUnits π ψL⁻¹ := transpose_blockMeanUnits π ψL
  have h𝓑 : (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0)ᵀ =
      coarsePenaltyInverse (1 ⊗ₖ Γᵀ) (blockMeanUnits (s := s) π ψL⁻¹) b c 0 := by
    rw [transpose_coarsePenaltyInverse (kronecker_one_mul_blockMeanUnits π ψL Γ),
      ← kroneckerMap_transpose, transpose_one, hP]
  have hR : (fun k : Fin (n + 1) → ZMod K ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M
      (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) k)ᵀ) =
        chartPenalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc
          Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹ (blockPenaltyCoeffs a b c 0) :=
    funext fun k ↦ transpose_chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M _ sc Γ π ψL z ψ hN0 hN _ k
  have hS : (weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
        (blockPenaltyCoeffs a b c 0))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) X') t)ᵀ =
        weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc
            Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹ (blockPenaltyCoeffs a b c 0))
          (penalizedOperatorC (fun μ ↦ -(γ μ)ᵀ) w ρ p β₁ M Γᵀ π ψL⁻¹ z⁻¹ ψ⁻¹
            (blockPenaltyCoeffs a b c 0)) X') t := by
    rw [transpose_weakenedSum]
    simp only [transpose_perturbedPolymerKernelSym, hR,
      transpose_penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ hN0 hN]
  have hY : ∀ (A : Matrix (B₁ × s) (B₁ × s) ℂ)
      (Q₀ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (S₀ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
      (Q₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ),
      (A * Q₀ * S₀ * Q₁ * A)ᵀ = Aᵀ * (Q₀ * S₀ * Q₁)ᵀ * Aᵀ := fun A Q₀ S₀ Q₁ ↦ by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [weakenedCovariance, weakenedCovariance, transpose_add, h𝓑]
  refine congrArg (coarsePenaltyInverse (1 ⊗ₖ Γᵀ) (blockMeanUnits (s := s) π ψL⁻¹) b c 0 + ·) ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  refine congrArg (((a * b ^ 2 : ℝ) : ℂ) • ·) ?_
  rw [hY, hsand, hS, h𝓑]
  simp only [Matrix.mul_assoc]

end Covariance

end AffineSignedPerm
