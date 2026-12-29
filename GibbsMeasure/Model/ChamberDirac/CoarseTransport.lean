/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain
public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansionGauge

/-!
# FBM1's transported coarse projection

FBM1 §4.2 (FBM1.tex l.1488–1500): at a complex connection `A` the `L`-block mean of the coarse
lattice of step `k` carries the transports `U_A(z', z) = e^{i q τ A(z', z)}` from the centre `z'`
of the `L`-block to the coarse site `z`,
`(P_L(A) v)(z) = U_A(z', z)⁻¹ L^{-d} ∑_{z'' ∈ B(z')} U_A(z', z'') v(z'')`, that is
`P_L(A) = blockMeanUnits βL U_A`. The nested phases of depth `k + 1` are those of depth `k` plus
the contour average from the centre of the block of side `L^{k+1}` to that of side `L^k`
(`nestedPhaseMap_succ_apply`), so when that contour average is a function `T A` of the coarse site
the block maps of depth `k + 1` are those of depth `k` times the diagonal of `U_A = e^{i q T A}`,
and the untransported mean `Π` is conjugated into `P_L(A)`.

## Main results

* `nestedPhaseMap_succ_apply`: `τ_{k+1} A (v) = τ_k A (v) + τ A(c_{k+1}, c_k)`.
* `localDeterminant_blockMean_one_mul_comp`: the local determinant term with the block maps of the
  phases `φ · (U ∘ β₁)` and the mean `Π` equals that with the block maps of `φ` and the mean
  `blockMeanUnits βL U` (`localDeterminant_conj_conj` by the diagonal of `U`); the fine means
  `𝒬♯ 𝒬`, `𝒬♯ P 𝒬` agree (`blockLiftUnits_mul_blockAverageUnits_mul_comp`,
  `blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp`), so do the polymer
  propagators (`blockedPropagatorC_eq_of_mul_eq`).
* `localDeterminantC_succ_blockMean_one_eq`: reduction of the identification of the carrier's
  `Ẽ` at depth `k + 1` with `Π` (`localDeterminantC`) with FBM1's `Ẽ` at depth `k` with the
  transported `P_L(A)` to the factorization `τ_{k+1} A = τ_k A + T A ∘ β₁` of the phases.
* `coarseTransportMap`: FBM1's transports `τ A(z', z)` of the coarse sites of the torus
  (`coarseTransportMap_gradient`: on a gradient they telescope to `λ(c_z) - λ(c'_z)`);
  `nestedPhaseMap_succ_torusLift_apply`: the factorization on the torus with the lift `torusLift`
  and the unit blocks `torusCoarse (L^k) N₁`.
* `localDeterminantC_succ_torusLift_eq`: on the torus, the carrier's `Ẽ` at depth `k + 1` with `Π`
  is FBM1's `Ẽ` of step `k`: `localDeterminantC` at depth `k` (block maps `𝒬_k(A)`, `𝒬♯_k(A)`)
  with FBM1's `P_L(A) = blockMeanUnits (torusCoarse L N') e^{i q τ A(z', z)}`.
* FBM1 Proposition 6.1 (analyticity, activity bound) and the small-field core of Proposition 6.2
  at FBM1's objects: `exists_analyticOnNhd_localDeterminantC_coarseTransportMap`,
  `exists_norm_symmetrizedTerm_localDeterminantC_coarseTransportMap_add_sub_le` (the compressed
  penalty pieces and the fine means under the change of frame:
  `blockLiftUnits_mul_penaltyPiece_blockMean_one_mul_blockAverageUnits_mul_comp`).
* `coarseDetC_succ_blockMean_one_eq`, `coarseDetC_succ_torusLift_eq`: FBM1's `δZ_k(A)` with
  `P_L(A)` is the coarse determinant at depth `k + 1` with `Π`
  (`det_smul_one_add_smul_conj_sub_mul`).
* `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap`: the first identity of
  FBM1 (eq:local-determinant-quotient) at FBM1's objects, at a locally gauge-trivial connection:
  `δZ_{k₀}(A) = e^{c_k^d n_k + ∑_Z Ẽ_{k₀}(Z, A)}`, with the torus witnesses of the block
  hypotheses (`isTorusBlocks_torusCoarse_torusCoarse`, `blockIndex_pow_succ_torusLift`,
  `torusCoarse_torusCoarse_torusCast`), the `A`-independent prefactor
  (`det_smul_one_add_smul_blockMeanUnits`) and its value `det (b + b_L Π) = e^{c_k^d n_k}`
  (`det_smul_one_add_smul_blockMeanUnits_eq_pow`,
  `det_smul_one_add_smul_blockMeanUnits_torusCoarse`).

## References

* FBM1: *Chamber fermion locality and local integration*, §1, §4.2 (block-algebra), §6.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian Complex
open scoped Kronecker

namespace AffineSignedPerm

/-! ### The nested phases one level up -/

section Nested

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ)
  (lift : X → Fin (n + 1) → ℤ)

/-- **The nested phases of depth `k + 1`** are those of depth `k` plus the contour average
`τ A(c_{k+1}, c_k)` from the centre `c_{k+1}` of the block of side `L^{k+1}` of the site to the
centre `c_k` of its block of side `L^k` (FBM1's transport `U_A(z', z) = e^{i q τ A(z', z)}`). -/
theorem nestedPhaseMap_succ_apply (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (v : X × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L (k + 1) lift A v = nestedPhaseMap p L k lift A v +
      (contourSumₗ (fun ν ↦ p (Pi.single ν 1))
        (p (blockCenter (L ^ (k + 1)) (blockIndex (L ^ (k + 1)) (lift v.1))))
        (blockCenter (L ^ k) (blockIndex (L ^ k) (lift v.1)) -
          blockCenter (L ^ (k + 1)) (blockIndex (L ^ (k + 1)) (lift v.1)))).complexExtend
        (latticeLinkField A) := by
  simp only [nestedPhaseMap_apply, LinearMap.complexExtend_apply, nestedContourSumₗ,
    sum_range_succ, LinearMap.add_apply, ofReal_add]
  ring

end Nested

/-! ### The block maps under a coarse change of frame -/

section Frame

variable {V B₁ B s : Type*} [Fintype V] [Fintype B₁] [DecidableEq B₁]
  [DecidableEq B] [Fintype s] [DecidableEq s]

/-- The diagonal of a coarse frame commutes with the coarse spin matrices `1 ⊗ Γ`. -/
theorem diagonal_mul_kronecker_one_mul_diagonal_inv (U : B₁ → ℂˣ) (Γ : Matrix s s ℂ) :
    diagonal (fun e : B₁ × s ↦ (U e.1 : ℂ)) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) *
        diagonal (fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) = (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ := by
  ext a c
  rw [mul_diagonal, diagonal_mul, kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h
  · rw [h, mul_comm (U c.1 : ℂ), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
  · simp

/-- **A coarse change of frame of the phases transports the coarse mean** (FBM1
(block-algebra)): the local determinant term with the block maps of the phases `φ · (U ∘ β₁)`
and the untransported mean `Π = blockMean βL 1` is that with the block maps of `φ` and the
transported mean `blockMeanUnits βL U = diag(U)⁻¹ Π diag(U)`. -/
theorem localDeterminant_blockMean_one_mul_comp (β₁ : V → B₁) (βL : B₁ → B) (Γ : Matrix s s ℂ)
    (b c ab2 : ℝ) (φ : V → ℂˣ) (U : B₁ → ℂˣ) (G : ℝ → Matrix (V × s) (V × s) ℂ) :
    localDeterminant ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean (s := s) βL 1) b c ab2
        (blockAverageUnits β₁ fun v ↦ φ v * U (β₁ v))
        (blockLiftUnits β₁ fun v ↦ φ v * U (β₁ v)) G =
      localDeterminant ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits βL U) b c ab2
        (blockAverageUnits β₁ φ) (blockLiftUnits β₁ φ) G := by
  classical
  have hD := diagonal_mul_diagonal_inv (s := s) U
  have hD' : (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (U e)⁻¹
  have h := localDeterminant_conj_conj ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits βL U) b c ab2
    (blockAverageUnits β₁ φ) (blockLiftUnits β₁ φ) G (Matrix.mul_one 1) hD hD'
  have e2 : (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) * blockMeanUnits βL U *
      (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) = blockMean βL 1 := by
    rw [blockMeanUnits_eq_mul]
    simp only [← Matrix.mul_assoc]
    rw [hD, Matrix.one_mul, Matrix.mul_assoc, hD, Matrix.mul_one]
  have e5 : (fun y ↦ (1 : Matrix (V × s) (V × s) ℂ) * G y * 1) = G := by
    funext y
    rw [Matrix.one_mul, Matrix.mul_one]
  rw [diagonal_mul_kronecker_one_mul_diagonal_inv, e2, Matrix.mul_one, Matrix.one_mul, e5] at h
  rw [blockAverageUnits_mul_comp, blockLiftUnits_mul_comp]
  exact h

/-- **A coarse change of frame transports the coarse mean in the integrand** (the integrand form
of `localDeterminant_blockMean_one_mul_comp`, pointwise in `y`). -/
theorem trace_localDeterminant_integrand_blockMean_one_mul_comp (β₁ : V → B₁) (βL : B₁ → B)
    (Γ : Matrix s s ℂ) (b c y : ℝ) (φ : V → ℂˣ) (U : B₁ → ℂˣ) (G : Matrix (V × s) (V × s) ℂ) :
    (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) *
      (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean (s := s) βL 1) b c y *
        blockAverageUnits (s := s) β₁ (fun v ↦ φ v * U (β₁ v)) * G *
        blockLiftUnits (s := s) β₁ (fun v ↦ φ v * U (β₁ v)) *
        coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean (s := s) βL 1) b c y)).trace =
      (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) *
        (coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) βL U) b c y *
          blockAverageUnits (s := s) β₁ φ * G * blockLiftUnits (s := s) β₁ φ *
          coarsePenaltyInverse ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits (s := s) βL U) b c
            y)).trace := by
  classical
  have hD := diagonal_mul_diagonal_inv (s := s) U
  have hD' : (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (U e)⁻¹
  have h := trace_localDeterminant_integrand_conj_conj ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
    (blockMeanUnits βL U) b c y (blockAverageUnits β₁ φ) (blockLiftUnits β₁ φ) G
    (Matrix.mul_one 1) hD hD'
  have e2 : (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) * blockMeanUnits βL U *
      (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) = blockMean βL 1 := by
    rw [blockMeanUnits_eq_mul]
    simp only [← Matrix.mul_assoc]
    rw [hD, Matrix.one_mul, Matrix.mul_assoc, hD, Matrix.mul_one]
  rw [diagonal_mul_kronecker_one_mul_diagonal_inv, e2] at h
  simp only [Matrix.mul_one, Matrix.one_mul] at h
  rw [blockAverageUnits_mul_comp, blockLiftUnits_mul_comp]
  exact h

/-- The fine means of the block maps of `φ · (U ∘ β₁)` with `Π` are those of `φ` with the
transported mean: `𝒬♯ 𝒬` is unchanged and `𝒬♯ Π 𝒬 = 𝒬♯_φ (blockMeanUnits βL U) 𝒬_φ`. -/
theorem blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp (β₁ : V → B₁)
    (βL : B₁ → B) (φ : V → ℂˣ) (U : B₁ → ℂˣ) :
    blockLiftUnits (s := s) β₁ (fun v ↦ φ v * U (β₁ v)) * blockMean βL 1 *
        blockAverageUnits β₁ (fun v ↦ φ v * U (β₁ v)) =
      blockLiftUnits β₁ φ * blockMeanUnits βL U * blockAverageUnits β₁ φ := by
  simp only [blockLiftUnits_mul_comp, blockAverageUnits_mul_comp, blockMeanUnits_eq_mul,
    Matrix.mul_assoc]

/-- The fine mean `𝒬♯ 𝒬` of the block maps is unchanged by a coarse change of frame. -/
theorem blockLiftUnits_mul_blockAverageUnits_mul_comp (β₁ : V → B₁) (φ : V → ℂˣ) (U : B₁ → ℂˣ) :
    blockLiftUnits (s := s) β₁ (fun v ↦ φ v * U (β₁ v)) *
        blockAverageUnits β₁ (fun v ↦ φ v * U (β₁ v)) =
      blockLiftUnits β₁ φ * blockAverageUnits β₁ φ := by
  have hD' : (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (U e)⁻¹
  rw [blockLiftUnits_mul_comp, blockAverageUnits_mul_comp, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), hD', Matrix.one_mul]

/-- The compressed penalty pieces of the block maps of `φ · (U ∘ β₁)` with the coarse mean `Π`
are those of `φ` with the transported mean `blockMeanUnits βL U`. -/
theorem blockLiftUnits_mul_penaltyPiece_blockMean_one_mul_blockAverageUnits_mul_comp
    (β₁ : V → B₁) (βL : B₁ → B) (Γ : Matrix s s ℂ) (φ : V → ℂˣ) (U : B₁ → ℂˣ)
    (a : Bool × Bool) :
    blockLiftUnits (s := s) β₁ (fun v ↦ φ v * U (β₁ v)) *
        penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 (blockMean βL 1) a *
        blockAverageUnits β₁ (fun v ↦ φ v * U (β₁ v)) =
      blockLiftUnits β₁ φ * penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 (blockMeanUnits βL U) a *
        blockAverageUnits β₁ φ := by
  have hD := diagonal_mul_diagonal_inv (s := s) U
  have hD' : (diagonal fun e : B₁ × s ↦ (((U e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : B₁ × s ↦ (U e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (U e)⁻¹
  have hS := diagonal_mul_kronecker_one_mul_diagonal_inv (fun e ↦ (U e)⁻¹) Γ
  simp only [inv_inv] at hS
  have h := penaltyPiece_conj_of_mul_eq_one hD' hD ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1
    (blockMean βL 1) a
  rw [hS, Matrix.mul_one, hD', ← blockMeanUnits_eq_mul] at h
  rw [blockLiftUnits_mul_comp, blockAverageUnits_mul_comp, h]
  simp only [Matrix.mul_assoc]

end Frame


/-! ### The carrier's local determinant term one level up -/

section Carrier

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- The polymer propagators see the block maps only through the fine means `𝒬♯ 𝒬`, `𝒬♯ P 𝒬`. -/
theorem blockedPropagatorC_eq_of_mul_eq {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [Fintype B₁]
    (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (a b bL : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    {Q Q₂ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' Q₂' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ}
    {P P₂ : Matrix (B₁ × s) (B₁ × s) ℂ} (h₁ : Q' * Q = Q₂' * Q₂)
    (h₂ : Q' * P * Q = Q₂' * P₂ * Q₂) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q Q' P X' Z =
      blockedPropagatorC γ w ρ p L ℓ₁ M sc Γ a b bL z Q₂ Q₂' P₂ X' Z := by
  funext y
  simp only [blockedPropagatorC, h₁, h₂]

/-- **Reduction of FBM1's identification of the local determinant term one level up**
(Divergences DEF-TAU): if the nested phases of depth `k + 1` are those of depth `k` plus a function
`T A` of the unit blocks (`hT`; FBM1's contour average `τ A(z', z)` of the coarse site,
`nestedPhaseMap_succ_apply`), the carrier's term at depth `k + 1` with the untransported coarse
mean `Π = blockMean βL 1` (`localDeterminantC`) is FBM1's term at depth `k`: the block maps
`𝒬_k(A)`, `𝒬♯_k(A)` of the phases `φ_A = e^{i q τ_k A}` and the transported coarse mean
`P_L(A) = blockMeanUnits βL U_A`, `U_A = e^{i q T A}`. The torus instance is
`localDeterminantC_succ_torusLift_eq` (`hT` = `nestedPhaseMap_succ_torusLift_apply`). -/
theorem localDeterminantC_succ_blockMean_one_eq {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ B : Type*} [DecidableEq B₁]
    [Fintype B₁] [DecidableEq B] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (βL : B₁ → B) (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) (k : ℕ)
    (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (T : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) → B₁ → ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (hT : ∀ v, nestedPhaseMap p L (k + 1) lift A v =
      nestedPhaseMap p L k lift A v + T A (β₁ v.1)) :
    localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q (k + 1) lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
        (blockMean βL 1) X' Z A =
      localDeterminantC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ)
        (blockMeanUnits βL (expPhaseC q T A)) X' Z A := by
  have hψ : expPhaseC q (nestedPhaseMap p L (k + 1) lift) A = fun v ↦
      expPhaseC q (nestedPhaseMap p L k lift) A v * expPhaseC q T A (β₁ v.1) := by
    funext v
    ext
    simp only [coe_expPhaseC, Units.val_mul, hT, mul_add, Complex.exp_add]
  have h₁ := blockLiftUnits_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  have h₂ := blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) βL
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  unfold localDeterminantC
  rw [hψ, blockedPropagatorC_eq_of_mul_eq γ w ρ p L ℓ₁ M sc Γ _ b bL (expLinkC q A) h₁ h₂ X' Z]
  exact localDeterminant_blockMean_one_mul_comp _ βL Γ b bL _ _ _ _

/-- The integrand form of `localDeterminantC_succ_blockMean_one_eq`: the integrand of the
carrier's term at depth `k + 1` with `Π = blockMean βL 1` is that of FBM1's term at depth `k`
with the transported mean `blockMeanUnits βL U_A`, pointwise in `y`. -/
theorem localDeterminantIntegrandC_succ_blockMean_one_eq {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ B : Type*} [DecidableEq B₁]
    [Fintype B₁] [DecidableEq B] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (βL : B₁ → B) (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) (k : ℕ)
    (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (T : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) → B₁ → ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (hT : ∀ v, nestedPhaseMap p L (k + 1) lift A v =
      nestedPhaseMap p L k lift A v + T A (β₁ v.1)) :
    localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q (k + 1) lift
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean βL 1) X' Z A =
      localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMeanUnits βL (expPhaseC q T A)) X' Z A := by
  have hψ : expPhaseC q (nestedPhaseMap p L (k + 1) lift) A = fun v ↦
      expPhaseC q (nestedPhaseMap p L k lift) A v * expPhaseC q T A (β₁ v.1) := by
    funext v
    ext
    simp only [coe_expPhaseC, Units.val_mul, hT, mul_add, Complex.exp_add]
  have h₁ := blockLiftUnits_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  have h₂ := blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) βL
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  funext y
  unfold localDeterminantIntegrandC
  rw [hψ, blockedPropagatorC_eq_of_mul_eq γ w ρ p L ℓ₁ M sc Γ _ b bL (expLinkC q A) h₁ h₂ X' Z]
  exact trace_localDeterminant_integrand_blockMean_one_mul_comp _ βL Γ b bL y _ _ _

end Carrier


/-! ### FBM1's transports on the torus -/

section Torus

open ZMod EuclideanSpace

/-- **The block of the integer lift is the lift of the block**: on the torus `(ℤ/a N₁)^ι`,
`⌊torusLift x / a⌋ = torusLift (torusCoarse a N₁ x)`. -/
theorem blockIndex_torusLift_eq_torusLift_torusCoarse {ι : Type*} {a N₁ : ℕ}
    [NeZero (a * N₁)] (x : ι → ZMod (a * N₁)) :
    blockIndex a (torusLift x) = torusLift (torusCoarse a N₁ x) := by
  funext μ
  have hlt : (x μ).val / a < N₁ := Nat.div_lt_of_lt_mul (ZMod.val_lt (x μ))
  simp only [blockIndex, torusLift_apply, torusCoarse, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
    Int.natCast_div]

/-- **The coarse blocks of the torus are aligned blocks**: `torusCoarse a N₁` on `(ℤ/a N₁)^ι` has
the blocks of side `a` as fibres. -/
theorem isTorusBlocks_torusCoarse {ι : Type*} (a N₁ : ℕ) [NeZero (a * N₁)] :
    IsTorusBlocks a (torusCoarse (ι := ι) a N₁) := by
  refine ⟨dvd_mul_right a N₁, fun x x' ↦ ?_⟩
  simp only [torusCoarse, funext_iff]
  refine forall_congr' fun ν ↦ ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (x ν))),
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (x' ν)))]

/-- **The `L`-blocks of the coarse torus are aligned blocks of the fine torus**: on
`(ℤ/a L N')^ι`, `torusCoarse L N' ∘ torusCoarse a (L N')` has the blocks of side `L a` as
fibres. -/
theorem isTorusBlocks_torusCoarse_torusCoarse {ι : Type*} (a L N' : ℕ) [NeZero (a * (L * N'))]
    [NeZero (L * N')] :
    IsTorusBlocks (L * a) fun x : ι → ZMod (a * (L * N')) ↦
      torusCoarse L N' (torusCoarse a (L * N') x) := by
  refine ⟨⟨N', by ring⟩, fun x x' ↦ ?_⟩
  have hv (y : ι → ZMod (a * (L * N'))) (ν : ι) :
      (torusCoarse a (L * N') y ν).val = (y ν).val / a := by
    simp only [torusCoarse, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (y ν)))]
  refine ((isTorusBlocks_torusCoarse L N').2 _ _).trans (forall_congr' fun ν ↦ ?_)
  rw [hv, hv, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm a L]

/-- **The block of side `L^{k+1}` of the integer lift** is the lift of the `L`-block of the coarse
torus: on `(ℤ/L^k L N')^ι`,
`⌊torusLift x / L^{k+1}⌋ = torusLift (torusCoarse L N' (torusCoarse (L^k) (L N') x))`. -/
theorem blockIndex_pow_succ_torusLift {ι : Type*} {L N' : ℕ} (k : ℕ) [NeZero (L ^ k * (L * N'))]
    [NeZero (L * N')] (x : ι → ZMod (L ^ k * (L * N'))) :
    blockIndex (L ^ (k + 1)) (torusLift x) =
      torusLift (torusCoarse L N' (torusCoarse (L ^ k) (L * N') x)) := by
  rw [pow_succ, blockIndex_mul, blockIndex_torusLift_eq_torusLift_torusCoarse,
    blockIndex_torusLift_eq_torusLift_torusCoarse]

/-- **Blocking twice commutes with the reduction**: for `z ∈ ℤ^ι`, the `L`-block of the coarse
block of `z mod L^k L N'` is `⌊z / L^{k+1}⌋ mod N'`. -/
theorem torusCoarse_torusCoarse_torusCast {ι : Type*} {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ)
    (z : ι → ℤ) :
    torusCoarse L N' (torusCoarse (L ^ k) (L * N') (torusCast (L ^ k * (L * N')) z)) =
      torusCast N' (blockIndex (L ^ (k + 1)) z) := by
  change torusCoarse L N' (torusCoarse (L ^ k) (L * N')
    (fun i ↦ (z i : ZMod (L ^ k * (L * N'))))) = _
  rw [torusCoarse_intCast, torusCoarse_intCast, pow_succ, blockIndex_mul]
  rfl

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ)

/-- **FBM1's transports of the coarse sites** `τ A(z', z)` (FBM1.tex l.1488–1494): for a coarse
site `z` of the torus `(ℤ/N₁)^{n+1}` of the blocks of side `L^k`, the contour average of the complex
connection `A` from the centre `z'` of its block of side `L^{k+1}` to its centre `z`
(`blockCenter (L^k) z` in the fine lattice). FBM1's `U_A(z', z) = e^{i q τ A(z', z)}` are
`expPhaseC q (coarseTransportMap p L k N₁) A`. -/
def coarseTransportMap (N₁ : ℕ) :
    (CubicalCell X (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ] ((Fin (n + 1) → ZMod N₁) → ℂ) :=
  LinearMap.pi fun z ↦ (contourSumₗ (fun ν ↦ p (Pi.single ν 1))
      (p (blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z))))
      (blockCenter (L ^ k) (torusLift z) -
        blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)))).complexExtend.comp
    (LinearMap.funLeft ℂ ℂ fun l : LatticeLink X (Fin (n + 1)) ↦
      CubicalCell.linkEquiv (l.site, l.dir))

theorem coarseTransportMap_apply (N₁ : ℕ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (z : Fin (n + 1) → ZMod N₁) :
    coarseTransportMap p L k N₁ A z = (contourSumₗ (fun ν ↦ p (Pi.single ν 1))
      (p (blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z))))
      (blockCenter (L ^ k) (torusLift z) -
        blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)))).complexExtend
      (latticeLinkField A) :=
  rfl

/-- **The transports of a gradient telescope**: for a real `λ`,
`τ(dλ)(z', z) = λ(c_z) - λ(c'_z)`, `c_z` the centre of the block of `z` and `c'_z` the centre of
its block of side `L^{k+1}` (`contourSumₗ_gradient`). -/
theorem coarseTransportMap_gradient (N₁ : ℕ) (f : X → ℝ) (z : Fin (n + 1) → ZMod N₁) :
    coarseTransportMap p L k N₁ (fun l ↦ ((f ((CubicalCell.linkEquiv.symm l).1 +
      p (Pi.single (CubicalCell.linkEquiv.symm l).2 1)) -
        f (CubicalCell.linkEquiv.symm l).1 : ℝ) : ℂ)) z =
      ((f (p (blockCenter (L ^ k) (torusLift z))) -
        f (p (blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)))) : ℝ) : ℂ) := by
  have hg : latticeLinkField (fun l ↦ ((f ((CubicalCell.linkEquiv.symm l).1 +
      p (Pi.single (CubicalCell.linkEquiv.symm l).2 1)) -
        f (CubicalCell.linkEquiv.symm l).1 : ℝ) : ℂ)) =
      fun l ↦ ((gradient (fun ν ↦ p (Pi.single ν 1)) f l : ℝ) : ℂ) := by
    funext l
    simp only [latticeLinkField, Equiv.symm_apply_apply, gradient_apply, LatticeLink.target]
  have hend : p (blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z))) +
      ∑ ν, (blockCenter (L ^ k) (torusLift z) -
        blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z))) ν • p (Pi.single ν 1) =
      p (blockCenter (L ^ k) (torusLift z)) := by
    simp only [← map_zsmul]
    rw [← map_sum, sum_zsmul_single_one, ← map_add]
    congr 1
    funext ν
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_id]
    abel
  rw [coarseTransportMap_apply, hg, LinearMap.complexExtend_ofReal, contourSumₗ_gradient, hend]

end Torus

section TorusPhase

open ZMod EuclideanSpace

variable {n : ℕ} (L k : ℕ)

/-- **The nested phases on the torus one level up** (FBM1 (block-algebra)): on the torus
`(ℤ/L^k N₁)^{n+1}` with the lift `torusLift`, `τ_{k+1} A = τ_k A + τ A(z', z)` at the coarse site
`z = torusCoarse (L^k) N₁ x` of the site (`coarseTransportMap`). -/
theorem nestedPhaseMap_succ_torusLift_apply {N₁ : ℕ} [NeZero (L ^ k * N₁)]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N₁)))
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N₁)) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod (L ^ k * N₁)) × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap p L (k + 1) torusLift A v = nestedPhaseMap p L k torusLift A v +
      coarseTransportMap p L k N₁ A (torusCoarse (L ^ k) N₁ v.1) := by
  rw [nestedPhaseMap_succ_apply, coarseTransportMap_apply,
    ← blockIndex_torusLift_eq_torusLift_torusCoarse, pow_succ, blockIndex_mul]

/-- **FBM1's phases one level up are the phases times the transports**:
`e^{i q τ_{k+1} A} = φ_A · (U_A ∘ torusCoarse (L^k) N₁)`, `U_A = e^{i q τ A(z', z)}`. -/
theorem expPhaseC_nestedPhaseMap_succ_torusLift {N₁ : ℕ} [NeZero (L ^ k * N₁)]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N₁))) (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N₁)) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap p L (k + 1) torusLift) A = fun v ↦
      expPhaseC q (nestedPhaseMap p L k torusLift) A v *
        expPhaseC q (coarseTransportMap p L k N₁) A (torusCoarse (L ^ k) N₁ v.1) := by
  funext v
  ext
  simp only [coe_expPhaseC, Units.val_mul, nestedPhaseMap_succ_torusLift_apply, mul_add,
    Complex.exp_add]

end TorusPhase


/-! ### FBM1's local determinant term with the transported coarse mean on the torus -/

section TorusCarrier

open ZMod EuclideanSpace CubicalCell

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The carrier's local determinant term one level up is FBM1's with the transported coarse
mean** (FBM1 (local-determinant-definition), FBM1.tex l.1488–1500), on the torus
`(ℤ/L^k L N')^{n+1}` with the lift `torusLift`, the unit blocks `torusCoarse (L^k) (L N')` and
the `L`-blocks `torusCoarse L N'` of the coarse torus: `localDeterminantC` at depth `k + 1` with
the untransported coarse mean `Π = blockMean (torusCoarse L N') 1` equals the term with FBM1's
block maps `𝒬_k(A)`, `𝒬♯_k(A)` of the phases `φ_A = e^{i q τ_k A}` and FBM1's
`P_L(A) = blockMeanUnits (torusCoarse L N') U_A`, `U_A(z', z) = e^{i q τ A(z', z)}`
(`coarseTransportMap`). At `ℓ₁ = L^k` this is FBM1's `Ẽ` of step `k`. -/
theorem localDeterminantC_succ_torusLift_eq {L N' K : ℕ} [NeZero L] [NeZero N'] [NeZero K]
    (k : ℕ) (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * (L * N')))) (ℓ₁ : ℕ)
    [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q (k + 1)
        torusLift ((1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ Γ)
        (blockMean (s := s) (torusCoarse L N') 1) X' Z A =
      localDeterminantC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q k torusLift
        (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap p L k (L * N')) A)) X' Z A :=
  localDeterminantC_succ_blockMean_one_eq γ w ρ p _ _ L ℓ₁ M sc Γ b bL q k torusLift X' Z
    (coarseTransportMap p L k (L * N')) A (nestedPhaseMap_succ_torusLift_apply L k p A)

/-- The propagator form of `localDeterminantC_succ_blockMean_one_eq`: the polymer propagator
`S_y(Z, A)` of depth `k + 1` with `Π = blockMean βL 1` is that of depth `k` with the transported
mean `blockMeanUnits βL U_A` (`blockedPropagatorC_eq_of_mul_eq`). -/
theorem blockedPropagatorAtC_succ_blockMean_one_eq {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ B : Type*} [DecidableEq B₁]
    [Fintype B₁] [DecidableEq B] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (βL : B₁ → B) (L ℓ₁ : ℕ)
    [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) (k : ℕ)
    (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (T : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) → B₁ → ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (hT : ∀ v, nestedPhaseMap p L (k + 1) lift A v =
      nestedPhaseMap p L k lift A v + T A (β₁ v.1)) :
    blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q (k + 1) lift (blockMean (s := s) βL 1) X'
        Z A =
      blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ M sc Γ b bL q k lift
        (blockMeanUnits βL (expPhaseC q T A)) X' Z A := by
  have hψ : expPhaseC q (nestedPhaseMap p L (k + 1) lift) A = fun v ↦
      expPhaseC q (nestedPhaseMap p L k lift) A v * expPhaseC q T A (β₁ v.1) := by
    funext v
    ext
    simp only [coe_expPhaseC, Units.val_mul, hT, mul_add, Complex.exp_add]
  have h₁ := blockLiftUnits_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  have h₂ := blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) βL
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  unfold blockedPropagatorAtC
  rw [hψ, blockedPropagatorC_eq_of_mul_eq γ w ρ p L ℓ₁ M sc Γ _ b bL (expLinkC q A) h₁ h₂ X' Z]

/-- The propagator form of `localDeterminantC_succ_torusLift_eq` on FBM1's torus. -/
theorem blockedPropagatorAtC_succ_torusLift_eq {L N' K : ℕ} [NeZero L] [NeZero N'] [NeZero K]
    (k : ℕ) (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * (L * N')))) (ℓ₁ : ℕ)
    [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    blockedPropagatorAtC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q (k + 1)
        torusLift (blockMean (s := s) (torusCoarse L N') 1) X' Z A =
      blockedPropagatorAtC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q k torusLift
        (blockMeanUnits (torusCoarse L N') (expPhaseC q (coarseTransportMap p L k (L * N')) A))
        X' Z A :=
  blockedPropagatorAtC_succ_blockMean_one_eq γ w ρ p _ _ L ℓ₁ M sc Γ b bL q k torusLift X' Z
    (coarseTransportMap p L k (L * N')) A (nestedPhaseMap_succ_torusLift_apply L k p A)

/-- The integrand form of `localDeterminantC_succ_torusLift_eq`, pointwise in `y`. -/
theorem localDeterminantIntegrandC_succ_torusLift_eq {L N' K : ℕ} [NeZero L] [NeZero N']
    [NeZero K] (k : ℕ) (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * (L * N'))))
    (ℓ₁ : ℕ) [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {κ' : Type*}
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantIntegrandC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q (k + 1)
        torusLift ((1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ Γ)
        (blockMean (s := s) (torusCoarse L N') 1) X' Z A =
      localDeterminantIntegrandC γ w ρ p (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc Γ b bL q k
        torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap p L k (L * N')) A)) X' Z A :=
  localDeterminantIntegrandC_succ_blockMean_one_eq γ w ρ p _ _ L ℓ₁ M sc Γ b bL q k torusLift X'
    Z (coarseTransportMap p L k (L * N')) A (nestedPhaseMap_succ_torusLift_apply L k p A)


/-- **FBM1 Proposition 6.1, analyticity and the activity bound, at FBM1's objects** (FBM1
(local-determinant-definition), FBM1.tex l.1488–1500, §6): on the torus `(ℤ/L^{k₀} L N')^{n+1}`
with the lift `torusLift`, the unit blocks `torusCoarse (L^{k₀}) (L N')` of side `ℓ₁ = L^{k₀}`
and the `L`-blocks `torusCoarse L N'` of the coarse torus, FBM1's local determinant term of step
`k₀` (`localDeterminantC` with the phases `φ_A = e^{i q τ_{k₀} A}` and the transported coarse mean
`P_L(A) = blockMeanUnits (torusCoarse L N') e^{i q τ A(z', z)}`, `coarseTransportMap`) obeys the
activity bound and is analytic on an open domain `𝒟` of complex connections on which the
compressed penalty pieces of `P_L(A)` are bounded by `q₀`, the link field `e^{i q A}` and its
inverse are within `ε₁` of the real link field and the penalty pieces of `𝒬♯ 𝒬`, `𝒬♯ P_L(A) 𝒬`
within `v₂` of the reference data, of sup range `L ℓ₁`; on `𝒟` closed under `A ↦ -A`, `A ↦ Ā`,
so does its symmetrized term. Corollary of `exists_analyticOnNhd_localDeterminantC` at depth
`k₀ + 1` with the untransported mean `Π = blockMean (torusCoarse L N') 1`
(`localDeterminantC_succ_torusLift_eq`). FBM1 states the proposition on its model domain `G̃_k`:
at FBM1's parameters that is `exists_chargeCeiling_analyticAt_localDeterminantC`, and the `E^d`
form at FBM1's polymers is in `exists_chargeCeiling_norm_localDeterminantC_le_exp_size`
(`LocalDeterminantDomain`). -/
theorem exists_analyticOnNhd_localDeterminantC_coarseTransportMap (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B : Type*} [DecidableEq B] (N' k₀ : ℕ) [NeZero N']
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k₀ * (L * N')))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → B), IsTorusBlocks (L * L ^ k₀) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s) (fun v : _ × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusCoarse (L ^ k₀) (L * N') v.1) φ₁ =
        blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → Circle)
        (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod (L * N')) → Circle, ∀ v : _ × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (torusCoarse (L ^ k₀) (L * N') v.1) : Circle)‖ ≤
              (L ^ k₀ : ℕ) * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : _ × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ (L ^ k₀ : ℕ) * δ) →
      CV * δ * (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      ∀ (q : ℝ)
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ)),
        IsOpen 𝒟 →
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
            penaltyPiece ((1 : Matrix (Fin (n + 1) → ZMod (L * N'))
              (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ Γ) 1 (blockMeanUnits (torusCoarse L N')
                (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) x *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
              i j‖ ≤ q₀) →
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ A ∈ 𝒟, ∀ l, ‖expLinkC q A l - u l‖ ≤ ε₁ ∧
        ‖(expLinkC q A l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r' : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ σ', ‖bondHopping γ w ρ r' (Fin.last (n + 1)) σ σ'‖ ≤ h) →
      Real.exp (ϑ / (L ^ k₀ : ℕ)) * (ε₁ * h) ≤ v₁ →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : (_ × SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
            (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
                blockMeanUnits (torusCoarse L N')
                  (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ torusCoarse (L ^ k₀) (L * N') v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N')
                (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A)) a x e ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * L ^ k₀) →
      (v₁ + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b) * v₂) * (2 * (C * (L ^ k₀ : ℕ))) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b) * v₂)) *
        (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      ∀ Z : Finset κ',
      (∀ A ∈ 𝒟, ‖localDeterminantC γ w ρ p (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
          (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ) (blockMeanUnits
            (torusCoarse L N') (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A‖ ≤
        2 * Real.pi * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b ^ 2) * q₀ *
          (#(blockedRowSupport (s := s) (N := L ^ k₀ * (L * N')) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z)) / b) ∧
      AnalyticOnNhd ℂ (fun A ↦ localDeterminantC γ w ρ p (torusCoarse (L ^ k₀) (L * N')) L
        (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ) (blockMeanUnits
          (torusCoarse L N') (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A) 𝒟 ∧
      ((∀ A ∈ 𝒟, -A ∈ 𝒟) → (∀ A ∈ 𝒟, star A ∈ 𝒟) →
        (∀ A ∈ 𝒟, ‖symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ p
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
              (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A) A‖ ≤
          2 * Real.pi * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b ^ 2) * q₀ *
            (#(blockedRowSupport (s := s) (N := L ^ k₀ * (L * N')) sc X' Z) *
              (2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z)) / b) ∧
        AnalyticOnNhd ℂ (symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ p
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
              (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A)) 𝒟) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_analyticOnNhd_localDeterminantC γ w ρ
    hn hγ hγγ hw hρ hw0 L hb le_rfl hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B} _ N' k₀ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1
    sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall q 𝒟 h𝒟
    q₀ hq₀ hq ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hPs hvG hrq Z ↦ ?_⟩
  have H := hspec b le_rfl le_rfl (L ^ k₀ * (L * N')) p hp (L ^ k₀) β hβt
    (torusCoarse (L ^ k₀) (L * N'))
    (isTorusBlocks_torusCoarse _ _) φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X'
    Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall (blockMean (torusCoarse L N') 1)
    (blockMean_mul_self _ _) (kronecker_one_mul_blockMean _ _ _) q (k₀ + 1) torusLift 𝒟 h𝒟 q₀ hq₀
    (fun A hA x i j ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_penaltyPiece_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hq A hA x i j) ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁
    (fun A hA a ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_blockAverageUnits_mul_comp,
        blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hV₂ A hA a)
    (fun A hA a x e ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_blockAverageUnits_mul_comp,
        blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hPs A hA a x e) hvG hrq Z
  rw [show localDeterminantC γ w ρ p (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
      (m + ρ / 2 * ∑ i, w i) sc Γ b bL q (k₀ + 1) torusLift (1 ⊗ₖ Γ)
      (blockMean (torusCoarse L N') 1) X' Z = _ from funext fun A ↦
    localDeterminantC_succ_torusLift_eq γ w ρ k₀ p (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q
      X' Z A] at H
  exact ⟨H.1, H.2.1, H.2.2.1⟩


/-- **The small-field core of FBM1 Proposition 6.2 at FBM1's objects** (FBM1
(local-determinant-definition), FBM1.tex l.1488–1500, §6): on the torus `(ℤ/L^{k₀} L N')^{n+1}`
with the lift `torusLift`, the unit blocks `torusCoarse (L^{k₀}) (L N')` of side `ℓ₁ = L^{k₀}`
and the `L`-blocks `torusCoarse L N'` of the coarse torus, the symmetrized term `E^d(Z, ·)` of
FBM1's local determinant term of step `k₀` (`localDeterminantC` with the phases
`φ_A = e^{i q τ_{k₀} A}` and the transported coarse mean
`P_L(A) = blockMeanUnits (torusCoarse L N') e^{i q τ A(z', z)}`, `coarseTransportMap`) obeys
`|E^d(Z, B + 𝒞) - E^d(Z, 𝒞)| ≤ 8 ε^{1/4} · 2π ℓ₁⁻¹ b² q₀ #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`
on a domain `𝒟` closed under `A ↦ -A`, `A ↦ Ā` with the distance conditions of
`exists_analyticOnNhd_localDeterminantC_coarseTransportMap`, for `0 < ε`, `256 ε < 1` and
`t B + 𝒞 ∈ 𝒟` for `|t| < e^{-1/4}/4`. Corollary of
`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le` at depth `k₀ + 1` with the
untransported mean `Π = blockMean (torusCoarse L N') 1` (`localDeterminantC_succ_torusLift_eq`).
The reduction of FBM1's `R̃_k × 𝔛_k` to the disc is owed as there. -/
theorem exists_norm_symmetrizedTerm_localDeterminantC_coarseTransportMap_add_sub_le
    (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B : Type*} [DecidableEq B] (N' k₀ : ℕ) [NeZero N']
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k₀ * (L * N')))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → B), IsTorusBlocks (L * L ^ k₀) β →
      ∀ (φ₁ : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s) (fun v : _ × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusCoarse (L ^ k₀) (L * N') v.1) φ₁ =
        blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → Circle)
        (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod (L * N')) → Circle, ∀ v : _ × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (torusCoarse (L ^ k₀) (L * N') v.1) : Circle)‖ ≤
              (L ^ k₀ : ℕ) * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : _ × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ (L ^ k₀ : ℕ) * δ) →
      CV * δ * (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      ∀ (q : ℝ)
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ)),
      (∀ A ∈ 𝒟, -A ∈ 𝒟) → (∀ A ∈ 𝒟, star A ∈ 𝒟) →
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
            penaltyPiece ((1 : Matrix (Fin (n + 1) → ZMod (L * N'))
              (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ Γ) 1 (blockMeanUnits (torusCoarse L N')
                (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) x *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
              i j‖ ≤ q₀) →
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ A ∈ 𝒟, ∀ l, ‖expLinkC q A l - u l‖ ≤ ε₁ ∧
        ‖(expLinkC q A l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r' : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ σ', ‖bondHopping γ w ρ r' (Fin.last (n + 1)) σ σ'‖ ≤ h) →
      Real.exp (ϑ / (L ^ k₀ : ℕ)) * (ε₁ * h) ≤ v₁ →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : (_ × SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
            (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
                blockMeanUnits (torusCoarse L N')
                  (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ torusCoarse (L ^ k₀) (L * N') v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1) (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N')
                (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap p L k₀ torusLift) A)) a x e ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * L ^ k₀) →
      (v₁ + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b) * v₂) * (2 * (C * (L ^ k₀ : ℕ))) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b) * v₂)) *
        (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      ∀ (Bc 𝒞 : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ)
        (ε : ℝ), 0 < ε → 256 * ε < 1 →
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * ε ^ (1 / 4 : ℝ))⁻¹, t • Bc + 𝒞 ∈ 𝒟) →
      ∀ Z : Finset κ',
      ‖symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ p
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
              (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A) (Bc + 𝒞) -
        symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ p
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
            torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
              (expPhaseC q (coarseTransportMap p L k₀ (L * N')) A)) X' Z A) 𝒞‖ ≤
        8 * ε ^ (1 / 4 : ℝ) * (2 * Real.pi * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b ^ 2) * q₀ *
          (#(blockedRowSupport (s := s) (N := L ^ k₀ * (L * N')) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z)) / b) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le γ w ρ hn hγ hγγ hw hρ hw0 L hb hbL
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B} _ N' k₀ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1
    sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall q 𝒟 h𝒟n
    h𝒟s q₀ hq₀ hq ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hPs hvG hrq Bc 𝒞 ε hε hε1 hcurve Z ↦ ?_⟩
  have H := hspec (L ^ k₀ * (L * N')) p hp (L ^ k₀) β hβt (torusCoarse (L ^ k₀) (L * N'))
    (isTorusBlocks_torusCoarse _ _) φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X'
    Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall (blockMean (torusCoarse L N') 1)
    (blockMean_mul_self _ _) (kronecker_one_mul_blockMean _ _ _) q (k₀ + 1) torusLift 𝒟 h𝒟n h𝒟s
    q₀ hq₀
    (fun A hA x i j ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_penaltyPiece_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hq A hA x i j) ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁
    (fun A hA a ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_blockAverageUnits_mul_comp,
        blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hV₂ A hA a)
    (fun A hA a x e ↦ by
      rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ p q A,
        blockLiftUnits_mul_blockAverageUnits_mul_comp,
        blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp]
      exact hPs A hA a x e) hvG hrq Bc 𝒞 ε hε hε1 hcurve Z
  rw [show localDeterminantC γ w ρ p (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
      (m + ρ / 2 * ∑ i, w i) sc Γ b bL q (k₀ + 1) torusLift (1 ⊗ₖ Γ)
      (blockMean (torusCoarse L N') 1) X' Z = _ from funext fun A ↦
    localDeterminantC_succ_torusLift_eq γ w ρ k₀ p (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q
      X' Z A] at H
  exact H

end TorusCarrier


/-! ### FBM1's `δZ` with the transported coarse mean -/

section CoarseDet

/-- **A coarse change of frame of the coarse operator**: for `D D' = 1 = D' D`,
`det (b + c D P D' - D Q G (t Q' D')) = det (b + c P - Q G (t Q'))`. -/
theorem det_smul_one_add_smul_conj_sub_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {D D' : Matrix ι ι ℂ} (hD : D * D' = 1) (hD' : D' * D = 1) (b c t : ℂ) (P : Matrix ι ι ℂ)
    (Q : Matrix ι κ ℂ) (G : Matrix κ κ ℂ) (Q' : Matrix κ ι ℂ) :
    (b • 1 + c • (D * P * D') - D * Q * G * (t • (Q' * D'))).det =
      (b • 1 + c • P - Q * G * (t • Q')).det := by
  have h : b • 1 + c • (D * P * D') - D * Q * G * (t • (Q' * D')) =
      D * (b • 1 + c • P - Q * G * (t • Q')) * D' := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, hD]
  rw [h, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, hD', det_one, one_mul]

/-- **The prefactor of `δZ` does not see the transports**:
`det (b + c Π_χ) = det (b + c Π)` for the mean `Π_χ = blockMeanUnits β χ` with phases `χ`
(`Π_χ = X⁻¹ Π X`, `blockMeanUnits_eq_mul`). -/
theorem det_smul_one_add_smul_blockMeanUnits {V B s : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype s] [DecidableEq s] (β : V → B) (χ : V → ℂˣ) (b c : ℂ) :
    (b • 1 + c • blockMeanUnits (s := s) β χ).det = (b • 1 + c • blockMean (s := s) β 1).det := by
  have hD := diagonal_mul_diagonal_inv (s := s) χ
  have hD' : (diagonal fun e : V × s ↦ (((χ e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : V × s ↦ (χ e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (χ e)⁻¹
  have e2 : blockMean (s := s) β 1 = (diagonal fun e : V × s ↦ (χ e.1 : ℂ)) *
      blockMeanUnits β χ * diagonal fun e : V × s ↦ (((χ e.1)⁻¹ : ℂˣ) : ℂ) := by
    rw [blockMeanUnits_eq_mul]
    simp only [← Matrix.mul_assoc]
    rw [hD, Matrix.one_mul, Matrix.mul_assoc, hD, Matrix.mul_one]
  have h := det_smul_one_add_smul_conj_sub_mul hD hD' b c 1 (blockMeanUnits (s := s) β χ)
    (0 : Matrix (V × s) (V × s) ℂ) 0 0
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero] at h
  rw [e2, h]

/-- **The prefactor of `δZ` as a power** (FBM1.tex l.2027–2029): for `b ≠ 0` and a partition `β`
meeting every block, `det (b + c Π_χ) = b^{|V| |s|} ((b + c) / b)^{|B| |s|}` (`Π_χ = 𝒬♯ 𝒬` with
`𝒬 𝒬♯ = 1`, `blockAverageUnits_mul_blockLiftUnits`, and `det (1 + X Y) = det (1 + Y X)`). -/
theorem det_smul_one_add_smul_blockMeanUnits_eq_pow {V B s : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] {β : V → B}
    (hβ : Function.Surjective β) (χ : V → ℂˣ) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    (b • 1 + c • blockMeanUnits (s := s) β χ).det =
      b ^ (Fintype.card V * Fintype.card s) *
        ((b + c) / b) ^ (Fintype.card B * Fintype.card s) := by
  have h : b • (1 : Matrix (V × s) (V × s) ℂ) + c • blockMeanUnits (s := s) β χ =
      b • (1 + ((b⁻¹ * c) • blockLiftUnits (s := s) β χ) * blockAverageUnits β χ) := by
    rw [← blockLiftUnits_mul_blockAverageUnits β χ, smul_add, Matrix.smul_mul, smul_smul,
      mul_inv_cancel_left₀ hb]
  have h1 : (1 : Matrix (B × s) (B × s) ℂ) +
      blockAverageUnits (s := s) β χ * ((b⁻¹ * c) • blockLiftUnits β χ) =
        (1 + b⁻¹ * c) • (1 : Matrix (B × s) (B × s) ℂ) := by
    rw [Matrix.mul_smul, blockAverageUnits_mul_blockLiftUnits β χ hβ, add_smul, one_smul]
  rw [h, det_smul, det_one_add_mul_comm, h1, det_smul, det_one, mul_one, Fintype.card_prod,
    Fintype.card_prod, add_div, div_self hb, div_eq_inv_mul]

/-- **FBM1's `det (b + b_L P_L) = e^{c_k^d n_k}`** (FBM1.tex l.2027–2029, the prefactor in
eq:local-determinant-quotient) on the coarse torus `(ℤ/L N')^ι` with its `L`-blocks
`torusCoarse L N'` and any phases `χ`: with `n_k = (L N')^d` sites (`d = |ι|`) and
`c_k^d = |s| ((1 - L^{-d}) log b + L^{-d} log (b + b_L))` (FBM1: `d = 3` and four spinor
components). -/
theorem det_smul_one_add_smul_blockMeanUnits_torusCoarse {ι s : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype s] [DecidableEq s] {L N' : ℕ} [NeZero L] [NeZero N']
    (χ : (ι → ZMod (L * N')) → ℂˣ) {b bL : ℝ} (hb : 0 < b) (hbL : 0 < b + bL) :
    ((b : ℂ) • 1 + (bL : ℂ) • blockMeanUnits (s := s) (EuclideanSpace.torusCoarse L N') χ).det =
      (Real.exp (Fintype.card s * ((1 - ((L : ℝ) ^ Fintype.card ι)⁻¹) * Real.log b +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * Real.log (b + bL)) *
          ((L * N' : ℕ) : ℝ) ^ Fintype.card ι) : ℂ) := by
  have hsurj : Function.Surjective (EuclideanSpace.torusCoarse (ι := ι) L N') := fun y ↦ by
    have hpos : 0 < #{x : ι → ZMod (L * N') | EuclideanSpace.torusCoarse L N' x = y} := by
      rw [EuclideanSpace.card_filter_torusCoarse_eq]
      exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  have hL : (L : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have e1 : ∀ (x : ℝ), 0 < x → ∀ m : ℕ, x ^ m = Real.exp (m * Real.log x) := fun x hx m ↦ by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [det_smul_one_add_smul_blockMeanUnits_eq_pow hsurj χ (by exact_mod_cast hb.ne'),
    Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
  have key : b ^ ((L * N') ^ Fintype.card ι * Fintype.card s) *
      ((b + bL) / b) ^ (N' ^ Fintype.card ι * Fintype.card s) =
      Real.exp (Fintype.card s * ((1 - ((L : ℝ) ^ Fintype.card ι)⁻¹) * Real.log b +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * Real.log (b + bL)) *
          ((L * N' : ℕ) : ℝ) ^ Fintype.card ι) := by
    rw [e1 b hb, e1 _ (div_pos hbL hb), ← Real.exp_add, Real.log_div hbL.ne' hb.ne']
    congr 1
    push_cast
    field_simp
    ring
  rw [← key]
  push_cast
  rfl

variable {n : ℕ} {X B₁ B s : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B₁]
  [DecidableEq B₁] [DecidableEq B] [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1's identification of `δZ` one level up** (Divergences DEF-TAU): if the
nested phases of depth `k + 1` are those of depth `k` plus a function `T A` of the unit blocks
(`hT`), the coarse determinant at depth `k + 1` with the untransported mean `Π = blockMean βL 1`
is the coarse determinant at depth `k` with the transported mean
`P_L(A) = blockMeanUnits βL e^{i q T A}`: the fine means `𝒬♯ 𝒬`, `𝒬♯ P 𝒬` of `F_∞(A)` agree and
the coarse operator is conjugated by the diagonal of `e^{i q T A}`. The torus instance, FBM1's
`δZ_k(A)`, is `coarseDetC_succ_torusLift_eq`. -/
theorem coarseDetC_succ_blockMean_one_eq (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (β₁ : X → B₁)
    (βL : B₁ → B) (Γ : Matrix s s ℂ) (b c a q : ℝ) (L k : ℕ) (lift : X → Fin (n + 1) → ℤ)
    (T : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → B₁ → ℂ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (hT : ∀ v, nestedPhaseMap p L (k + 1) lift A v =
      nestedPhaseMap p L k lift A v + T A (β₁ v.1)) :
    coarseDetC γ w ρ p M β₁ Γ (blockMean βL 1) b c a q L (k + 1) lift A =
      coarseDetC γ w ρ p M β₁ Γ (blockMeanUnits βL (expPhaseC q T A)) b c a q L k lift A := by
  have hψ : expPhaseC q (nestedPhaseMap p L (k + 1) lift) A = fun v ↦
      expPhaseC q (nestedPhaseMap p L k lift) A v * expPhaseC q T A (β₁ v.1) := by
    funext v
    ext
    simp only [coe_expPhaseC, Units.val_mul, hT, mul_add, Complex.exp_add]
  have h₁ := blockLiftUnits_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  have h₂ := blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) βL
    (expPhaseC q (nestedPhaseMap p L k lift) A) (expPhaseC q T A)
  have hD := diagonal_mul_diagonal_inv (s := s) (expPhaseC q T A)
  have hD' : (diagonal fun e : B₁ × s ↦ (((expPhaseC q T A e.1)⁻¹ : ℂˣ) : ℂ)) *
      (diagonal fun e : B₁ × s ↦ (expPhaseC q T A e.1 : ℂ)) = 1 := by
    simpa only [inv_inv] using diagonal_mul_diagonal_inv (s := s) fun e ↦ (expPhaseC q T A e)⁻¹
  have e2 : blockMean (s := s) βL 1 = (diagonal fun e : B₁ × s ↦ (expPhaseC q T A e.1 : ℂ)) *
      blockMeanUnits βL (expPhaseC q T A) *
        diagonal fun e : B₁ × s ↦ (((expPhaseC q T A e.1)⁻¹ : ℂˣ) : ℂ) := by
    rw [blockMeanUnits_eq_mul]
    simp only [← Matrix.mul_assoc]
    rw [hD, Matrix.one_mul, Matrix.mul_assoc, hD, Matrix.mul_one]
  unfold coarseDetC
  rw [hψ, h₁, h₂, blockAverageUnits_mul_comp, blockLiftUnits_mul_comp, e2]
  exact det_smul_one_add_smul_conj_sub_mul hD hD' _ _ _ _ _ _ _

open ZMod EuclideanSpace in
/-- **FBM1's `δZ_k(A)` is the coarse determinant one level up with `Π`** (FBM1
(block-algebra), FBM1.tex l.1488–1500), on the torus `(ℤ/L^k L N')^{n+1}` with the lift
`torusLift`, the unit blocks `torusCoarse (L^k) (L N')` and the `L`-blocks `torusCoarse L N'` of
the coarse torus: `coarseDetC` at depth `k + 1` with the untransported coarse mean
`Π = blockMean (torusCoarse L N') 1` equals `coarseDetC` at depth `k` (phases
`φ_A = e^{i q τ_k A}`) with FBM1's transported mean
`P_L(A) = blockMeanUnits (torusCoarse L N') e^{i q τ A(z', z)}` (`coarseTransportMap`). -/
theorem coarseDetC_succ_torusLift_eq {L N' : ℕ} [NeZero L] [NeZero N'] (k : ℕ)
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * (L * N')))) (M : ℝ)
    (Γ : Matrix s s ℂ) (b c a q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    coarseDetC γ w ρ p M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMean (s := s) (torusCoarse L N') 1) b c a q L (k + 1) torusLift A =
      coarseDetC γ w ρ p M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMeanUnits (torusCoarse L N') (expPhaseC q (coarseTransportMap p L k (L * N')) A))
        b c a q L k torusLift A :=
  coarseDetC_succ_blockMean_one_eq γ w ρ p M _ _ Γ b c a q L k torusLift
    (coarseTransportMap p L k (L * N')) A (nestedPhaseMap_succ_torusLift_apply L k p A)

end CoarseDet

/-! ### FBM1's `δZ` expansion at FBM1's objects -/

section DeltaZ

open ZMod EuclideanSpace CubicalCell

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The first identity of FBM1 (eq:local-determinant-quotient) at FBM1's objects**, at a locally
gauge-trivial connection (FBM1 Proposition 6.1, FBM1.tex l.2155–2157; FBM1 (block-algebra),
l.1488–1500): on the torus `(ℤ/L^{k₀} L N')^{n+1}` with the reduction `torusCast`, the lift
`torusLift`, the unit blocks `torusCoarse (L^{k₀}) (L N')` of side `ℓ₁ = L^{k₀}` and the
`L`-blocks `torusCoarse L N'` of the coarse torus, let `A` be within `θ₁` of a real connection
`A₀` that is, on the `L`-blocks meeting the enlarged cube of each corner `k`, within `θ₀` of the
gradient of a real potential `ν_k`. Under the smallness conditions of
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge` at depth `k₀ + 1`, FBM1's
`F_∞(A)` (block maps of the phases `φ_A = e^{i q τ_{k₀} A}`, transported coarse mean
`P_L(A) = blockMeanUnits (torusCoarse L N') e^{i q τ A(z', z)}`, `coarseTransportMap`) is
invertible and FBM1's `δZ_{k₀}(A) = e^{c_k^d n_k + ∑_Z Ẽ_{k₀}(Z, A)}` with FBM1's local
determinant terms `Ẽ_{k₀}` (`localDeterminantC` at depth `k₀` with `P_L(A)`), `n_k = (L N')^{n+1}`
and `c_k^d = |s| ((1 - L^{-(n+1)}) log b + L^{-(n+1)} log (b + b_L))`: the prefactor
`det (b + b_L P_L(A))` is `A`-independent (`det_smul_one_add_smul_blockMeanUnits`) and equals
`e^{c_k^d n_k}` (`det_smul_one_add_smul_blockMeanUnits_torusCoarse`, FBM1.tex l.2027–2029); every
integral `Ẽ_{k₀}(Z, A)` converges absolutely (QED3.tex 31a47c5 l.8281–8282; the integrand at depth
`k₀ + 1` with `Π` is FBM1's, `localDeterminantIntegrandC_succ_torusLift_eq`). The
reduction of FBM1's domain `G̃_k` to the local-gauge hypotheses is
`IsLocallyGaugeBounded.exists_abs_sub_gradient_le`, the identity on `G̃_k`
`exists_coarseDetC_eq_exp_sum_localDeterminantC_of_isLocallyGaugeBounded`
(`ChamberDirac/LocalDeterminantDomain`). At `θ₀ = t / L^{k₀}` the smallness condition on `θ₀`
reads `C_V C |q| (1 + (n + 1) L) t ≤ 1/2`, uniform in `k₀`. Corollary of
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge` at depth `k₀ + 1` with the
untransported mean `Π = blockMean (torusCoarse L N') 1` (`coarseDetC_succ_torusLift_eq`,
`localDeterminantC_succ_torusLift_eq`). The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (q : ℝ) (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ)
        (A₀ : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
        (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
          torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + Pi.single μ 1) - ν k x)| ≤ θ₀) →
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      CV * (|q| * ((((L ^ k₀ : ℕ) : ℝ) + (n + 1) * L ^ (k₀ + 1)) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁) ≤ 1 →
      (Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |q| * θ₁ * (Fintype.card s *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b₁) *
          ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
            (4 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁)))))) * (2 * (C * (L ^ k₀ : ℕ))) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁))))))) *
              (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      IsUnit (blockedChamberDiracC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (expLinkC q A) (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N') (expPhaseC q
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * b : ℝ) : ℂ))).det ∧
      coarseDetC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (torusCoarse (L ^ k₀) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          b bL ((L ^ k₀ : ℕ) : ℝ)⁻¹ q L k₀ torusLift A =
        Complex.exp (((Fintype.card s * ((1 - ((L : ℝ) ^ (n + 1))⁻¹) * Real.log b +
          ((L : ℝ) ^ (n + 1))⁻¹ * Real.log (b + bL)) * ((L * N' : ℕ) : ℝ) ^ (n + 1) : ℝ) : ℂ) +
          ∑ Z : Finset κ', localDeterminantC γ w ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
            (blockMeanUnits (torusCoarse L N') (expPhaseC q
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A) ∧
      ∀ Z : Finset κ', MeasureTheory.IntegrableOn (localDeterminantIntegrandC γ w ρ
        (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
        (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A)
        (Set.Ioi 0) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge γ w ρ hn hγ hγγ hw hρ hw0 L hL
      hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK
    hdvd hodd
    hN3 hsc κ' _ _ X' Kc hX' r hr q A A₀ ν θ₀ θ₁ hθ₀ hA₀ hA h1 h2 h3 h4 ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hN : ∀ e, #{v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k₀) (L * N') v.1 = e} =
        (L ^ k₀) ^ Fintype.card (Fin (n + 1)) * Fintype.card (SignedPerm (Fin (n + 1))) :=
    fun e ↦ by
      rw [← card_filter_torusCoarse_eq (ι := Fin (n + 1)) (L := L ^ k₀) (N' := L * N') e]
      exact card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
        fun x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N') x = e
  have H := hspec b hb₀b hbb₁ (L ^ k₀ * (L * N')) (torusCast _) (fun μ ↦ torusCast_single _ μ)
    (L ^ k₀)
    (fun x ↦ torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x))
    (isTorusBlocks_torusCoarse_torusCoarse _ _ _) (torusCoarse (L ^ k₀) (L * N'))
    (isTorusBlocks_torusCoarse _ _)
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
        torusCoarse (L ^ k₀) (L * N') v.1) (torusCoarse L N'))
    Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr
    (blockMean (torusCoarse L N') 1) (blockMean_mul_self _ _) (kronecker_one_mul_blockMean _ _ _)
    (fun ψ ↦ by
      rw [blockMean_one]
      exact blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN _ ψ)
    q (k₀ + 1) torusLift (torusCast_torusLift _)
    (fun x x' h ↦ by
      rw [blockIndex_pow_succ_torusLift, blockIndex_pow_succ_torusLift]
      exact congrArg torusLift h)
    (fun z x h ↦ by
      rw [torusCoarse_torusCoarse_torusCast, h, ← torusCoarse_torusCoarse_torusCast,
        torusCast_torusLift])
    A A₀ ν θ₀ θ₁ hθ₀ (fun k x μ hx ↦ by rw [torusCast_single]; exact hA₀ k x μ hx) hA h1 h2 h3 h4
  obtain ⟨hU, hdet, hint⟩ := H
  rw [expPhaseC_nestedPhaseMap_succ_torusLift L k₀ _ q A,
    blockLiftUnits_mul_blockAverageUnits_mul_comp,
    blockLiftUnits_mul_blockMean_one_mul_blockAverageUnits_mul_comp] at hU
  rw [coarseDetC_succ_torusLift_eq] at hdet
  simp only [localDeterminantC_succ_torusLift_eq] at hdet
  have hc := det_smul_one_add_smul_blockMeanUnits_torusCoarse (s := s) (ι := Fin (n + 1))
    (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) hb
    (add_pos hb hbL)
  rw [Fintype.card_fin] at hc
  rw [Complex.exp_add, ← Complex.ofReal_exp, ← hc, det_smul_one_add_smul_blockMeanUnits]
  refine ⟨hU, hdet, fun Z ↦ ?_⟩
  rw [← localDeterminantIntegrandC_succ_torusLift_eq]
  exact hint Z

end DeltaZ

end AffineSignedPerm
