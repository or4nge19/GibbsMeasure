/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityStep
public import GibbsMeasure.Model.ChamberDirac.GaussianBlock
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MeanFieldSubstitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockMarginal
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The exact block density at a fixed photon field

[NL1, prop:rg-step-density-identity] for `k ≥ 1`, at a fixed photon field after the removal of the
real gauge (`Renormalization/DensityGauge`), on the block averages with complex phases. The block
Gaussian of [NL1, eq:rg-step-block-transformation] couples the fine generators `Ψ` of the unit
sites `B × s` to the coarse generators `Φ` of the `L`-blocks `B' × s` through `𝒜 = Q_π(χ)`,
`𝒜' = Q_π(χ⁻¹)` with the coupling `b = b_L N_π` (`N_π` sites per `L`-block, the measure `L³` of the
coarse pairing). For the incoming coarse operator `𝒟` (the quadratic form of the density):

* `add_smul_transpose_mul_eq_terminalFineMaps`: the quadratic operator of the block integration
  is `K = 𝒟 + b_L Q♯ Q` (`ChamberDirac.terminalFineMaps`), [NL1]'s `K_k = D_k + b_L 𝒜♯ 𝒜`;
* `smul_sub_smul_eq_smul_terminalCoarseMaps`: its coarse operator is
  `b - b² 𝒜 K⁻¹ 𝒜'ᵀ = N_π (b_L - b_L² Q K⁻¹ Q♯)`, `N_π` times the coarse operator `D⁰_{k+1}`
  (eq:rg-step-unscaled-coarse);
* `smul_inv_mul_transpose_eq_terminalFieldMaps` and
  `smul_inv_transpose_mul_transpose_eq_terminalFieldMaps` (eq:rg-step-mean-fields): the mean
  fields are `Ψ^c = b K⁻¹ 𝒜'ᵀ Φ = H^c Φ` and `Ψ̄^c = b K⁻ᵀ 𝒜ᵀ Φ̄ = H̄^c Φ̄`, with
  `H^c = b_L K⁻¹ Q♯(χ)` and `H̄^c = b_L (Kᵀ)⁻¹ Q♯(χ⁻¹)` the field maps of the second step for `𝒟`
  and for its transpose `𝒟ᵀ` with the reversed phases;
* `transpose_terminalCoarseMaps`: the transpose of a coarse operator is the coarse operator of the
  transposed fine operator with the reversed phases ([NL1, eq:rg-step-transpose]), so the
  barred fields are the fields of the transposed system;
* `meanFieldShift_map_inl_map_pairMap` ([NL1, §9], `H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#`): for an
  interaction in old generators substituted by `pairMap P₀ P₁` (rows `P₀ᵀ`, `P₁ᵀ` the field maps
  of the old generators), the mean-field translation of the block integration substitutes
  `pairMap (K⁻ᵀ P₀) P₁` in the fluctuation `W` and `c • pairMap (P₀ᵀ H^c)ᵀ (P₁ᵀ H̄^c)ᵀ` in the
  coarse generators, for coarse fields `Φ = c e(·, 0)`, `Φ̄ = c e(·, 1)`;
* `berezinPartial_exp_blockAction_mul_map_pairMap` (the fermionic identity of
  prop:rg-step-density-identity): the block integral is
  `det K · exp (gaussianForm (c² N_π D⁰_{k+1})) · ∫ e^{-W̄ W} (substituted interaction)`.

The old generators are evaluated through `evalMatrix H δ = fromCols Hᵀ (δ H)ᵀ` (the fields at the
ordinary legs and their Hölder quotients at the pair legs), and `transpose_evalMatrix_mul`
composes an evaluation with the field map of the next step. On the chamber operators
`Renormalization/BlockStep` identifies `D⁰_{k+1}` with `L⁻¹ D_{k+1}(B')` and `H_k H^c` with
`H_{k+1}(B')`; for the barred fields, `barMeanFieldC` (the field map of the transposed chamber
operator with the reversed phases) obeys `barMeanFieldC_mul_terminalFieldMaps_transpose`,
`H̄_k H̄^c = H̄_{k+1}(B')`.

Not stated here: the photon fluctuation integral over the box (`ProbabilityTheory.boxGaussian`,
`ProbabilityTheory.setIntegral_pi_box_eq` give `∫_{Box} dμ_I = μ_I(Box) ∫ dμ̂`), the removal of
the real gauge (`Renormalization/DensityGauge`), the extraction of the vacuum and mass
(`Renormalization/Extraction`) and the rescaling of the Hölder legs, which enter with the
evaluation homomorphisms of [NL1, §9].

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.2–3.3 and §9.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AffineSignedPerm

section BlockGaussian

variable {V B s : Type*} [Fintype V] [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s]
  [DecidableEq (V × s)] (β : V → B) (ψ : V → ℂˣ) {N : ℕ}

omit [Fintype V] [DecidableEq B] in
theorem inv_inv_units (ψ : V → ℂˣ) : (fun v ↦ ((ψ v)⁻¹)⁻¹) = ψ := by
  funext v
  exact inv_inv _

omit [Fintype B] [Fintype s] [DecidableEq (V × s)] in
/-- `Q(ψ)ᵀ = N⁻¹ Q♯(ψ⁻¹)` for blocks of `N` sites. -/
theorem transpose_blockAverageUnits (hN : ∀ e, #{v | β v = e} = N) :
    (blockAverageUnits (s := s) β ψ)ᵀ =
      ((N : ℂ)⁻¹) • blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹ := by
  have h := transpose_blockAverageUnits_inv (s := s) β (fun v ↦ (ψ v)⁻¹) hN
  rwa [inv_inv_units] at h

omit [Fintype B] [Fintype s] [DecidableEq (V × s)] in
/-- `Q♯(ψ)ᵀ = N Q(ψ⁻¹)` for blocks of `N` sites. -/
theorem transpose_blockLiftUnits (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N) :
    (blockLiftUnits (s := s) β ψ)ᵀ = (N : ℂ) • blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹ := by
  have h := congrArg Matrix.transpose (transpose_blockAverageUnits_inv (s := s) β ψ hN)
  rw [transpose_transpose, transpose_smul] at h
  rw [h, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0), one_smul]

omit [DecidableEq (V × s)] in
/-- **The quadratic operator of the block integration** ([NL1]'s `K_k = D_k + b_L 𝒜♯ 𝒜`): with
`b = b_L N`, `𝒟 + b Q(ψ⁻¹)ᵀ Q(ψ) = 𝒟 + b_L Q♯ Q`. -/
theorem add_smul_transpose_mul_eq_terminalFineMaps (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) :
    𝒟 + ((bL : ℂ) * N) • ((blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)ᵀ *
        blockAverageUnits (s := s) β ψ) =
      ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL := by
  rw [ChamberDirac.terminalFineMaps, mul_smul,
    smul_transpose_blockAverageUnits_inv_mul_blockAverageUnits β ψ hN0 hN,
    blockLiftUnits_mul_blockAverageUnits]

/-- **The coarse operator of the block integration** (eq:rg-step-unscaled-coarse): with
`b = b_L N`, `b - b² Q(ψ) K⁻¹ Q(ψ⁻¹)ᵀ = N (b_L - b_L² Q K⁻¹ Q♯)`. -/
theorem smul_sub_smul_eq_smul_terminalCoarseMaps (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) :
    ((bL : ℂ) * N) • (1 : Matrix (B × s) (B × s) ℂ) - ((bL : ℂ) * N) ^ 2 •
        (blockAverageUnits (s := s) β ψ *
          (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
            (blockLiftUnits (s := s) β ψ) bL)⁻¹ *
          (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)ᵀ) =
      (N : ℂ) • ChamberDirac.terminalCoarseMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [transpose_blockAverageUnits_inv β ψ hN, ChamberDirac.terminalCoarseMaps_eq,
    Matrix.mul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
  congr 2
  · ring
  · field_simp

/-- **The mean field of the block integration** (eq:rg-step-mean-fields): with `b = b_L N`,
`b K⁻¹ Q(ψ⁻¹)ᵀ = b_L K⁻¹ Q♯(ψ)`, the field map of the second step. -/
theorem smul_inv_mul_transpose_eq_terminalFieldMaps (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) :
    ((bL : ℂ) * N) • ((ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL)⁻¹ *
        (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)ᵀ) =
      ChamberDirac.terminalFieldMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [transpose_blockAverageUnits_inv β ψ hN, Matrix.mul_smul, smul_smul]
  simp only [ChamberDirac.terminalFieldMaps, ChamberDirac.terminalPropagatorMaps]
  congr 1
  field_simp

omit [DecidableEq (V × s)] in
/-- The transposed quadratic operator is that of the transposed fine operator with the reversed
phases: `Kᵀ = 𝒟ᵀ + b_L Q♯(ψ⁻¹) Q(ψ⁻¹)`. -/
theorem transpose_terminalFineMaps (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N)
    (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) :
    (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL)ᵀ =
      ChamberDirac.terminalFineMaps 𝒟ᵀ (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
        (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [ChamberDirac.terminalFineMaps, ChamberDirac.terminalFineMaps, transpose_add, transpose_smul,
    transpose_mul, transpose_blockAverageUnits β ψ hN, transpose_blockLiftUnits β ψ hN0 hN,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hN',
    mul_one]

/-- **The barred mean field of the block integration** (eq:rg-step-mean-fields): with
`b = b_L N`, `b K⁻ᵀ Q(ψ)ᵀ = b_L (Kᵀ)⁻¹ Q♯(ψ⁻¹)`, the field map of the second step for the
transposed fine operator with the reversed phases. -/
theorem smul_inv_transpose_mul_transpose_eq_terminalFieldMaps (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) :
    ((bL : ℂ) * N) • ((ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) bL)⁻¹ᵀ * (blockAverageUnits (s := s) β ψ)ᵀ) =
      ChamberDirac.terminalFieldMaps 𝒟ᵀ (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
        (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [transpose_nonsing_inv, transpose_terminalFineMaps β ψ hN0 hN,
    transpose_blockAverageUnits β ψ hN, Matrix.mul_smul, smul_smul]
  simp only [ChamberDirac.terminalFieldMaps, ChamberDirac.terminalPropagatorMaps]
  congr 1
  field_simp

/-- **The transpose of a coarse operator** ([NL1, eq:rg-step-transpose]): the coarse operator of
the transposed fine operator with the reversed phases. -/
theorem transpose_terminalCoarseMaps (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N)
    (R : Matrix (V × s) (V × s) ℂ) (a : ℝ) :
    (ChamberDirac.terminalCoarseMaps R (blockAverageUnits (s := s) β ψ)
        (blockLiftUnits (s := s) β ψ) a)ᵀ =
      ChamberDirac.terminalCoarseMaps Rᵀ (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
        (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) a := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  rw [ChamberDirac.terminalCoarseMaps_eq, ChamberDirac.terminalCoarseMaps_eq, transpose_sub,
    transpose_smul, transpose_one, transpose_smul, transpose_mul, transpose_mul,
    transpose_nonsing_inv, transpose_terminalFineMaps β ψ hN0 hN,
    transpose_blockLiftUnits β ψ hN0 hN, transpose_blockAverageUnits β ψ hN, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hN',
    mul_one]
  simp only [Matrix.mul_assoc]

end BlockGaussian

section MeanField

variable {V B s G : Type*} [Fintype V] [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s]
  [LinearOrder (V × s)] [LinearOrder (B × s)] [Fintype G] [LinearOrder G]
  (β : V → B) (ψ : V → ℂˣ) {N : ℕ}

/-- **The mean-field translation of an interaction in substituted generators** ([NL1, §9],
`H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#`): for coarse fields `Φ = c e(·, 0)`, `Φ̄ = c e(·, 1)` and the
block coupling `b = b_L N`, the block integration translates `pairMap P₀ P₁ y` to
`(pairMap (K⁻ᵀ P₀) P₁ × c • pairMap (P₀ᵀ H^c)ᵀ (P₁ᵀ H̄^c)ᵀ) y`, with the field maps
`H^c`, `H̄^c` of the second step for `𝒟` and for `𝒟ᵀ` with the reversed phases. -/
theorem meanFieldShift_map_inl_map_pairMap (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N)
    (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ) (c : ℂ) (P₀ P₁ : Matrix (V × s) G ℂ)
    (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ)) :
    meanFieldShift 𝒟 (blockAverageUnits (s := s) β ψ)
        (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹) ((bL : ℂ) * N)
        (fun z ↦ c • (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
        (fun z ↦ c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
        (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y)) =
      ExteriorAlgebra.map (LinearMap.inl ℂ _ ((B × s) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap ((ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
            (blockLiftUnits (s := s) β ψ) bL)⁻¹ᵀ * P₀) P₁ +
        LinearMap.inr ℂ ((V × s) ×ₗ Fin 2 → ℂ) _ ∘ₗ
          (c • pairMap (P₀ᵀ * ChamberDirac.terminalFieldMaps 𝒟 (blockAverageUnits (s := s) β ψ)
            (blockLiftUnits (s := s) β ψ) bL)ᵀ
            (P₁ᵀ * ChamberDirac.terminalFieldMaps 𝒟ᵀ
              (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
              (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL)ᵀ)) y := by
  have hK := add_smul_transpose_mul_eq_terminalFineMaps (s := s) β ψ hN0 hN 𝒟 bL
  have h0 := smul_inv_mul_transpose_eq_terminalFieldMaps (s := s) β ψ hN0 hN 𝒟 bL
  have h1 := smul_inv_transpose_mul_transpose_eq_terminalFieldMaps (s := s) β ψ hN0 hN 𝒟 bL
  rw [meanFieldShift, map_map_apply, map_map_apply, LinearMap.comp_assoc,
    comp_inl_comp_pairMap_eq]
  refine congrArg (fun f ↦ ExteriorAlgebra.map f y) (congrArg₂ (· + ·) ?_ ?_)
  · rw [hK]
  · refine congrArg (LinearMap.inr ℂ ((V × s) ×ₗ Fin 2 → ℂ) _ ∘ₗ ·) ?_
    rw [← pairShift_smul_single]
    refine congrArg₂ pairShift ?_ ?_
    · funext g
      rw [sum_smul_meanFieldSource]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hK, ← h0, Matrix.mul_smul, Matrix.mul_assoc]
      congr!
    · funext g
      rw [sum_smul_meanFieldSource']
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hK, ← h1, Matrix.mul_smul, Matrix.mul_assoc]
      congr!

end MeanField

section Fermion

variable {V B s G : Type*} [Fintype V] [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s]
  [LinearOrder (V × s)] [LinearOrder (B × s)] [Fintype G] [LinearOrder G]
  (β : V → B) (ψ : V → ℂˣ) {N : ℕ}

/-- The coarse quadratic form of the scaled coarse generators:
`-∑ D z z' (c ψ̄'_z)(c ψ'_{z'}) = gaussianForm (c² D)`. -/
theorem neg_sum_smul_single_mul_single (D : Matrix (B × s) (B × s) ℂ) (c : ℂ) :
    -∑ z, ∑ z', D z z' • (ι ℂ (c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ)) *
        ι ℂ (c • (Pi.single (toLex (z', 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))) =
      gaussianForm (c ^ 2 • D) := by
  simp only [gaussianForm, Matrix.smul_apply, smul_eq_mul, map_smul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_smul, sq]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [show D z z' * (c * c) = c * (c * D z z') by ring, mul_assoc]
  congr!

/-- **The fermionic identity of the exact block density** ([NL1, prop:rg-step-density-identity],
at a fixed photon field after the removal of the real gauge, `k ≥ 1`): for coarse fields
`Φ = c e(·, 0)`, `Φ̄ = c e(·, 1)` and the block coupling `b = b_L N`, the block integral of an
interaction in old generators substituted by `pairMap P₀ P₁` is
`det K · exp (gaussianForm (c² N D⁰)) · ∫ e^{-W̄ W} (pairMap (K⁻ᵀ P₀) P₁ × c pairMap (P₀ᵀ H^c)ᵀ
(P₁ᵀ H̄^c)ᵀ) y`, with `K = 𝒟 + b_L Q♯ Q`, the coarse operator `D⁰ = b_L - b_L² Q K⁻¹ Q♯`
(`ChamberDirac.terminalCoarseMaps`) and the field maps `H^c`, `H̄^c` of the second step. -/
theorem berezinPartial_exp_blockAction_mul_map_pairMap
    [Module ℚ (ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ))]
    [Module ℚ (ExteriorAlgebra ℂ (((V × s) ×ₗ Fin 2 → ℂ) × ((B × s) ×ₗ Fin 2 → ℂ)))]
    (hN0 : N ≠ 0) (hN : ∀ e, #{v | β v = e} = N) (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℝ)
    (c : ℂ) (P₀ P₁ : Matrix (V × s) G ℂ) (y : ExteriorAlgebra ℂ (G ×ₗ Fin 2 → ℂ))
    (hK : IsUnit (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
      (blockLiftUnits (s := s) β ψ) bL).det) :
    berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 (blockAverageUnits (s := s) β ψ)
          (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹) ((bL : ℂ) * N)
          (fun z ↦ c • (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
          (fun z ↦ c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ))) *
          ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y)) =
      (ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
          (blockLiftUnits (s := s) β ψ) bL).det •
        (IsNilpotent.exp (gaussianForm ((c ^ 2 * N) • ChamberDirac.terminalCoarseMaps 𝒟
            (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)) *
          berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (LinearMap.inl ℂ _ ((B × s) ×ₗ Fin 2 → ℂ) ∘ₗ
                  pairMap ((ChamberDirac.terminalFineMaps 𝒟 (blockAverageUnits (s := s) β ψ)
                    (blockLiftUnits (s := s) β ψ) bL)⁻¹ᵀ * P₀) P₁ +
                LinearMap.inr ℂ ((V × s) ×ₗ Fin 2 → ℂ) _ ∘ₗ
                  (c • pairMap (P₀ᵀ * ChamberDirac.terminalFieldMaps 𝒟
                    (blockAverageUnits (s := s) β ψ) (blockLiftUnits (s := s) β ψ) bL)ᵀ
                    (P₁ᵀ * ChamberDirac.terminalFieldMaps 𝒟ᵀ
                      (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)
                      (blockLiftUnits (s := s) β fun v ↦ (ψ v)⁻¹) bL)ᵀ)) y)) := by
  have hKe := add_smul_transpose_mul_eq_terminalFineMaps (s := s) β ψ hN0 hN 𝒟 bL
  have hK' : IsUnit (𝒟 + ((bL : ℂ) * N) • ((blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹)ᵀ *
      blockAverageUnits (s := s) β ψ)).det := by
    rw [hKe]; exact hK
  have h := blockIntegration_eq 𝒟 (blockAverageUnits (s := s) β ψ)
    (blockAverageUnits (s := s) β fun v ↦ (ψ v)⁻¹) ((bL : ℂ) * N)
    (fun z ↦ c • (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ))
    (fun z ↦ c • (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ)) hK'
    (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (ExteriorAlgebra.map (pairMap P₀ P₁) y))
  have hm := meanFieldShift_map_inl_map_pairMap β ψ hN0 hN 𝒟 bL c P₀ P₁ y
  rw [meanFieldShift] at hm
  rw [h, hm, neg_sum_smul_single_mul_single, hKe,
    smul_sub_smul_eq_smul_terminalCoarseMaps (s := s) β ψ hN0 hN 𝒟 bL, smul_smul]

end Fermion

section Evaluation

variable {V W C Q : Type*} [Fintype V]

/-- **The evaluation matrix of the old generators**: the rows of the fields `H` at the ordinary
legs and of their Hölder quotients `δ H` at the pair legs, as the substitution matrix
`fromCols Hᵀ (δ H)ᵀ` of `pairMap` (`ψ(x) ↦ ∑ₜ H x t Ψₜ`, `χ(q) ↦ ∑ₜ (δ H) q t Ψₜ`). -/
def evalMatrix (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) [Fintype C] :
    Matrix V (C ⊕ Q) ℂ :=
  fromCols Hᵀ (δ * H)ᵀ

omit [Fintype V] in
@[simp]
theorem evalMatrix_apply_inl [Fintype C] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) (v : V) (x : C) :
    evalMatrix H δ v (Sum.inl x) = H x v := rfl

omit [Fintype V] in
theorem evalMatrix_apply_inr [Fintype C] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) (v : V) (q : Q) :
    evalMatrix H δ v (Sum.inr q) = ∑ x, δ q x * H x v := rfl

omit [Fintype V] in
/-- **The column of an evaluated leg only reads the rows of its sites**: the columns of
`evalMatrix H δ` and `evalMatrix H' δ` at the ordinary leg `x` agree if the rows of `H` and `H'` at
`x` agree, and at the pair leg `q` if they agree at every site with `δ q x ≠ 0`. -/
theorem evalMatrix_apply_congr [Fintype C] {H H' : Matrix C V ℂ} (δ : Matrix Q C ℂ) {g : C ⊕ Q}
    (h : ∀ x, (g = Sum.inl x ∨ ∃ q, g = Sum.inr q ∧ δ q x ≠ 0) → H x = H' x) (v : V) :
    evalMatrix H δ v g = evalMatrix H' δ v g := by
  rcases g with x | q
  · simp only [evalMatrix_apply_inl]
    rw [h x (Or.inl rfl)]
  · rw [evalMatrix_apply_inr, evalMatrix_apply_inr]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hq : δ q x = 0
    · rw [hq, zero_mul, zero_mul]
    · rw [h x (Or.inr ⟨q, rfl, hq⟩)]

/-- **Mean fields of evaluated generators**: composing the evaluation at `H` with the field map
`M` of the next step is the evaluation at `H M`, `(evalMatrix H δ)ᵀ M = (evalMatrix (H M) δ)ᵀ`. -/
theorem transpose_evalMatrix_mul [Fintype C] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ)
    (M : Matrix V W ℂ) :
    (evalMatrix H δ)ᵀ * M = (evalMatrix (H * M) δ)ᵀ := by
  rw [evalMatrix, evalMatrix, transpose_fromCols, transpose_fromCols, transpose_transpose,
    transpose_transpose, transpose_transpose, transpose_transpose, fromRows_mul,
    Matrix.mul_assoc]

end Evaluation

section Chamber

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B B' : Type*} [DecidableEq B] [Fintype B] [DecidableEq B']
  [Fintype B'] (β : X → B) (π : B → B') (η b bL μ L : ℝ)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (χ : B → ℂˣ)

/-- **The barred field map at a complex connection** `H̄_k`: the field map of the transposed
chamber operator `(η⁻¹ ∑ᵢ Δᵢ(z) + μ)ᵀ` with the reversed block phases (the field map
`C⁻¹ H_k(-B) C` of [NL1] through the transpose identities, eq:rg-step-transpose). -/
def barMeanFieldC : Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ :=
  ChamberDirac.terminalFieldMaps ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)ᵀ
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ v.1)⁻¹))
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ v.1)⁻¹)) b

variable {p γ w ρ β π η b bL μ L z ψ χ}

/-- **The barred field maps of two levels** ([NL1, eq:rg-step-induced-fields], barred): the barred
field map of level `k` at the barred mean field of the block integration is the barred field map of
level `k + 1`, `H̄_k(B) (b_L (K_kᵀ)⁻¹ Q♯(χ⁻¹)) = H̄_{k+1}(B')`. -/
theorem barMeanFieldC_mul_terminalFieldMaps_transpose (hL : L ≠ 0) (hb : b ≠ 0)
    (hbL : b + bL ≠ 0) {N Nπ : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (hNπ0 : Nπ ≠ 0) (hNπ : ∀ e, #{x | π x = e} = Nπ) (hπ : Function.Surjective π)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ z ψ)
      (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL).det) :
    barMeanFieldC p γ w ρ β η b μ z ψ * ChamberDirac.terminalFieldMaps
        (coarseOperatorC p γ w ρ β η b μ z ψ)ᵀ (blockAverageUnits (s := s) π fun e ↦ (χ e)⁻¹)
        (blockLiftUnits (s := s) π fun e ↦ (χ e)⁻¹) bL =
      barMeanFieldC p γ w ρ (π ∘ β) (η / L) (L * (b * bL / (b + bL))) (L * μ) z
        (fun x ↦ χ (β x) * ψ x) := by
  have hNc : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} =
      N * Fintype.card (SignedPerm (Fin (n + 1))) := card_filter_chamber_eq β hN
  have hNc0 : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    Nat.mul_ne_zero hN0 Fintype.card_ne_zero
  have hT : (coarseOperatorC p γ w ρ β η b μ z ψ)ᵀ =
      ChamberDirac.terminalCoarseMaps
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ v.1)⁻¹))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ v.1)⁻¹)) b :=
    transpose_terminalCoarseMaps (s := s) _ _ hNc0 hNc _ b
  have hF' : IsUnit (ChamberDirac.terminalFineMaps
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)ᵀ
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ v.1)⁻¹))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ v.1)⁻¹)) b).det := by
    rw [← transpose_terminalFineMaps (s := s) _ _ hNc0 hNc, det_transpose]
    exact hF
  have hK' : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ z ψ)ᵀ
      (blockAverageUnits (s := s) π fun e ↦ (χ e)⁻¹)
      (blockLiftUnits (s := s) π fun e ↦ (χ e)⁻¹) bL).det := by
    rw [← transpose_terminalFineMaps (s := s) _ _ hNπ0 hNπ, det_transpose]
    exact hK
  rw [hT] at hK' ⊢
  have h := ChamberDirac.terminalFieldMaps_blockAverageUnits_step hL hb hbL hNc hπ hF' hK'
  rw [barMeanFieldC, h, barMeanFieldC, Matrix.inv_smul_add_smul_one_succ hL, transpose_smul]
  congr 3 <;> (funext v; simp [mul_comm])

end Chamber

end AffineSignedPerm
