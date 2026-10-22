/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockIntegration

/-!
# The Gaussian block integration with the block averages

FBM1 Theorem B (`thm:fermion-block-integration`) for the block averages: integrating out the
fields on the sites `V × s` (the unit spinors at level `k ≥ 1`, the chamber spinors at level
`0`) against coarse fields on the blocks `B × s`, coupled through `𝒜 = Q(A)` and
`𝒜' = Q(-A)` (`blockAverage` with phases `φ` and `φ⁻¹`), with the target pairing of measure `N`
(the number of sites per block, `L³` in FBM1), the quadratic operator is

  `K = 𝒟 + b_L Π`,  `Π = Q♯ Q`  (`blockMean`),

FBM1's `K_k = D_k + b_L P_L` and `K_0 = D_A + μ + b_L J P_L J*`
(`blockIntegration_blockAverage_eq`). The coarse operator is `D⁰ = b - b² 𝒜 K⁻¹ 𝒜'ᵀ` with
`b = b_L N`.

## References

* FBM1: *Chamber fermion locality and local integration*, §5.2, Theorem B.
-/

@[expose] public section

open Finset Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {V B s N : Type*} [Fintype V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s] [LinearOrder (V × s)] [AddCommGroup N] [Module ℂ N]

omit [LinearOrder (V × s)] [AddCommGroup N] [Module ℂ N] in
/-- **The quadratic operator of the block integration is `𝒟 + b_L Π`**: with the target pairing
of measure `N`, `𝒟 + b_L N 𝒜'ᵀ 𝒜 = 𝒟 + b_L Π`, `𝒜 = Q(φ)`, `𝒜' = Q(φ⁻¹)`. -/
theorem add_smul_transpose_blockAverage_inv_mul_blockAverage (β : V → B) (φ : V → Circle)
    {Nb : ℕ} (hN0 : Nb ≠ 0) (hN : ∀ e, #{v | β v = e} = Nb) (𝒟 : Matrix (V × s) (V × s) ℂ)
    (bL : ℂ) :
    𝒟 + (bL * Nb) • ((blockAverage (s := s) β fun v ↦ (φ v)⁻¹)ᵀ * blockAverage β φ) =
      𝒟 + bL • blockMean β φ := by
  rw [mul_smul, smul_transpose_blockAverage_inv_mul_blockAverage β φ hN0 hN]

/-- **FBM1 Theorem B with the block averages** (Gaussian-block-integration): for
`K = 𝒟 + b_L Π` invertible, the block integral against the coarse fields `Φ, Φ̄` with coupling
`b = b_L N` is `det K · exp (-⟨Φ̄, D⁰ Φ⟩) · ∫ exp (-⟨W̄, W⟩) F(W̄ + K⁻ᵀ s̄, K⁻¹ W + K⁻¹ s)`,
`D⁰ = b - b² 𝒜 K⁻¹ 𝒜'ᵀ`, `s = b 𝒜'ᵀ Φ`, `s̄ = b 𝒜ᵀ Φ̄`. -/
theorem blockIntegration_blockAverage_eq [Module ℚ (ExteriorAlgebra ℂ N)]
    [Module ℚ (ExteriorAlgebra ℂ (((V × s) ×ₗ Fin 2 → ℂ) × N))]
    (β : V → B) (φ : V → Circle) {Nb : ℕ} (hN0 : Nb ≠ 0) (hN : ∀ e, #{v | β v = e} = Nb)
    (𝒟 : Matrix (V × s) (V × s) ℂ) (bL : ℂ) (Φ Φ' : B × s → N)
    (hK : IsUnit (𝒟 + bL • blockMean β φ).det)
    (F : ExteriorAlgebra ℂ (((V × s) ×ₗ Fin 2 → ℂ) × N)) :
    let 𝒜 := blockAverage (s := s) β φ
    let 𝒜' := blockAverage (s := s) β fun v ↦ (φ v)⁻¹
    let K := 𝒟 + bL • blockMean β φ
    let b := bL * Nb
    berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b Φ Φ') * F) =
      K.det • (IsNilpotent.exp (-∑ z, ∑ z', (b • (1 : Matrix (B × s) (B × s) ℂ) -
            b ^ 2 • (𝒜 * K⁻¹ * 𝒜'ᵀ)) z z' • (ι ℂ (Φ' z) * ι ℂ (Φ z'))) *
          berezinPartial (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
            (ExteriorAlgebra.map (LinearMap.inl ℂ _ N) (IsNilpotent.exp (gaussianForm 1)) *
              ExteriorAlgebra.map (((pairMap K⁻¹ᵀ 1).prodMap LinearMap.id) ∘ₗ
                (LinearMap.id + LinearMap.inr ℂ _ N ∘ₗ
                  pairShift (fun t ↦ ∑ u, K⁻¹ t u • ∑ z, (b * 𝒜' z u) • Φ z)
                    (fun t ↦ ∑ u, K⁻¹ u t • ∑ z, (b * 𝒜 z u) • Φ' z) ∘ₗ
                    LinearMap.fst ℂ _ N)) F)) := by
  intro 𝒜 𝒜' K b
  have hKe : 𝒟 + b • (𝒜'ᵀ * 𝒜) = K :=
    add_smul_transpose_blockAverage_inv_mul_blockAverage β φ hN0 hN 𝒟 bL
  have h := blockIntegration_eq 𝒟 𝒜 𝒜' b Φ Φ' (hKe ▸ hK) F
  rw [hKe] at h
  exact h

end AffineSignedPerm
