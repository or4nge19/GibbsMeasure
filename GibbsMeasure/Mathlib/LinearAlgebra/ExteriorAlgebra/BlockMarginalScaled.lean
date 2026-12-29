/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockDensity

/-!
# The block marginal at scaled coarse fields

`berezin_berezinPartial_exp_blockAction_zero_mul` integrates the Gaussian block transformation at
the coarse fields `Φ_z = e(z, 0)`, `Φ̄_z = e(z, 1)`. Here the coarse fields carry scalars,
`Φ_z = a_z e(z, 0)`, `Φ̄_z = a'_z e(z, 1)` (in [NL1] the scaled, phased outgoing fields
`L⁻¹ e^{± i e ω} Ψ'`):

* `map_prodMap_pairMap_blockAction`: the block action at the scaled fields is the image of the
  one at `e(z, 0)`, `e(z, 1)` under the diagonal substitution `pairMap (diag a) (diag a')` of the
  coarse generators (acting on the external factor only);
* `berezin_berezinPartial_exp_blockAction_smul_mul`: hence, by naturality of the partial integral
  in the external generators (`ExteriorAlgebra.map_berezinPartial`) and the determinant of the
  substitution (`ExteriorAlgebra.berezin_map_pairMap`), the marginal is
  `(∏ a) (∏ a') b^{|μ|} ∫ DΨ F`;
* `WeightedEven.berezin_val_blockIntegral_smul`, `WeightedEven.berezin_val_blockTransform_smul`:
  the same for the fine block integral and the block transformation of even densities,
  `∫ DΦ (T F) = c (∏ a) (∏ a') b^{|μ|} ∫_S dμ(ζ) ∫ DΨ F(ζ)`.

Searched (pin `d13f23b7` and the carrier's `Mathlib/LinearAlgebra/ExteriorAlgebra/`): the
naturality `ExteriorAlgebra.map_berezinPartial` (PartialBerezin) is the generic lemma needed; no
marginal at scaled coarse fields existed.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3,
  eq:rg-step-block-marginal.
-/

@[expose] public section

open Finset Module Matrix MeasureTheory

namespace ExteriorAlgebra

section Scaled

variable {R κ μ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ] [LinearOrder μ]

/-- The diagonal substitution of the generator pairs scales `ψ_z` by `a_z`. -/
theorem pairMap_diagonal_single_zero (a a' : μ → R) (z : μ) :
    pairMap (diagonal a) (diagonal a') (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → R) =
      a z • Pi.single (toLex (z, 0)) 1 := by
  rw [pairMap_single_zero]
  simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The diagonal substitution of the generator pairs scales `ψ̄_z` by `a'_z`. -/
theorem pairMap_diagonal_single_one (a a' : μ → R) (z : μ) :
    pairMap (diagonal a) (diagonal a') (Pi.single (toLex (z, 1)) 1 : μ ×ₗ Fin 2 → R) =
      a' z • Pi.single (toLex (z, 1)) 1 := by
  rw [pairMap_single_one]
  simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Scaled coarse fields are a substitution of the coarse generators**: the block action with
the coarse fields `Φ_z = a_z e(z, 0)`, `Φ̄_z = a'_z e(z, 1)` is the image of the one with
`Φ_z = e(z, 0)`, `Φ̄_z = e(z, 1)` under `id × pairMap (diag a) (diag a')`. -/
theorem map_prodMap_pairMap_blockAction (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R)
    (a a' : μ → R) :
    map ((LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap (pairMap (diagonal a) (diagonal a')))
        (blockAction 𝒟 𝒜 𝒜' b (fun z ↦ Pi.single (toLex (z, 0)) 1)
          (fun z ↦ Pi.single (toLex (z, 1)) 1)) =
      blockAction 𝒟 𝒜 𝒜' b (fun z ↦ a z • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ a' z • Pi.single (toLex (z, 1)) 1) := by
  have hl : (LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap (pairMap (diagonal a) (diagonal a'))
      ∘ₗ LinearMap.inl R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R) = LinearMap.inl R _ _ :=
    LinearMap.ext fun _ ↦ by simp
  have hσ (v : μ ×ₗ Fin 2 → R) (u : κ ×ₗ Fin 2 → R) :
      (LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap (pairMap (diagonal a) (diagonal a'))
        (LinearMap.inr R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R) v - LinearMap.inl R _ _ u) =
        LinearMap.inr R _ _ (pairMap (diagonal a) (diagonal a') v) - LinearMap.inl R _ _ u := by
    simp
  rw [blockAction, blockAction, map_sub, map_map_apply, hl, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_mul, map_apply_ι, map_apply_ι, hσ, hσ, pairMap_diagonal_single_zero,
    pairMap_diagonal_single_one]

variable [Algebra ℚ R]

/-- **The block marginal at scaled coarse fields**: integrating out the fine fields and then the
coarse fields of `exp (-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩) F(Ψ)` at `Φ_z = a_z e(z, 0)`,
`Φ̄_z = a'_z e(z, 1)` gives `(∏ a) (∏ a') b^{|μ|} ∫ DΨ F`. -/
theorem berezin_berezinPartial_exp_blockAction_smul_mul (𝒜 𝒜' : Matrix μ κ R) (b : R)
    (a a' : μ → R) (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (μ ×ₗ Fin 2))
        (berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b (fun z ↦ a z • Pi.single (toLex (z, 0)) 1)
            (fun z ↦ a' z • Pi.single (toLex (z, 1)) 1)) *
            map (LinearMap.inl R _ (μ ×ₗ Fin 2 → R)) F)) =
      (∏ z, a z) * (∏ z, a' z) * b ^ Fintype.card μ *
        berezin (Pi.basisFun R (κ ×ₗ Fin 2)) F := by
  have hF : map ((LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap
      (pairMap (diagonal a) (diagonal a'))) (map (LinearMap.inl R _ (μ ×ₗ Fin 2 → R)) F) =
      map (LinearMap.inl R _ (μ ×ₗ Fin 2 → R)) F := by
    have hl : (LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap
        (pairMap (diagonal a) (diagonal a')) ∘ₗ LinearMap.inl R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R) =
        LinearMap.inl R _ _ :=
      LinearMap.ext fun _ ↦ by simp
    rw [map_map_apply, hl]
  have hE : IsNilpotent.exp (blockAction 0 𝒜 𝒜' b (fun z ↦ a z • Pi.single (toLex (z, 0)) 1)
      (fun z ↦ a' z • Pi.single (toLex (z, 1)) 1)) =
      map ((LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] _).prodMap
        (pairMap (diagonal a) (diagonal a')))
        (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b (fun z ↦ Pi.single (toLex (z, 0)) 1)
          (fun z ↦ Pi.single (toLex (z, 1)) 1))) := by
    rw [IsNilpotent.map_exp (isNilpotent_blockAction _ _ _ _ _ _),
      map_prodMap_pairMap_blockAction]
  rw [hE, ← hF, ← map_mul, ← map_berezinPartial, berezin_map_pairMap,
    berezin_berezinPartial_exp_blockAction_zero_mul, det_diagonal, det_diagonal]
  ring

end Scaled

namespace WeightedEven

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [Fintype μ] [LinearOrder μ]
  (w : κ ×ₗ Fin 2 → ℝ) (w₂ : μ ×ₗ Fin 2 → ℝ)

/-- **The block marginal of the fine block integral at scaled coarse fields**: at
`Φ_z = a_z e(z, 0)`, `Φ̄_z = a'_z e(z, 1)` the total integral of the block integral is
`(∏ a) (∏ a') b^{|μ|} ∫ DΨ F`. -/
theorem berezin_val_blockIntegral_smul (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (a a' : μ → ℂ)
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    berezin (Pi.basisFun ℂ (μ ×ₗ Fin 2)) (val _ w₂ (blockIntegral w w₂ 𝒜 𝒜' b
      (fun z ↦ a z • Pi.single (toLex (z, 0)) 1) (fun z ↦ a' z • Pi.single (toLex (z, 1)) 1)
        x)) =
      (∏ z, a z) * (∏ z, a' z) * b ^ Fintype.card μ *
        berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w x) :=
  berezin_berezinPartial_exp_blockAction_smul_mul 𝒜 𝒜' b a a' _

variable [Fact (∀ q, 0 < w q)] [Fact (∀ q, 0 < w₂ q)] {Ω : Type*} [MeasurableSpace Ω]

/-- **The marginal of the block transformation at scaled coarse fields**: at
`Φ_z = a_z e(z, 0)`, `Φ̄_z = a'_z e(z, 1)`,
`∫ DΦ (T F) = c (∏ a) (∏ a') b^{|μ|} ∫_S dμ(ζ) ∫ DΨ F(ζ)`. -/
theorem berezin_val_blockTransform_smul (c : ℂ) (ν : Measure Ω) (S : Set Ω)
    (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (a a' : μ → ℂ)
    {F : Ω → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w} (hF : IntegrableOn F S ν) :
    berezin (Pi.basisFun ℂ (μ ×ₗ Fin 2)) (val _ w₂ (blockTransform w w₂ c ν S 𝒜 𝒜' b
      (fun z ↦ a z • Pi.single (toLex (z, 0)) 1) (fun z ↦ a' z • Pi.single (toLex (z, 1)) 1)
        F)) =
      c * ((∏ z, a z) * (∏ z, a' z) * b ^ Fintype.card μ) *
        ∫ ζ in S, berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w (F ζ)) ∂ν := by
  have hI : berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w (∫ ζ in S, F ζ ∂ν)) =
      ∫ ζ in S, berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w (F ζ)) ∂ν :=
    ((LinearMap.toContinuousLinearMap ((berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))).comp
      (val _ w).toLinearMap))).integral_comp_comm hF |>.symm
  rw [blockTransform_eq w w₂ c ν S 𝒜 𝒜' b _ _ hF, map_smul, map_smul,
    berezin_val_blockIntegral_smul, smul_eq_mul, hI, mul_assoc c]

end WeightedEven

end ExteriorAlgebra
