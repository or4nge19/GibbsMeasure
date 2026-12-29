/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockGauge

/-!
# The marginal of the Gaussian block transformation

Integrating out first the fine fields `Ψ` and then the coarse fields `Φ` of
`exp (-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩) F(Ψ)` gives `b^{|μ|} ∫ DΨ F`
(`berezin_berezinPartial_exp_blockAction_zero_mul`, [NL1, eq:rg-step-block-marginal]): the block
transformation preserves the total integral up to the outgoing Gaussian normalization.

The proof integrates in the other order (`berezin_berezinPartial_comm`, Berezin–Fubini for the two
orders of the generators: no sign when the generators integrated second are even in number), and
translates the coarse fields by the averaged fine fields, `Φ ↦ Φ + 𝒜 Ψ`, which leaves the partial
integral over `Φ` unchanged (`ExteriorAlgebra.berezinPartial_map_translate`); what remains is the
coarse Gaussian `∫ DΦ e^{-b ⟨Φ̄, Φ⟩} = b^{|μ|}`.

Phases of the coarse fields (`e^{± i e ω}` in [NL1]) are moved into `𝒜`, `𝒜'` by
`ExteriorAlgebra.map_blockAction_gauge`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3,
  eq:rg-step-block-marginal.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

section Comm

variable {R P N : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
  {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- **Berezin–Fubini in both orders**: when the generators of `N` are even in number, integrating
out first those of `P` and then those of `N` is integrating out first those of `N` and then those
of `P`. -/
theorem berezin_berezinPartial_comm (b : Basis I R P) (b₂ : Basis J R N)
    (hJ : Even (Fintype.card J)) (x : ExteriorAlgebra R (P × N)) :
    berezin b₂ (berezinPartial b x) =
      berezin b (berezinPartial b₂ (map (LinearEquiv.prodComm R P N).toLinearMap x)) := by
  have hl : (LinearEquiv.prodComm R P N).toLinearMap ∘ₗ LinearMap.inl R P N =
      LinearMap.inr R N P := by ext <;> simp
  have hr : (LinearEquiv.prodComm R P N).toLinearMap ∘ₗ LinearMap.inr R P N =
      LinearMap.inl R N P := by ext <;> simp
  have h := linearMap_ext_map_inl_mul_map_inr (F := berezin b₂ ∘ₗ berezinPartial b)
    (G := berezin b ∘ₗ berezinPartial b₂ ∘ₗ
      (map (LinearEquiv.prodComm R P N).toLinearMap).toLinearMap) fun a c ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map, hl, hr,
        berezinPartial_map_inl_mul_map_inr, berezinPartial_map_inr_mul_of_even b₂ hJ,
        berezinPartial_map_inl, map_smul, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
  exact LinearMap.congr_fun h x

end Comm

section Marginal

variable {R κ μ : Type*} [CommRing R] [Algebra ℚ R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [LinearOrder μ]

variable (R) in
/-- The averaged fine fields `-(𝒜 Ψ)_z`, `-(𝒜' Ψ̄)_z` attached to the coarse generators
`Φ_z = e (z, 0)`, `Φ̄_z = e (z, 1)`: the translation of the coarse fields in the block marginal. -/
noncomputable def averageShift (𝒜 𝒜' : Matrix μ κ R) : (μ ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R) :=
  ∑ z, ((LinearMap.proj (toLex (z, 0)) : (μ ×ₗ Fin 2 → R) →ₗ[R] R).smulRight
      (-∑ t, 𝒜 z t • (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R)) +
    (LinearMap.proj (toLex (z, 1)) : (μ ×ₗ Fin 2 → R) →ₗ[R] R).smulRight
      (-∑ t, 𝒜' z t • (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R)))

omit [Algebra ℚ R] in
theorem averageShift_single_zero (𝒜 𝒜' : Matrix μ κ R) (z : μ) :
    averageShift R 𝒜 𝒜' (Pi.single (toLex (z, 0)) 1) =
      -∑ t, 𝒜 z t • (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) := by
  simp [averageShift, Pi.single_apply, Prod.ext_iff]

omit [Algebra ℚ R] in
theorem averageShift_single_one (𝒜 𝒜' : Matrix μ κ R) (z : μ) :
    averageShift R 𝒜 𝒜' (Pi.single (toLex (z, 1)) 1) =
      -∑ t, 𝒜' z t • (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R) := by
  simp [averageShift, Pi.single_apply, Prod.ext_iff]

omit [Algebra ℚ R] in
theorem map_map_apply {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂)
    (x : ExteriorAlgebra R M₁) : map f (map g x) = map (f ∘ₗ g) x := by
  rw [← map_comp_map, AlgHom.comp_apply]

omit [Algebra ℚ R] in
/-- The coarse Gaussian form `-b ⟨Φ̄, Φ⟩`. -/
theorem gaussianForm_smul_one (b : R) :
    gaussianForm (b • (1 : Matrix μ μ R)) =
      -(b • ∑ z, ι R (Pi.single (toLex (z, 1)) 1 : μ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → R)) := by
  simp only [gaussianForm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]

omit [Algebra ℚ R] in
/-- The swapped block action is the coarse Gaussian, translated by the averaged fine fields. -/
theorem map_prodComm_blockAction_zero (𝒜 𝒜' : Matrix μ κ R) (b : R) :
    map (LinearEquiv.prodComm R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R)).toLinearMap
        (blockAction 0 𝒜 𝒜' b (fun z ↦ Pi.single (toLex (z, 0)) 1)
          (fun z ↦ Pi.single (toLex (z, 1)) 1)) =
      map ((LinearMap.id + LinearMap.inr R _ _ ∘ₗ averageShift R 𝒜 𝒜' ∘ₗ LinearMap.fst R _ _) ∘ₗ
        LinearMap.inl R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R))
          (gaussianForm (b • (1 : Matrix μ μ R))) := by
  have hg : gaussianForm (0 : Matrix κ κ R) = 0 := by simp [gaussianForm]
  rw [gaussianForm_smul_one, blockAction, hg, map_zero, zero_sub]
  simp only [map_neg, map_smul, map_sum, map_mul, map_apply_ι]
  congr 2
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 2
  · refine Prod.ext ?_ ?_
    · simp [Prod.snd_sum]
    · simp [Prod.fst_sum, averageShift_single_one]
  · refine Prod.ext ?_ ?_
    · simp [Prod.snd_sum]
    · simp [Prod.fst_sum, averageShift_single_zero]

/-- **The marginal of the block transformation** ([NL1, eq:rg-step-block-marginal]): integrating
out the fine fields and then the coarse fields of `exp (-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩) F(Ψ)` gives
`b^{|μ|} ∫ DΨ F`. -/
theorem berezin_berezinPartial_exp_blockAction_zero_mul (𝒜 𝒜' : Matrix μ κ R) (b : R)
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (μ ×ₗ Fin 2))
        (berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b (fun z ↦ Pi.single (toLex (z, 0)) 1)
            (fun z ↦ Pi.single (toLex (z, 1)) 1)) *
            map (LinearMap.inl R _ (μ ×ₗ Fin 2 → R)) F)) =
      b ^ Fintype.card μ * berezin (Pi.basisFun R (κ ×ₗ Fin 2)) F := by
  have hJ : Even (Fintype.card (μ ×ₗ Fin 2)) := by simp [Fintype.card_lex]
  set τ := LinearMap.id + LinearMap.inr R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R) ∘ₗ
    averageShift R 𝒜 𝒜' ∘ₗ LinearMap.fst R _ _
  have hτ : τ ∘ₗ LinearMap.inr R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R) =
      LinearMap.inr R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R) := by ext <;> simp [τ]
  have hr : (LinearEquiv.prodComm R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R)).toLinearMap ∘ₗ
      LinearMap.inl R _ _ = LinearMap.inr R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R) := by
    ext <;> simp
  have hF : map (LinearEquiv.prodComm R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R)).toLinearMap
      (map (LinearMap.inl R _ (μ ×ₗ Fin 2 → R)) F) =
      map τ (map (LinearMap.inr R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R)) F) := by
    rw [map_map_apply, map_map_apply, hr, hτ]
  have hG : map (LinearEquiv.prodComm R (κ ×ₗ Fin 2 → R) (μ ×ₗ Fin 2 → R)).toLinearMap
      (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b (fun z ↦ Pi.single (toLex (z, 0)) 1)
        (fun z ↦ Pi.single (toLex (z, 1)) 1))) =
      map τ (map (LinearMap.inl R (μ ×ₗ Fin 2 → R) (κ ×ₗ Fin 2 → R))
        (IsNilpotent.exp (gaussianForm (b • (1 : Matrix μ μ R))))) := by
    rw [IsNilpotent.map_exp (isNilpotent_blockAction _ _ _ _ _ _), map_prodComm_blockAction_zero,
      map_map_apply, IsNilpotent.map_exp (isNilpotent_gaussianForm _)]
  rw [berezin_berezinPartial_comm _ _ hJ, map_mul, hF, hG, ← map_mul,
    berezinPartial_map_translate, berezinPartial_map_inl_mul_map_inr, map_smul,
    berezin_exp_gaussianForm, det_smul, det_one, mul_one, smul_eq_mul]

end Marginal

end ExteriorAlgebra
