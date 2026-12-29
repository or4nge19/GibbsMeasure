/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockMarginal
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExpectation

/-!
# Gaussian densities and the block transformation on the even Grassmann algebra

Densities of a Gaussian block renormalization step are even elements of a complex Grassmann
algebra (`ExteriorAlgebra.WeightedEven`), so that exponentials of interactions with a vacuum term
and integrals over a photon field are taken in a Banach algebra.

* `WeightedEven.gaussianDensity D₀ A c V = (det D₀)⁻¹ e^c exp (-⟨Ψ̄, A Ψ⟩ + V)`: the density
  whose Berezin integral is `berezinDensity` (`berezin_val_gaussianDensity`).
* `blockAction_mem_even`, `exp_blockAction_mem_even`: the block action
  `-⟨Ψ̄, 𝒟 Ψ⟩ - b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩` and its exponential are even.
* `WeightedEven.blockIntegral 𝒜 𝒜' b φ φ'`: the fine Berezin integral
  `F ↦ ∫ DΨ e^{-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩} F(Ψ)`, from even densities of the fine generators to even
  elements of the coarse generators `Φ_z = φ z`, `Φ̄_z = φ' z`;
  `berezin_val_blockIntegral`: at `Φ = e(·, 0)`, `Φ̄ = e(·, 1)` its total integral is
  `b^{|μ|} ∫ DΨ F` (the block marginal `berezin_berezinPartial_exp_blockAction_zero_mul`).
* `WeightedEven.blockTransform c μ S 𝒜 𝒜' b φ φ' F = c ∫_S dμ(ζ) ∫ DΨ e^{…} F(ζ)`, a family of
  even densities indexed by a field `ζ` integrated over a set `S`; `blockTransform_eq` moves the
  fine integral out of the field integral, `berezin_val_blockTransform` is the marginal
  `∫ DΦ (T F) = c b^{|μ|} ∫_S dμ(ζ) ∫ DΨ F(ζ)`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3:
  eq:rg-step-input-density, eq:rg-step-block-transformation, eq:rg-step-block-marginal.
-/

@[expose] public section

noncomputable section

open Finset Module Matrix MeasureTheory

namespace ExteriorAlgebra

section Even

variable {R κ μ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [AddCommGroup N] [Module R N]

/-- **The block action is even**: a Gaussian form and a sum of products of two generators. -/
theorem blockAction_mem_even (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    blockAction 𝒟 𝒜 𝒜' b φ φ' ∈
      CliffordAlgebra.even (0 : QuadraticForm R ((κ ×ₗ Fin 2 → R) × N)) :=
  Subalgebra.sub_mem _
    (map_mem_even _ (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)))
    (Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun _ _ ↦
      mem_even_of_mem_exteriorPower_two (ι_mul_ι_mem_exteriorPower _ _)) _)

/-- **The exponential of the block action is even.** -/
theorem exp_blockAction_mem_even [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))] (𝒟 : Matrix κ κ R)
    (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b φ φ') ∈
      CliffordAlgebra.even (0 : QuadraticForm R ((κ ×ₗ Fin 2 → R) × N)) :=
  exp_mem_even (blockAction_mem_even 𝒟 𝒜 𝒜' b φ φ')

end Even

namespace WeightedEven

section Density

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ)
  [Fact (∀ q, 0 < w q)]

/-- **The Gaussian density** `(det D₀)⁻¹ e^c exp (-⟨Ψ̄, A Ψ⟩ + V)` of the quadratic action `A` and
the even interaction `V`, relative to the reference matrix `D₀`; its Berezin integral is
`berezinDensity` (`berezin_val_gaussianDensity`). -/
def gaussianDensity (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w :=
  ((D₀.det)⁻¹ * Complex.exp c) • NormedSpace.exp (gaussianFormEven w A + V)

omit [DecidableEq κ] in
/-- The Gaussian factor of the density is the finite exponential of the Gaussian form:
`exp (-⟨Ψ̄, A Ψ⟩ + V) = exp (-⟨Ψ̄, A Ψ⟩) exp V`. -/
theorem val_exp_gaussianFormEven_add (A : Matrix κ κ ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    val _ w (NormedSpace.exp (gaussianFormEven w A + V)) =
      IsNilpotent.exp (gaussianForm A) * val _ w (NormedSpace.exp V) := by
  have h := exp_gaussianForm_mul_val_exp_eq (w := w) A 0 V
  have h0 : gaussianForm (0 : Matrix κ κ ℂ) = 0 := by simp [gaussianForm]
  simp only [h0, IsNilpotent.exp_zero, one_mul, sub_zero] at h
  exact h.symm

/-- **The integral of the Gaussian density is the Berezin density.** -/
theorem berezin_val_gaussianDensity (D₀ A : Matrix κ κ ℂ) (c : ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w (gaussianDensity w D₀ A c V)) =
      berezinDensity D₀ A c (reweight _ w 1 V) := by
  rw [gaussianDensity, map_smul, val_exp_gaussianFormEven_add, map_smul, berezinDensity,
    val_exp_reweight, smul_eq_mul]

end Density

section Block

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [Fintype μ] [LinearOrder μ]
  (w : κ ×ₗ Fin 2 → ℝ) (w₂ : μ ×ₗ Fin 2 → ℝ)

/-- **The fine block integral** `F ↦ ∫ DΨ e^{-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩} F(Ψ)` of even densities of
the fine generators `κ ×ₗ Fin 2`, with values in the even elements of the coarse generators
`μ ×ₗ Fin 2` (the external fields `Φ_z = φ z`, `Φ̄_z = φ' z`). -/
def blockIntegral (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) :
    WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w →ₗ[ℂ] WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂
    where
  toFun x := ⟨berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b φ φ') *
        map (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ)) (val _ w x)),
    berezinPartial_mem_even _ ⟨Fintype.card κ, by simp; ring⟩
      (Subalgebra.mul_mem _ (exp_blockAction_mem_even 0 𝒜 𝒜' b φ φ')
        (map_mem_even _ x.2))⟩
  map_add' x y := Subtype.ext (by simp only [map_add, mul_add]; rfl)
  map_smul' c x := Subtype.ext (by simp only [map_smul, mul_smul_comm]; rfl)

omit [LinearOrder μ] in
theorem val_blockIntegral (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ)
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    val _ w₂ (blockIntegral w w₂ 𝒜 𝒜' b φ φ' x) =
      berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 0 𝒜 𝒜' b φ φ') *
          map (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ)) (val _ w x)) :=
  rfl

/-- **The block marginal** ([NL1, eq:rg-step-block-marginal]): at the coarse fields
`Φ_z = e(z, 0)`, `Φ̄_z = e(z, 1)` the total integral of the block integral is `b^{|μ|} ∫ DΨ F`. -/
theorem berezin_val_blockIntegral (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ)
    (x : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    berezin (Pi.basisFun ℂ (μ ×ₗ Fin 2)) (val _ w₂ (blockIntegral w w₂ 𝒜 𝒜' b
      (fun z ↦ Pi.single (toLex (z, 0)) 1) (fun z ↦ Pi.single (toLex (z, 1)) 1) x)) =
      b ^ Fintype.card μ * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w x) :=
  berezin_berezinPartial_exp_blockAction_zero_mul 𝒜 𝒜' b _

variable [Fact (∀ q, 0 < w q)] [Fact (∀ q, 0 < w₂ q)] {Ω : Type*} [MeasurableSpace Ω]

/-- **The block transformation** `T F = c ∫_S dμ(ζ) ∫ DΨ e^{-b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩} F(ζ)` of a
family `F` of even densities indexed by a field `ζ` ([NL1, eq:rg-step-block-transformation]). -/
def blockTransform (c : ℂ) (ν : Measure Ω) (S : Set Ω) (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ)
    (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) (F : Ω → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    WeightedEven (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂ :=
  c • ∫ ζ in S, blockIntegral w w₂ 𝒜 𝒜' b φ φ' (F ζ) ∂ν

/-- For an integrable family the fine block integral comes out of the field integral:
`T F = c ∫ DΨ e^{…} ∫_S F`. -/
theorem blockTransform_eq (c : ℂ) (ν : Measure Ω) (S : Set Ω) (𝒜 𝒜' : Matrix μ κ ℂ) (b : ℂ)
    (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) {F : Ω → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hF : IntegrableOn F S ν) :
    blockTransform w w₂ c ν S 𝒜 𝒜' b φ φ' F =
      c • blockIntegral w w₂ 𝒜 𝒜' b φ φ' (∫ ζ in S, F ζ ∂ν) := by
  rw [blockTransform]
  congr 1
  exact (LinearMap.toContinuousLinearMap (blockIntegral w w₂ 𝒜 𝒜' b φ φ')).integral_comp_comm hF

/-- **The marginal of the block transformation** ([NL1, eq:rg-step-block-marginal]): at
`Φ_z = e(z, 0)`, `Φ̄_z = e(z, 1)`, `∫ DΦ (T F) = c b^{|μ|} ∫_S dμ(ζ) ∫ DΨ F(ζ)`. -/
theorem berezin_val_blockTransform (c : ℂ) (ν : Measure Ω) (S : Set Ω) (𝒜 𝒜' : Matrix μ κ ℂ)
    (b : ℂ) {F : Ω → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w} (hF : IntegrableOn F S ν) :
    berezin (Pi.basisFun ℂ (μ ×ₗ Fin 2)) (val _ w₂ (blockTransform w w₂ c ν S 𝒜 𝒜' b
      (fun z ↦ Pi.single (toLex (z, 0)) 1) (fun z ↦ Pi.single (toLex (z, 1)) 1) F)) =
      c * b ^ Fintype.card μ *
        ∫ ζ in S, berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (val _ w (F ζ)) ∂ν := by
  rw [blockTransform_eq w w₂ c ν S 𝒜 𝒜' b _ _ hF, map_smul, map_smul, berezin_val_blockIntegral,
    smul_eq_mul, mul_assoc]
  congr 2
  exact ((LinearMap.toContinuousLinearMap ((berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))).comp
    (val _ w).toLinearMap))).integral_comp_comm hF |>.symm

end Block

end WeightedEven

end ExteriorAlgebra
