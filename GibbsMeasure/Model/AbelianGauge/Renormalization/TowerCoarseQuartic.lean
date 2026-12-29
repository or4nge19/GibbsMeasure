/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseMean
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorSpin
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuarticReading

/-!
# Degree-four coefficients of the QED tower mixture

The quartic coefficient of the interaction is the signed difference of two centered
second moments of coarse-operator entries. For indices in opposite spin sectors, the
crossed term vanishes by block diagonality. Each identity is stated under the unnormalized
measure, whose density is the blocked determinant on the fluctuation box.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 6, 8, 12 (l.4559–4594, l.4632–4639);
  Proposition 6.2, proof, Step 1 (l.5139–5184).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge.Extraction

/-- **Linearity for a centered product**: for integrable `β`, `β f₁ ⋯ β f₄` and
`β (f₁ f₂ - f₃ f₄)`, the centered product `β ((f₁ - e₁)(f₂ - e₂) - (f₃ - e₃)(f₄ - e₄))` is
integrable, with the integral expanded in the five integrals. -/
theorem integral_mul_centered_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {β f₁ f₂ f₃ f₄ : X → ℂ} (hβ : Integrable β ν)
    (hP : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z)) ν)
    (h₁ : Integrable (fun z ↦ β z * f₁ z) ν) (h₂ : Integrable (fun z ↦ β z * f₂ z) ν)
    (h₃ : Integrable (fun z ↦ β z * f₃ z) ν) (h₄ : Integrable (fun z ↦ β z * f₄ z) ν)
    (e₁ e₂ e₃ e₄ : ℂ) :
    Integrable (fun z ↦ β z * ((f₁ z - e₁) * (f₂ z - e₂) - (f₃ z - e₃) * (f₄ z - e₄))) ν ∧
      ∫ z, β z * ((f₁ z - e₁) * (f₂ z - e₂) - (f₃ z - e₃) * (f₄ z - e₄)) ∂ν =
        ∫ z, β z * (f₁ z * f₂ z - f₃ z * f₄ z) ∂ν - e₂ * ∫ z, β z * f₁ z ∂ν -
          e₁ * ∫ z, β z * f₂ z ∂ν + e₁ * e₂ * ∫ z, β z ∂ν + e₄ * ∫ z, β z * f₃ z ∂ν +
          e₃ * ∫ z, β z * f₄ z ∂ν - e₃ * e₄ * ∫ z, β z ∂ν := by
  have hfun : (fun z ↦ β z * ((f₁ z - e₁) * (f₂ z - e₂) - (f₃ z - e₃) * (f₄ z - e₄))) =
      fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) - e₁ * (β z * f₂ z) +
        e₁ * e₂ * β z + e₄ * (β z * f₃ z) + e₃ * (β z * f₄ z) - e₃ * e₄ * β z :=
    funext fun z ↦ by ring
  have s1 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z)) ν :=
    hP.sub (h₁.const_mul e₂)
  have s2 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) -
      e₁ * (β z * f₂ z)) ν := s1.sub (h₂.const_mul e₁)
  have s3 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) -
      e₁ * (β z * f₂ z) + e₁ * e₂ * β z) ν := s2.add (hβ.const_mul (e₁ * e₂))
  have s4 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) -
      e₁ * (β z * f₂ z) + e₁ * e₂ * β z + e₄ * (β z * f₃ z)) ν := s3.add (h₃.const_mul e₄)
  have s5 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) -
      e₁ * (β z * f₂ z) + e₁ * e₂ * β z + e₄ * (β z * f₃ z) + e₃ * (β z * f₄ z)) ν :=
    s4.add (h₄.const_mul e₃)
  have s6 : Integrable (fun z ↦ β z * (f₁ z * f₂ z - f₃ z * f₄ z) - e₂ * (β z * f₁ z) -
      e₁ * (β z * f₂ z) + e₁ * e₂ * β z + e₄ * (β z * f₃ z) + e₃ * (β z * f₄ z) -
      e₃ * e₄ * β z) ν := s5.sub (hβ.const_mul (e₃ * e₄))
  refine ⟨by rw [hfun]; exact s6, ?_⟩
  rw [hfun, integral_sub s5 (hβ.const_mul (e₃ * e₄)), integral_add s4 (h₄.const_mul e₃),
    integral_add s3 (h₃.const_mul e₄), integral_add s2 (hβ.const_mul (e₁ * e₂)),
    integral_sub s1 (h₂.const_mul e₁), integral_sub hP (h₁.const_mul e₂), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **The algebra of the comparison of degree four**: if `x_S = C σ I_P`,
`x_S = x₀ (V_S + σ ((k₁ - d₁)(k₂ - d₂) - (k₃ - d₃)(k₄ - d₄) - v_{ac} v_{bd}))`, `x₀ = C I₀`,
`C ≠ 0`, `σ² = 1` and `v_{ac} = 0`, then the centered integral
`I_P - I₀ ((d₁ - k₁)(d₂ - k₂) - (d₃ - k₃)(d₄ - k₄))`, written through the means
`I_i = I₀ (d_i - k_i)`, is `I₀ σ V_S`. -/
theorem sub_mul_add_eq_of_mixture {C I₀ Iₚ xS x₀ VS σ d₁ d₂ d₃ d₄ k₁ k₂ k₃ k₄ vac vbd : ℂ}
    (hC : C ≠ 0) (hσ : σ * σ = 1) (h1 : xS = C * (σ * Iₚ))
    (h2 : xS = x₀ * (VS + σ * ((k₁ - d₁) * (k₂ - d₂) - (k₃ - d₃) * (k₄ - d₄) - vac * vbd)))
    (h3 : x₀ = C * I₀) (hv : vac = 0) :
    Iₚ - (d₂ - k₂) * (I₀ * (d₁ - k₁)) - (d₁ - k₁) * (I₀ * (d₂ - k₂)) +
        (d₁ - k₁) * (d₂ - k₂) * I₀ + (d₄ - k₄) * (I₀ * (d₃ - k₃)) +
        (d₃ - k₃) * (I₀ * (d₄ - k₄)) - (d₃ - k₃) * (d₄ - k₄) * I₀ = I₀ * (σ * VS) := by
  subst hv
  have e4 : σ * Iₚ = I₀ * VS + σ * I₀ * ((d₁ - k₁) * (d₂ - k₂) - (d₃ - k₃) * (d₄ - k₄)) :=
    mul_left_cancel₀ hC (by linear_combination -h1 + h2 +
      (VS + σ * ((k₁ - d₁) * (k₂ - d₂) - (k₃ - d₃) * (k₄ - d₄) - 0 * vbd)) * h3)
  linear_combination σ * e4 - (Iₚ - I₀ * ((d₁ - k₁) * (d₂ - k₂) - (d₃ - k₃) * (d₄ - k₄))) * hσ

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

section Quartic

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **Every linear form of the density of the tower through the mixture** (QED3_supplement.tex
l.5162–5165, the first identity of Step 1 (i), read by a linear form `ℓ`): for `L > 1`, `ρ ≥ 0`,
at every real added mass and terminal field at which the scalar part of the density is nonzero,
`det B · ℓ(exp(-⟨Ψ̄, 𝒟 Ψ⟩))` is integrable on the box and `ℓ` of the density is the constant of
the mixture times its integral. -/
theorem integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (ℓ : ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
        (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det * ℓ (IsNilpotent.exp (gaussianForm
        (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun
        i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))))) (towerBox (Fin 3) L (κ := κb)
        (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
      ℓ (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) = (Complex.exp (-(εv *
          ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) * (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast
          (towerSize L N (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q
          (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
          (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕
          Fin 2)) * (L : ℂ) ^ ((j + 1) * Fintype.card (((Fin 3 → ZMod (towerSize L N (j + 1))) ×
          SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))))) * ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N
          qb, (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m)
          A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det * ℓ (IsNilpotent.exp
          (gaussianForm (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)))) ∂(Measure.pi
          fun _ ↦ gaussianReal 0 1) := by
  have hE := towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero L bE ρ q αχ μ εv
    hL hρ m j N qb A hF
  have hint : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i
      l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det • NormedSpace.exp
      (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))))
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    by_contra hni
    refine hF ?_
    rw [hE, integral_undef hni, smul_zero, map_zero, map_zero]
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  have hpt : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ, ℓ (WeightedEven.val _ 1
      ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun
      i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det • NormedSpace.exp
      (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))))) =
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i
      l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det * ℓ (IsNilpotent.exp (gaussianForm
      (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i
      l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)))) := fun z ↦ by
    rw [map_smul, map_smul, hval, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · exact ((LinearMap.toContinuousLinearMap (ℓ.comp (WeightedEven.val _
      1).toLinearMap)).integrable_comp
      hint).congr (Filter.Eventually.of_forall hpt)
  · rw [hE, map_smul, map_smul, smul_eq_mul, apply_val_integral _ hint]
    congr 1
    exact congrArg (MeasureTheory.integral _) (funext hpt)

/-- **The coefficients of degree four of the interaction as covariances under `det B mup`**
(QED3_supplement.tex l.4593–4594 at a general terminal field, l.5150): for `L > 1`, `ρ ≥ 0`, at
every real added mass `m` of either sign and terminal field `A`, if the density of the tower has
a nonzero scalar part and equals the Gaussian density `(det D₀)⁻¹ e^{c₀} exp(-⟨Ψ̄, D_k Ψ⟩ + V)`,
then for indices `a ≠ c`, `b ≠ d` there is a sign `σ = ±1` such that, at the monomial
`S = {ψ̄_a, ψ_b, ψ̄_c, ψ_d}`: (1) the coefficient of `ψ̄_a ψ̄_c` of `V` is `0`; (2) the centered
product `det B (δ𝒟_{ab} δ𝒟_{cd} - δ𝒟_{ad} δ𝒟_{cb})` is integrable on the box, with
`δ𝒟 = 𝒟 - (D_k - K_V)` (`D_k - K_V` is the mean of `𝒟`,
`setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity`); (3) its integral is
`(∫ det B) σ V_S`. So `V_S = σ 𝖤[δ𝒟_{ab} δ𝒟_{cd} - δ𝒟_{ad} δ𝒟_{cb}]` under the normalised
measure; where (P1) gives `δ𝒟_{ad} = δ𝒟_{cb} = 0` this is the print's
`± 𝖤[δ𝒟_{ab} δ𝒟_{cd}]`. -/
theorem exists_sign_setIntegral_det_mul_centered_eq_of_eq_gaussianDensity (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀
        : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A = WeightedEven.gaussianDensity 1 D₀ Dk c₀ V)
    {a b c d : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)} (hac : a ≠ c) (hbd : b ≠ d) :
    let B := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
        (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
    let D := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ towerCoarseOperator L chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE
        (j + 1) N z ⟨i, l⟩)
    let E := fun (x y : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ↦ Dk x y - pairCoeff (toLex (x, (1 : Fin
        2))) (toLex (y, (0 : Fin 2))) (WeightedEven.val _ 1 V)
    let δ := fun z (x y : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ↦ D z x y - E x y
    let s := towerBox (Fin 3) L (κ := κb) (j + 1) N qb
    let ν := (Measure.pi fun _ ↦ gaussianReal 0 1)
    let S := {toLex (a, (1 : Fin 2)), toLex (b, (0 : Fin 2)),
      toLex (c, (1 : Fin 2)), toLex (d, (0 : Fin 2))}
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (1 : Fin 2))) (WeightedEven.val _ 1 V) = 0 ∧
      IntegrableOn (fun z ↦ B z * (δ z a b * δ z c d - δ z a d * δ z c b)) s ν ∧
      ∫ z in s, B z * (δ z a b * δ z c d - δ z a d * δ z c b) ∂ν =
        (∫ z in s, B z ∂ν) * (σ * (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2)).ExteriorAlgebra.repr
          (WeightedEven.val _ 1 V) S) := by
  intro B D E δ s ν S
  obtain ⟨σ, hσ, H⟩ := exists_repr_gaussian_card_four (κ := (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) hac
      hbd
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨H1, H2⟩ := H S (Finset.ext fun x ↦ by simp [S])
  have hσ2 : σ * σ = 1 := by
    rcases hσ with h | h
    · rw [h, one_mul]
    · rw [h, neg_mul_neg, one_mul]
  have hpq : (toLex (a, (1 : Fin 2)) : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ≠ toLex (c, (1
      : Fin 2)) := fun h ↦
    hac (congrArg (fun x : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex x).1) h)
  have hr2 : ∀ (D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ℂ) (T : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)), T.card ≤ 1 → (Pi.basisFun ℂ
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm D) T = 0
      :=
    fun D T hT ↦ repr_gaussianForm_of_card_ne_two D (by omega)
  obtain ⟨hIS, hxS⟩ := integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity L bE
    ρ q αχ μ εv hL hρ m j N qb A hF ((Finsupp.lapply S).comp (Pi.basisFun ℂ (((Fin 3 → ZMod N) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr.toLinearMap)
  obtain ⟨-, hxac⟩ := integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity L bE
    ρ q αχ μ εv hL hρ m j N qb A hF (pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (1 : Fin 2))))
  obtain ⟨hI0, -⟩ := integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity L bE
    ρ q αχ μ εv hL hρ m j N qb A hF constCoeff
  have hℓ : ∀ x, ((Finsupp.lapply S).comp (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ
      Fin 2)).ExteriorAlgebra.repr.toLinearMap) x = (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin
      2)) ×ₗ Fin 2)).ExteriorAlgebra.repr x S := fun x ↦ rfl
  simp only [hℓ, H1] at hIS hxS
  simp only [pairCoeff_exp_of_repr_eq_zero hpq (hr2 _), pairCoeff_gaussianForm_of_snd_eq _ hpq rfl,
    mul_zero, integral_zero] at hxac
  simp only [constCoeff_exp_of_repr_eq_zero (hr2 _), mul_one] at hI0
  have hx0 := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A
  have hC : (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) * (∑ i, bondDifferenceC (n
      := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
      (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin
      2)) * (L : ℂ) ^ ((j + 1) * Fintype.card (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm
      (Fin 3)) × (Fin 2 ⊕ Fin 2))))) ≠ 0 := left_ne_zero_of_mul (hx0 ▸ hF)
  have hvac : pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (1 : Fin 2))) (WeightedEven.val _ 1 V) =
      0 := by
    have h := pairCoeff_val_gaussianDensity_of_ne 1 hpq D₀ Dk c₀ V
    rw [← hN, hxac, pairCoeff_gaussianForm_of_snd_eq _ hpq rfl, zero_add] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hF
  have hP : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (towerBlockedOperator
      L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
      (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det * (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 *
      √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i,
      l⟩) a b * towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m)
      A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c d - towerCoarseOperator L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
      (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a d * towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2,
      6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c
      b)) (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine (Integrable.const_mul hIS σ).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    beta_reduce
    linear_combination ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q
        αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
        (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun
        i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a b * towerCoarseOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
        (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c d - towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 *
        √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i,
        l⟩) a d * towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ +
        m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c b)) * hσ2
  have hσI : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, (towerBlockedOperator L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE
      (j + 1) N z ⟨i, l⟩)).det * (σ * (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a b *
      towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l
      ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c d - towerCoarseOperator L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE
      (j + 1) N z ⟨i, l⟩) a d * towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1)
      N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c b))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = σ * ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i
      l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det * (towerCoarseOperator L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
      (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a b * towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2,
      6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c
      d - towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun
      i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a d * towerCoarseOperator L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
      (Fin 3) L bE (j + 1) N z ⟨i, l⟩) c b) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rw [← integral_const_mul]
    exact congrArg (MeasureTheory.integral _) (funext fun z ↦ by ring)
  rw [hσI] at hxS
  have hxG := H2 1 D₀ Dk c₀ V
  rw [← hN] at hxG
  have hm := setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity L bE ρ q αχ μ
    εv hL hρ m j N qb A hF hN
  have hint := integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero L bE ρ q αχ μ
    εv hL hρ m j N qb A hF
  obtain ⟨hcent, hexp⟩ := integral_mul_centered_eq hI0 hP (hint a b) (hint c d) (hint a d)
    (hint c b) (Dk a b - pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
        (WeightedEven.val _ 1 V)) (Dk c d - pairCoeff (toLex (c, (1 : Fin 2))) (toLex (d, (0 : Fin
        2))) (WeightedEven.val _ 1 V)) (Dk a d - pairCoeff (toLex (a, (1 : Fin 2))) (toLex (d, (0 :
        Fin 2))) (WeightedEven.val _ 1 V)) (Dk c b - pairCoeff (toLex (c, (1 : Fin 2))) (toLex (b,
        (0 : Fin 2))) (WeightedEven.val _ 1 V))
  refine ⟨hvac, hcent, ?_⟩
  rw [hexp, hm a b, hm c d, hm a d, hm c b]
  exact sub_mul_add_eq_of_mixture hC hσ2 hxS hxG hx0 hvac

/-- For two indices in each spin sector, the quartic interaction coefficient is the signed
covariance of the two same-sector entries. Both the raw and centered products are integrable
with the blocked determinant as weight. -/
theorem exists_sign_quartic_spin_covariance (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀
        : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A = WeightedEven.gaussianDensity 1 D₀ Dk c₀ V)
    (x y u v : Fin 3 → ZMod N) (i l p r : Fin 2) :
    let a : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (x, Sum.inl i)
    let b : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (y, Sum.inl l)
    let c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (u, Sum.inr p)
    let d : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (v, Sum.inr r)
    let B := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
        (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
    let D := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ towerCoarseOperator L chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE
        (j + 1) N z ⟨i, l⟩)
    let E := fun (a b : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ↦ Dk a b - pairCoeff (toLex (a, (1 : Fin
        2))) (toLex (b, (0 : Fin 2))) (WeightedEven.val _ 1 V)
    let s := towerBox (Fin 3) L (κ := κb) (j + 1) N qb
    let ν := (Measure.pi fun _ ↦ gaussianReal 0 1)
    let S := {toLex (a, (1 : Fin 2)), toLex (b, (0 : Fin 2)),
      toLex (c, (1 : Fin 2)), toLex (d, (0 : Fin 2))}
    IntegrableOn (fun z ↦ B z * (D z a b * D z c d)) s ν ∧
      IntegrableOn (fun z ↦ B z * ((D z a b - E a b) * (D z c d - E c d))) s ν ∧
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        ∫ z in s, B z * ((D z a b - E a b) * (D z c d - E c d)) ∂ν =
          (∫ z in s, B z ∂ν) * (σ * (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
              2)).ExteriorAlgebra.repr
            (WeightedEven.val _ 1 V) S) := by
  intro a b c d B D E s ν S
  have hcross (z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ) : D z a d = 0 :=
    ((towerCoarseOperator_chamberGamma_spin L ρ (j + 1) N q αχ (μ + m) A (fun i l ↦
        towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).1 x v i r).1
  have hac : a ≠ c := by simp [a, c]
  have hbd : b ≠ d := by simp [b, d]
  have hI₀ : (∫ z in s, B z ∂ν) ≠ 0 := by
    have hx := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A
    exact right_ne_zero_of_mul (hx ▸ hF)
  have hm := setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity L bE ρ q αχ μ
    εv hL hρ m j N qb A hF hN a d
  change ∫ z in s, B z * D z a d ∂ν = (∫ z in s, B z ∂ν) * E a d at hm
  simp only [hcross, mul_zero, integral_zero] at hm
  have hE := (mul_eq_zero.1 hm.symm).resolve_left hI₀
  obtain ⟨σ, hσ, _, hint, hval⟩ := exists_sign_setIntegral_det_mul_centered_eq_of_eq_gaussianDensity
    L bE ρ q αχ μ εv hL hρ m j N qb A hF hN hac hbd
  let g := fun z ↦ (D z a b - E a b) * (D z c d - E c d)
  let k := fun z ↦ (D z a d - E a d) * (D z c b - E c b)
  change IntegrableOn (fun z ↦ B z * (g z - k z)) s ν at hint
  change ∫ z in s, B z * (g z - k z) ∂ν = _ at hval
  have hk (z) : k z = 0 := by simp only [k, hcross, hE, sub_zero, zero_mul]
  simp only [hk, sub_zero] at hint hval
  refine ⟨?_, hint, σ, hσ, hval⟩
  have h₁ : IntegrableOn (fun z ↦ B z * D z a b) s ν :=
    integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero
      L bE ρ q αχ μ εv hL hρ m j N qb A hF a b
  have h₂ : IntegrableOn (fun z ↦ B z * D z c d) s ν :=
    integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero
      L bE ρ q αχ μ εv hL hρ m j N qb A hF c d
  have h₀ : IntegrableOn B s ν := by
    by_contra h
    exact hI₀ (integral_undef h)
  refine (((hint.add (h₁.mul_const (E c d))).add (h₂.mul_const (E a b))).sub
    (h₀.mul_const (E a b * E c d))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  change B z * g z + B z * D z a b * E c d + B z * D z c d * E a b -
    B z * (E a b * E c d) = B z * (D z a b * D z c d)
  dsimp only [g]
  ring

end Quartic

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.integral_mul_centered_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.integral_mul_centered_eq

/-- info:
'AbelianGauge.Extraction.sub_mul_add_eq_of_mixture' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.sub_mul_add_eq_of_mixture

/-- info:
'AbelianGauge.integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_det_mul_apply_exp_gaussianForm_and_apply_val_towerDensity

/-- info:
'AbelianGauge.exists_sign_setIntegral_det_mul_centered_eq_of_eq_gaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sign_setIntegral_det_mul_centered_eq_of_eq_gaussianDensity

/-- info:
'AbelianGauge.exists_sign_quartic_spin_covariance' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sign_quartic_spin_covariance
