/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSpinVariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseQuartic

/-! # Coarse-operator variances in the tower mixture -/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

section Quartic

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- The spin-polarized vector variance and the Hilbert–Schmidt variance, with the sum of
quartic coefficients evaluated at the same terminal field. -/
theorem towerCoarse_variances_le_of_eq_gaussianDensity (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀
        : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A = WeightedEven.gaussianDensity 1 D₀ Dk c₀ V)
    (Ψ : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) (hΨ : ∀ x i, Ψ (x, Sum.inr i) = 0) {c : ℝ} (hc0 : 0
        ≤ c)
    (hc : ∀ b, ‖Ψ b‖ ^ 2 ≤ c) :
    let β := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (towerBlockedOperator L
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis
        (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
    let D := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ towerCoarseOperator L chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE
        (j + 1) N z ⟨i, l⟩)
    let E := Dk - Matrix.of fun x y ↦ pairCoeff (toLex (x, (1 : Fin 2))) (toLex (y, (0 : Fin 2)))
        (WeightedEven.val _ 1 V)
    let δ := fun z ↦ D z - E
    let s := towerBox (Fin 3) L (κ := κb) (j + 1) N qb
    let ν := (Measure.pi fun _ ↦ gaussianReal 0 1)
    let I := ∫ z in s, ‖β z‖ ∂ν
    let g := fun S ↦ ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
        2)).ExteriorAlgebra.repr
      (WeightedEven.val _ 1 V) S‖
    let A₄ := ∑ S : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
    IntegrableOn (fun z ↦ ‖β z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
      ∫ z in s, ‖β z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * (c * A₄) ∧
      IntegrableOn (fun z ↦ ‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
      ∫ z in s, ‖β z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * A₄) := by
  intro β D E δ s ν I g A₄
  have hspin := fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerCoarseOperator_chamberGamma_spin L ρ (j + 1) N q αχ (μ + m) A (fun i l ↦
      towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)
  have hβ (z) : 0 ≤ β z := det_towerBlockedOperator_chamberGamma_standard_nonneg
    L ρ (j + 1) N q αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)
  have hβr (z) : β z = (‖β z‖ : ℝ) := Complex.eq_coe_norm_of_nonneg (hβ z)
  have hdet : (∫ z in s, β z ∂ν) = (I : ℂ) := by
    change _ = ((∫ z in s, ‖β z‖ ∂ν : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    exact congrArg (MeasureTheory.integral _) (funext hβr)
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hI0 : (∫ z in s, β z ∂ν) ≠ 0 := by
    have hx := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A
    exact right_ne_zero_of_mul (hx ▸ hF)
  have hm (a b) : ∫ z in s, β z * D z a b ∂ν = (∫ z in s, β z ∂ν) * E a b :=
    setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity L bE ρ q αχ μ εv
      hL hρ m j N qb A hF hN a b
  have hδzero {a b} (h : ∀ z, D z a b = 0) (z) : δ z a b = 0 := by
    have hM := hm a b
    simp only [h, mul_zero, integral_zero] at hM
    change D z a b - E a b = 0
    rw [h z, (mul_eq_zero.1 hM.symm).resolve_left hI0, sub_zero]
  have h1 z x y i l := hδzero (fun w ↦ ((hspin w).1 x y i l).2) z
  have h1' z x y i l := hδzero (fun w ↦ ((hspin w).1 x y i l).1) z
  have h2 (z) (a b : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : star (δ z a b) = δ z (b.1, b.2.swap)
      (a.1, a.2.swap) := by
    have hJ : star (∫ z in s, β z * D z a b ∂ν) =
        ∫ z in s, β z * D z (b.1, b.2.swap) (a.1, a.2.swap) ∂ν := by
      rw [Complex.star_def, ← integral_conj]
      refine congrArg (MeasureTheory.integral _) (funext fun w ↦ ?_)
      have hbs : star (β w) = β w := by rw [hβr w, Complex.star_def, Complex.conj_ofReal]
      exact (star_mul' _ _).trans (congrArg₂ _ hbs ((hspin w).2 a b))
    have hstar : star (∫ w in s, β w ∂ν) = ∫ w in s, β w ∂ν := by
      rw [hdet, Complex.star_def, Complex.conj_ofReal]
    rw [hm, hm, star_mul', hstar] at hJ
    change star (D z a b - E a b) = _ - _
    rw [star_sub, (hspin z).2 a b, mul_left_cancel₀ hI0 hJ]
  have hT (x y u : Fin 3 → ZMod N) (i l p : Fin 2) :
      let a : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (x, Sum.inl i)
      let b : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (y, Sum.inl l)
      let c' : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (u, Sum.inr p)
      let d : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) := (x, Sum.inr i)
      let S := {toLex (a, (1 : Fin 2)), toLex (b, (0 : Fin 2)),
        toLex (c', (1 : Fin 2)), toLex (d, (0 : Fin 2))}
      IntegrableOn (fun z ↦ β z * δ z a b * δ z c' d) s ν ∧
        ‖∫ z in s, β z * δ z a b * δ z c' d ∂ν‖ ≤ I * g S := by
    intro a b c' d S
    obtain ⟨_, hint, σ, hσ, hval⟩ := exists_sign_quartic_spin_covariance
      L bE ρ q αχ μ εv hL hρ m j N qb A hF hN x y u x i l p i
    have hσn : ‖σ‖ = 1 := by rcases hσ with h | h <;> simp [h]
    change IntegrableOn (fun z ↦ β z * (δ z a b * δ z c' d)) s ν at hint
    change ∫ z in s, β z * (δ z a b * δ z c' d) ∂ν = (∫ z in s, β z ∂ν) *
      (σ * (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (WeightedEven.val _ 1 V) S) at hval
    refine ⟨by simpa only [mul_assoc] using hint, ?_⟩
    apply le_of_eq
    simp only [mul_assoc, hval, hdet, norm_mul, hσn, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hI]
    rfl
  have HA := integrableOn_and_setIntegral_norm_mul_sum_norm_sq_mulVec_le
    (β := β) (δ := δ) hβ h1 h2 hI (g := g) (fun _ ↦ norm_nonneg _)
    (fun x i y l u p ↦ (hT x y u i l p).1) (fun x i y l u p ↦ (hT x y u i l p).2)
    Ψ hΨ hc0 hc
  have HB := integrableOn_and_setIntegral_norm_mul_sum_sum_norm_sq_le
    (β := β) (δ := δ) hβ h1 h1' h2 hI (g := g) (fun _ ↦ norm_nonneg _)
    (fun x i y l ↦ (hT x y y i l l).1) (fun x i y l ↦ (hT x y y i l l).2)
  exact ⟨HA.1, HA.2, HB⟩

end Quartic

end AbelianGauge

/-- info: 'AbelianGauge.towerCoarse_variances_le_of_eq_gaussianDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarse_variances_le_of_eq_gaussianDensity
