/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFieldIntegral
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TopDegree
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The scalar part of the field Gaussian integral along a line of couplings

The augmentation `ε = algebraMapInv` (the scalar part) of a Grassmann integral sees only the
integration generators: `ε (ℐ x) = m_ν (fst_* x)`, the external generators set to zero
(`ExteriorAlgebra.algebraMapInv_gaussianPartialIntegral`; with the field average,
`ExteriorAlgebra.WeightedEven.algebraMapInv_val_fieldGaussianIntegral`). It is a continuous
algebra map, so `ε (exp x) = exp (ε x)` (`ExteriorAlgebra.WeightedEven.algebraMapInv_val_exp`).

**Nonconstancy along a line** (`exists_algebraMapInv_val_fieldGaussianIntegral_exp_ne`). Let the
local terms be affine in a coupling `c ∈ ℂ`, `V c = V 0 + c (V 1 - V 0)`, with scalar part
`ε ∑ V 0 = 0` and with slope whose integration-generator part is a Gaussian form,
`fst_* ∑ (V 1 - V 0) = -ψ̄ G ψ`, `det G ≠ 0`, on at least one mode. Then
`c ↦ ε ℐ exp ∑ V c` is a polynomial of degree `T = #modes` whose top coefficient is
`(∏ ν⁻¹) det G ≠ 0`: the slope is nilpotent, `exp (A + c D) = exp A ∑_{j ≤ T} c^j D^j / j!`, and
the top degree absorbs everything but the scalar part `ε exp A = 1`
(`ExteriorAlgebra.berezin_mul_gaussianForm_pow_card`). So it is not constant on any infinite set
of couplings (`Polynomial.eq_of_infinite_eval_eq`). No smallness and no perturbation theory enter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Module

namespace ExteriorAlgebra

section ScalarPart

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- **The scalar part of the Gaussian partial integral** is the Gaussian moment of the integrand
with the external generators set to zero: `ε (ℐ x) = m_ν (fst_* x)`. -/
theorem algebraMapInv_gaussianPartialIntegral (ν : κ → ℂˣ)
    (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    algebraMapInv (gaussianPartialIntegral ν x) =
      diagonalGaussianMoment ν (map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) x) := by
  have hl : (LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (0 : N →ₗ[ℂ] N) =
      LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N ∘ₗ LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N :=
    LinearMap.ext fun _ ↦ by simp
  have h1 := gaussianPartialIntegral_map_inl_mul_map_inr (N := N) ν
    (map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) x) 1
  rw [map_one, mul_one] at h1
  rw [← algebraMapInv_map (0 : N →ₗ[ℂ] N) (gaussianPartialIntegral ν x),
    map_gaussianPartialIntegral, hl, ← map_comp_map, AlgHom.comp_apply, h1, map_smul, map_one,
    smul_eq_mul, mul_one]

/-- **The top power of a Gaussian form vanishes one step up**: `(-ψ̄ G ψ)^{#κ + 1} = 0`. -/
theorem gaussianForm_pow_card_add_one (G : Matrix κ κ ℂ) :
    gaussianForm G ^ (Fintype.card κ + 1) = 0 := by
  have hcard : Fintype.card (κ ×ₗ Fin 2) = Fintype.card κ * 2 := by simp
  refine eq_zero_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower G)) ?_
  rw [hcard, smul_eq_mul]
  omega

/-- **The Gaussian moment against the top power** of a Gaussian form:
`m_ν (a (-ψ̄ G ψ)^{#κ}) = (∏ ν⁻¹) ε(a) #κ! det G`. -/
theorem diagonalGaussianMoment_mul_gaussianForm_pow_card (ν : κ → ℂˣ)
    (a : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (G : Matrix κ κ ℂ) :
    diagonalGaussianMoment ν (a * gaussianForm G ^ Fintype.card κ) =
      (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * (algebraMapInv a * ((Fintype.card κ).factorial * G.det)) := by
  have hε : algebraMapInv (IsNilpotent.exp (gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))) =
      1 := by
    rw [IsNilpotent.map_exp ⟨_, gaussianForm_pow_card_add_one _⟩ algebraMapInv]
    simp [gaussianForm, algebraMapInv]
  rw [diagonalGaussianMoment_apply, ← mul_assoc, berezin_mul_gaussianForm_pow_card, map_mul, hε,
    one_mul]

end ScalarPart

namespace WeightedEven

section Exp

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  (b : Basis I ℂ M) (w : I → ℝ) [Fact (∀ i, 0 < w i)]

/-- **The scalar part of the exponential** is the exponential of the scalar part. -/
theorem algebraMapInv_val_exp (x : WeightedEven b w) :
    algebraMapInv (val b w (NormedSpace.exp x)) = Complex.exp (algebraMapInv (val b w x)) := by
  let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Complex.exp_eq_exp_ℂ]
  let ψ : WeightedEven b w →ₐ[ℂ] ℂ := (algebraMapInv : ExteriorAlgebra ℂ M →ₐ[ℂ] ℂ).comp (val b w)
  exact NormedSpace.map_exp ψ ψ.toLinearMap.continuous_of_finiteDimensional x

/-- **The exponential of a continuous map is evaluated pointwise.** -/
theorem exp_continuousMap_apply [TopologicalSpace X] [CompactSpace X]
    (f : C(X, WeightedEven b w)) (x : X) : NormedSpace.exp f x = NormedSpace.exp (f x) := by
  let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ C(X, WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ (WeightedEven b w) x)
    (continuous_eval_const x) f

end Exp

section Field

variable {κ N J L : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N] [Fintype J]
  [LinearOrder J] (b₂ : Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)]

/-- **The scalar part of the field Gaussian integral**:
`ε (ℐ G) = ∫ m_ν (fst_* G(Φ)) d(⊗ μ)(Φ)`. -/
theorem algebraMapInv_val_fieldGaussianIntegral (G : C((∀ l, Ω l), WeightedEven
    (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) :
    algebraMapInv (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ G)) =
      ∫ Φ, diagonalGaussianMoment ν (map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)
        (val _ _ (G Φ))) ∂(Measure.pi μ) := by
  have h := ContinuousLinearMap.integral_comp_comm
    (LinearMap.toContinuousLinearMap ((algebraMapInv : ExteriorAlgebra ℂ N →ₐ[ℂ] ℂ).toLinearMap ∘ₗ
      (val b₂ w).toLinearMap)) (integrable_gaussianIntegral_comp b₂ w wW ν μ G)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h
  rw [fieldGaussianIntegral_apply, ← h]
  refine integral_congr_ae (ae_of_all _ fun Φ ↦ ?_)
  simp only [val_gaussianIntegral]
  exact algebraMapInv_gaussianPartialIntegral ν _

omit [Fact (∀ j, 0 < w j)] in
/-- **The exponential along a nilpotent direction, external generators set to zero**: if
`fst_* y₁ = -ψ̄ G ψ`, then
`fst_* exp (y₀ + c y₁) = fst_* (exp y₀) ∑_{j ≤ #κ} (c^j / j!) (-ψ̄ G ψ)^j`. -/
theorem map_fst_val_exp_add_smul (G : Matrix κ κ ℂ)
    {y₀ y₁ : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))}
    (h₁ : map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ y₁) = gaussianForm G) (c : ℂ) :
    map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ (NormedSpace.exp (y₀ + c • y₁))) =
      map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ (NormedSpace.exp y₀)) *
        ∑ j ∈ range (Fintype.card κ + 1),
          ((j.factorial : ℚ)⁻¹ • (c ^ j • gaussianForm G ^ j)) := by
  have hw1 : Fact (∀ i : κ ×ₗ Fin 2, 0 < (fun _ : κ ×ₗ Fin 2 ↦ (1 : ℝ)) i) :=
    ⟨fun _ ↦ one_pos⟩
  let φ : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) →ₐ[ℂ]
      WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ)) :=
    ((map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)).comp (val _ _)).codRestrict
      (CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ))) fun z ↦ map_mem_even _ z.2
  have hφ : ∀ z, val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ)) (φ z) =
      map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ z) := fun _ ↦ rfl
  have hexp : ∀ z, val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ)) (NormedSpace.exp (φ z)) =
      map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ (NormedSpace.exp z)) := fun z ↦
    val_exp_eq_map_val_exp _ _ _ _ (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (hφ z)
  let _ : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ))) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hpow : (c • gaussianForm G) ^ (Fintype.card κ + 1) = 0 := by
    rw [smul_pow, gaussianForm_pow_card_add_one, smul_zero]
  have hnil : IsNilpotent (val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ)) (c • φ y₁)) := by
    rw [map_smul, hφ, h₁]
    exact ⟨_, hpow⟩
  have hval : val (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ (1 : ℝ)) (c • φ y₁) =
      c • gaussianForm G := by
    rw [map_smul, hφ, h₁]
  rw [← hexp, ← hexp, map_add, map_smul, NormedSpace.exp_add, map_mul,
    val_exp_of_isNilpotent _ _ hnil, hval, IsNilpotent.exp_eq_sum hpow]
  simp only [smul_pow]

/-- **The scalar part of the field Gaussian integral is not constant along a line of couplings.**
Let the local terms `V c t` be affine in `c ∈ ℂ` (`haff`), with `ε ∑ₜ V 0 t = 0` (`hq`) and with
slope whose integration-generator part is a Gaussian form, `fst_* ∑ₜ (V 1 t - V 0 t) = -ψ̄ G ψ`
(`hD`), `det G ≠ 0`, on at least one mode. Then on every infinite set `S` of couplings and for
every `c₀`, some `c ∈ S` has `ε ℐ exp ∑ₜ V c t ≠ ε ℐ exp ∑ₜ V c₀ t`: the left side is a
polynomial in `c` of degree `#κ` with top coefficient `(∏ ν⁻¹) det G` (the expansion
`map_fst_val_exp_add_smul`, the top degree `diagonalGaussianMoment_mul_gaussianForm_pow_card`,
`ε exp ∑ V 0 = exp 0 = 1`). -/
theorem exists_algebraMapInv_val_fieldGaussianIntegral_exp_ne [Nonempty κ] {T : Type*}
    [Fintype T] {V : ℂ → T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))} (G : Matrix κ κ ℂ) (hG : G.det ≠ 0)
    (haff : ∀ c t Φ, val _ _ (V c t Φ) =
      val _ _ (V 0 t Φ) + c • (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ)))
    (hq : ∀ Φ, algebraMapInv (∑ t, val _ _ (V 0 t Φ)) = 0)
    (hD : ∀ Φ, map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (∑ t, (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ))) = gaussianForm G)
    {S : Set ℂ} (hS : S.Infinite) (c₀ : ℂ) :
    ∃ c ∈ S, algebraMapInv (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ
        (NormedSpace.exp (∑ t, V c t)))) ≠
      algebraMapInv (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ
        (NormedSpace.exp (∑ t, V c₀ t)))) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ t, V 0 t := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = ∑ t, V 1 t - ∑ t, V 0 t := ⟨_, rfl⟩
  have hDΦ : ∀ Φ, map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N) (val _ _ (D Φ)) = gaussianForm G :=
    fun Φ ↦ by
      have h := hD Φ
      rw [hDd]
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply, map_sub,
        map_sum, Finset.sum_sub_distrib] at h ⊢
      exact h
  have hA0 : ∀ Φ, algebraMapInv (val _ _ (A Φ)) = 0 := fun Φ ↦ by
    rw [hA, ContinuousMap.coe_sum, Finset.sum_apply, map_sum]
    exact hq Φ
  have hU : ∀ c, ∑ t, V c t = A + c • D := fun c ↦ ContinuousMap.ext fun Φ ↦
    val_injective _ _ (by
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, map_add, map_smul, map_sub, map_sum,
        hA, hDd, haff c, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum])
  let Ψ : C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) →ₗ[ℂ] ℂ :=
    ((algebraMapInv : ExteriorAlgebra ℂ N →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (val b₂ w).toLinearMap) ∘ₗ
      fieldGaussianIntegral b₂ w wW ν μ
  have hΨ : ∀ H, Ψ H = algebraMapInv (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ H)) :=
    fun _ ↦ rfl
  have hP : ∀ c, Ψ (NormedSpace.exp (∑ t, V c t)) =
      ∑ j ∈ range (Fintype.card κ + 1),
        ((j.factorial : ℚ)⁻¹ • c ^ j) * Ψ (NormedSpace.exp A * D ^ j) := fun c ↦ by
    have hK : Ψ (NormedSpace.exp (∑ t, V c t)) = Ψ (∑ j ∈ range (Fintype.card κ + 1),
        ((j.factorial : ℚ)⁻¹ • c ^ j) • (NormedSpace.exp A * D ^ j)) := by
      rw [hU c, hΨ, hΨ, algebraMapInv_val_fieldGaussianIntegral,
        algebraMapInv_val_fieldGaussianIntegral]
      refine integral_congr_ae (ae_of_all _ fun Φ ↦ ?_)
      simp only [exp_continuousMap_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
      rw [map_fst_val_exp_add_smul b₂ w wW G (hDΦ Φ) c]
      simp only [map_sum, map_smul, map_mul, map_pow, hDΦ, Finset.mul_sum, mul_smul_comm,
        map_rat_smul, smul_eq_mul, smul_mul_assoc]
    rw [hK, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hβT : Ψ (NormedSpace.exp A * D ^ Fintype.card κ) =
      (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * ((Fintype.card κ).factorial * G.det) := by
    have hpt : ∀ Φ, diagonalGaussianMoment ν (map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)
        (val _ _ ((NormedSpace.exp A * D ^ Fintype.card κ) Φ))) =
        (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * ((Fintype.card κ).factorial * G.det) := fun Φ ↦ by
      rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, exp_continuousMap_apply, map_mul,
        map_mul, map_pow, map_pow, hDΦ, diagonalGaussianMoment_mul_gaussianForm_pow_card,
        algebraMapInv_map, algebraMapInv_val_exp, hA0, Complex.exp_zero, one_mul]
    rw [hΨ, algebraMapInv_val_fieldGaussianIntegral]
    simp only [hpt, integral_const, probReal_univ, one_smul]
  let p : Polynomial ℂ := ∑ j ∈ range (Fintype.card κ + 1),
    Polynomial.C ((j.factorial : ℚ)⁻¹ • Ψ (NormedSpace.exp A * D ^ j)) * Polynomial.X ^ j
  have heval : ∀ c, p.eval c = Ψ (NormedSpace.exp (∑ t, V c t)) := fun c ↦ by
    rw [hP c]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_comm]
  by_contra hcon
  have hcon' : ∀ c ∈ S, Ψ (NormedSpace.exp (∑ t, V c t)) =
      Ψ (NormedSpace.exp (∑ t, V c₀ t)) := fun c hc ↦ by
    by_contra h
    exact hcon ⟨c, hc, h⟩
  have hpq : p = Polynomial.C (Ψ (NormedSpace.exp (∑ t, V c₀ t))) :=
    Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono fun c hc ↦ by
      simp only [Set.mem_ofPred_eq, Polynomial.eval_C, heval]
      exact hcon' c hc)
  have hcoeff := congrArg (fun r : Polynomial ℂ ↦ r.coeff (Fintype.card κ)) hpq
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
    Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true, Fintype.card_ne_zero,
    ite_false] at hcoeff
  rw [hβT, smul_eq_zero] at hcoeff
  rcases hcoeff with h | h
  · exact inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h
  · exact mul_ne_zero (prod_ne_zero_iff.2 fun t _ ↦ Units.ne_zero _)
      (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hG) h

end Field

section Witness

variable {κ N J L : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N] [Fintype J]
  [LinearOrder J] (b₂ : Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)]

/-- **The hypotheses of `exists_algebraMapInv_val_fieldGaussianIntegral_exp_ne` are satisfiable**
at every `G`: the one constant local term `V c = c (-ψ̄ G ψ)` (the Gaussian form in the
integration generators) is affine in `c`, has `ε V 0 = 0` and slope `-ψ̄ G ψ`. At `G = 1`
(`det 1 = 1`) the nonconstancy theorem applies on every nonempty set of modes. -/
theorem exists_affine_gaussianForm_slope (G : Matrix κ κ ℂ) :
    ∃ V : ℂ → Unit → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))),
      (∀ c t Φ, val _ _ (V c t Φ) =
        val _ _ (V 0 t Φ) + c • (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ))) ∧
      (∀ Φ, algebraMapInv (∑ t, val _ _ (V 0 t Φ)) = 0) ∧
      (∀ Φ, map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)
        (∑ t, (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ))) = gaussianForm G) := by
  let K : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) :=
    ⟨map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) (gaussianForm G),
      map_mem_even _ (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower G))⟩
  have hK : val (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) K =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) (gaussianForm G) := rfl
  have hfi : map (LinearMap.fst ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) (gaussianForm G)) = gaussianForm G := by
    rw [← AlgHom.comp_apply, map_comp_map, LinearMap.fst_comp_inl, map_id, AlgHom.id_apply]
  refine ⟨fun c _ ↦ ContinuousMap.const _ (c • K), fun c t Φ ↦ ?_, fun Φ ↦ ?_, fun Φ ↦ ?_⟩
  · simp only [ContinuousMap.const_apply, map_smul, zero_smul, one_smul, map_zero, sub_zero,
      zero_add]
  · simp only [ContinuousMap.const_apply, zero_smul, map_zero, Finset.sum_const_zero]
  · simp only [ContinuousMap.const_apply, zero_smul, one_smul, map_zero, sub_zero,
      Finset.univ_unique, Finset.sum_singleton, hK, hfi]

end Witness

end WeightedEven

end ExteriorAlgebra
