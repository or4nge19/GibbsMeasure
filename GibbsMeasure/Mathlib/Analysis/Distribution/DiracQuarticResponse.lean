/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticAsymptotics
public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierTrace
public import GibbsMeasure.Mathlib.Analysis.Fourier.FourProduct
public import GibbsMeasure.Mathlib.Analysis.Distribution.VertexField

/-!
# The quartic response of the Dirac resolvent at large mass

For a Clifford family `γ` on a finite-dimensional `F` with a chirality `U`, the **quartic
response** of a Schwartz operator field `A` is
`quarticResponse hγ hM A = -¼ tr (S_M A)⁴`, `S_M = (M + γ·∂)⁻¹` (`MeasureTheory.Lp.diracResolvent`).

* **Momentum form**: `tr (S_M A)⁴ = quarticMoment γ M (𝓕 A)`
  (`ContinuousLinearMap.IsCliffordFamily.trace_diracResolvent_mul_mulL_pow_four`), from the
  momentum trace formula `MeasureTheory.Lp.trace_fourierMultiplier_mul_mulL_pow_four` and the
  loop coordinates (`MeasureTheory.integral_comp_loopCoords`).
* **Position form of the coefficient**: for `𝓕 A = ∑_μ i 𝓕 c_μ γ_μ` and the derivatives
  `d_{νμ}` of the `c_μ` (`𝓕 d_{νμ} = 2πi κ_ν 𝓕 c_μ`), the integrated loop coefficient is
  `(2π)⁻⁴ ∫ Q(d(x))` (`IsCliffordFamily.integral_loopCoeff_cliffordField_eq`, by the Fourier
  four-product formula), and for a real gradient `d = G` it is `-(dim F/(8π)) ∫ ‖curl G‖⁴`
  (`IsCliffordFamily.integral_loopCoeff_cliffordField_eq_curl`).
* **The large-mass coefficient** (abstract form): for `M ≥ 1`,
  `|q_{4,M}(A) - dim F ∫ ‖curl G‖⁴ / (960 π M⁵)| ≤ C M⁻⁷` with the explicit
  `C = loopExpansionConst F · weightedNorm (𝓕 A) 31 / 168`
  (`IsCliffordFamily.norm_quarticResponse_sub_le`).

* **The vector potential**: for `A = iγ·a = vertexField γ a` with a real Schwartz vector field
  `a` and `M ≥ 1`, `|q_{4,M}(a) - dim F ∫ ‖curl a‖⁴ / (960 π M⁵)| ≤ C_a M⁻⁷`
  (`IsCliffordFamily.norm_quarticResponse_vertexField_sub_le`), with the explicit
  `C_a = quarticConst γ a = loopExpansionConst F · ∫ (1 + |z|)³¹ ∏_l ‖𝓕(iγ·a)(κ_l)‖ / 168`
  (finite: `weightedIntegrable_fourier_vertexField`); for `dim F = 4` the coefficient is
  `(240 π M⁵)⁻¹` (`IsCliffordFamily.norm_quarticResponse_vertexField_sub_le_of_finrank_eq_four`).
  This is [PR1] Theorem A, eq:large-mass-quartic.
* **Reality**: `conj q_{4,M}(a) = q_{4,M}(a)` (`IsCliffordFamily.conj_quarticResponse_vertexField`,
  [PR1] Theorem A, first clause), from the carrier's
  `MeasureTheory.Lp.conj_tsum_inner_diracResolvent_mul_mulL_pow_four` in the basis that defines
  `ContinuousLinearMap.trace`; hence `0 < 24 q_{4,M}(a) ↔ 0 < Re (24 q_{4,M}(a))` in the order of
  `ℂ` (`IsCliffordFamily.quarticResponse_vertexField_pos_iff`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem A and §2.

## Searches

Mathlib `d13f23b7` has no Dirac operator; the carrier has the resolvent (`DiracResolvent`), the
momentum trace formula (`MultiplierTrace`), the loop calculus (`DiracLoop*`, `DiracQuartic*`) and
the four-product formula (`FourProduct`).
-/

@[expose] public section

open MeasureTheory Filter Set SchwartzMap LineDeriv
open scoped Topology FourierTransform ENNReal

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- **The quartic trace is the quartic moment of the Fourier transform**:
`tr (S_M A)⁴ = quarticMoment γ M (𝓕 A)`. -/
theorem IsCliffordFamily.trace_diracResolvent_mul_mulL_pow_four (hγ : IsCliffordFamily γ)
    {M : ℝ} (hM : 0 < M) (A : 𝓢(V, F →L[ℂ] F)) :
    ((MeasureTheory.Lp.diracResolvent hγ hM *
        MeasureTheory.Lp.mulL 2 volume A.toBoundedContinuousFunction) ^ 4).trace =
      quarticMoment γ M (𝓕 (A : V → F →L[ℂ] F)) := by
  have hg : ∫⁻ x, ‖diracSymbolBCF hγ hM x‖ₑ ^ 4 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (MeasureTheory.Lp.lintegral_enorm_diracSymbolBCF_pow_four_le hγ hM)
  rw [MeasureTheory.Lp.diracResolvent,
    MeasureTheory.Lp.trace_fourierMultiplier_mul_mulL_pow_four _ hg A]
  have h := integral_comp_loopCoords (volume : Measure V) (fun ξ : V × V × V × V ↦
    LinearMap.trace ℂ F
      (diracSymbol γ M ξ.1 ∘L 𝓕 (A : V → F →L[ℂ] F) (ξ.1 - ξ.2.1) ∘L diracSymbol γ M ξ.2.1 ∘L
        𝓕 (A : V → F →L[ℂ] F) (ξ.2.1 - ξ.2.2.1) ∘L diracSymbol γ M ξ.2.2.1 ∘L
          𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.1 - ξ.2.2.2) ∘L diracSymbol γ M ξ.2.2.2 ∘L
            𝓕 (A : V → F →L[ℂ] F) (ξ.2.2.2 - ξ.1)))
  simp only [← Measure.volume_eq_prod] at h
  simp only [diracSymbolBCF_apply]
  rw [← h, quarticMoment]
  congr 1
  funext p
  obtain ⟨v, a, b, c⟩ := p
  simp only [MeasurableEquiv.loopCoords_apply, conservedLegsOf, List.ofFn_succ,
    List.ofFn_zero, diracChainOpen, conservedLegs, Matrix.cons_val_zero, Matrix.cons_val_succ,
    
    mul_one]
  have e1 : v - (v - a) = a := by abel
  have e2 : v - a - (v - a - b) = b := by abel
  have e3 : v - a - b - (v - a - b - c) = c := by abel
  have e4 : v - a - b - c - v = -(a + b + c) := by abel
  rw [e1, e2, e3, e4]
  rfl

/-! ### The loop coefficient integral in position space -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem _root_.SchwartzMap.integrable_prod_fin {n : ℕ} (f : Fin (n + 1) → 𝓢(V, ℂ)) :
    Integrable fun x ↦ ∏ i, f i x := by
  have e : (fun x ↦ ∏ i, f i x) = fun x ↦ f 0 x * ∏ i : Fin n, f i.succ x :=
    funext fun x ↦ Fin.prod_univ_succ _
  rw [e]
  refine (f 0).integrable.mul_bdd (c := ∏ i : Fin n, ‖(f i.succ).toBoundedContinuousFunction‖)
    (continuous_finsetProd _ fun i _ ↦ (f i.succ).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦
    (f i.succ).toBoundedContinuousFunction.norm_coe_le_norm x

/-- **The integrated loop coefficient in position space**: for a vertex field with coefficients
`x(κ)_μ = i 𝓕 c_μ(κ)` and Schwartz maps `d_{νμ}` with `𝓕 d_{νμ}(κ) = 2πi κ_ν 𝓕 c_μ(κ)` (the
derivatives `∂_ν c_μ`), `∫ Φ = (2π)⁻⁴ ∫ Q(d(x), …, d(x)) dx`. -/
theorem IsCliffordFamily.integral_loopCoeff_cliffordField_eq (hγ : IsCliffordFamily γ)
    (c : Fin 3 → 𝓢(V, ℂ)) (dd : Fin 3 → Fin 3 → 𝓢(V, ℂ))
    (hdd : ∀ ν μ κ, 𝓕 (dd ν μ) κ = 2 * Real.pi * Complex.I * κ ν * 𝓕 (c μ) κ) :
    ∫ z : V × V × V, loopCoeff γ (conservedLegsOf
        (cliffordField γ fun κ μ ↦ Complex.I * 𝓕 (c μ) κ) z) =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ x, quarticForm γ (fun _ ↦ Matrix.of fun ν μ ↦ dd ν μ x) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfac : ∀ (κ : V) (ν μ : Fin 3), (κ ν : ℂ) * (Complex.I * 𝓕 (c μ) κ) =
      (2 * Real.pi : ℂ)⁻¹ * 𝓕 (dd ν μ) κ := by
    intro κ ν μ
    rw [hdd]
    field_simp
  simp_rw [hγ.loopCoeff_conservedLegsOf_cliffordField, quarticForm_apply, Matrix.of_apply, hfac]
  have hint : ∀ a : Fin 4 → Fin 3 × Fin 3, Integrable fun z : V × V × V ↦
      ∏ i, 𝓕 (dd (a i).1 (a i).2) (conservedLegs z i) := fun a ↦
    SchwartzMap.integrable_prod_fourier_conservedLegs fun i ↦ dd (a i).1 (a i).2
  have hint' : ∀ a : Fin 4 → Fin 3 × Fin 3, Integrable fun x : V ↦
      ∏ i, dd (a i).1 (a i).2 x := fun a ↦
    SchwartzMap.integrable_prod_fin (n := 3) fun i ↦ dd (a i).1 (a i).2
  have e : ∀ z : V × V × V, ∑ a : Fin 4 → Fin 3 × Fin 3, loopCoeff γ (basisLeg γ ∘ a) *
      ∏ i, ((2 * Real.pi : ℂ)⁻¹ * 𝓕 (dd (a i).1 (a i).2) (conservedLegs z i)) =
      ∑ a : Fin 4 → Fin 3 × Fin 3, ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (loopCoeff γ (basisLeg γ ∘ a) *
        ∏ i, 𝓕 (dd (a i).1 (a i).2) (conservedLegs z i)) := by
    intro z
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ ↦ ((hint a).const_mul _).const_mul _,
    integral_finsetSum _ fun a _ ↦ (hint' a).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    SchwartzMap.integral_prod_fourier_conservedLegs]

/-- **The integrated loop coefficient of a real gradient**: if `d_{νμ}(x) = G(x)_{νμ}` is real,
`∫ Φ = -(dim F / (8π)) ∫ ‖curl G‖⁴`. -/
theorem IsCliffordFamily.integral_loopCoeff_cliffordField_eq_curl (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (c : Fin 3 → 𝓢(V, ℂ)) (dd : Fin 3 → Fin 3 → 𝓢(V, ℂ))
    (hdd : ∀ ν μ κ, 𝓕 (dd ν μ) κ = 2 * Real.pi * Complex.I * κ ν * 𝓕 (c μ) κ)
    (G : V → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ ν μ x, dd ν μ x = (G x ν μ : ℂ)) :
    ∫ z : V × V × V, loopCoeff γ (conservedLegsOf
        (cliffordField γ fun κ μ ↦ Complex.I * 𝓕 (c μ) κ) z) =
      -((Module.finrank ℂ F : ℂ) / (8 * Real.pi)) * ∫ x, ((‖matCurl (G x)‖ ^ 4 : ℝ) : ℂ) := by
  rw [hγ.integral_loopCoeff_cliffordField_eq c dd hdd]
  have e : ∀ x, quarticForm γ (fun _ ↦ Matrix.of fun ν μ ↦ dd ν μ x) =
      -2 * (Real.pi : ℂ) ^ 3 * Module.finrank ℂ F * ((‖matCurl (G x)‖ ^ 4 : ℝ) : ℂ) := by
    intro x
    have hm : (Matrix.of fun ν μ ↦ dd ν μ x) = (G x).map ((↑) : ℝ → ℂ) := by
      ext ν μ; simp [hG]
    rw [hm, hγ.quarticForm_map_ofReal_eq hU2 hUγ]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- **The quartic response** `q_{4,M}(A) = -¼ tr (S_M A)⁴` of a Schwartz operator field. -/
noncomputable def quarticResponse (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V, F →L[ℂ] F)) : ℂ :=
  -(1 / 4 : ℂ) * ((MeasureTheory.Lp.diracResolvent hγ hM *
    MeasureTheory.Lp.mulL 2 volume A.toBoundedContinuousFunction) ^ 4).trace

/-- **The large-mass coefficient of the quartic response** (abstract form): if
`𝓕 A = ∑_μ i 𝓕 c_μ γ_μ` with `𝓕 d_{νμ} = 2πi κ_ν 𝓕 c_μ` and `d_{νμ} = G_{νμ}` real, then for
`M ≥ 1`, `|q_{4,M}(A) - dim F ∫ ‖curl G‖⁴ / (960 π M⁵)| ≤ C M⁻⁷` with
`C = loopExpansionConst F · weightedNorm (𝓕 A) 31 / 168`. -/
theorem IsCliffordFamily.norm_quarticResponse_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (A : 𝓢(V, F →L[ℂ] F)) (c : Fin 3 → 𝓢(V, ℂ))
    (hA : 𝓕 (A : V → F →L[ℂ] F) = cliffordField γ fun κ μ ↦ Complex.I * 𝓕 (c μ) κ)
    (hX : WeightedIntegrable (𝓕 (A : V → F →L[ℂ] F)) 31)
    (dd : Fin 3 → Fin 3 → 𝓢(V, ℂ))
    (hdd : ∀ ν μ κ, 𝓕 (dd ν μ) κ = 2 * Real.pi * Complex.I * κ ν * 𝓕 (c μ) κ)
    (G : V → Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ ν μ x, dd ν μ x = (G x ν μ : ℂ))
    {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticResponse hγ (one_pos.trans_le hM) A -
        ((Module.finrank ℂ F : ℂ) / (960 * Real.pi)) * ((M ^ 5)⁻¹ : ℝ) *
          ∫ x, ((‖matCurl (G x)‖ ^ 4 : ℝ) : ℂ)‖ ≤
      loopExpansionConst F * weightedNorm (𝓕 (A : V → F →L[ℂ] F)) 31 / 168 * (M ^ 7)⁻¹ := by
  set x : V → Fin 3 → ℂ := fun κ μ ↦ Complex.I * 𝓕 (c μ) κ
  have hx : Continuous x := continuous_pi fun μ ↦ continuous_const.mul (𝓕 (c μ)).continuous
  rw [hA] at hX ⊢
  have h := hγ.norm_quarticMoment_sub_le hU2 hUγ hx hX hM
  rw [hγ.integral_loopCoeff_cliffordField_eq_curl hU2 hUγ c dd hdd G hG] at h
  rw [quarticResponse, hγ.trace_diracResolvent_mul_mulL_pow_four, hA]
  set I := ∫ x, ((‖matCurl (G x)‖ ^ 4 : ℝ) : ℂ)
  set Q := quarticMoment γ M (cliffordField γ x)
  have e : -(1 / 4 : ℂ) * Q - ((Module.finrank ℂ F : ℂ) / (960 * Real.pi)) * ((M ^ 5)⁻¹ : ℝ) * I =
      -(1 / 4 : ℂ) * (Q - ((M ^ 5)⁻¹ / 30 : ℝ) •
        (-((Module.finrank ℂ F : ℂ) / (8 * Real.pi)) * I)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [e, norm_mul, norm_neg, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  calc 1 / 4 * ‖Q - ((M ^ 5)⁻¹ / 30 : ℝ) • (-((Module.finrank ℂ F : ℂ) / (8 * Real.pi)) * I)‖
      ≤ 1 / 4 * (1 / 6 * loopExpansionConst F * weightedNorm (cliffordField γ x) 31 *
          ((M ^ 7)⁻¹ / 7)) := by gcongr
    _ = _ := by ring


/-- The curl `(∂₁a₂ - ∂₂a₁, ∂₂a₀ - ∂₀a₂, ∂₀a₁ - ∂₁a₀)` of a vector field `a : Fin 3 → V → ℝ`. -/
noncomputable def vectorCurl (a : Fin 3 → V → ℝ) (x : V) : V :=
  matCurl (Matrix.of fun ν μ ↦ fderiv ℝ (a μ) x (EuclideanSpace.single ν 1))

/-- The explicit constant `C_a = loopExpansionConst F · ∫ (1 + |z|)³¹ ∏ ‖𝓕(iγ·a)(κ_l)‖ / 168` of
the large-mass expansion. -/
noncomputable def quarticConst (γ : Fin 3 → F →L[ℂ] F) (a : Fin 3 → 𝓢(V, ℝ)) : ℝ :=
  loopExpansionConst F * weightedNorm (𝓕 (vertexField γ a : V → F →L[ℂ] F)) 31 / 168

omit [FiniteDimensional ℂ F] in
theorem weightedIntegrable_fourier_vertexField (a : Fin 3 → 𝓢(V, ℝ)) (k : ℕ) :
    WeightedIntegrable (𝓕 (vertexField γ a : V → F →L[ℂ] F)) k := by
  have h := integrable_one_add_norm_pow_mul_prod_conservedLegs (volume : Measure V)
    (fun _ ↦ 𝓕 (vertexField γ a)) k
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
  refine h.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [hyperSize, fourier_coe]
  ring

/-- **The large-mass coefficient of the quartic response of `iγ·a`** ([PR1] Theorem A,
eq:large-mass-quartic): for a real Schwartz vector field `a` and `M ≥ 1`,
`|q_{4,M}(a) - dim F ∫ ‖curl a‖⁴ / (960 π M⁵)| ≤ C_a M⁻⁷`. -/
theorem IsCliffordFamily.norm_quarticResponse_vertexField_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticResponse hγ (one_pos.trans_le hM) (vertexField γ a) -
        ((Module.finrank ℂ F : ℂ) / (960 * Real.pi)) * ((M ^ 5)⁻¹ : ℝ) *
          ∫ x, ((‖vectorCurl (fun μ ↦ a μ) x‖ ^ 4 : ℝ) : ℂ)‖ ≤
      quarticConst γ a * (M ^ 7)⁻¹ := by
  have hA : 𝓕 (vertexField γ a : V → F →L[ℂ] F) =
      cliffordField γ fun κ μ ↦ Complex.I * 𝓕 (ofRealCLM (a μ)) κ := by
    funext κ
    rw [fourier_vertexField_apply, cliffordField]
    simp_rw [fourier_coe]
  have h := hγ.norm_quarticResponse_sub_le hU2 hUγ (vertexField γ a) (fun μ ↦ ofRealCLM (a μ))
    hA (weightedIntegrable_fourier_vertexField a 31)
    (fun ν μ ↦ ofRealCLM (∂_{EuclideanSpace.single ν (1 : ℝ)} (a μ)))
    (fun ν μ κ ↦ fourier_ofRealCLM_lineDerivOp_single_apply (a μ) ν κ)
    (fun x ↦ Matrix.of fun ν μ ↦ fderiv ℝ (a μ) x (EuclideanSpace.single ν 1))
    (fun ν μ x ↦ by simp [lineDerivOp_apply_eq_fderiv]) hM
  exact h

/-- **[PR1] Theorem A, eq:large-mass-quartic** for four-component spinors (`dim F = 4`):
`|q_{4,M}(a) - (240 π M⁵)⁻¹ ∫ ‖curl a‖⁴| ≤ C_a M⁻⁷` for `M ≥ 1`. -/
theorem IsCliffordFamily.norm_quarticResponse_vertexField_sub_le_of_finrank_eq_four
    (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hF : Module.finrank ℂ F = 4)
    (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticResponse hγ (one_pos.trans_le hM) (vertexField γ a) -
        ((240 * Real.pi * M ^ 5 : ℝ) : ℂ)⁻¹ *
          ∫ x, ((‖vectorCurl (fun μ ↦ a μ) x‖ ^ 4 : ℝ) : ℂ)‖ ≤
      quarticConst γ a * (M ^ 7)⁻¹ := by
  have h := hγ.norm_quarticResponse_vertexField_sub_le hU2 hUγ a hM
  rw [hF] at h
  refine le_of_eq_of_le ?_ h
  congr 2
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans_le hM).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

open scoped ComplexConjugate in
/-- **The quartic response of `iγ·a` is real** ([PR1] Theorem A, first clause): for a chirality
`U` and real `a`, `conj q_{4,M}(a) = q_{4,M}(a)`. -/
theorem IsCliffordFamily.conj_quarticResponse_vertexField (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 < M) :
    conj (quarticResponse hγ hM (vertexField γ a)) = quarticResponse hγ hM (vertexField γ a) := by
  have h := MeasureTheory.Lp.conj_tsum_inner_diracResolvent_mul_mulL_pow_four hγ hM
    (vertexField γ a) hU2 hUγ (adjoint_vertexField_apply hγ.adjoint_eq a)
    (mul_vertexField_apply hUγ a)
    (Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ
      (Lp (α := EuclideanSpace ℝ (Fin 3)) F 2))))
  rw [quarticResponse, map_mul, trace, traceOfBasis, h]
  congr 1
  simp [map_ofNat]

open scoped ComplexOrder in
/-- In the order of `ℂ`, `24 q_{4,M}(a)` is positive iff its real part is. -/
theorem IsCliffordFamily.quarticResponse_vertexField_pos_iff (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 < M) :
    0 < 24 * quarticResponse hγ hM (vertexField γ a) ↔
      0 < (24 * quarticResponse hγ hM (vertexField γ a)).re := by
  have him := Complex.conj_eq_iff_im.1 (hγ.conj_quarticResponse_vertexField hU2 hUγ a hM)
  rw [Complex.lt_def]
  simp [him]

end ContinuousLinearMap
