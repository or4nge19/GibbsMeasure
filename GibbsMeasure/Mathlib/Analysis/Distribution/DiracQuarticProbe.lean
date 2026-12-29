/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticResponse
public import GibbsMeasure.Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.MeanValue
public import GibbsMeasure.Mathlib.Analysis.Fourier.FourierTransform
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Dilated and compact positive probes for the quartic Dirac response

For a Clifford family `γ` with a chirality `U` on a finite-dimensional `F`, and a real Schwartz
vector field `a`, with `a_ℓ = dilate ℓ a = ℓ a(ℓ⁻¹ ·)` and `I(a) = ∫ ‖curl a‖⁴` (`curlQuartic`):

* **Scaling**: `q_{4,M}(a_ℓ) = ℓ⁸ q_{4,ℓM}(a)` (`IsCliffordFamily.quarticResponse_dilate`), from
  `ŝ_M(u) = ℓ ŝ_{ℓM}(ℓu)` and `𝓕(iγ·a_ℓ)(κ) = ℓ⁴ 𝓕(iγ·a)(ℓκ)`.
* **The dilated probe**: for `m > 0` and `ℓ m ≥ 1`,
  `|24 q_{4,m}(a_ℓ) - 24 dim F ℓ³ I(a) / (960 π m⁵)| ≤ 24 C_a ℓ m⁻⁷`
  (`IsCliffordFamily.norm_quarticResponse_dilate_sub_le`); for `dim F = 4` the leading term is
  `ℓ³ I(a) / (10 π m⁵)`, i.e. `b(f_ℓ) = ℓ³ I/(10π m̄⁵) + O(ℓ m̄⁻⁷)` ([PR1] B7/T02).
* **Positivity**: if `dim F > 0` and `I(a) > 0`, every `m > 0` has a dilation with
  `24 q_{4,m}(a_ℓ) > 0` in the order of `ℂ`, i.e. real and positive
  (`IsCliffordFamily.exists_quarticResponse_dilate_pos`).
* **A compact probe** ([PR1] Theorem A, prop:positive-probe, last clause): for every `m̄ > 0`
  there is a real, antisymmetric, compactly supported Schwartz two-form `β` with
  `b = 24 q_{4,m̄}(d^*β) > 0` (`IsCliffordFamily.exists_quarticResponse_codifferential_pos`);
  `β = ℓ • dilate ℓ (ψ e₀ ∧ e₁)` for a bump `ψ`, and `I(d^*β) > 0` because a compactly supported
  `ψ` with `∂₂∂₀ψ = 0` vanishes (`HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero`).

**The doubled Pauli family** `γ_μ = diag(σ_μ, -σ_μ)` on `ℂ² ⊕ ℂ²` (`doubledPauli`, through
`Matrix.toEuclideanCLM`) is a Clifford family (`isCliffordFamily_doubledPauli`, from
`isCliffordFamily_toEuclideanCLM`) with chirality `[[0, 1], [1, 0]]` (`doubledPauliChirality`), so
[PR1] Theorem A and T02 hold verbatim for it: the response is real
(`conj_quarticResponse_doubledPauli_vertexField`), the `(240 π M⁵)⁻¹` estimate
(`norm_quarticResponse_doubledPauli_sub_le`), the dilation formula
`b(dd^*β⁽ˡ⁾) = ℓ³ ∫ ‖curl d^*β‖⁴ / (10 π m̄⁵) + O(ℓ m̄⁻⁷)` for `β⁽ˡ⁾ = ℓ² β(·/ℓ)`
(`norm_quarticResponse_doubledPauli_codifferential_dilate_sub_le`) and the positive compact probe
(`exists_quarticResponse_doubledPauli_codifferential_pos`).

Positivity is in the order of `ℂ` (`open scoped ComplexOrder`): the response is real by
`IsCliffordFamily.conj_quarticResponse_vertexField`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem A (prop:positive-probe) and eq:probe-positive-dilation.
-/

@[expose] public section

open MeasureTheory Filter Set SchwartzMap LineDeriv
open scoped Topology FourierTransform ENNReal InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin 3)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- `ŝ_M(u) = ℓ ŝ_{ℓM}(ℓ u)` for `ℓ > 0`. -/
theorem diracSymbol_eq_smul_diracSymbol_mul {M ℓ : ℝ} (hℓ : 0 < ℓ) (u : V) :
    diracSymbol γ M u = (ℓ : ℂ) • diracSymbol γ (ℓ * M) (ℓ • u) := by
  simp only [diracSymbol, norm_smul, Real.norm_of_nonneg hℓ.le, cliffordDot_smul, smul_smul,
    smul_sub]
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  by_cases hd : M ^ 2 + 4 * Real.pi ^ 2 * ‖u‖ ^ 2 = 0
  · have hd' : (ℓ * M) ^ 2 + 4 * Real.pi ^ 2 * (ℓ * ‖u‖) ^ 2 = 0 := by
      rw [mul_pow, mul_pow, ← mul_assoc, mul_comm (4 * Real.pi ^ 2) (ℓ ^ 2), mul_assoc, ← mul_add,
        hd, mul_zero]
    rw [hd, hd']
    simp
  · have e : ((ℓ * M) ^ 2 + 4 * Real.pi ^ 2 * (ℓ * ‖u‖) ^ 2)⁻¹ =
        (ℓ ^ 2)⁻¹ * (M ^ 2 + 4 * Real.pi ^ 2 * ‖u‖ ^ 2)⁻¹ := by
      rw [← mul_inv, mul_add, mul_pow, mul_pow]; ring_nf
    rw [e]
    have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ'
    have hdc : ((M ^ 2 + 4 * Real.pi ^ 2 * ‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast at hdc ⊢
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- **Dilation of open chains**: `chain_M(L)(v) = ℓⁿ chain_{ℓM}(ℓ L)(ℓ v)`. -/
theorem diracChainOpen_eq_smul_legScale {M ℓ : ℝ} (hℓ : 0 < ℓ) (L : List (V × (F →L[ℂ] F)))
    (v : V) : diracChainOpen γ M L v =
      (ℓ : ℂ) ^ L.length • diracChainOpen γ (ℓ * M) (legScale ℓ L) (ℓ • v) := by
  induction L generalizing v with
  | nil => simp [diracChainOpen, legScale]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    simp only [legScale, List.map_cons, diracChainOpen, List.length_cons] at ih ⊢
    rw [ih, diracSymbol_eq_smul_diracSymbol_mul (γ := γ) (M := M) hℓ, smul_sub, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, mul_comm]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- Scaling every vertex of an open chain by `c` multiplies it by `cⁿ`. -/
theorem diracChainOpen_map_smul_vertex (M : ℝ) (c : ℂ) (L : List (V × (F →L[ℂ] F))) (v : V) :
    diracChainOpen γ M (L.map fun p ↦ (p.1, c • p.2)) v =
      c ^ L.length • diracChainOpen γ M L v := by
  induction L generalizing v with
  | nil => simp [diracChainOpen]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    simp only [List.map_cons, diracChainOpen, List.length_cons, ih, mul_smul_comm, smul_mul_assoc,
      smul_smul, pow_succ, mul_comm]

theorem conservedLegs_smul (ℓ : ℝ) (z : V × V × V) (i : Fin 4) :
    conservedLegs (ℓ • z) i = ℓ • conservedLegs z i := by
  fin_cases i <;> simp [conservedLegs, smul_add]

omit [CompleteSpace F] in
/-- **Dilation of the quartic moment**: `G_M(ℓ⁴ X(ℓ ·)) = ℓ⁸ G_{ℓM}(X)`. -/
theorem quarticMoment_dilate (X : V → F →L[ℂ] F) {M ℓ : ℝ} (hℓ : 0 < ℓ) :
    quarticMoment γ M (fun κ ↦ ((ℓ ^ 4 : ℝ) : ℂ) • X (ℓ • κ)) =
      ((ℓ ^ 8 : ℝ) : ℂ) * quarticMoment γ (ℓ * M) X := by
  set g : V × (V × V × V) → ℂ := fun p ↦
    clmTrace F (diracChainOpen γ (ℓ * M) (List.ofFn (conservedLegsOf X p.2)) p.1)
  have hpt : ∀ p : V × (V × V × V), clmTrace F (diracChainOpen γ M
      (List.ofFn (conservedLegsOf (fun κ ↦ ((ℓ ^ 4 : ℝ) : ℂ) • X (ℓ • κ)) p.2)) p.1) =
        ((ℓ ^ 20 : ℝ) : ℂ) * g (ℓ • p) := by
    intro p
    rw [diracChainOpen_eq_smul_legScale hℓ, List.length_ofFn]
    have e : legScale ℓ (List.ofFn (conservedLegsOf (fun κ ↦ ((ℓ ^ 4 : ℝ) : ℂ) • X (ℓ • κ)) p.2))
        = (List.ofFn (conservedLegsOf X (ℓ • p.2))).map
          fun q ↦ (q.1, ((ℓ ^ 4 : ℝ) : ℂ) • q.2) := by
      simp only [legScale, List.map_ofFn, Function.comp_def, conservedLegsOf, conservedLegs_smul]
    rw [e, diracChainOpen_map_smul_vertex, List.length_ofFn, map_smul, map_smul, smul_smul,
      smul_eq_mul]
    simp only [g, Prod.smul_fst, Prod.smul_snd]
    push_cast
    ring
  have h2 : ((volume : Measure V).prod (volume : Measure V)).IsAddHaarMeasure := inferInstance
  have h3 : ((volume : Measure V).prod ((volume : Measure V).prod
      (volume : Measure V))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h4 : ((volume : Measure V).prod ((volume : Measure V).prod ((volume : Measure V).prod
      (volume : Measure V)))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure V).prod
    ((volume : Measure V).prod ((volume : Measure V).prod (volume : Measure V)))) g ℓ
  have hdim : Module.finrank ℝ (V × (V × V × V)) = 12 := by
    simp [Module.finrank_prod]
  rw [hdim, abs_of_pos (by positivity)] at h
  simp only [← Measure.volume_eq_prod] at h
  rw [quarticMoment, quarticMoment]
  simp_rw [hpt]
  rw [integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

omit [FiniteDimensional ℂ F] in
/-- **The Fourier transform of the dilated vertex field**: `𝓕(iγ·a_ℓ)(κ) = ℓ⁴ 𝓕(iγ·a)(ℓ κ)`. -/
theorem fourier_vertexField_dilate (a : Fin 3 → 𝓢(V, ℝ)) {ℓ : ℝ} (hℓ : 0 < ℓ) (κ : V) :
    𝓕 (vertexField γ (fun μ ↦ dilate ℓ hℓ (a μ)) : V → F →L[ℂ] F) κ =
      ((ℓ ^ 4 : ℝ) : ℂ) • 𝓕 (vertexField γ a : V → F →L[ℂ] F) (ℓ • κ) := by
  have e : (vertexField γ (fun μ ↦ dilate ℓ hℓ (a μ)) : V → F →L[ℂ] F) =
      (ℓ : ℂ) • fun x ↦ (vertexField γ a : V → F →L[ℂ] F) (ℓ⁻¹ • x) := by
    funext x
    simp only [Pi.smul_apply, coe_vertexField, SchwartzMap.dilate_apply, smul_eq_mul,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    push_cast
    ring_nf
  rw [e, FourierTransform.fourier_smul, Pi.smul_apply, Real.fourier_comp_inv_smul_of_pos _ hℓ,
    finrank_euclideanSpace_fin, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Dilation of the quartic response**: `q_{4,M}(a_ℓ) = ℓ⁸ q_{4,ℓM}(a)`. -/
theorem IsCliffordFamily.quarticResponse_dilate (hγ : IsCliffordFamily γ) (a : Fin 3 → 𝓢(V, ℝ))
    {M ℓ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) :
    quarticResponse hγ hM (vertexField γ fun μ ↦ dilate ℓ hℓ (a μ)) =
      ((ℓ ^ 8 : ℝ) : ℂ) * quarticResponse hγ (mul_pos hℓ hM) (vertexField γ a) := by
  rw [quarticResponse, quarticResponse, hγ.trace_diracResolvent_mul_mulL_pow_four,
    hγ.trace_diracResolvent_mul_mulL_pow_four]
  have e : 𝓕 (vertexField γ (fun μ ↦ dilate ℓ hℓ (a μ)) : V → F →L[ℂ] F) =
      fun κ ↦ ((ℓ ^ 4 : ℝ) : ℂ) • 𝓕 (vertexField γ a : V → F →L[ℂ] F) (ℓ • κ) :=
    funext fun κ ↦ fourier_vertexField_dilate a hℓ κ
  rw [e, quarticMoment_dilate _ hℓ]
  ring

/-- `I(a) = ∫ ‖curl a‖⁴`. -/
noncomputable def curlQuartic (a : Fin 3 → 𝓢(V, ℝ)) : ℝ :=
  ∫ x, ‖vectorCurl (fun μ ↦ a μ) x‖ ^ 4

/-- **The dilated probe** ([PR1] eq:probe-positive-dilation): for `m > 0` and `ℓ m ≥ 1`,
`|24 q_{4,m}(a_ℓ) - 24 dim F ℓ³ I(a) / (960 π m⁵)| ≤ 24 C_a ℓ m⁻⁷`. -/
theorem IsCliffordFamily.norm_quarticResponse_dilate_sub_le (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (a : Fin 3 → 𝓢(V, ℝ)) {m ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ) (hℓm : 1 ≤ ℓ * m) :
    ‖24 * quarticResponse hγ hm (vertexField γ fun μ ↦ dilate ℓ hℓ (a μ)) -
        ((24 * Module.finrank ℂ F * ℓ ^ 3 * curlQuartic a / (960 * Real.pi * m ^ 5) : ℝ) : ℂ)‖ ≤
      24 * quarticConst γ a * ℓ * (m ^ 7)⁻¹ := by
  rw [hγ.quarticResponse_dilate a hm hℓ]
  have h := hγ.norm_quarticResponse_vertexField_sub_le hU2 hUγ a hℓm
  rw [integral_complex_ofReal, ← curlQuartic] at h
  have e : 24 * (((ℓ ^ 8 : ℝ) : ℂ) * quarticResponse hγ (mul_pos hℓ hm) (vertexField γ a)) -
      ((24 * Module.finrank ℂ F * ℓ ^ 3 * curlQuartic a / (960 * Real.pi * m ^ 5) : ℝ) : ℂ) =
      ((24 * ℓ ^ 8 : ℝ) : ℂ) * (quarticResponse hγ (mul_pos hℓ hm) (vertexField γ a) -
        ((Module.finrank ℂ F : ℂ) / (960 * Real.pi)) * (((ℓ * m) ^ 5)⁻¹ : ℝ) *
          (curlQuartic a : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 24 * ℓ ^ 8 * ‖quarticResponse hγ (mul_pos hℓ hm) (vertexField γ a) -
        ((Module.finrank ℂ F : ℂ) / (960 * Real.pi)) * (((ℓ * m) ^ 5)⁻¹ : ℝ) *
          (curlQuartic a : ℂ)‖
      ≤ 24 * ℓ ^ 8 * (quarticConst γ a * ((ℓ * m) ^ 7)⁻¹) := by gcongr
    _ = 24 * quarticConst γ a * ℓ * (m ^ 7)⁻¹ := by
        field_simp

omit [FiniteDimensional ℂ F] in
/-- `C_a ≥ 0`. -/
theorem quarticConst_nonneg (a : Fin 3 → 𝓢(V, ℝ)) : 0 ≤ quarticConst γ a := by
  unfold quarticConst loopExpansionConst weightedNorm
  have h1 : 0 ≤ ∫ v : V, (2 * (1 + ‖v‖)⁻¹) ^ 9 := integral_nonneg fun v ↦ by positivity
  have h2 : 0 ≤ ∫ z : V × V × V, (1 + hyperSize z) ^ 31 *
      ∏ l, ‖𝓕 (vertexField γ a : V → F →L[ℂ] F) (conservedLegs z l)‖ :=
    integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (by linarith [hyperSize_nonneg z]) _)
      (Finset.prod_nonneg fun l _ ↦ norm_nonneg _)
  positivity

/-- **A positive dilated probe** ([PR1] Theorem A, prop:positive-probe, general form): if
`dim F > 0` and `∫ ‖curl a‖⁴ > 0`, then for every `m > 0` some dilation `a_ℓ` has
`24 q_{4,m}(a_ℓ) > 0`. -/
theorem IsCliffordFamily.exists_quarticResponse_dilate_pos (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (hF : 0 < Module.finrank ℂ F) (a : Fin 3 → 𝓢(V, ℝ)) (hI : 0 < curlQuartic a) {m : ℝ}
    (hm : 0 < m) :
    ∃ (ℓ : ℝ) (hℓ : 0 < ℓ),
      0 < 24 * quarticResponse hγ hm (vertexField γ fun μ ↦ dilate ℓ hℓ (a μ)) := by
  set C := quarticConst γ a
  have hC := quarticConst_nonneg (γ := γ) a
  set d : ℝ := (Module.finrank ℂ F : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 hF
  set t := 960 * Real.pi * C / (d * curlQuartic a * m ^ 2)
  have ht : 0 ≤ t := by positivity
  set ℓ := m⁻¹ + t + 1
  have hℓ : 0 < ℓ := by positivity
  have hℓm : 1 ≤ ℓ * m := by
    have : ℓ * m = 1 + (t + 1) * m := by simp only [ℓ]; field_simp; ring
    nlinarith [mul_nonneg ht hm.le]
  refine ⟨ℓ, hℓ, ?_⟩
  have h := hγ.norm_quarticResponse_dilate_sub_le hU2 hUγ a hm hℓ hℓm
  set Q := 24 * quarticResponse hγ hm (vertexField γ fun μ ↦ dilate ℓ hℓ (a μ))
  set L : ℝ := 24 * d * ℓ ^ 3 * curlQuartic a / (960 * Real.pi * m ^ 5)
  have hre : L - ‖Q - (L : ℂ)‖ ≤ Q.re := by
    have h1 := Complex.abs_re_le_norm (Q - L)
    have h2 : (Q - L).re = Q.re - L := by simp
    rw [h2] at h1
    have := neg_abs_le (Q.re - L)
    linarith
  have hlt : 24 * C * ℓ * (m ^ 7)⁻¹ < L := by
    have hℓ1 : 1 + t ≤ ℓ := by simp only [ℓ]; linarith [inv_pos.2 hm]
    have hℓt : t < ℓ ^ 2 := by nlinarith
    simp only [L, t] at hℓt ⊢
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < d * curlQuartic a * m ^ 2)] at hℓt
    rw [lt_div_iff₀ (by positivity)]
    have hm7 : (m ^ 7)⁻¹ * m ^ 5 = (m ^ 2)⁻¹ := by field_simp
    calc 24 * C * ℓ * (m ^ 7)⁻¹ * (960 * Real.pi * m ^ 5)
        = 24 * ℓ * (960 * Real.pi * C) * (m ^ 2)⁻¹ := by rw [← hm7]; ring
      _ < 24 * ℓ * (ℓ ^ 2 * (d * curlQuartic a * m ^ 2)) * (m ^ 2)⁻¹ := by gcongr
      _ = 24 * d * ℓ ^ 3 * curlQuartic a := by field_simp
  exact (hγ.quarticResponse_vertexField_pos_iff hU2 hUγ _ hm).2 (by linarith)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem continuous_vectorCurl (a : Fin 3 → 𝓢(V, ℝ)) : Continuous (vectorCurl fun μ ↦ a μ) := by
  have h : ∀ ν μ, Continuous fun x ↦ fderiv ℝ (a μ) x (EuclideanSpace.single ν 1) :=
    fun ν μ ↦ (∂_{EuclideanSpace.single ν (1 : ℝ)} (a μ)).continuous
  unfold vectorCurl matCurl
  simp only [Matrix.of_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact (h _ _).sub (h _ _))

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem hasCompactSupport_vectorCurl {a : Fin 3 → V → ℝ} (ha : ∀ μ, HasCompactSupport (a μ)) :
    HasCompactSupport (vectorCurl a) := by
  refine HasCompactSupport.intro (isCompact_iUnion ha) fun x hx ↦ ?_
  simp only [mem_iUnion, not_exists] at hx
  simp [vectorCurl, matCurl, fderiv_of_notMem_tsupport ℝ (hx _)]

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- `I(a) > 0` as soon as `curl a` does not vanish identically, for compactly supported `a`. -/
theorem curlQuartic_pos {a : Fin 3 → 𝓢(V, ℝ)} (ha : ∀ μ, HasCompactSupport (a μ)) {x : V}
    (hx : vectorCurl (fun μ ↦ a μ) x ≠ 0) : 0 < curlQuartic a :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((continuous_vectorCurl a).norm.pow 4)
    ((hasCompactSupport_vectorCurl ha).comp_left (g := fun v : V ↦ ‖v‖ ^ 4) (by simp))
    (fun y ↦ by simp only [Pi.zero_apply]; positivity) (pow_ne_zero 4 (norm_ne_zero_iff.2 hx))

/-- **A positive compact probe** ([PR1] Theorem A, prop:positive-probe): for every `m̄ > 0` there
is a real compactly supported smooth two-form `β` with `b = 24 q_{4,m̄}(d^*β) > 0`. -/
theorem IsCliffordFamily.exists_quarticResponse_codifferential_pos (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (hF : 0 < Module.finrank ℂ F) {m : ℝ} (hm : 0 < m) :
    ∃ β : Fin 3 → Fin 3 → 𝓢(V, ℝ), (∀ μ ν, β μ ν = -β ν μ) ∧
      (∀ μ ν, HasCompactSupport (β μ ν)) ∧
      0 < 24 * quarticResponse hγ hm (vertexField γ (codifferential β)) := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ : 𝓢(V, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hψ : HasCompactSupport ψ := b.hasCompactSupport
  have hψ0 : ψ 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  set β₀ : Fin 3 → Fin 3 → 𝓢(V, ℝ) := ![![0, ψ, 0], ![-ψ, 0, 0], ![0, 0, 0]]
  have hβ₀a : ∀ μ ν, β₀ μ ν = -β₀ ν μ := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [β₀]
  have hβ₀c : ∀ μ ν, HasCompactSupport (β₀ μ ν) := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [β₀, hψ, hψ.neg, HasCompactSupport.zero]
  set a₀ := codifferential β₀
  have ha₀ := hasCompactSupport_codifferential hβ₀c
  have ha₂ : a₀ 2 = 0 := by simp [a₀, codifferential, β₀, Fin.sum_univ_three]
  have ha₁ : a₀ 1 = -∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ψ := by
    simp [a₀, codifferential, β₀, Fin.sum_univ_three]
  have hcurl : ∀ x, (vectorCurl (fun μ ↦ a₀ μ) x) 0 =
      fderiv ℝ ((∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ψ : 𝓢(V, ℝ)) : V → ℝ) x
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    intro x
    simp [vectorCurl, matCurl, ha₁, ha₂, fderiv_neg]
  have hI : 0 < curlQuartic a₀ := by
    by_contra h0
    have hz : ∀ x, vectorCurl (fun μ ↦ a₀ μ) x = 0 := fun x ↦ by
      by_contra hx; exact h0 (curlQuartic_pos ha₀ hx)
    have h1 : ((∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ψ : 𝓢(V, ℝ)) : V → ℝ) = 0 :=
      (hasCompactSupport_lineDerivOp hψ _).eq_zero_of_fderiv_apply_eq_zero
        (SchwartzMap.differentiable _) (v := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp)
        fun x ↦ by rw [← hcurl, hz]; rfl
    have h2 : (ψ : V → ℝ) = 0 :=
      hψ.eq_zero_of_fderiv_apply_eq_zero ψ.differentiable
        (v := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
        fun x ↦ by rw [← lineDerivOp_apply_eq_fderiv, h1]; rfl
    have := congr_fun h2 0
    rw [hψ0] at this
    exact one_ne_zero this
  obtain ⟨ℓ, hℓ, hpos⟩ := hγ.exists_quarticResponse_dilate_pos hU2 hUγ hF a₀ hI hm
  refine ⟨fun μ ν ↦ ℓ • dilate ℓ hℓ (β₀ μ ν), fun μ ν ↦ by
    beta_reduce; rw [hβ₀a μ ν]; simp,
    fun μ ν ↦ ?_, ?_⟩
  · exact (hasCompactSupport_dilate (hβ₀c μ ν) ℓ hℓ).comp_left (g := fun y ↦ ℓ • y)
      (smul_zero ℓ)
  · have e : codifferential (fun μ ν ↦ ℓ • dilate ℓ hℓ (β₀ μ ν)) =
        fun ν ↦ dilate ℓ hℓ (a₀ ν) := funext (codifferential_smul_dilate β₀ hℓ)
    rw [e]
    exact hpos

section DoubledPauli

open Matrix
open scoped InnerProduct

/-- A Hermitian Clifford family of matrices is a Clifford family of operators on Euclidean
space. -/
theorem isCliffordFamily_toEuclideanCLM {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Fin d → Matrix n n ℂ} (hH : ∀ μ, (σ μ).IsHermitian)
    (hσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) :
    IsCliffordFamily fun μ ↦ toEuclideanCLM (𝕜 := ℂ) (σ μ) where
  adjoint_eq μ := by
    rw [← star_eq_adjoint, ← map_star, star_eq_conjTranspose, (hH μ).eq]
  anticomm μ ν := by
    rw [← map_mul, ← map_mul, ← map_add, hσ]
    split_ifs
    · exact map_ofNat _ 2
    · exact map_zero _

/-- **The doubled Pauli family** `γ_μ = diag(σ_μ, -σ_μ)` on `ℂ² ⊕ ℂ²`. -/
noncomputable def doubledPauli (μ : Fin 3) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  toEuclideanCLM (𝕜 := ℂ) (fromBlocks (pauli μ) 0 0 (-pauli μ))

/-- The chirality `[[0, 1], [1, 0]]` of the doubled Pauli family. -/
noncomputable def doubledPauliChirality :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  toEuclideanCLM (𝕜 := ℂ) (fromBlocks 0 1 1 0)

theorem isCliffordFamily_doubledPauli : IsCliffordFamily doubledPauli :=
  isCliffordFamily_toEuclideanCLM
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)

theorem doubledPauliChirality_mul_self : doubledPauliChirality * doubledPauliChirality = 1 := by
  rw [doubledPauliChirality, ← map_mul, fromBlocks_multiply]
  simp [fromBlocks_one]

theorem doubledPauliChirality_mul_doubledPauli (μ : Fin 3) :
    doubledPauliChirality * doubledPauli μ = -(doubledPauli μ * doubledPauliChirality) := by
  rw [doubledPauliChirality, doubledPauli, ← map_mul, ← map_mul, ← map_neg, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp

open scoped ComplexConjugate in
/-- **[PR1] Theorem A, first clause, for `γ = diag(σ, -σ)` on `ℂ⁴`**: the quartic response of a
real vector field is real; the chirality is `γ₅ = [[0, 1], [1, 0]]`. -/
theorem conj_quarticResponse_doubledPauli_vertexField (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ}
    (hM : 0 < M) :
    conj (quarticResponse isCliffordFamily_doubledPauli hM (vertexField doubledPauli a)) =
      quarticResponse isCliffordFamily_doubledPauli hM (vertexField doubledPauli a) :=
  isCliffordFamily_doubledPauli.conj_quarticResponse_vertexField doubledPauliChirality_mul_self
    doubledPauliChirality_mul_doubledPauli a hM

/-- **[PR1] Theorem A, eq:large-mass-quartic, for `γ = diag(σ, -σ)` on `ℂ⁴`**: for `M ≥ 1`,
`|q_{4,M}(a) - (240 π M⁵)⁻¹ ∫ ‖curl a‖⁴| ≤ C_a M⁻⁷`. -/
theorem norm_quarticResponse_doubledPauli_sub_le (a : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 1 ≤ M) :
    ‖quarticResponse isCliffordFamily_doubledPauli (one_pos.trans_le hM)
          (vertexField doubledPauli a) -
        ((240 * Real.pi * M ^ 5 : ℝ) : ℂ)⁻¹ *
          ∫ x, ((‖vectorCurl (fun μ ↦ a μ) x‖ ^ 4 : ℝ) : ℂ)‖ ≤
      quarticConst doubledPauli a * (M ^ 7)⁻¹ :=
  isCliffordFamily_doubledPauli.norm_quarticResponse_vertexField_sub_le_of_finrank_eq_four
    doubledPauliChirality_mul_self doubledPauliChirality_mul_doubledPauli
    (by simp) a hM

/-- **The dilated compact probe** ([PR1] T02/B7): for `γ = diag(σ, -σ)`, a family `β`,
`β⁽ˡ⁾ = ℓ • dilate ℓ β = ℓ² β(·/ℓ)` and `ℓ m̄ ≥ 1`,
`|24 q_{4,m̄}(d^*β⁽ˡ⁾) - ℓ³ ∫ ‖curl d^*β‖⁴ / (10 π m̄⁵)| ≤ 24 C_{d^*β} ℓ m̄⁻⁷`. -/
theorem norm_quarticResponse_doubledPauli_codifferential_dilate_sub_le
    (β : Fin 3 → Fin 3 → 𝓢(V, ℝ)) {m ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ) (hℓm : 1 ≤ ℓ * m) :
    ‖24 * quarticResponse isCliffordFamily_doubledPauli hm
          (vertexField doubledPauli (codifferential fun μ ν ↦ ℓ • dilate ℓ hℓ (β μ ν))) -
        ((ℓ ^ 3 * curlQuartic (codifferential β) / (10 * Real.pi * m ^ 5) : ℝ) : ℂ)‖ ≤
      24 * quarticConst doubledPauli (codifferential β) * ℓ * (m ^ 7)⁻¹ := by
  have h := isCliffordFamily_doubledPauli.norm_quarticResponse_dilate_sub_le
    doubledPauliChirality_mul_self doubledPauliChirality_mul_doubledPauli (codifferential β) hm hℓ
    hℓm
  rw [show Module.finrank ℂ (EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) = 4 by simp] at h
  have e : codifferential (fun μ ν ↦ ℓ • dilate ℓ hℓ (β μ ν)) =
      fun ν ↦ dilate ℓ hℓ (codifferential β ν) := funext (codifferential_smul_dilate β hℓ)
  have e' : (24 * ((4 : ℕ) : ℝ) * ℓ ^ 3 * curlQuartic (codifferential β) /
      (960 * Real.pi * m ^ 5)) =
        ℓ ^ 3 * curlQuartic (codifferential β) / (10 * Real.pi * m ^ 5) := by
    push_cast
    field_simp
    ring
  rw [e]
  rwa [e'] at h

/-- **A positive compact probe for `γ = diag(σ, -σ)`** ([PR1] Theorem A, prop:positive-probe;
T02): for every `m̄ > 0` there is a real, antisymmetric, compactly supported two-form `β` with
`b(dd^*β) = 24 q_{4,m̄}(d^*β) > 0`. -/
theorem exists_quarticResponse_doubledPauli_codifferential_pos {m : ℝ} (hm : 0 < m) :
    ∃ β : Fin 3 → Fin 3 → 𝓢(V, ℝ), (∀ μ ν, β μ ν = -β ν μ) ∧
      (∀ μ ν, HasCompactSupport (β μ ν)) ∧
      0 < 24 * quarticResponse isCliffordFamily_doubledPauli hm
        (vertexField doubledPauli (codifferential β)) :=
  isCliffordFamily_doubledPauli.exists_quarticResponse_codifferential_pos
    doubledPauliChirality_mul_self doubledPauliChirality_mul_doubledPauli
    (by simp) hm

end DoubledPauli

end ContinuousLinearMap
