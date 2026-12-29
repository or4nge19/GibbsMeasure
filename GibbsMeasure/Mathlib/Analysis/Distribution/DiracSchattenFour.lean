/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorusResponse
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticProbe

/-!
# The Dirac quartic operators are in `S₄` and their fourth traces are real

For a Clifford family `γ`, `M > 0` and a Schwartz operator field `A`:

* **`S_M A ∈ S₄`** on `L²(ℝ³; F)` (`MeasureTheory.Lp.isSchatten_four_diracResolvent_mul_mulL`):
  `(S_M A)(S_M A)† = S_M (A A†) S_M†` is Hilbert–Schmidt
  (`MeasureTheory.Lp.isSchatten_two_fourierMultiplier_mul_mulL_mul` with the symbols `s` and
  `s†`), and `T T† ∈ S₂` gives `T ∈ S₄`
  (`ContinuousLinearMap.IsSchatten.of_comp_adjoint`);
* **`S^R V^R ∈ S₄`** on `ℓ²(ℤ³; F)` for `A` vanishing off the box
  (`MeasureTheory.Lp.isSchatten_four_diracTorusResolvent_mul_vertex`): `S^R V^R = (S^R ι A) ι†`
  and `(S^R ι A)(S^R ι A)† = S^R V^R(A A†) S^R†` is a diagonal sandwich of a torus vertex
  (`MeasureTheory.Lp.isSchatten_two_diagonal_comp_diracTorusVertex_comp_diagonal`);
* **the torus fourth trace is real** when a chirality `U` (`U² = 1`) anticommutes with the `γ_μ`
  and with the values of `A`, and the values of `A` are skew-adjoint
  (`MeasureTheory.Lp.conj_trace_diracTorusResolvent_mul_vertex_pow_four`): the box transform
  commutes with the fibrewise `U` (`MeasureTheory.Lp.boxFourier_comp_mulL_const`), so
  `S^R† = U S^R U` and `V^R† = U V^R U`, and the abstract
  `ContinuousLinearMap.conj_tsum_inner_mul_pow_four_of_adjoint_eq` applies.

For `A = iγ·a` with `a` real (`SchwartzMap.vertexField`) these give the first clause of [PR1]
Theorem B (`ContinuousLinearMap.IsCliffordFamily.conj_quarticTorusResponse_vertexField`; the
infinite-volume reality is `ContinuousLinearMap.IsCliffordFamily.conj_quarticResponse_vertexField`).
For [PR1]'s `γ_ν = diag(σ_ν, -σ_ν)` the chirality is `γ₅ = [[0, 1], [1, 0]]` and both traces are
real with no hypothesis (`ContinuousLinearMap.conj_quarticTorusResponse_doubledPauli_vertexField`,
`ContinuousLinearMap.conj_quarticResponse_doubledPauli_vertexField`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), Theorem B (`prop:response-fourth`), first clause, and §4 (the
  reality argument with `γ₅`).
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped FourierTransform InnerProductSpace InnerProduct ComplexInnerProductSpace SchwartzMap
  Topology BoundedContinuousFunction ENNReal ComplexConjugate

noncomputable section

namespace SchwartzMap

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The pointwise product `x ↦ A x (A x)†` of a Schwartz operator field with its adjoint. -/
def mulStar (A : 𝓢(V, F →L[ℂ] F)) : 𝓢(V, F →L[ℂ] F) :=
  pairing (ContinuousLinearMap.mul ℂ (F →L[ℂ] F)) A
    (postcompCLM ((starAddEquiv : (F →L[ℂ] F) ≃+ (F →L[ℂ] F)).toAddMonoidHom.toRealLinearMap
      continuous_star) A)

theorem mulStar_apply (A : 𝓢(V, F →L[ℂ] F)) (x : V) : A.mulStar x = A x * star (A x) :=
  rfl

end SchwartzMap

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

local notation "V3" => EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℂ F] in
theorem mulL_comp_adjoint_mulL (A : 𝓢(V3, F →L[ℂ] F)) :
    mulL 2 volume A.toBoundedContinuousFunction ∘L
        (mulL 2 volume A.toBoundedContinuousFunction)† =
      mulL 2 volume A.mulStar.toBoundedContinuousFunction := by
  have e : A.toBoundedContinuousFunction * star A.toBoundedContinuousFunction =
      A.mulStar.toBoundedContinuousFunction := by
    ext1 x
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply,
      SchwartzMap.toBoundedContinuousFunction_apply, SchwartzMap.toBoundedContinuousFunction_apply,
      SchwartzMap.mulStar_apply]
  rw [adjoint_mulL, ← mulL_mul, e]

/-! ### Schatten-four membership -/

/-- **`S_M A` is in `S₄`**: `(S_M A)(S_M A)† = S_M (A A†) S_M†` is Hilbert–Schmidt. -/
theorem isSchatten_four_diracResolvent_mul_mulL (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(V3, F →L[ℂ] F)) :
    (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction).IsSchatten 4 := by
  have hS : (diracResolvent hγ hM)† =
    fourierMultiplierStarAlgHom F (star (diracSymbolBCF hγ hM)) := by
    rw [← star_eq_adjoint]
    exact (map_star (fourierMultiplierStarAlgHom F) _).symm
  have hs4 : ∫⁻ ξ, ‖diracSymbolBCF hγ hM ξ‖ₑ ^ 4 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_diracSymbolBCF_pow_four_le hγ hM)
  have hs4' : ∫⁻ ξ, ‖star (diracSymbolBCF hγ hM) ξ‖ₑ ^ 4 ≠ ⊤ := by
    have e : ∀ ξ, ‖star (diracSymbolBCF hγ hM) ξ‖ₑ = ‖diracSymbolBCF hγ hM ξ‖ₑ := fun ξ ↦ by
      rw [BoundedContinuousFunction.star_apply, star_eq_adjoint, ← ofReal_norm, ← ofReal_norm,
        LinearIsometryEquiv.norm_map]
    simp_rw [e]
    exact hs4
  have hTT : (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction) ∘L
      (diracResolvent hγ hM * mulL 2 volume A.toBoundedContinuousFunction)† =
        diracResolvent hγ hM * (mulL 2 volume A.toBoundedContinuousFunction ∘L
          (mulL 2 volume A.toBoundedContinuousFunction)†) * (diracResolvent hγ hM)† := by
    simp only [← star_eq_adjoint, ← mul_def, star_mul, mul_assoc]
  have h2 : (diracResolvent hγ hM * mulL 2 volume A.mulStar.toBoundedContinuousFunction *
      (diracResolvent hγ hM)†).IsSchatten 2 := by
    rw [hS]
    exact isSchatten_two_fourierMultiplier_mul_mulL_mul _ _ A.mulStar hs4 hs4'
  rw [← mulL_comp_adjoint_mulL, ← hTT] at h2
  have h4 := IsSchatten.of_comp_adjoint two_pos h2
  rwa [show (2 : ℝ) * 2 = 4 by norm_num] at h4

/-- **`S^R V^R` is in `S₄`** on `ℓ²(ℤ³; F)`, for `A` vanishing off the box. -/
theorem isSchatten_four_diracTorusResolvent_mul_vertex (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hA : ∀ x ∉ boxIco c R, A x = 0) :
    (diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction).IsSchatten
      4 := by
  set D := diracTorusResolvent hγ hM R
  set ι := boxFourier (F := F) hR halfShift c
  set Â := mulL 2 volume A.toBoundedContinuousFunction
  have hB : ∀ x ∉ boxIco c R, A.mulStar x = 0 := fun x hx ↦ by
    rw [SchwartzMap.mulStar_apply, hA x hx, zero_mul]
  have hT : D * diracTorusVertex hR c A.toBoundedContinuousFunction = (D ∘L ι ∘L Â) ∘L ι† := rfl
  have hTT : (D ∘L ι ∘L Â) ∘L (D ∘L ι ∘L Â)† =
      D ∘L diracTorusVertex hR c A.mulStar.toBoundedContinuousFunction ∘L D† := by
    rw [adjoint_comp, adjoint_comp]
    unfold diracTorusVertex
    rw [← mulL_comp_adjoint_mulL]
    rfl
  have hDadj : D† = lp.diagonal (fun n ↦ (diracSymbol γ M (shiftedFreq R halfShift n))†)
      (C := M⁻¹) fun n ↦ (LinearIsometryEquiv.norm_map _ _).le.trans
        (hγ.norm_diracSymbol_le hM _) :=
    lp.adjoint_diagonal _ _
  have h2 : ((D ∘L ι ∘L Â) ∘L (D ∘L ι ∘L Â)†).IsSchatten 2 := by
    rw [hTT, hDadj]
    exact isSchatten_two_diagonal_comp_diracTorusVertex_comp_diagonal hR c A.mulStar hB _ _ _ _
      (fun n ↦ ‖diracSymbol γ M (shiftedFreq R halfShift n)‖) (fun _ ↦ le_rfl)
      (fun _ ↦ (LinearIsometryEquiv.norm_map _ _).le)
      (tsum_ofReal_norm_diracSymbol_sq_sq_ne_top hγ hM hR)
  have h4 := IsSchatten.of_comp_adjoint two_pos h2
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at h4
  rw [hT]
  exact h4.comp_right four_pos _

/-! ### The torus fourth trace is real -/

/-- The box transform commutes with a constant fibrewise operator: `ι Û = U_ℓ ι`. -/
theorem boxFourier_comp_mulL_const {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (U : F →L[ℂ] F) :
    boxFourier hR halfShift c ∘L mulL 2 volume (BoundedContinuousFunction.const V3 U) =
      lp.diagonal (fun _ ↦ U) (C := ‖U‖) (fun _ ↦ le_rfl) ∘L boxFourier hR halfShift c := by
  ext1 f
  ext n
  rw [comp_apply, comp_apply, lp.diagonal_apply, boxFourier_apply, boxFourier_apply,
    boxCoeff_congr_ae halfShift c (coeFn_mulL _ f)]
  simp only [boxCoeff, BoundedContinuousFunction.const_apply, map_smul]
  congr 1
  rw [← U.integral_comp_comm (integrableOn_boxIco_fourierChar_smul (Lp.memLp f) c R _)]
  simp only [map_smul]

/-- The constant fibrewise operator `U_ℓ = diag(U)` on `ℓ²(ℤ³; F)`. -/
abbrev constDiagonal (U : F →L[ℂ] F) :
    lp (fun _ : Fin 3 → ℤ ↦ F) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ ↦ F) 2 :=
  lp.diagonal (fun _ ↦ U) (C := ‖U‖) fun _ ↦ le_rfl

omit [FiniteDimensional ℂ F] in
theorem adjoint_mulL_const (U : F →L[ℂ] F) :
    (mulL 2 (volume : Measure V3) (BoundedContinuousFunction.const V3 U))† =
      mulL 2 volume (BoundedContinuousFunction.const V3 (U†)) := by
  have e : star (BoundedContinuousFunction.const V3 U) =
      BoundedContinuousFunction.const V3 (U†) := by
    ext1 x
    rw [BoundedContinuousFunction.star_apply, BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.const_apply, star_eq_adjoint]
  rw [adjoint_mulL, e]

/-- `Û ι† = ι† U_ℓ`. -/
theorem mulL_const_comp_adjoint_boxFourier {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (U : F →L[ℂ] F) :
    mulL 2 volume (BoundedContinuousFunction.const V3 U) ∘L (boxFourier hR halfShift c)† =
      (boxFourier hR halfShift c)† ∘L constDiagonal U := by
  have h := congrArg ContinuousLinearMap.adjoint (boxFourier_comp_mulL_const (F := F) hR c (U†))
  simp only [adjoint_comp, adjoint_mulL_const, adjoint_adjoint, lp.adjoint_diagonal] at h
  exact h

omit [FiniteDimensional ℂ F] in
/-- **`S^R† = U_ℓ S^R U_ℓ`** for a chirality `U` (`U² = 1`, `U γ_μ = -γ_μ U`). -/
theorem adjoint_diracTorusResolvent (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) (R : ℝ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) :
    (diracTorusResolvent hγ hM R)† =
      constDiagonal U * diracTorusResolvent hγ hM R * constDiagonal U := by
  rw [diracTorusResolvent, lp.adjoint_diagonal, lp.diagonal_mul_diagonal,
    lp.diagonal_mul_diagonal]
  exact lp.diagonal_congr _ _ fun n ↦ (hγ.mul_diracSymbol_mul_eq_adjoint hU2 hUγ M _).symm

/-- **`V^R† = U_ℓ V^R U_ℓ`** when `(A·)† = Û (A·) Û`. -/
theorem adjoint_diracTorusVertex {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ)
    (A : V3 →ᵇ (F →L[ℂ] F)) {U : F →L[ℂ] F}
    (hA : (mulL 2 volume A)† = mulL 2 volume (BoundedContinuousFunction.const V3 U) *
      mulL 2 volume A * mulL 2 volume (BoundedContinuousFunction.const V3 U)) :
    (diracTorusVertex hR c A)† = constDiagonal U * diracTorusVertex hR c A * constDiagonal U := by
  have h1 := boxFourier_comp_mulL_const (F := F) hR c U
  have h2 := mulL_const_comp_adjoint_boxFourier (F := F) hR c U
  unfold diracTorusVertex
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, hA]
  simp only [mul_def, comp_assoc]
  rw [h2, ← comp_assoc (boxFourier hR halfShift c), h1, comp_assoc]

open ComplexConjugate in
/-- **The torus fourth trace is real**: for a chirality `U` (`U² = 1`) anticommuting with the
`γ_μ` and with the values of `A`, skew-adjoint values of `A`, and `A` vanishing off the box,
`conj tr (S^R V^R)⁴ = tr (S^R V^R)⁴`. -/
theorem conj_trace_diracTorusResolvent_mul_vertex_pow_four (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F))
    (hAbox : ∀ x ∉ boxIco c R, A x = 0) {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hA : ∀ x, (A x)† = -A x)
    (hUA : ∀ x, U * A x = -(A x * U)) :
    conj (((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^
      4).trace) =
      ((diracTorusResolvent hγ hM R * diracTorusVertex hR c A.toBoundedContinuousFunction) ^
        4).trace := by
  set D := diracTorusResolvent hγ hM R
  set V := diracTorusVertex hR c A.toBoundedContinuousFunction
  have hUU : constDiagonal U * constDiagonal U = 1 := by
    rw [lp.diagonal_mul_diagonal]
    exact lp.diagonal_eq_one _ fun _ ↦ hU2
  have hS := adjoint_diracTorusResolvent hγ hM R hU2 hUγ
  have hV := adjoint_diracTorusVertex hR c A.toBoundedContinuousFunction
    (adjoint_mulL_eq_mul_mul A hU2 hA hUA)
  have hG : (D * V * D).IsSchatten 2 := isSchatten_two_diracTorusSandwich hγ hM hR c A hAbox
  have h4 : (D * V) ^ 4 = (D * V * D * V) * (D * V * D * V) := by noncomm_ring
  have h1 : ((D * V) ^ 4).IsSchatten 1 := by
    rw [h4, mul_def]
    exact (hG.comp_right two_pos V).comp Real.HolderConjugate.two_two (hG.comp_right two_pos V)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (lp (fun _ : Fin 3 → ℤ ↦ F) 2)
  rw [trace_eq_traceOfBasis_of_isSchatten_one h1 b, traceOfBasis]
  exact conj_tsum_inner_mul_pow_four_of_adjoint_eq hUU hS hV hG b

open ComplexConjugate in
/-- **The torus quartic response is real** under the hypotheses of
`MeasureTheory.Lp.conj_trace_diracTorusResolvent_mul_vertex_pow_four`. -/
theorem conj_quarticTorusResponse (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M) {R : ℝ}
    (hR : 0 < R) (c : Fin 3 → ℝ) (A : 𝓢(V3, F →L[ℂ] F)) (hAbox : ∀ x ∉ boxIco c R, A x = 0)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (hA : ∀ x, (A x)† = -A x) (hUA : ∀ x, U * A x = -(A x * U)) :
    conj (quarticTorusResponse hγ hM hR c A) = quarticTorusResponse hγ hM hR c A := by
  rw [quarticTorusResponse, map_mul,
    conj_trace_diracTorusResolvent_mul_vertex_pow_four hγ hM hR c A hAbox hU2 hUγ hA hUA]
  congr 1
  simp [map_ofNat]

end MeasureTheory.Lp

namespace ContinuousLinearMap

open MeasureTheory.Lp EuclideanSpace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F}

open ComplexConjugate in
/-- **The torus quartic response of `iγ·a` is real** ([PR1] Theorem B, first clause): for a
chirality `U` and real `a` vanishing off the box, `conj q₄^R(a) = q₄^R(a)`. -/
theorem IsCliffordFamily.conj_quarticTorusResponse_vertexField (hγ : IsCliffordFamily γ)
    {U : F →L[ℂ] F} (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U))
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (ha : ∀ x ∉ boxIco c R, vertexField γ a x = 0) :
    conj (quarticTorusResponse hγ hM hR c (vertexField γ a)) =
      quarticTorusResponse hγ hM hR c (vertexField γ a) :=
  conj_quarticTorusResponse hγ hM hR c _ ha hU2 hUγ (adjoint_vertexField_apply hγ.adjoint_eq a)
    (mul_vertexField_apply hUγ a)

open ComplexConjugate in
/-- **[PR1] Theorem B, first clause, for `γ = diag(σ, -σ)` on `ℂ⁴`**: the torus quartic response
of a real vector field vanishing off the box is real; the chirality is `γ₅ = [[0, 1], [1, 0]]`. -/
theorem conj_quarticTorusResponse_doubledPauli_vertexField
    (a : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) {M : ℝ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (c : Fin 3 → ℝ) (ha : ∀ x ∉ boxIco c R, vertexField doubledPauli a x = 0) :
    conj (quarticTorusResponse isCliffordFamily_doubledPauli hM hR c
        (vertexField doubledPauli a)) =
      quarticTorusResponse isCliffordFamily_doubledPauli hM hR c (vertexField doubledPauli a) :=
  isCliffordFamily_doubledPauli.conj_quarticTorusResponse_vertexField
    doubledPauliChirality_mul_self doubledPauliChirality_mul_doubledPauli a hM hR c ha

end ContinuousLinearMap
