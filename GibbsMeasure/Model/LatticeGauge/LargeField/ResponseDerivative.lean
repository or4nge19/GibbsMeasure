/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstraintCorrection
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Linear
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Mathlib.Analysis.Complex.SchwarzLipschitz

/-!
# The derivative of the constraint correction: bounds and the linear cancellation

`YM3/YM3_main.tex` @5d883a6 (YM3), the derivative estimates of `sec:nonlinear-response`
(eq:response-derivative-bounds, L26489–26512; eq:response-linear-cancellation, L26513–26518) and
the cancellation in the current term of the proof of Proposition I-87-35 (L26551–26583), at the
weight `w = 1`, for the response data `ResponseMaps` ("The letters `Q, 𝖧, 𝖲, 𝖪, 𝖦` below denote
maps satisfying the stated assumptions", L26200–26201):

* `ResponseMaps.sharpNorm` `sup|f|^♯ = sup_y ξ_y³ max_{y_b = y} |f(b)|` (L26206, L26219–26222): the
  sup norm `supNorm` at spacings `ξ_y³`, with its seminorm API. Both norms are the native function
  norm after applying `weightMul` (`supNorm_eq_norm_weightMul`, `sharpNorm_eq_norm_weightMul`);
* `exists_constraintDeriv_transpose`: on the open ball, `𝔇(A')ᵀ φ = M_T ψ` with
  `ψ + 𝖧ᵀ M_T ψ = φ`, `M_T = 𝖢'_Tᵀ`, `T = 𝓛(A')` (from (I-86-59));
* `constraintDeriv_transpose_bounds`: eq:response-derivative-bounds at `w = 1`,
  `sup|𝔇ᵢᵀ φ|^♯ ≤ 4 C₃ ε sup|φ|` and `sup|(𝔇₁ᵀ - 𝔇₂ᵀ) φ|^♯ ≤ 8 C₃ sup|A₁' - A₂'| sup|φ|`
  (printed with `𝖾 ≥ 1` factors);
* `meanRemainderSecond_eq`, `sharpNorm_meanRemainderSecond_transpose_le`: `𝖢''[A'] = 𝖢''_0 A'` is
  linear in `A'` and `sup|𝖢''[A']ᵀ φ|^♯ ≤ C₃ sup|A'| sup|φ|` ("Differentiating
  (eq:response-average-transpose) at zero", L26555–26560);
* `hasDerivAt_constraintDeriv_smul_zero`: eq:response-linear-cancellation,
  `d/dt 𝔇(tA')|_{t=0} = 𝖢''[A']` (hence for the transposes);
* `sharpNorm_currentCancellation_sub_le`: the Schwarz gain (L26561–26577): for
  `sup|A_i'| ≤ ε' < ε`, `sup|(𝖭(A₁') - 𝖭(A₂'))φ|^♯ ≤ 9 C₃ (ε'/ε) sup|A₁' - A₂'| sup|φ|`,
  `𝖭 = 𝔇ᵀ - 𝖢''ᵀ`. The source instance has `ε = ε₃`.

The hypotheses are the consequences at `w = 1` of the source's (ii) (with
(eq:response-average-transpose)) and (I-86-50): a maximum over `N(y)` is at most the supremum, and
`sup|X| = ‖X‖` on the rows (every row is placed at a top). Generic helpers:
`HasFDerivAt.hasDerivAt_comp_smul`, `pairingTranspose_smul`,
`exists_clm_pairingTranspose_apply`.

These are ingredient leaves. The substitution of the printed radius `ε₃ = c_W / 𝖻̂` and `𝖾`
factors, the six-term reduced-field estimate, and the second contraction are still owed, as are
the hypotheses at `localResponseMaps` and `decoupledPropagators` (lgt Divergences,
YM3-STEP-PROGRAMME [DECOUPLED-EXISTENCE]). No new source-data definedness follows here.
-/

@[expose] public section

open Filter Topology Metric Set

namespace LatticeGauge.LargeField

section TransposeLinear

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {α β : Type*} [Fintype α] [Fintype β]

/-- **The transpose commutes with scalars**, `(c T)ᵀ = c Tᵀ`. -/
theorem pairingTranspose_smul {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ) (c : ℂ)
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wα wβ (c • T) = c • pairingTranspose wα wβ T :=
  (eq_pairingTranspose hα wβ _ _ fun f g ↦ by
    simp only [LinearMap.smul_apply, map_smul, weightedPairing_pairingTranspose hα,
      LinearMap.smul_apply, smul_eq_mul]).symm

/-- **`T ↦ Tᵀ g` is a continuous linear map** on the continuous linear maps (finite dimension). -/
theorem exists_clm_pairingTranspose_apply {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (g : β → tracelessSubmodule n) :
    ∃ L : ((α → tracelessSubmodule n) →L[ℂ] β → tracelessSubmodule n) →L[ℂ]
        α → tracelessSubmodule n, ∀ T, L T = pairingTranspose wα wβ T.toLinearMap g := by
  let L₀ : ((α → tracelessSubmodule n) →L[ℂ] β → tracelessSubmodule n) →ₗ[ℂ]
      α → tracelessSubmodule n :=
    { toFun := fun T ↦ pairingTranspose wα wβ T.toLinearMap g
      map_add' := fun T₁ T₂ ↦ by
        simp only [ContinuousLinearMap.toLinearMap_add, pairingTranspose_add hα,
          LinearMap.add_apply]
      map_smul' := fun c T ↦ by
        simp only [ContinuousLinearMap.toLinearMap_smul, pairingTranspose_smul hα,
          LinearMap.smul_apply, RingHom.id_apply] }
  exact ⟨⟨L₀, LinearMap.continuous_of_finiteDimensional
    (E := (α → tracelessSubmodule n) →L[ℂ] β → tracelessSubmodule n) L₀⟩, fun T ↦ rfl⟩

end TransposeLinear

section SharpNorm

open scoped Matrix.Norms.L2Operator

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Finite β]

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

theorem mul_norm_le_supNorm [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A : β → tracelessSubmodule n) (x : β) :
    M.topSpacing (M.bondTop x) * ‖A x‖ ≤ M.supNorm A :=
  (mul_le_mul_of_nonneg_left (M.norm_le_iSup_norm A (y := M.bondTop x) ⟨x, rfl⟩) (hξ _)).trans
    (M.topNorm_le_supNorm _ A)

omit [Finite β] in
theorem supNorm_le_of_forall {K : ℝ} (hK : 0 ≤ K) {A : β → tracelessSubmodule n}
    (h : ∀ x, M.topSpacing (M.bondTop x) * ‖A x‖ ≤ K) : M.supNorm A ≤ K := by
  refine Real.iSup_le (fun y ↦ ?_) hK
  rcases le_or_gt 0 (M.topSpacing y) with hy | hy
  · rw [topNorm, Real.mul_iSup_of_nonneg hy]
    exact Real.iSup_le (fun i ↦ by obtain ⟨x, rfl⟩ := i; exact h x) hK
  · exact (mul_nonpos_of_nonpos_of_nonneg hy.le (M.iSup_norm_nonneg A y)).trans hK

omit [Finite β] in
/-- The sup norm is the native function norm after applying its bond weights. -/
theorem supNorm_eq_norm_weightMul [Fintype β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (A : β → tracelessSubmodule n) :
    M.supNorm A = ‖weightMul n (fun x ↦ (M.topSpacing (M.bondTop x) : ℂ)) A‖ := by
  have he (x : β) :
      ‖weightMul n (fun x ↦ (M.topSpacing (M.bondTop x) : ℂ)) A x‖ =
        M.topSpacing (M.bondTop x) * ‖A x‖ := by
    rw [weightMul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hξ _)]
  refine le_antisymm (M.supNorm_le_of_forall (norm_nonneg _) fun x ↦ ?_) ?_
  · exact (he x).symm.trans_le (norm_le_pi_norm _ x)
  · exact (pi_norm_le_iff_of_nonneg (M.supNorm_nonneg hξ A)).2 fun x ↦
      (he x).trans_le (M.mul_norm_le_supNorm hξ A x)

omit [Finite β] in
theorem supNorm_smul (c : ℂ) (A : β → tracelessSubmodule n) :
    M.supNorm (c • A) = ‖c‖ * M.supNorm A := by
  have h : ∀ y, M.topNorm y (c • A) = ‖c‖ * M.topNorm y A := fun y ↦ by
    have e : (⨆ x : {x // M.bondTop x = y}, ‖(c • A) x‖) =
        ‖c‖ * ⨆ x : {x // M.bondTop x = y}, ‖A x‖ := by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
      simp only [Pi.smul_apply, norm_smul]
    rw [topNorm, topNorm, e]
    ring
  rw [supNorm, supNorm, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  simp only [h]

omit [Finite β] in
/-- **The sharp sup norm** `sup|f|^♯ = sup_y ξ_y³ max_{y_b = y} |f(b)|` (YM3 L26206, L26219–26222,
the weight `w = 1`), an empty maximum zero: the sup norm `supNorm` of the response data with the
spacings `ξ_y³`. -/
noncomputable def sharpNorm (f : β → tracelessSubmodule n) : ℝ :=
  ({ M with topSpacing := fun y ↦ M.topSpacing y ^ 3 } : ResponseMaps n β ρ τ).supNorm f

omit [Finite β] in
theorem sharpNorm_nonneg (hξ : ∀ y, 0 ≤ M.topSpacing y) (f : β → tracelessSubmodule n) :
    0 ≤ M.sharpNorm f :=
  ResponseMaps.supNorm_nonneg _ (fun y ↦ pow_nonneg (hξ y) 3) f

theorem sharpNorm_add_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (f g : β → tracelessSubmodule n) : M.sharpNorm (f + g) ≤ M.sharpNorm f + M.sharpNorm g :=
  ResponseMaps.supNorm_add_le _ (fun y ↦ pow_nonneg (hξ y) 3) f g

omit [Finite β] in
@[simp]
theorem sharpNorm_neg (f : β → tracelessSubmodule n) : M.sharpNorm (-f) = M.sharpNorm f :=
  ResponseMaps.supNorm_neg _ f

omit [Finite β] in
@[simp]
theorem sharpNorm_zero : M.sharpNorm 0 = 0 :=
  ResponseMaps.supNorm_zero _

theorem sharpNorm_sub_le [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (f g : β → tracelessSubmodule n) : M.sharpNorm (f - g) ≤ M.sharpNorm f + M.sharpNorm g :=
  ResponseMaps.supNorm_sub_le _ (fun y ↦ pow_nonneg (hξ y) 3) f g

omit [Finite β] in
theorem sharpNorm_smul (c : ℂ) (f : β → tracelessSubmodule n) :
    M.sharpNorm (c • f) = ‖c‖ * M.sharpNorm f :=
  ResponseMaps.supNorm_smul _ c f

theorem mul_norm_le_sharpNorm [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (f : β → tracelessSubmodule n) (x : β) :
    M.topSpacing (M.bondTop x) ^ 3 * ‖f x‖ ≤ M.sharpNorm f :=
  ResponseMaps.mul_norm_le_supNorm
    ({ M with topSpacing := fun y ↦ M.topSpacing y ^ 3 } : ResponseMaps n β ρ τ)
    (fun y ↦ pow_nonneg (hξ y) 3) f x

omit [Finite β] in
theorem sharpNorm_le_of_forall {K : ℝ} (hK : 0 ≤ K) {f : β → tracelessSubmodule n}
    (h : ∀ x, M.topSpacing (M.bondTop x) ^ 3 * ‖f x‖ ≤ K) : M.sharpNorm f ≤ K :=
  ResponseMaps.supNorm_le_of_forall _ hK h

omit [Finite β] in
/-- The sharp norm is the native function norm with the cubic spacing weights. -/
theorem sharpNorm_eq_norm_weightMul [Fintype β] [Finite τ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    (f : β → tracelessSubmodule n) :
    M.sharpNorm f = ‖weightMul n (fun x ↦ ((M.topSpacing (M.bondTop x) ^ 3 : ℝ) : ℂ)) f‖ :=
  ResponseMaps.supNorm_eq_norm_weightMul
    ({ M with topSpacing := fun y ↦ M.topSpacing y ^ 3 } : ResponseMaps n β ρ τ)
    (fun y ↦ pow_nonneg (hξ y) 3) f

end ResponseMaps

end SharpNorm

section Derivative

open scoped Matrix.Norms.L2Operator

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Fintype β] [Fintype ρ] [Finite τ]

namespace ResponseMaps

variable (M : ResponseMaps n β ρ τ)

omit [Fintype β] in
/-- **`𝖢'_0 = 0`** (YM3 (ii), L26250: "`𝖢(0) = 𝖢'_0 = 0`") from the quadratic bound at `w = 1`:
near `0`, `‖𝖢(A)‖ ≤ C₂ sup|A|² ≤ C₂ (sup_y ξ_y)² ‖A‖²`. -/
theorem hasFDerivAt_meanRemainder_zero [Finite β] (hξ : ∀ y, 0 ≤ M.topSpacing y) {C₂ c₄ : ℝ}
    (hc₄ : 0 < c₄)
    (hCbd : ∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2) :
    HasFDerivAt M.meanRemainder
      (0 : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n) 0 := by
  have := Fintype.ofFinite β
  have h0 : M.meanRemainder 0 = 0 := by
    have h := hCbd 0 (by rw [supNorm_zero]; exact hc₄)
    rw [supNorm_zero] at h
    exact norm_le_zero_iff.1 (h.trans_eq (by ring))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h0, sub_zero, _root_.zero_apply]
  have hev : ∀ᶠ A in 𝓝 (0 : β → tracelessSubmodule n), M.supNorm A < c₄ :=
    (M.isOpen_supNorm_lt hξ c₄).mem_nhds (show M.supNorm 0 < c₄ by rw [supNorm_zero]; exact hc₄)
  have hO : M.meanRemainder =O[𝓝 0] fun A ↦ ‖A‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (|C₂| * (⨆ y, M.topSpacing y) ^ 2) ?_
    filter_upwards [hev] with A hA
    rw [norm_pow, norm_norm]
    calc ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2 := hCbd A hA
      _ ≤ |C₂| * M.supNorm A ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C₂| * ((⨆ y, M.topSpacing y) * ‖A‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.supNorm_nonneg hξ A)
            (M.supNorm_le_mul_norm hξ A) 2) (abs_nonneg _)
      _ = |C₂| * (⨆ y, M.topSpacing y) ^ 2 * ‖A‖ ^ 2 := by ring
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

omit [Fintype β] [Fintype ρ] in
/-- `𝖢'` is differentiable at `0` (`𝖢` is holomorphic on `sup|A| < c₄`, hence analytic). -/
theorem differentiableAt_fderiv_meanRemainder [Finite β] [Finite ρ] (hξ : ∀ y, 0 ≤ M.topSpacing y)
    {c₄ : ℝ} (hc₄ : 0 < c₄) (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄}) :
    DifferentiableAt ℂ (fderiv ℂ M.meanRemainder) 0 := by
  have := Fintype.ofFinite β
  have := Fintype.ofFinite ρ
  have hCa := hCd.analyticOnNhd_of_finiteDimensional (M.isOpen_supNorm_lt hξ c₄)
  exact (hCa.fderiv 0 (show M.supNorm 0 < c₄ by rw [supNorm_zero]; exact hc₄)).differentiableAt

omit [Finite τ] [Fintype β] [Fintype ρ] in
/-- **`𝖢''[A'] = 𝖢''_0 A'`** (L26368): `𝖢''[A']` is the second derivative of `𝖢` at `0` in the
direction `A'`, in particular linear in `A'`. -/
theorem meanRemainderSecond_eq (h : DifferentiableAt ℂ (fderiv ℂ M.meanRemainder) 0)
    (A : β → tracelessSubmodule n) :
    M.meanRemainderSecond A = fderiv ℂ (fderiv ℂ M.meanRemainder) 0 A := by
  have hd := h.hasFDerivAt.hasDerivAt_comp_smul A
  change (fderiv ℂ (fun t : ℂ ↦ fderiv ℂ M.meanRemainder (t • A)) 0) 1 = _
  rw [hd.hasFDerivAt.fderiv]
  simp

/- The hypotheses: the spacings are nonnegative and the pairing weights nowhere zero; (ii) with
(eq:response-average-transpose) of YM3 L26250–26268 and (I-86-50) of L26291–26303 at the weight
`w = 1`, with `sup|X| = ‖X‖` on the rows. -/
variable (hξ : ∀ y, 0 ≤ M.topSpacing y) (hβw : ∀ x, M.bondWeight x ≠ 0)
  (hρw : ∀ c, M.rowWeight c ≠ 0)
  {H : (ρ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n} {b C₂ C₃ c₄ : ℝ} (hb : 1 ≤ b)
  (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hc₄ : 0 < c₄)
  (hCbd : ∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2)
  (hClip : ∀ r ≤ c₄ / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r → M.supNorm A₂ ≤ r →
    ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤ 4 * C₂ * r * M.supNorm (A₁ - A₂))
  (hH : ∀ X, M.responseNorm (H X) ≤ b * ‖X‖)
  (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄})
  (hCT : ∀ A₁ A₂, M.supNorm A₁ ≤ c₄ / 2 → M.supNorm A₂ ≤ c₄ / 2 → ∀ X,
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
        (fderiv ℂ M.meanRemainder A₁).toLinearMap X -
      pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder A₂).toLinearMap X) ≤
      C₃ * M.supNorm (A₁ - A₂) * ‖X‖)
  (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight H f‖ ≤ 8 * b * M.sharpNorm f)

include hξ hc₄ hCbd hCT in
/-- **`sup|𝖢'_Tᵀ X|^♯ ≤ C₃ sup|T| sup|X|`** for `sup|T| ≤ c₄/2` (YM3
(eq:response-average-transpose), first line, at `w = 1`; from its second line and `𝖢'_0 = 0`). -/
theorem sharpNorm_fderiv_meanRemainder_transpose_le {T : β → tracelessSubmodule n}
    (hT : M.supNorm T ≤ c₄ / 2) (X : ρ → tracelessSubmodule n) :
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
      (fderiv ℂ M.meanRemainder T).toLinearMap X) ≤ C₃ * M.supNorm T * ‖X‖ := by
  have h0 := (M.hasFDerivAt_meanRemainder_zero hξ hc₄ hCbd).fderiv
  have h := hCT T 0 hT (by rw [supNorm_zero]; linarith) X
  rwa [h0, ContinuousLinearMap.toLinearMap_zero, pairingTranspose_zero, LinearMap.zero_apply,
    sub_zero, sub_zero] at h

include hξ hβw hC₃ hc₄ hCbd hCd hCT in
/-- Differentiating the transpose estimate at zero gives the bound used in the current
cancellation (YM3 L26555–26560, `w = 1`): `sup|𝖢''[A]ᵀ X|^♯ ≤ C₃ sup|A| sup|X|`. -/
theorem sharpNorm_meanRemainderSecond_transpose_le (A : β → tracelessSubmodule n)
    (X : ρ → tracelessSubmodule n) :
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
      (M.meanRemainderSecond A).toLinearMap X) ≤ C₃ * M.supNorm A * ‖X‖ := by
  have hC' := M.differentiableAt_fderiv_meanRemainder hξ hc₄ hCd
  have h0 := (M.hasFDerivAt_meanRemainder_zero hξ hc₄ hCbd).fderiv
  obtain ⟨L, hL⟩ := exists_clm_pairingTranspose_apply hβw M.rowWeight X
  have hK : 0 ≤ C₃ * M.supNorm A * ‖X‖ :=
    mul_nonneg (mul_nonneg hC₃ (M.supNorm_nonneg hξ A)) (norm_nonneg X)
  refine M.sharpNorm_le_of_forall hK fun b ↦ ?_
  let e := (((M.topSpacing (M.bondTop b) ^ 3 : ℝ) : ℂ) •
    ContinuousLinearMap.proj b).comp L
  have he (T : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n) :
      e T = ((M.topSpacing (M.bondTop b) ^ 3 : ℝ) : ℂ) •
        pairingTranspose M.bondWeight M.rowWeight T.toLinearMap X b := by
    simp only [e, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hL]
  have hen (T : (β → tracelessSubmodule n) →L[ℂ] ρ → tracelessSubmodule n) :
      ‖e T‖ = M.topSpacing (M.bondTop b) ^ 3 *
        ‖pairingTranspose M.bondWeight M.rowWeight T.toLinearMap X b‖ := by
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hξ _) 3)]
  have hd : HasDerivAt (fun t : ℂ ↦ e (fderiv ℂ M.meanRemainder (t • A)))
      (e (M.meanRemainderSecond A)) 0 := by
    rw [M.meanRemainderSecond_eq hC']
    have hl := hC'.hasFDerivAt.hasDerivAt_comp_smul A
    have hp := e.comp_hasFDerivAt_tvs hl.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hp.hasDerivAt
  rw [← hen]
  refine hd.le_of_lip' hK ?_
  have ht : ContinuousAt (fun t : ℂ ↦ M.supNorm (t • A)) 0 :=
    (M.continuous_supNorm hξ).continuousAt.comp (continuousAt_id.smul continuousAt_const)
  have hev : ∀ᶠ t : ℂ in 𝓝 0, M.supNorm (t • A) < c₄ / 2 :=
    ht.eventually (gt_mem_nhds (by simp only [zero_smul, supNorm_zero]; linarith))
  filter_upwards [hev] with t ht
  have hz : e (fderiv ℂ M.meanRemainder ((0 : ℂ) • A)) = 0 := by
    rw [zero_smul, h0, ContinuousLinearMap.map_zero]
  rw [hz, sub_zero, sub_zero, hen]
  calc M.topSpacing (M.bondTop b) ^ 3 *
        ‖pairingTranspose M.bondWeight M.rowWeight
          (fderiv ℂ M.meanRemainder (t • A)).toLinearMap X b‖
      ≤ M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
          (fderiv ℂ M.meanRemainder (t • A)).toLinearMap X) :=
        M.mul_norm_le_sharpNorm hξ _ b
    _ ≤ C₃ * M.supNorm (t • A) * ‖X‖ :=
        M.sharpNorm_fderiv_meanRemainder_transpose_le hξ hc₄ hCbd hCT ht.le X
    _ = (C₃ * M.supNorm A * ‖X‖) * ‖t‖ := by rw [supNorm_smul]; ring

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH in
/-- `sup|𝓛(A')| ≤ 2 sup|A'|` (eq:response-first-differences at `A₂' = 0`, `𝓛(0) = 0`). -/
theorem supNorm_responseMap_le [Finite β] {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) {ε' : ℝ} (hε' : ε' ≤ ε) {A : β → tracelessSubmodule n}
    (hA : M.supNorm A ≤ ε') : M.supNorm (M.responseMap H (ε / b) A) ≤ 2 * ε' := by
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A).trans hA
  have h := (M.responseMap_sub_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' hA
    (A₂ := 0) (by rw [supNorm_zero]; exact hε'0)).2.1
  have h0 : M.responseMap H (ε / b) 0 = 0 := by
    rw [responseMap, M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC,
      map_zero, sub_zero]
  rw [h0, sub_zero, sub_zero] at h
  linarith

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH hCd in
/-- The linear coefficient of `𝔇 = 𝖣'` is `𝖢''₀` (YM3
eq:response-linear-cancellation, L26513–26518). This differentiates the constraint identity
twice, using `𝖢'₀ = 𝖣'₀ = 0` and `𝓛'₀ = I`. -/
theorem hasFDerivAt_constraintDeriv_zero [Finite β] {ε : ℝ} (hε : 0 < ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) :
    HasFDerivAt (M.constraintDeriv H (ε / b))
      (fderiv ℂ (fderiv ℂ M.meanRemainder) 0) 0 := by
  have := Fintype.ofFinite β
  have hZ : M.supNorm (0 : β → tracelessSubmodule n) < ε := by simpa using hε
  have hP := M.isOpen_supNorm_lt hξ ε
  have hD := M.analyticOnNhd_constraintCorrection hξ hb hC₂ hc₄ hCbd hClip hH hCd
    hε.le hεc hεC
  have hD0 := M.constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH hε.le hεc hεC
  have hdD := M.hasFDerivAt_constraintCorrection_zero hξ hb hC₂ hc₄ hCbd hClip hH
    hε hεc hεC
  have hC0 := (M.hasFDerivAt_meanRemainder_zero hξ hc₄ hCbd).fderiv
  have hT0 : M.responseMap H (ε / b) 0 = 0 := by
    rw [responseMap, hD0, map_zero, sub_zero]
  have hTa : AnalyticAt ℂ (M.responseMap H (ε / b)) 0 :=
    analyticAt_id.sub ((LinearMap.toContinuousLinearMap H).analyticAt _ |>.comp (hD 0 hZ))
  have hdT : HasFDerivAt (M.responseMap H (ε / b)) (ContinuousLinearMap.id ℂ _) 0 := by
    change HasFDerivAt (fun A ↦ A - H (M.constraintCorrection H (ε / b) A)) _ 0
    have hp := (LinearMap.toContinuousLinearMap H).comp_hasFDerivAt hdD
    simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.comp_zero, sub_zero, responseMap, Pi.sub_apply, id_eq] using
        (hasFDerivAt_id (0 : β →
        tracelessSubmodule n)).fun_sub hp
  have hCa : AnalyticAt ℂ M.meanRemainder (M.responseMap H (ε / b) 0) := by
    rw [hT0]
    exact (hCd.analyticOnNhd_of_finiteDimensional (M.isOpen_supNorm_lt hξ c₄)) 0
      (by simpa using hc₄)
  have hev : M.constraintCorrection H (ε / b) =ᶠ[𝓝 0]
      (M.meanRemainder ∘ M.responseMap H (ε / b)) := by
    filter_upwards [hP.mem_nhds hZ] with A hA
    exact (M.isConstraintCorrection_constraintCorrection
      (M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂ hc₄ hCbd hClip hH
        hε.le hεc hεC hA.le)).2
  have heq : fderiv ℂ (M.constraintDeriv H (ε / b)) 0 =
      fderiv ℂ (fderiv ℂ M.meanRemainder) 0 := by
    apply ContinuousLinearMap.ext
    intro A
    apply ContinuousLinearMap.ext
    intro δ
    change fderiv ℂ (fderiv ℂ (M.constraintCorrection H (ε / b))) 0 A δ = _
    rw [(hev.fderiv (𝕜 := ℂ)).fderiv_eq]
    have key := fderiv_fderiv_comp_apply hCa hTa A δ
    simpa only [hT0, hdT.fderiv, ContinuousLinearMap.id_apply, hC0,
      _root_.zero_apply, add_zero] using key
  rw [← heq]
  exact (hD.fderiv 0 hZ).differentiableAt.hasFDerivAt

omit [Fintype β] in
include hξ hb hC₂ hc₄ hCbd hClip hH hCd in
/-- The directional form of the linear cancellation (YM3 L26513–26518), before transposition. -/
theorem hasDerivAt_constraintDeriv_smul_zero [Finite β] {ε : ℝ} (hε : 0 < ε)
    (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) (A : β → tracelessSubmodule n) :
    HasDerivAt (fun t : ℂ ↦ M.constraintDeriv H (ε / b) (t • A))
      (M.meanRemainderSecond A) 0 := by
  have := Fintype.ofFinite β
  rw [M.meanRemainderSecond_eq (M.differentiableAt_fderiv_meanRemainder hξ hc₄ hCd)]
  exact (M.hasFDerivAt_constraintDeriv_zero hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc
    hεC).hasDerivAt_comp_smul A

include hξ hβw hρw hb hC₂ hc₄ hCbd hClip hH hCd in
/-- **`𝔇(A')ᵀ φ = M_T ψ` with `ψ + 𝖧ᵀ M_T ψ = φ`** on the open ball `sup|A'| < ε` (YM3 (I-86-59),
`ψ = Ψ_T φ`; `M_T = 𝖢'_Tᵀ`, `T = 𝓛(A')`). -/
theorem exists_constraintDeriv_transpose {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' < ε)
    (φ : ρ → tracelessSubmodule n) :
    ∃ ψ, ψ + pairingTranspose M.rowWeight M.bondWeight H (pairingTranspose M.bondWeight
        M.rowWeight (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap ψ) = φ ∧
      pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H (ε / b) A').toLinearMap φ =
        pairingTranspose M.bondWeight M.rowWeight
          (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap ψ := by
  obtain ⟨hU, hD⟩ := M.pairingTranspose_constraintDeriv hξ hb hC₂ hc₄ hCbd hClip hH hβw hρw hCd
    hε hεc hεC hA'
  set m := pairingTranspose M.bondWeight M.rowWeight
    (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap
  set P := 1 + pairingTranspose M.rowWeight M.bondWeight H ∘ₗ m with hP
  refine ⟨Ring.inverse P φ, ?_, ?_⟩
  · have h := LinearMap.congr_fun (Ring.mul_inverse_cancel P hU) φ
    rw [Module.End.mul_apply, Module.End.one_apply] at h
    conv_rhs => rw [← h]
    rw [hP, LinearMap.add_apply, Module.End.one_apply, LinearMap.comp_apply]
  · rw [hD, LinearMap.comp_apply]

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT in
/-- **The derivative bound at one point** (YM3 eq:response-derivative-bounds, first line, `w = 1`;
proof L26500 "`𝔇ᵢᵀ = Mᵢ Ψᵢ`"): for `sup|A'| < ε`, `sup|A'| ≤ ε' ≤ ε` and `32 C₃ 𝖻̂ ε ≤ 1`, the
representative `ψ = Ψ_T φ` has `sup|ψ| ≤ 2 sup|φ|` and `sup|𝔇(A')ᵀ φ|^♯ ≤ 4 C₃ ε' sup|φ|`. -/
theorem exists_constraintDeriv_transpose_le {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) (hε3 : 32 * C₃ * b * ε ≤ 1) {ε' : ℝ} (hε' : ε' ≤ ε)
    {A' : β → tracelessSubmodule n} (hA' : M.supNorm A' < ε) (hA'ε' : M.supNorm A' ≤ ε')
    (φ : ρ → tracelessSubmodule n) :
    ∃ ψ, ψ + pairingTranspose M.rowWeight M.bondWeight H (pairingTranspose M.bondWeight
        M.rowWeight (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap ψ) = φ ∧
      pairingTranspose M.bondWeight M.rowWeight (M.constraintDeriv H (ε / b) A').toLinearMap φ =
        pairingTranspose M.bondWeight M.rowWeight
          (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap ψ ∧
      ‖ψ‖ ≤ 2 * ‖φ‖ ∧
      M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A').toLinearMap φ) ≤ 4 * C₃ * ε' * ‖φ‖ := by
  obtain ⟨ψ, hψ, hDψ⟩ := M.exists_constraintDeriv_transpose hξ hβw hρw hb hC₂ hc₄ hCbd hClip hH
    hCd hε hεc hεC hA' φ
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A').trans hA'ε'
  have hT := M.supNorm_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' hA'ε'
  set m := pairingTranspose M.bondWeight M.rowWeight
    (fderiv ℂ M.meanRemainder (M.responseMap H (ε / b) A')).toLinearMap
  have hm : M.sharpNorm (m ψ) ≤ C₃ * (2 * ε') * ‖ψ‖ :=
    (M.sharpNorm_fderiv_meanRemainder_transpose_le hξ hc₄ hCbd hCT (by linarith) ψ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC₃) (norm_nonneg ψ))
  have hψφ : ‖ψ‖ ≤ ‖φ‖ + 8 * b * M.sharpNorm (m ψ) := by
    have e : ψ = φ - pairingTranspose M.rowWeight M.bondWeight H (m ψ) :=
      eq_sub_of_add_eq hψ
    calc ‖ψ‖ = ‖φ - pairingTranspose M.rowWeight M.bondWeight H (m ψ)‖ := by rw [← e]
      _ ≤ ‖φ‖ + ‖pairingTranspose M.rowWeight M.bondWeight H (m ψ)‖ := norm_sub_le _ _
      _ ≤ ‖φ‖ + 8 * b * M.sharpNorm (m ψ) := add_le_add_right (hHT _) _
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hsmall : 32 * C₃ * b * ε' ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hε' (by positivity)) hε3
  have hs0 := M.sharpNorm_nonneg hξ (m ψ)
  have hkey : M.sharpNorm (m ψ) ≤ 4 * C₃ * ε' * ‖φ‖ := by
    have h1 : M.sharpNorm (m ψ) ≤ 2 * C₃ * ε' * ‖φ‖ + 16 * (C₃ * b * ε') * M.sharpNorm (m ψ) :=
      hm.trans ((mul_le_mul_of_nonneg_left hψφ (by positivity)).trans_eq (by ring))
    have h2 : 16 * (C₃ * b * ε') * M.sharpNorm (m ψ) ≤ 1 / 2 * M.sharpNorm (m ψ) :=
      mul_le_mul_of_nonneg_right (by linarith) hs0
    linarith
  refine ⟨ψ, hψ, hDψ, ?_, hDψ ▸ hkey⟩
  have h3 : 8 * b * M.sharpNorm (m ψ) ≤ ‖φ‖ := by
    calc 8 * b * M.sharpNorm (m ψ) ≤ 8 * b * (4 * C₃ * ε' * ‖φ‖) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = (32 * C₃ * b * ε') * ‖φ‖ := by ring
      _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg φ)
      _ = ‖φ‖ := one_mul _
  linarith

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT in
/-- **eq:response-derivative-bounds at `w = 1`** (YM3 L26489–26512, the printed constants with
`𝖾 = 1`, `𝖾 ≥ 1`): for `sup|A_i'| < ε`, `sup|A_i'| ≤ ε' ≤ ε`, `32 C₃ 𝖻̂ ε ≤ 1`,
`sup|𝔇ᵢᵀ φ|^♯ ≤ 4 C₃ ε' sup|φ|` and `sup|(𝔇₁ᵀ - 𝔇₂ᵀ) φ|^♯ ≤ 8 C₃ sup|A₁' - A₂'| sup|φ|`. -/
theorem constraintDeriv_transpose_bounds {ε : ℝ} (hε : 0 ≤ ε) (hεc : 8 * ε ≤ c₄)
    (hεC : 32 * C₂ * b * ε ≤ 1) (hε3 : 32 * C₃ * b * ε ≤ 1) {ε' : ℝ} (hε' : ε' ≤ ε)
    {A₁ A₂ : β → tracelessSubmodule n} (hA₁ : M.supNorm A₁ < ε) (hA₂ : M.supNorm A₂ < ε)
    (h₁ : M.supNorm A₁ ≤ ε') (h₂ : M.supNorm A₂ ≤ ε') (φ : ρ → tracelessSubmodule n) :
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A₁).toLinearMap φ) ≤ 4 * C₃ * ε' * ‖φ‖ ∧
      M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
          (M.constraintDeriv H (ε / b) A₁).toLinearMap φ -
        pairingTranspose M.bondWeight M.rowWeight
          (M.constraintDeriv H (ε / b) A₂).toLinearMap φ) ≤
        8 * C₃ * M.supNorm (A₁ - A₂) * ‖φ‖ := by
  obtain ⟨ψ₁, e₁, hD₁, hψ₁, hk₁⟩ := M.exists_constraintDeriv_transpose_le hξ hβw hρw hb hC₂ hC₃
    hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 hε' hA₁ h₁ φ
  obtain ⟨ψ₂, e₂, hD₂, -, -⟩ := M.exists_constraintDeriv_transpose_le hξ hβw hρw hb hC₂ hC₃
    hc₄ hCbd hClip hH hCd hCT hHT hε hεc hεC hε3 hε' hA₂ h₂ φ
  refine ⟨hk₁, ?_⟩
  rw [hD₁, hD₂]
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A₁).trans h₁
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  set T₁ := M.responseMap H (ε / b) A₁
  set T₂ := M.responseMap H (ε / b) A₂
  set m₁ := pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder T₁).toLinearMap
  set m₂ := pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder T₂).toLinearMap
  set Ht := pairingTranspose M.rowWeight M.bondWeight H
  set Δ := m₁ ψ₁ - m₂ ψ₂
  have hψ : ψ₁ - ψ₂ = -Ht Δ := by
    calc ψ₁ - ψ₂ = (ψ₁ + Ht (m₁ ψ₁)) - (ψ₂ + Ht (m₂ ψ₂)) - (Ht (m₁ ψ₁) - Ht (m₂ ψ₂)) := by abel
      _ = -Ht Δ := by rw [e₁, e₂, sub_self, zero_sub, ← map_sub]
  have hΔ : Δ = (m₁ ψ₁ - m₂ ψ₁) - m₂ (Ht Δ) := by
    have h : m₂ ψ₁ - m₂ ψ₂ = -m₂ (Ht Δ) := by rw [← map_sub, hψ, map_neg]
    calc Δ = m₁ ψ₁ - m₂ ψ₂ := rfl
      _ = (m₁ ψ₁ - m₂ ψ₁) + (m₂ ψ₁ - m₂ ψ₂) := by abel
      _ = (m₁ ψ₁ - m₂ ψ₁) - m₂ (Ht Δ) := by rw [h]; abel
  have hT₁ := M.supNorm_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' h₁
  have hT₂ := M.supNorm_responseMap_le hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' h₂
  have hTd := (M.responseMap_sub_bounds hξ hb hC₂ hc₄ hCbd hClip hH hε hεc hεC hε' h₁ h₂).2.1
  have hδ := M.supNorm_nonneg hξ (A₁ - A₂)
  have hA : M.sharpNorm (m₁ ψ₁ - m₂ ψ₁) ≤ 4 * C₃ * M.supNorm (A₁ - A₂) * ‖φ‖ := by
    refine (hCT T₁ T₂ (by linarith) (by linarith) ψ₁).trans ?_
    calc C₃ * M.supNorm (T₁ - T₂) * ‖ψ₁‖ ≤ C₃ * (2 * M.supNorm (A₁ - A₂)) * (2 * ‖φ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTd hC₃) hψ₁ (norm_nonneg _) (by positivity)
      _ = 4 * C₃ * M.supNorm (A₁ - A₂) * ‖φ‖ := by ring
  have hB : M.sharpNorm (m₂ (Ht Δ)) ≤ 1 / 2 * M.sharpNorm Δ := by
    refine (M.sharpNorm_fderiv_meanRemainder_transpose_le hξ hc₄ hCbd hCT (by linarith)
      (Ht Δ)).trans ?_
    have hsmall : 32 * C₃ * b * ε' ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hε' (by positivity)) hε3
    calc C₃ * M.supNorm T₂ * ‖Ht Δ‖ ≤ C₃ * (2 * ε') * (8 * b * M.sharpNorm Δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT₂ hC₃) (hHT Δ) (norm_nonneg _)
            (by positivity)
      _ = (16 * C₃ * b * ε') * M.sharpNorm Δ := by ring
      _ ≤ 1 / 2 * M.sharpNorm Δ :=
          mul_le_mul_of_nonneg_right (by linarith) (M.sharpNorm_nonneg hξ Δ)
  have hsum : M.sharpNorm Δ ≤ M.sharpNorm (m₁ ψ₁ - m₂ ψ₁) + M.sharpNorm (m₂ (Ht Δ)) := by
    conv_lhs => rw [hΔ]
    exact M.sharpNorm_sub_le hξ _ _
  linarith

include hξ hb hC₂ hc₄ hCbd hClip hH hCd in
/-- The derivative `𝔇 = 𝖣'` is holomorphic on the constraint ball (YM3 L26524–26527). -/
theorem analyticOnNhd_constraintDeriv {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) :
    AnalyticOnNhd ℂ (M.constraintDeriv H (ε / b)) {A | M.supNorm A < ε} := by
  exact (M.analyticOnNhd_constraintCorrection hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc
    hεC).fderiv

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT in
/-- Before the Schwarz gain, `𝖭 = 𝔇ᵀ - 𝖢''ᵀ` has Lipschitz constant `9 C₃` in the sharp norm
(YM3 L26561–26564, `w = 1`). -/
theorem sharpNorm_constraintDerivRemainder_sub_le {ε : ℝ} (hε : 0 < ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) (hε3 : 32 * C₃ * b * ε ≤ 1)
    {A₁ A₂ : β → tracelessSubmodule n} (hA₁ : M.supNorm A₁ < ε) (hA₂ : M.supNorm A₂ < ε)
    (φ : ρ → tracelessSubmodule n) :
    M.sharpNorm ((pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A₁).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₁).toLinearMap φ) -
      (pairingTranspose M.bondWeight M.rowWeight
          (M.constraintDeriv H (ε / b) A₂).toLinearMap φ -
        pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₂).toLinearMap φ)) ≤
      9 * C₃ * M.supNorm (A₁ - A₂) * ‖φ‖ := by
  have hD := (M.constraintDeriv_transpose_bounds hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
    hCd hCT hHT hε.le hεc hεC hε3 le_rfl hA₁ hA₂ hA₁.le hA₂.le φ).2
  have hC' := M.differentiableAt_fderiv_meanRemainder hξ hc₄ hCd
  obtain ⟨L, hL⟩ := exists_clm_pairingTranspose_apply hβw M.rowWeight φ
  have he : pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₁).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₂).toLinearMap φ =
      pairingTranspose M.bondWeight M.rowWeight
        (M.meanRemainderSecond (A₁ - A₂)).toLinearMap φ := by
    rw [← hL, ← hL, ← hL]
    refine (L.map_sub (M.meanRemainderSecond A₁) (M.meanRemainderSecond A₂)).symm.trans
      (congrArg L ?_)
    simp only [M.meanRemainderSecond_eq hC']
    symm
    apply eq_sub_iff_add_eq.mpr
    exact ((fderiv ℂ (fderiv ℂ M.meanRemainder) 0).map_add (A₁ - A₂) A₂).symm.trans
      (congrArg _ (sub_add_cancel A₁ A₂))
  have hC := M.sharpNorm_meanRemainderSecond_transpose_le hξ hβw hC₃ hc₄ hCbd hCd hCT
    (A₁ - A₂) φ
  rw [sub_sub_sub_comm, he]
  exact (M.sharpNorm_sub_le hξ _ _).trans (by linarith)

include hξ hβw hb hC₂ hc₄ hCbd hClip hH hCd in
/-- The transposed derivative remainder `𝖭(A) φ` is holomorphic on the constraint ball
(ingredient for YM3 L26561–26577). -/
theorem analyticOnNhd_constraintDerivRemainder_transpose {ε : ℝ} (hε : 0 ≤ ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) (φ : ρ → tracelessSubmodule n) :
    AnalyticOnNhd ℂ (fun A ↦ pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A).toLinearMap φ)
      {A | M.supNorm A < ε} := by
  obtain ⟨L, hL⟩ := exists_clm_pairingTranspose_apply hβw M.rowWeight φ
  have hC' := M.differentiableAt_fderiv_meanRemainder hξ hc₄ hCd
  let lin := L.comp (fderiv ℂ (fderiv ℂ M.meanRemainder) 0)
  have he : (fun A ↦ L (M.constraintDeriv H (ε / b) A) - lin A) =
      (fun A ↦ pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A).toLinearMap φ) := by
    funext A
    simp only [lin, ContinuousLinearMap.comp_apply, M.meanRemainderSecond_eq hC', hL]
  rw [← he]
  have hDa := M.analyticOnNhd_constraintDeriv hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc hεC
  intro A hA
  exact ((L.analyticAt _).comp (hDa A hA)).sub (lin.analyticAt A)

include hξ hβw hb hC₂ hc₄ hCbd hClip hH hCd in
/-- The transposed derivative remainder has zero derivative at zero
(ingredient for YM3 eq:response-linear-cancellation, L26513–26518). -/
theorem hasFDerivAt_constraintDerivRemainder_transpose_zero {ε : ℝ}
    (hε : 0 < ε) (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1)
    (φ : ρ → tracelessSubmodule n) :
    HasFDerivAt (fun A ↦ pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A).toLinearMap φ)
      (0 : (β → tracelessSubmodule n) →L[ℂ] β → tracelessSubmodule n) 0 := by
  obtain ⟨L, hL⟩ := exists_clm_pairingTranspose_apply hβw M.rowWeight φ
  have hC' := M.differentiableAt_fderiv_meanRemainder hξ hc₄ hCd
  let lin := L.comp (fderiv ℂ (fderiv ℂ M.meanRemainder) 0)
  have hd := M.hasFDerivAt_constraintDeriv_zero hξ hb hC₂ hc₄ hCbd hClip hH hCd hε hεc hεC
  have hp := L.comp_hasFDerivAt_tvs hd
  have hl : HasFDerivAt lin lin (0 : β → tracelessSubmodule n) := lin.hasFDerivAt
  have hz := hp.fun_sub hl
  simpa only [Function.comp_def, lin, ContinuousLinearMap.comp_apply, hL,
    M.meanRemainderSecond_eq hC', sub_self] using hz

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT in
/-- The Schwarz amplitude gain for `𝖭 = 𝔇ᵀ - 𝖢''ᵀ` in the current term (YM3 L26561–26577,
`w = 1`): on amplitude `ε' < ε`, its Lipschitz constant gains the factor `ε' / ε`. -/
theorem sharpNorm_currentCancellation_sub_le {ε : ℝ} (hε : 0 < ε)
    (hεc : 8 * ε ≤ c₄) (hεC : 32 * C₂ * b * ε ≤ 1) (hε3 : 32 * C₃ * b * ε ≤ 1)
    {ε' : ℝ} (hε' : ε' < ε) {A₁ A₂ : β → tracelessSubmodule n}
    (h₁ : M.supNorm A₁ ≤ ε') (h₂ : M.supNorm A₂ ≤ ε') (φ : ρ → tracelessSubmodule n) :
    M.sharpNorm ((pairingTranspose M.bondWeight M.rowWeight
        (M.constraintDeriv H (ε / b) A₁).toLinearMap φ -
      pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₁).toLinearMap φ) -
      (pairingTranspose M.bondWeight M.rowWeight
          (M.constraintDeriv H (ε / b) A₂).toLinearMap φ -
        pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A₂).toLinearMap φ)) ≤
      9 * C₃ * (ε' / ε) * M.supNorm (A₁ - A₂) * ‖φ‖ := by
  let N := fun A ↦ pairingTranspose M.bondWeight M.rowWeight
      (M.constraintDeriv H (ε / b) A).toLinearMap φ -
    pairingTranspose M.bondWeight M.rowWeight (M.meanRemainderSecond A).toLinearMap φ
  change M.sharpNorm (N A₁ - N A₂) ≤ _
  have hN (A B : β → tracelessSubmodule n) (hA : M.supNorm A < ε)
      (hB : M.supNorm B < ε) :
      M.sharpNorm (N A - N B) ≤ 9 * C₃ * M.supNorm (A - B) * ‖φ‖ :=
    M.sharpNorm_constraintDerivRemainder_sub_le hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH
      hCd hCT hHT hε hεc hεC hε3 hA hB φ
  have hε'0 : 0 ≤ ε' := (M.supNorm_nonneg hξ A₁).trans h₁
  have hδ := M.supNorm_nonneg hξ (A₁ - A₂)
  rcases hε'0.eq_or_lt with hzero | hpos
  · have hd : M.supNorm (A₁ - A₂) = 0 := le_antisymm
      ((M.supNorm_sub_le hξ A₁ A₂).trans (by linarith)) hδ
    simpa only [hd, mul_zero, zero_mul] using hN A₁ A₂ (h₁.trans_lt hε') (h₂.trans_lt hε')
  have hNa := M.analyticOnNhd_constraintDerivRemainder_transpose hξ hβw hb hC₂ hc₄ hCbd hClip
    hH hCd hε.le hεc hεC φ
  have hNd := M.hasFDerivAt_constraintDerivRemainder_transpose_zero hξ hβw hb hC₂ hc₄ hCbd hClip
    hH hCd hε hεc hεC φ
  let e := LinearMap.toContinuousLinearMap
    (weightMul n fun z ↦ ((M.topSpacing (M.bondTop z) ^ 3 : ℝ) : ℂ))
  let F := e ∘ N
  have hn (A B : β → tracelessSubmodule n) : ‖F A - F B‖ = M.sharpNorm (N A - N B) := by
    change ‖e (N A) - e (N B)‖ = _
    rw [← e.map_sub]
    exact (M.sharpNorm_eq_norm_weightMul hξ _).symm
  have hFd : DifferentiableOn ℂ F {A | M.supNorm A < ε} := by
    intro A hA
    exact ((e.analyticAt _).comp (hNa A hA)).differentiableAt.differentiableWithinAt
  have hF0 : fderiv ℂ F 0 = 0 := by
    have hp := e.comp_hasFDerivAt hNd
    simpa only [ContinuousLinearMap.comp_zero] using hp.fderiv
  have hLip (A B : β → tracelessSubmodule n) (hA : M.supNorm A < ε)
      (hB : M.supNorm B < ε) : ‖F A - F B‖ ≤ (9 * C₃ * ‖φ‖) * M.supNorm (A - B) := by
    rw [hn]
    exact (hN A B hA hB).trans_eq (by ring)
  have hk : 0 ≤ 9 * C₃ * ‖φ‖ := by positivity
  have hs0 := Complex.norm_sub_le_mul_div_of_fderiv_eq_zero
    (E := β → tracelessSubmodule n) (F := β → tracelessSubmodule n)
    (f := F) (R := ε) (r := ε') (K := 9 * C₃ * ‖φ‖) (x := A₁) (y := A₂) M.supNorm
  -- Instantiate the amplitude before its hypotheses; one large application unfolds the data.
  have hshom := hs0 (fun t A ↦ M.supNorm_smul t A)
  have hs1 := hshom hpos hε' hk
  have hs2 := hs1 (M.isOpen_supNorm_lt hξ ε)
  have hs3 := hs2 hFd
  have hs4 := hs3 hF0
  have hs5 := hs4 hLip
  have hs := hs5 h₁ h₂
  rw [hn] at hs
  exact hs.trans_eq (by ring)

end ResponseMaps

end Derivative

end LatticeGauge.LargeField
