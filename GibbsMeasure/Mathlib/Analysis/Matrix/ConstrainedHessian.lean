/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGradient

/-!
# The Hessian kernel of the nonlinear part of the action after a linearising change

Continuation of `GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGradient`: the derivative of the
gradient `G = δV/δA′` (`Matrix.remainderGradient`) and its two-sided kernel bound, the bound `b_W`
of the research note RS6 §4.4 (4.17) for the functional of T. Bałaban, CMP 102 (1985), 277,
(80)–(90).

**Three-index kernels.** The second derivative of the linearising map `D` is a three-index kernel
`T : C → I × I`, `D″(A)[h, k](c) = ∑_{x,y} μ(x) μ(y) T(c; x, y) h(x) k(y)`: the derivative of the
kernel `D′(B)` of `D′` is `h ↦ (c, x) ↦ ∑_y μ(y) T(c; x, y) h(y)` (`Matrix.contractKernel`). In
the gradient `D′` occurs transposed, `D′ᵀ f`; its derivative contracts the output slot of `T`
against `f` (`Matrix.contractOut`, `Matrix.measuredApplyT_contractKernel`). A three-index kernel
is **bounded for contractions of its output** (`Matrix.IsContractBounded`) when both marked lines
of RS6 Lemma 3 with the output contracted are bounded; then the contraction against a field of
scaled norm `F` is two-sided bounded by `F b` (`Matrix.IsContractBounded.isKernelBounded`).

**The Hessian** (`Matrix.hasFDerivAt_remainderGradient`). With `D′(B)`, `D_r′(B)` of kernels
`D(B)`, `D_r(B)` whose derivatives at `A` have three-index kernels `T`, `T_r`, `D` with derivative
`D(A)` at `A`, and `g₀` with derivative of kernel `G₂` at `A` (for `g₀ = ∇V₀ ∘ P`,
`G₂ = V₀″(P) P′`), the gradient field `B ↦ G(B)` has at `A` the derivative of kernel
(`Matrix.remainderHessian`)

  `-T_r ⋆ Hᵀ J - E D′ - (T ⋆ Eᵀ A + D′ᵀ Eᵀ) + ½ (T ⋆ F D + D′ᵀ F D′ + T ⋆ Fᵀ D + D′ᵀ Fᵀ D′)`
  `+ G₂ - (T ⋆ Hᵀ g₀ + D′ᵀ Hᵀ G₂)`,

`T ⋆ f = contractOut μ_C T f`, products measured (`Matrix.measuredMul`).

**The bound** (`Matrix.isKernelBounded_remainderHessian`, RS6 (4.17)): with the two-sided bounds
`b_H, b_E, b_F, d₁` of `H, E, F, D′`, the contraction bounds `d₂, d_{r,2}` of `T, T_r`, the bound
`b_g` of `G₂`, and the scaled norms `J_*, a, d₀, v₀` of `J, A, D(A), g₀(A)`, the Hessian kernel
is two-sided bounded at rate `ρ` by

  `b_H J_* d_{r,2} + b_E d₁ + (b_E a d₂ + d₁ b_E) + ½ (2 (b_F d₀ d₂ + d₁ b_F d₁)) + b_g`
  `+ (b_H v₀ d₂ + d₁ b_H b_g)`.

Every summand carries a small factor when `a = ε`: `d_{r,2}` (the remainder `D_r` is of third
order), `d₁ = O(ε)` (RS6 (4.7)), `a`, `d₀ = O(ε²)`, `b_g = O(ε)` (`V₀` starts in degree three)
and `v₀ = O(ε²)`; so this is `B_W = O(ε)`. The constants `d₁, d₂, d_{r,2}, b_g` on the actual
objects are those of CMP 98 Proposition 4 ((149) and its Cauchy consequences, RS6 (4.0)–(4.8))
and of the plaquette functional `V₀`; they are inputs of this file, not proved here.
-/

@[expose] public section

open Finset Real
open scoped NNReal

namespace Matrix

variable {𝕜 I J K C P : Type*} [RCLike 𝕜] [PseudoMetricSpace P]

/-! ### Algebra of measured actions -/

section Algebra

variable [Fintype I] [Fintype J] [Fintype K] [Fintype C]

omit [Fintype J] [Fintype K] [Fintype C] in
theorem measuredApplyT_eq_measuredApply_transpose (μ : I → ℝ) (M : Matrix I J 𝕜)
    (g : I → 𝕜) : measuredApplyT μ M g = measuredApply μ Mᵀ g :=
  rfl

omit [Fintype J] [Fintype K] [Fintype C] in
@[simp]
theorem measuredApplyT_zero (μ : I → ℝ) (M : Matrix I J 𝕜) : measuredApplyT μ M 0 = 0 := by
  funext z
  simp [measuredApplyT]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem add_measuredApply (μ : J → ℝ) (M M' : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (M + M') q = measuredApply μ M q + measuredApply μ M' q := by
  funext x
  simp only [measuredApply, add_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem sub_measuredApply (μ : J → ℝ) (M M' : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (M - M') q = measuredApply μ M q - measuredApply μ M' q := by
  funext x
  simp only [measuredApply, sub_apply, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem neg_measuredApply (μ : J → ℝ) (M : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (-M) q = -measuredApply μ M q := by
  funext x
  simp only [measuredApply, neg_apply, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem smul_measuredApply (μ : J → ℝ) (a : 𝕜) (M : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (a • M) q = a • measuredApply μ M q := by
  funext x
  simp only [measuredApply, smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

omit [Fintype I] [Fintype C] in
/-- **Composition of measured actions** is the action of the measured product. -/
theorem measuredApply_measuredApply [DecidableEq J] (μJ : J → ℝ) (μK : K → ℝ)
    (S : Matrix I J 𝕜) (T : Matrix J K 𝕜) (q : K → 𝕜) :
    measuredApply μJ S (measuredApply μK T q) = measuredApply μK (measuredMul μJ S T) q := by
  funext x
  simp only [measuredApply, measuredMul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- **The contraction of the output slot** of a three-index kernel `T : C → J × K` against a
field `f` on `C`: `(x, y) ↦ ∑_c μ_C(c) T(c; x, y) f(c)`. -/
noncomputable def contractOut (μC : C → ℝ) (T : Matrix C (J × K) 𝕜) (f : C → 𝕜) :
    Matrix J K 𝕜 :=
  of fun x y ↦ ∑ c, (μC c : 𝕜) * (T c (x, y) * f c)

omit [Fintype I] [Fintype J] in
/-- **The transpose of a contracted three-index kernel**: the derivative `h ↦ T[·, h]` of a
kernel family, applied transposed to `f`, is the output contraction of `T` against `f`
applied to `h`. -/
theorem measuredApplyT_contractKernel (μC : C → ℝ) (μK : K → ℝ) (T : Matrix C (J × K) 𝕜)
    (h : K → 𝕜) (f : C → 𝕜) :
    measuredApplyT μC (contractKernel μK T h) f = measuredApply μK (contractOut μC T f) h := by
  funext x
  simp only [measuredApplyT, measuredApply, contractKernel, contractOut, of_apply,
    RCLike.real_smul_eq_coe_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

end Algebra

/-! ### Two-sided bounds of contractions -/

section Bounds

variable [Fintype I] [Fintype J] [Fintype K] [Fintype C]

/-- **A three-index kernel bounded for contractions of its output** (the two marked lines of
RS6 Lemma 3 when the output `c` is contracted against a field normalized by `W_f`): with the
output `x` normalized by `W_J`, `W_J⋆` and the input `y` by `W_K`, `W_K⋆`,
`sup_x ∑_{c,y} e^{ρ d(x,y)} |μ_C(c) W_f(c)⁻¹ W_J(x) μ_K(y) W_K(y)⁻¹| ‖T(c; x, y)‖ ≤ b` and
`sup_y ∑_{c,x} e^{ρ d(x,y)} |μ_C(c) W_f(c)⁻¹ μ_J(x) W_J⋆(x)⁻¹ W_K⋆(y)| ‖T(c; x, y)‖ ≤ b`. -/
def IsContractBounded (ρ : ℝ) (pJ : J → P) (pK : K → P) (μC : C → ℝ) (μJ : J → ℝ)
    (μK : K → ℝ) (Wf : C → ℝ) (WJ WJs : J → ℝ) (WK WKs : K → ℝ) (T : Matrix C (J × K) 𝕜)
    (b : ℝ≥0) : Prop :=
  (∀ x, ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
      (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) ≤ b) ∧
    ∀ y, ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
      (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) ≤ b

omit [Fintype I] [Fintype J] [Fintype K] in
theorem abs_mul_norm_sum_le_of_contract {μC : C → ℝ} {Wf : C → ℝ} (hWf : ∀ c, 0 < Wf c)
    (T : C → 𝕜) {f : C → 𝕜} {F : ℝ} (hf : ∀ c, Wf c * ‖f c‖ ≤ F) (s : ℝ) :
    |s| * ‖∑ c, (μC c : 𝕜) * (T c * f c)‖ ≤ F * ∑ c, |μC c / Wf c * s| * ‖T c‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc := hWf c
  have hfc : ‖f c‖ ≤ F / Wf c := by rw [le_div_iff₀ hc]; linarith [hf c]
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_mul, abs_div, abs_of_pos hc]
  calc |s| * (|μC c| * (‖T c‖ * ‖f c‖))
      ≤ |s| * (|μC c| * (‖T c‖ * (F / Wf c))) := by gcongr
    _ = F * (|μC c| / Wf c * |s| * ‖T c‖) := by field_simp

/-- **Contraction of the output slot** (RS6 Lemma 3): if `T` is bounded for contractions of its
output by `b` and `W_f(c) ‖f(c)‖ ≤ F`, then `contractOut μ_C T f` is two-sided bounded by
`F b`. -/
theorem IsContractBounded.isKernelBounded {ρ : ℝ} {pJ : J → P} {pK : K → P} {μC : C → ℝ}
    {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ}
    {T : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b) (hWf : ∀ c, 0 < Wf c)
    {f : C → 𝕜} {F : ℝ≥0} (hf : ∀ c, Wf c * ‖f c‖ ≤ F) :
    IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs (contractOut μC T f) (F * b) := by
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    have h1 := hT.1 x
    rw [← NNReal.coe_le_coe]
    push_cast
    calc ∑ y, exp (ρ * dist (pJ x) (pK y)) *
          ‖forwardKernel μK WJ WK (contractOut μC T f) x y‖
        ≤ ∑ y, exp (ρ * dist (pJ x) (pK y)) *
            (F * ∑ c, |μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          simp only [forwardKernel, contractOut, of_apply, norm_smul, Real.norm_eq_abs]
          exact abs_mul_norm_sum_le_of_contract hWf (fun c ↦ T c (x, y)) hf _
      _ = F * ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          ring
      _ ≤ F * b := mul_le_mul_of_nonneg_left h1 F.2
  · refine weightedColNorm_le_iff.2 fun y ↦ ?_
    have h1 := hT.2 y
    rw [← NNReal.coe_le_coe]
    push_cast
    calc ∑ x, exp (ρ * dist (pJ x) (pK y)) *
          ‖pairedKernel μJ WJs WKs (contractOut μC T f) x y‖
        ≤ ∑ x, exp (ρ * dist (pJ x) (pK y)) *
            (F * ∑ c, |μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          simp only [pairedKernel, contractOut, of_apply, norm_smul, Real.norm_eq_abs]
          exact abs_mul_norm_sum_le_of_contract hWf (fun c ↦ T c (x, y)) hf _
      _ = F * ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      _ ≤ F * b := mul_le_mul_of_nonneg_left h1 F.2

omit [Fintype I] [Fintype C] in
/-- Scalar multiples of two-sided bounded kernels. -/
theorem IsKernelBounded.smul {ρ : ℝ} {pJ : J → P} {pK : K → P} {μJ : J → ℝ} {μK : K → ℝ}
    {WJ WJs : J → ℝ} {WK WKs : K → ℝ} {T : Matrix J K 𝕜} {b : ℝ≥0}
    (h : IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs T b) (a : 𝕜) :
    IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs (a • T) (‖a‖₊ * b) := by
  have hf : ∀ x y, ‖forwardKernel μK WJ WK (a • T) x y‖₊ =
      ‖a‖₊ * ‖forwardKernel μK WJ WK T x y‖₊ := fun x y ↦ by
    simp only [forwardKernel, of_apply, smul_apply, smul_eq_mul, nnnorm_smul, nnnorm_mul]
    ring
  have hp : ∀ x y, ‖pairedKernel μJ WJs WKs (a • T) x y‖₊ =
      ‖a‖₊ * ‖pairedKernel μJ WJs WKs T x y‖₊ := fun x y ↦ by
    simp only [pairedKernel, of_apply, smul_apply, smul_eq_mul, nnnorm_smul, nnnorm_mul]
    ring
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    simp only [hf, mul_left_comm _ ‖a‖₊, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_weightedRowNorm x).trans h.1) (by positivity)
  · refine weightedColNorm_le_iff.2 fun y ↦ ?_
    simp only [hp, mul_left_comm _ ‖a‖₊, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_weightedColNorm y).trans h.2) (by positivity)

end Bounds

/-! ### The derivative of a transposed action of a matrix family -/

section Derivative

variable [Finite J] [Fintype C]

omit [PseudoMetricSpace P] in
/-- **The product rule for the transposed measured action** `B ↦ M(B)ᵀ f(B)`: its derivative is
`h ↦ M′(h)ᵀ f(A) + M(A)ᵀ f′(h)`. -/
theorem hasFDerivAt_measuredApplyT {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (μC : C → ℝ) {M : E → C → J → 𝕜} {M' : E →L[𝕜] (C → J → 𝕜)} {f : E → C → 𝕜}
    {f' : E →L[𝕜] (C → 𝕜)} {A : E} (hM : HasFDerivAt M M' A) (hf : HasFDerivAt f f' A) :
    ∃ L : E →L[𝕜] (J → 𝕜), HasFDerivAt (fun B ↦ measuredApplyT μC (of (M B)) (f B)) L A ∧
      ∀ h, L h = measuredApplyT μC (of (M' h)) (f A) + measuredApplyT μC (of (M A)) (f' h) := by
  have := Fintype.ofFinite J
  have hc : ∀ z : J, ∃ Lz : E →L[𝕜] 𝕜,
      HasFDerivAt (fun B ↦ measuredApplyT μC (of (M B)) (f B) z) Lz A ∧
        ∀ h, Lz h = ∑ c, (μC c : 𝕜) * (M A c z * f' h c + f A c * M' h c z) := by
    intro z
    have hMc : ∀ c, HasFDerivAt (fun B ↦ M B c z)
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : J ↦ 𝕜) z).comp
          ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : C ↦ J → 𝕜) c).comp M')) A := by
      intro c
      have h1 : HasFDerivAt (fun B ↦ M B c)
          ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : C ↦ J → 𝕜) c).comp M') A :=
        hasFDerivAt_pi'.1 hM c
      exact hasFDerivAt_pi'.1 h1 z
    have hfc : ∀ c, HasFDerivAt (fun B ↦ f B c)
        ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : C ↦ 𝕜) c).comp f') A :=
      fun c ↦ hasFDerivAt_pi'.1 hf c
    have hterm : ∀ c ∈ (Finset.univ : Finset C), HasFDerivAt
        (fun B ↦ (μC c : 𝕜) * (M B c z * f B c))
        ((μC c : 𝕜) • (M A c z • (ContinuousLinearMap.proj c).comp f' +
          f A c • (ContinuousLinearMap.proj z).comp ((ContinuousLinearMap.proj c).comp M'))) A :=
      fun c _ ↦ ((hMc c).mul (hfc c)).const_mul (μC c : 𝕜)
    have hs := HasFDerivAt.fun_sum hterm
    refine ⟨_, hs, fun h ↦ ?_⟩
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  choose L hL hLe using hc
  refine ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi'.2 fun z ↦ ?_, fun h ↦ ?_⟩
  · simpa using hL z
  · funext z
    rw [ContinuousLinearMap.pi_apply, hLe]
    simp only [Pi.add_apply, measuredApplyT, of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring

end Derivative

/-! ### The Hessian kernel -/

section Hessian

variable [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- **The Hessian kernel of the nonlinear part of the action** after the linearising change: the
kernel of the derivative of `G = δV/δA′` (see the module documentation). `Dk` is the kernel of
`D′(A)`, `T`, `Tr` the three-index kernels of `D″(A)`, `D_r″(A)`, `G₂` the kernel of the
derivative of `g₀`, `g = g₀(A)` and `Dv = D(A)`. -/
noncomputable def remainderHessian (μ : I → ℝ) (μC : C → ℝ) (Hk Ek : Matrix I C 𝕜)
    (Fk : Matrix C C 𝕜) (Dk : Matrix C I 𝕜) (T Tr : Matrix C (I × I) 𝕜) (J A g : I → 𝕜)
    (G₂ : Matrix I I 𝕜) (Dv : C → 𝕜) : Matrix I I 𝕜 :=
  -contractOut μC Tr (measuredApplyT μ Hk J) - measuredMul μC Ek Dk -
    (contractOut μC T (measuredApplyT μ Ek A) + measuredMul μC Dkᵀ Ekᵀ) +
    (1 / 2 : 𝕜) • ((contractOut μC T (measuredApply μC Fk Dv) +
        measuredMul μC Dkᵀ (measuredMul μC Fk Dk)) +
      (contractOut μC T (measuredApplyT μC Fk Dv) + measuredMul μC Dkᵀ (measuredMul μC Fkᵀ Dk))) +
    G₂ - (contractOut μC T (measuredApplyT μ Hk g) + measuredMul μC Dkᵀ (measuredMul μ Hkᵀ G₂))

/-- **The derivative of the gradient** (CMP 102 (85)–(90) differentiated): see the module
documentation. -/
theorem hasFDerivAt_remainderGradient (μ : I → ℝ) (μC : C → ℝ) (Hk Ek : Matrix I C 𝕜)
    (Fk : Matrix C C 𝕜) (J : I → 𝕜) {D : (I → 𝕜) → C → 𝕜} {Dk Drk : (I → 𝕜) → C → I → 𝕜}
    {g₀ : (I → 𝕜) → I → 𝕜} {A : I → 𝕜} {Dk' Drk' : (I → 𝕜) →L[𝕜] (C → I → 𝕜)}
    {T Tr : Matrix C (I × I) 𝕜} {G₂ : Matrix I I 𝕜}
    (hD : HasFDerivAt D (measuredApplyCLM μ (of (Dk A))) A) (hDk : HasFDerivAt Dk Dk' A)
    (hT : ∀ h, of (Dk' h) = contractKernel μ T h) (hDrk : HasFDerivAt Drk Drk' A)
    (hTr : ∀ h, of (Drk' h) = contractKernel μ Tr h)
    (hg₀ : HasFDerivAt g₀ (measuredApplyCLM μ G₂) A) :
    HasFDerivAt
      (fun B ↦ remainderGradient μ μC Hk Ek Fk (of (Dk B)) (of (Drk B)) J B (g₀ B) (D B))
      (measuredApplyCLM μ
        (remainderHessian μ μC Hk Ek Fk (of (Dk A)) T Tr J A (g₀ A) G₂ (D A))) A := by
  obtain ⟨L1, h1, e1⟩ := hasFDerivAt_measuredApplyT μC hDrk
    (hasFDerivAt_const (measuredApplyT μ Hk J) A)
  have h2 : HasFDerivAt (fun B ↦ measuredApply μC Ek (D B))
      ((measuredApplyCLM μC Ek).comp (measuredApplyCLM μ (of (Dk A)))) A :=
    (measuredApplyCLM μC Ek).hasFDerivAt.comp A hD
  obtain ⟨L3, h3, e3⟩ := hasFDerivAt_measuredApplyT μC hDk
    ((measuredApplyCLM μ Ekᵀ).hasFDerivAt (x := A))
  obtain ⟨L4, h4, e4⟩ := hasFDerivAt_measuredApplyT μC hDk
    ((measuredApplyCLM μC Fk).hasFDerivAt.comp A hD)
  obtain ⟨L5, h5, e5⟩ := hasFDerivAt_measuredApplyT μC hDk
    ((measuredApplyCLM μC Fkᵀ).hasFDerivAt.comp A hD)
  obtain ⟨L6, h6, e6⟩ := hasFDerivAt_measuredApplyT μC hDk
    ((measuredApplyCLM μ Hkᵀ).hasFDerivAt.comp A hg₀)
  have hall := ((((h1.neg.sub h2).sub h3).add ((h4.add h5).const_smul (1 / 2 : 𝕜))).add hg₀).sub h6
  refine hall.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, measuredApplyCLM_apply, Function.comp_apply, e1, e3, e4, e5,
    e6, _root_.zero_apply, measuredApplyT_zero, add_zero, hT, hTr, measuredApplyT_contractKernel]
  simp only [measuredApplyT_eq_measuredApply_transpose, measuredApply_measuredApply,
    remainderHessian, add_measuredApply, sub_measuredApply, neg_measuredApply, smul_measuredApply]

/-- **The two-sided bound of the Hessian kernel** (RS6 (4.17), assembled): see the module
documentation. -/
theorem isKernelBounded_remainderHessian {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P} {pC : C → P}
    {μ : I → ℝ} {μC : C → ℝ} {WX WY : I → ℝ} {WC WCs : C → ℝ} (hWX : ∀ x, 0 < WX x)
    (hWY : ∀ x, 0 < WY x) (hWC : ∀ c, 0 < WC c) (hWCs : ∀ c, 0 < WCs c)
    {Hk Ek : Matrix I C 𝕜} {Fk : Matrix C C 𝕜} {Dk : Matrix C I 𝕜} {T Tr : Matrix C (I × I) 𝕜}
    {G₂ : Matrix I I 𝕜} {bH bE bF d₁ d₂ dr bg : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC WX WY WC WCs Hk bH)
    (hE : IsKernelBounded ρ pI pC μ μC WY WX WC WCs Ek bE)
    (hF : IsKernelBounded ρ pC pC μC μC WCs WC WC WCs Fk bF)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs WX WY Dk d₁)
    (hT : IsContractBounded ρ pI pI μC μ μ WCs WY WX WX WY T d₂)
    (hTr : IsContractBounded ρ pI pI μC μ μ WCs WY WX WX WY Tr dr)
    (hG₂ : IsKernelBounded ρ pI pI μ μ WY WX WX WY G₂ bg) {J A g : I → 𝕜} {Dv : C → 𝕜}
    {Jb a d₀ v₀ : ℝ≥0} (hJ : ∀ x, WY x * ‖J x‖ ≤ Jb) (hA : ∀ x, WX x * ‖A x‖ ≤ a)
    (hDv : ∀ c, WC c * ‖Dv c‖ ≤ d₀) (hg : ∀ x, WY x * ‖g x‖ ≤ v₀) :
    IsKernelBounded ρ pI pI μ μ WY WX WX WY
      (remainderHessian μ μC Hk Ek Fk Dk T Tr J A g G₂ Dv)
      (bH * Jb * dr + bE * d₁ + (bE * a * d₂ + d₁ * bE) +
        2⁻¹ * ((bF * d₀ * d₂ + d₁ * (bF * d₁)) + (bF * d₀ * d₂ + d₁ * (bF * d₁))) + bg +
        (bH * v₀ * d₂ + d₁ * (bH * bg))) := by
  have hWCne : ∀ c, WC c ≠ 0 := fun c ↦ (hWC c).ne'
  have hWCsne : ∀ c, WCs c ≠ 0 := fun c ↦ (hWCs c).ne'
  -- the fields contracted with the three-index kernels, in the paired coarse norm
  have field (F : C → 𝕜) (b : ℝ) (h : ∀ c, |WCs c| * ‖F c‖ ≤ b) :
      ∀ c, WCs c * ‖F c‖ ≤ b := fun c ↦ by
    simpa [abs_of_pos (hWCs c)] using h c
  have fJ := field _ _ fun c ↦ (hH.mul_norm_measuredApplyT_le hρ hWY Jb.2 hJ c)
  have fA := field _ _ fun c ↦ (hE.mul_norm_measuredApplyT_le hρ hWX a.2 hA c)
  have fF := field _ _ fun c ↦ (hF.mul_norm_measuredApply_le hρ hWC d₀.2 hDv c)
  have fFt := field _ _ fun c ↦ (hF.mul_norm_measuredApplyT_le hρ hWC d₀.2 hDv c)
  have fg := field _ _ fun c ↦ (hH.mul_norm_measuredApplyT_le hρ hWY v₀.2 hg c)
  have hDt := hD.transpose
  have h1 := (hTr.isKernelBounded hWCs (F := bH * Jb) (by exact_mod_cast fJ)).neg
  have h2 := hE.mul hρ hWCne hWCsne hD
  have h3 := (hT.isKernelBounded hWCs (F := bE * a) (by exact_mod_cast fA)).add
    (hDt.mul hρ hWCsne hWCne hE.transpose)
  have h4 := (hT.isKernelBounded hWCs (F := bF * d₀) (by exact_mod_cast fF)).add
    (hDt.mul hρ hWCsne hWCne (hF.mul hρ hWCne hWCsne hD))
  have h5 := (hT.isKernelBounded hWCs (F := bF * d₀) (by exact_mod_cast fFt)).add
    (hDt.mul hρ hWCsne hWCne (hF.transpose.mul hρ hWCne hWCsne hD))
  have h6 := (hT.isKernelBounded hWCs (F := bH * v₀) (by exact_mod_cast fg)).add
    (hDt.mul hρ hWCsne hWCne (hH.transpose.mul hρ (fun x ↦ (hWY x).ne') (fun x ↦ (hWX x).ne')
      hG₂))
  have h12 : ‖(1 / 2 : 𝕜)‖₊ = 2⁻¹ := by
    ext
    simp
  have hall := (((((h1.sub h2).sub h3).add ((h4.add h5).smul (1 / 2 : 𝕜))).add hG₂).sub h6)
  rw [h12] at hall
  exact hall

end Hessian

end Matrix
