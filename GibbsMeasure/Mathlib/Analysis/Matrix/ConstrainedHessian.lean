/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGradient
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned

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
against `f` (`Matrix.contractOut`, `Matrix.measuredApplyT_contractKernel`). A bilinear map `Φ` of
fields has the three-index kernel `K(Φ)(c; x, y) = (μ(x) μ(y))⁻¹ Φ(δ_x)(δ_y)(c)`
(`Matrix.measuredKernelOf₂`); the kernel family of `D′` then has derivative kernel `K(D″ᵀ)`
(`Matrix.measuredKernelOf_apply_eq_contractKernel`), output and input compositions are measured
products (`Matrix.measuredMul_measuredKernelOf_measuredKernelOf₂`,
`Matrix.measuredKernelOf₂_bilinearComp`), and an identity `Ψ + S Ψ = Φ(P·, Q·)` of bilinear maps
is the kernel identity `(𝟙 + K(S)) ⋆ K(Ψ) = K(Φ) ⋆ (K(P) ⊗ K(Q))`
(`Matrix.measuredMul_one_add_measuredKernelOf₂_eq`; in general `Ψ + S Ψ = Ξ` gives
`(𝟙 + K(S)) ⋆ K(Ψ) = K(Ξ)`, `Matrix.measuredMul_one_add_measuredKernelOf₂_eq_of_apply`, and the
four-term shape of the third-order equation is
`Matrix.measuredMul_one_add_measuredKernelOf₂_eq_sub`).
A three-index kernel
is **bounded for contractions of its output** (`Matrix.IsContractBounded`) when both marked lines
of RS6 Lemma 3 with the output contracted are bounded; then the contraction against a field of
scaled norm `F` is two-sided bounded by `F b` (`Matrix.IsContractBounded.isKernelBounded`). The
entries of `T` may lie in any seminormed group (research note rs103 (6.3) in general fibres: the
bilinear maps pairing the contracted field with a kernel entry, in operator norm); a kernel with
entries in a normed `ℝ`-algebra dominated by `∑_c |μ_C(c)| ‖T(c; x, y)‖ φ(c)`, `W_f φ ≤ F`, is
two-sided bounded by `F b` (`Matrix.IsContractBounded.isKernelBounded_of_norm_le`). Composing the
contracted output with a kernel `S` whose paired line at `W_f` is at most `b_S` multiplies the bound
by `b_S` (`Matrix.IsContractBounded.measuredMul_left`); so a solution of `(𝟙 + K) ⋆ X = Y` with `K`
two-sided bounded by `q < 1` is bounded by `(1 - q)⁻¹` times the bound of `Y`
(`Matrix.IsContractBounded.of_measuredMul_one_add_eq`: the Neumann step of the reduction
`C″ → D₂`, `(1 + C′h) D″ = C″(P′·)(P′·)`, research note rs103 §9 (3)); composing both inputs
with kernels `P`, `Q`, `T(P·, Q·) = T ⋆ (P ⊗ Q)`, multiplies it by `b_P b_Q`
(`Matrix.IsContractBounded.measuredMul_kronecker`). Together: if
`(𝟙 + K) ⋆ X = T ⋆ (P ⊗ Q)`, then `X` is bounded for contractions by `(1 - q)⁻¹ b_P b b_Q`.
For `P = 1 - H D′`, `b_P = 1 + b_H d₁` (`Matrix.isKernelBounded_measuredKernelOf_one_sub_comp`;
the measured unit is bounded by one, `Matrix.isKernelBounded_measuredOne`). The mean value
inequality holds in the contraction norm: a family whose derivatives along `[0, 1]` are bounded
for contractions by `b` has `T(1) - T(0)` bounded by `b`
(`Matrix.IsContractBounded.sub_of_hasDerivAt`, via `Matrix.sum_mul_norm_sub_le_of_hasDerivAt`).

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

**At radius `r`** (`Matrix.isKernelBounded_remainderHessian_mul_add`, research note rs103
(6.4)–(6.7)): with `a = r`, `d₁ = B r`, `d₀ = A_D r²`, `d_{r,2} = D₃ r`, `b_g = P₀ r`,
`v₀ = N r²`, the bound is `r (C₀ + C₁ r)` with the constants of rs103 (6.7) (auxiliary toward
CMP 102b (189), NOT the source statement).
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
theorem measuredApplyT_zero (μ : I → ℝ) (M : Matrix I J 𝕜) :
    measuredApplyT μ M (0 : I → 𝕜) = 0 := by
  funext z
  simp [measuredApplyT]

omit [Fintype I] [Fintype K] [Fintype C] in
/-- The measured action is additive in the kernel, for entries in any semiring `R` acting on the
fibre `V` (scalar kernels: `R = V = 𝕜`; operator-valued kernels: `R = V →L[ℝ] V`). -/
theorem add_measuredApply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [DistribSMul ℝ V] (μ : J → ℝ) (M M' : Matrix I J R) (q : J → V) :
    measuredApply μ (M + M') q = measuredApply μ M q + measuredApply μ M' q := by
  funext x
  simp only [measuredApply, Matrix.add_apply, Pi.add_apply, add_smul, smul_add,
      Finset.sum_add_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem sub_measuredApply (μ : J → ℝ) (M M' : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (M - M') q = measuredApply μ M q - measuredApply μ M' q := by
  funext x
  simp only [measuredApply, Matrix.sub_apply, Pi.sub_apply, sub_smul, smul_sub,
      Finset.sum_sub_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem neg_measuredApply (μ : J → ℝ) (M : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (-M) q = -measuredApply μ M q := by
  funext x
  simp only [measuredApply, Matrix.neg_apply, Pi.neg_apply, neg_smul, smul_neg,
      Finset.sum_neg_distrib]

omit [Fintype I] [Fintype K] [Fintype C] in
theorem smul_measuredApply (μ : J → ℝ) (a : 𝕜) (M : Matrix I J 𝕜) (q : J → 𝕜) :
    measuredApply μ (a • M) q = a • measuredApply μ M q := by
  funext x
  simp only [measuredApply_apply_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

omit [Fintype I] [Fintype C] in
/-- **Composition of measured actions** is the action of the measured product. -/
theorem measuredApply_measuredApply [DecidableEq J] (μJ : J → ℝ) (μK : K → ℝ)
    (S : Matrix I J 𝕜) (T : Matrix J K 𝕜) (q : K → 𝕜) :
    measuredApply μJ S (measuredApply μK T q) = measuredApply μK (measuredMul μJ S T) q := by
  funext x
  simp only [measuredApply, measuredMul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
    Finset.mul_sum, Finset.sum_mul]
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
  simp only [measuredApplyT, measuredApply, contractKernel, contractOut, of_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

end Algebra

/-! ### The three-index kernel of a bilinear map of fields -/

section KernelOf₂

variable [DecidableEq J] [DecidableEq K]

/-- **The measured three-index kernel of a bilinear map of fields**, the two-input form of
`Matrix.measuredKernelOf`: `K(Φ)(c; x, y) = (μ_J(x) μ_K(y))⁻¹ Φ(δ_x)(δ_y)(c)`, so that
`Φ f g (c) = ∑_{x,y} μ_J(x) μ_K(y) K(Φ)(c; x, y) f(x) g(y)`
(`Matrix.apply_apply_eq_sum_measuredKernelOf₂`). -/
noncomputable def measuredKernelOf₂ (μJ : J → ℝ) (μK : K → ℝ)
    (Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) : Matrix C (J × K) 𝕜 :=
  of fun c z ↦ (μJ z.1 * μK z.2)⁻¹ • Φ (Pi.single z.1 1) (Pi.single z.2 1) c

theorem measuredKernelOf₂_apply (μJ : J → ℝ) (μK : K → ℝ)
    (Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) (c : C) (x : J) (y : K) :
    measuredKernelOf₂ μJ μK Φ c (x, y) =
      (μJ x * μK y)⁻¹ • Φ (Pi.single x 1) (Pi.single y 1) c :=
  rfl

/-- **A bilinear map through its three-index kernel**:
`Φ f g (c) = ∑_{x,y} μ_J(x) μ_K(y) K(Φ)(c; x, y) f(x) g(y)`. -/
theorem apply_apply_eq_sum_measuredKernelOf₂ [Fintype J] [Fintype K] {μJ : J → ℝ}
    {μK : K → ℝ} (hμJ : ∀ x, μJ x ≠ 0) (hμK : ∀ y, μK y ≠ 0)
    (Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) (f : J → 𝕜) (g : K → 𝕜) (c : C) :
    Φ f g c =
      ∑ x, ∑ y, (μJ x * μK y) • (measuredKernelOf₂ μJ μK Φ c (x, y) * (f x * g y)) := by
  have eJ (x : J) (a : 𝕜) : (Pi.single x a : J → 𝕜) = a • Pi.single x 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have eK (y : K) (a : 𝕜) : (Pi.single y a : K → 𝕜) = a • Pi.single y 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [← Finset.univ_sum_single f, ← Finset.univ_sum_single g]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [eJ x, eK y, map_smul, map_smul, _root_.smul_apply, Pi.smul_apply, Pi.smul_apply,
    measuredKernelOf₂_apply, smul_mul_assoc, smul_inv_smul₀ (mul_ne_zero (hμJ x) (hμK y)),
    smul_eq_mul, smul_eq_mul]
  ring

/-- **The kernel of a bilinear map at a fixed first input is a contraction of its three-index
kernel**: `K(Φ f) = ctr_K(K(Φᵀ), f)` (`Matrix.contractKernel`, the second input contracted). So if
`Dk(B)` is the kernel of `D′(B)`, the derivative `h ↦ K(D″(B) h)` of the kernel family has the
three-index kernel `K(D″(B)ᵀ)` (`ContinuousLinearMap.flip`), the hypothesis `hT` of
`Matrix.hasFDerivAt_remainderGradient`. -/
theorem measuredKernelOf_apply_eq_contractKernel [Fintype C] [Fintype J] [Fintype K]
    {μK : K → ℝ} (hμK : ∀ y, μK y ≠ 0) (μJ : J → ℝ)
    (Φ : (K → 𝕜) →L[𝕜] (J → 𝕜) →L[𝕜] (C → 𝕜)) (f : K → 𝕜) :
    measuredKernelOf μJ (Φ f) = contractKernel μK (measuredKernelOf₂ μJ μK Φ.flip) f := by
  ext c x
  rw [measuredKernelOf_apply, contractKernel, of_apply,
    show Φ f (Pi.single x 1) = Φ.flip (Pi.single x 1) f from rfl,
    apply_eq_sum_measuredKernelOf hμK, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [measuredKernelOf_apply, measuredKernelOf₂_apply, mul_inv, mul_smul, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, smul_comm (μJ x)⁻¹]

/-- **Composing the output of a bilinear map with a linear map** is the measured product of
kernels: if `Ψ f g = S (Φ f g)`, then `K(Ψ) = K(S) ⋆ K(Φ)`. -/
theorem measuredMul_measuredKernelOf_measuredKernelOf₂ [Fintype C] [DecidableEq C]
    {μC : C → ℝ} (hμC : ∀ c, μC c ≠ 0) (μJ : J → ℝ) (μK : K → ℝ)
    (S : (C → 𝕜) →L[𝕜] (I → 𝕜)) {Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)}
    {Ψ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (I → 𝕜)} (h : ∀ f g, Ψ f g = S (Φ f g)) :
    measuredMul μC (measuredKernelOf μC S) (measuredKernelOf₂ μJ μK Φ) =
      measuredKernelOf₂ μJ μK Ψ := by
  ext i ⟨x, y⟩
  rw [measuredMul_apply, measuredKernelOf₂_apply, h, apply_eq_sum_measuredKernelOf hμC,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [measuredKernelOf₂_apply, mul_smul_comm, smul_comm]

theorem measuredKernelOf₂_add (μJ : J → ℝ) (μK : K → ℝ)
    (Φ Ψ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) :
    measuredKernelOf₂ μJ μK (Φ + Ψ) = measuredKernelOf₂ μJ μK Φ + measuredKernelOf₂ μJ μK Ψ := by
  ext c ⟨x, y⟩
  simp [measuredKernelOf₂_apply, smul_add]

theorem measuredKernelOf₂_sub (μJ : J → ℝ) (μK : K → ℝ)
    (Φ Ψ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) :
    measuredKernelOf₂ μJ μK (Φ - Ψ) = measuredKernelOf₂ μJ μK Φ - measuredKernelOf₂ μJ μK Ψ := by
  ext c ⟨x, y⟩
  simp [measuredKernelOf₂_apply, smul_sub]

/-- **A linearised equation of bilinear maps as an identity of three-index kernels**: if
`Ψ f g + S (Ψ f g) = Ξ f g` for all `f`, `g`, then `(𝟙 + K(S)) ⋆ K(Ψ) = K(Ξ)`. -/
theorem measuredMul_one_add_measuredKernelOf₂_eq_of_apply [Fintype C] [DecidableEq C]
    {μC : C → ℝ} (hμC : ∀ c, μC c ≠ 0) (μJ : J → ℝ) (μK : K → ℝ) {S : (C → 𝕜) →L[𝕜] (C → 𝕜)}
    {Ψ Ξ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)} (h : ∀ f g, Ψ f g + S (Ψ f g) = Ξ f g) :
    measuredMul μC (measuredOne μC + measuredKernelOf μC S) (measuredKernelOf₂ μJ μK Ψ) =
      measuredKernelOf₂ μJ μK Ξ := by
  rw [measuredMul, Matrix.add_mul, Matrix.add_mul, ← measuredMul, ← measuredMul,
    measuredOne_measuredMul hμC]
  ext c ⟨x, y⟩
  rw [Matrix.add_apply, measuredMul_apply, measuredKernelOf₂_apply, measuredKernelOf₂_apply, ← h,
    Pi.add_apply, apply_eq_sum_measuredKernelOf hμC S, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [measuredKernelOf₂_apply, mul_smul_comm, smul_comm]

open scoped Kronecker in
/-- **Composing both inputs of a bilinear map with linear maps** is the measured product with the
Kronecker product of their kernels: `K(Φ(P·, Q·)) = K(Φ) ⋆ (K(P) ⊗ K(Q))` (measure `μ_J ⊗ μ_K`). -/
theorem measuredKernelOf₂_bilinearComp {J' K' : Type*} [Fintype C] [Fintype J] [Fintype K]
    [Fintype J'] [Fintype K'] [DecidableEq J'] [DecidableEq K'] {μJ : J → ℝ} {μK : K → ℝ}
    (hμJ : ∀ x, μJ x ≠ 0) (hμK : ∀ y, μK y ≠ 0) (μJ' : J' → ℝ) (μK' : K' → ℝ)
    (Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)) (P' : (J' → 𝕜) →L[𝕜] (J → 𝕜))
    (Q' : (K' → 𝕜) →L[𝕜] (K → 𝕜)) :
    measuredKernelOf₂ μJ' μK' (Φ.bilinearComp P' Q') =
      measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) (measuredKernelOf₂ μJ μK Φ)
        (measuredKernelOf μJ' P' ⊗ₖ measuredKernelOf μK' Q') := by
  ext c ⟨x, y⟩
  rw [measuredMul_apply, Fintype.sum_prod_type, measuredKernelOf₂_apply,
    ContinuousLinearMap.bilinearComp_apply, apply_apply_eq_sum_measuredKernelOf₂ hμJ hμK,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [kronecker_apply, measuredKernelOf_apply, measuredKernelOf_apply]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

open scoped Kronecker in
/-- **A linearised equation of bilinear maps as an identity of three-index kernels**: if
`Ψ f g + S (Ψ f g) = Φ (P f) (Q g)` for all `f`, `g`, then
`(𝟙 + K(S)) ⋆ K(Ψ) = K(Φ) ⋆ (K(P) ⊗ K(Q))`. At `Ψ = D″(B)`, `S = C′(B′) h`, `Φ = C″(B′)`,
`P = Q = P′ = 1 - h D′(B)` this is the kernel form of `fderiv_fderiv_linearizingChange_apply`
(research note rs103 (4.1), §9 (3)). -/
theorem measuredMul_one_add_measuredKernelOf₂_eq {J' K' : Type*} [Fintype C] [DecidableEq C]
    [Fintype J] [Fintype K] [Finite J'] [Finite K'] [DecidableEq J'] [DecidableEq K']
    {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ} (hμC : ∀ c, μC c ≠ 0) (hμJ : ∀ x, μJ x ≠ 0)
    (hμK : ∀ y, μK y ≠ 0) (μJ' : J' → ℝ) (μK' : K' → ℝ) {S : (C → 𝕜) →L[𝕜] (C → 𝕜)}
    {Ψ : (J' → 𝕜) →L[𝕜] (K' → 𝕜) →L[𝕜] (C → 𝕜)} {Φ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)}
    {P' : (J' → 𝕜) →L[𝕜] (J → 𝕜)} {Q' : (K' → 𝕜) →L[𝕜] (K → 𝕜)}
    (h : ∀ f g, Ψ f g + S (Ψ f g) = Φ (P' f) (Q' g)) :
    measuredMul μC (measuredOne μC + measuredKernelOf μC S) (measuredKernelOf₂ μJ' μK' Ψ) =
      measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) (measuredKernelOf₂ μJ μK Φ)
        (measuredKernelOf μJ' P' ⊗ₖ measuredKernelOf μK' Q') := by
  have := Fintype.ofFinite J'
  have := Fintype.ofFinite K'
  rw [← measuredKernelOf₂_bilinearComp hμJ hμK]
  exact measuredMul_one_add_measuredKernelOf₂_eq_of_apply hμC μJ' μK' h

open scoped Kronecker in
/-- **The third-order linearised equation as an identity of three-index kernels** (the shape of
research note rs103 (4.3) at a fixed first input, in the order of
`fderiv_fderiv_fderiv_linearizingChange_apply` transposed): if
`Ψ f g + S (Ψ f g) = Φ₁ (P f) (Q g) - Φ₂ (P f) (B g) - Φ₂ (A f) (Q g) - M (Θ f g)`, then
`(𝟙 + K(S)) ⋆ K(Ψ) = K(Φ₁) ⋆ (K(P) ⊗ K(Q)) - K(Φ₂) ⋆ (K(P) ⊗ K(B)) - K(Φ₂) ⋆ (K(A) ⊗ K(Q))
- K(M) ⋆ K(Θ)`. -/
theorem measuredMul_one_add_measuredKernelOf₂_eq_sub {J' K' : Type*} [Fintype C]
    [DecidableEq C] [Fintype J] [Fintype K] [Finite J'] [Finite K'] [DecidableEq J']
    [DecidableEq K'] {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ} (hμC : ∀ c, μC c ≠ 0)
    (hμJ : ∀ x, μJ x ≠ 0) (hμK : ∀ y, μK y ≠ 0) (μJ' : J' → ℝ) (μK' : K' → ℝ)
    {S M : (C → 𝕜) →L[𝕜] (C → 𝕜)} {Ψ Θ : (J' → 𝕜) →L[𝕜] (K' → 𝕜) →L[𝕜] (C → 𝕜)}
    {Φ₁ Φ₂ : (J → 𝕜) →L[𝕜] (K → 𝕜) →L[𝕜] (C → 𝕜)} {P' A' : (J' → 𝕜) →L[𝕜] (J → 𝕜)}
    {Q' B' : (K' → 𝕜) →L[𝕜] (K → 𝕜)}
    (h : ∀ f g, Ψ f g + S (Ψ f g) =
      Φ₁ (P' f) (Q' g) - Φ₂ (P' f) (B' g) - Φ₂ (A' f) (Q' g) - M (Θ f g)) :
    measuredMul μC (measuredOne μC + measuredKernelOf μC S) (measuredKernelOf₂ μJ' μK' Ψ) =
      measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) (measuredKernelOf₂ μJ μK Φ₁)
          (measuredKernelOf μJ' P' ⊗ₖ measuredKernelOf μK' Q') -
        measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) (measuredKernelOf₂ μJ μK Φ₂)
          (measuredKernelOf μJ' P' ⊗ₖ measuredKernelOf μK' B') -
        measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) (measuredKernelOf₂ μJ μK Φ₂)
          (measuredKernelOf μJ' A' ⊗ₖ measuredKernelOf μK' Q') -
        measuredMul μC (measuredKernelOf μC M) (measuredKernelOf₂ μJ' μK' Θ) := by
  have := Fintype.ofFinite J'
  have := Fintype.ofFinite K'
  rw [measuredMul_one_add_measuredKernelOf₂_eq_of_apply hμC μJ' μK' (Ξ := Φ₁.bilinearComp P' Q' -
      Φ₂.bilinearComp P' B' - Φ₂.bilinearComp A' Q' -
      (ContinuousLinearMap.compL 𝕜 (K' → 𝕜) (C → 𝕜) (C → 𝕜) M).comp Θ) h,
    measuredKernelOf₂_sub, measuredKernelOf₂_sub, measuredKernelOf₂_sub,
    measuredKernelOf₂_bilinearComp hμJ hμK, measuredKernelOf₂_bilinearComp hμJ hμK,
    measuredKernelOf₂_bilinearComp hμJ hμK,
    measuredMul_measuredKernelOf_measuredKernelOf₂ hμC μJ' μK' M (Φ := Θ)
      (Ψ := (ContinuousLinearMap.compL 𝕜 (K' → 𝕜) (C → 𝕜) (C → 𝕜) M).comp Θ) fun _ _ ↦ rfl]

end KernelOf₂

/-! ### Two-sided bounds of contractions -/

section Bounds

variable [Fintype I] [Fintype J] [Fintype K] [Fintype C]

/-- **A three-index kernel bounded for contractions of its output** (the two marked lines of
RS6 Lemma 3 when the output `c` is contracted against a field normalized by `W_f`; research note
rs103 (6.3), the two-marked-leg bound): with the output `x` normalized by `W_J`, `W_J⋆` and the
input `y` by `W_K`, `W_K⋆`,
`sup_x ∑_{c,y} e^{ρ d(x,y)} |μ_C(c) W_f(c)⁻¹ W_J(x) μ_K(y) W_K(y)⁻¹| ‖T(c; x, y)‖ ≤ b` and
`sup_y ∑_{c,x} e^{ρ d(x,y)} |μ_C(c) W_f(c)⁻¹ μ_J(x) W_J⋆(x)⁻¹ W_K⋆(y)| ‖T(c; x, y)‖ ≤ b`. The
entries lie in any seminormed group: scalars, or in general fibres the bilinear maps pairing the
contracted field with a kernel entry, in operator norm (no colour basis). -/
def IsContractBounded {E : Type*} [SeminormedAddCommGroup E] (ρ : ℝ) (pJ : J → P) (pK : K → P)
    (μC : C → ℝ) (μJ : J → ℝ) (μK : K → ℝ) (Wf : C → ℝ) (WJ WJs : J → ℝ) (WK WKs : K → ℝ)
    (T : Matrix C (J × K) E) (b : ℝ≥0) : Prop :=
  (∀ x, ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
      (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) ≤ b) ∧
    ∀ y, ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
      (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) ≤ b

/-- **Contraction of the output slot, in general fibres** (RS6 Lemma 3; research note rs103 (6.3)
with operator-valued entries): if a three-index kernel `T` with entries in any seminormed group
(the bilinear maps `T(c; x, y)` pairing the contracted field with a kernel entry, in operator norm)
is bounded for contractions of its output by `b`, `W_f(c) φ(c) ≤ F` with `φ ≥ 0`, and a kernel `M`
with entries in a normed `ℝ`-algebra is dominated, `‖M(x, y)‖ ≤ ∑_c |μ_C(c)| ‖T(c; x, y)‖ φ(c)`,
then `M` is two-sided bounded by `F b`. At `φ = ‖f‖` and `M(x, y) = ∑_c μ_C(c) T(c; x, y)(f(c))`
this is the contraction bound without a colour basis; scalar form:
`IsContractBounded.isKernelBounded`. -/
theorem IsContractBounded.isKernelBounded_of_norm_le {E R : Type*} [SeminormedAddCommGroup E]
    [NormedRing R] [NormedAlgebra ℝ R] {ρ : ℝ} {pJ : J → P} {pK : K → P} {μC : C → ℝ}
    {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ}
    {T : Matrix C (J × K) E} {b : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b) (hWf : ∀ c, 0 < Wf c)
    {φ : C → ℝ} {F : ℝ≥0} (hf : ∀ c, Wf c * φ c ≤ F) {M : Matrix J K R}
    (hM : ∀ x y, ‖M x y‖ ≤ ∑ c, |μC c| * (‖T c (x, y)‖ * φ c)) :
    IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs M (F * b) := by
  have key (s : ℝ) (x : J) (y : K) :
      |s| * ∑ c, |μC c| * (‖T c (x, y)‖ * φ c) ≤
        F * ∑ c, |μC c / Wf c * s| * ‖T c (x, y)‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hc := hWf c
    have hfc : φ c ≤ F / Wf c := by rw [le_div_iff₀ hc]; linarith [hf c]
    rw [abs_mul, abs_div, abs_of_pos hc]
    calc |s| * (|μC c| * (‖T c (x, y)‖ * φ c))
        ≤ |s| * (|μC c| * (‖T c (x, y)‖ * (F / Wf c))) := by gcongr
      _ = F * (|μC c| / Wf c * |s| * ‖T c (x, y)‖) := by field_simp
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    have h1 := hT.1 x
    rw [← NNReal.coe_le_coe]
    push_cast
    calc ∑ y, exp (ρ * dist (pJ x) (pK y)) * ‖forwardKernel μK WJ WK M x y‖
        ≤ ∑ y, exp (ρ * dist (pJ x) (pK y)) *
            (F * ∑ c, |μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          exact (norm_forwardKernel_apply_le_abs_mul _ _ _ _ x y).trans
            ((mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg _)).trans (key _ x y))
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
    calc ∑ x, exp (ρ * dist (pJ x) (pK y)) * ‖pairedKernel μJ WJs WKs M x y‖
        ≤ ∑ x, exp (ρ * dist (pJ x) (pK y)) *
            (F * ∑ c, |μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          exact (norm_pairedKernel_apply_le_abs_mul _ _ _ _ x y).trans
            ((mul_le_mul_of_nonneg_left (hM x y) (abs_nonneg _)).trans (key _ x y))
      _ = F * ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          ring
      _ ≤ F * b := mul_le_mul_of_nonneg_left h1 F.2

/-- **Contraction of the output slot** (RS6 Lemma 3): if `T` is bounded for contractions of its
output by `b` and `W_f(c) ‖f(c)‖ ≤ F`, then `contractOut μ_C T f` is two-sided bounded by
`F b` (`IsContractBounded.isKernelBounded_of_norm_le` at `φ = ‖f‖`). -/
theorem IsContractBounded.isKernelBounded {ρ : ℝ} {pJ : J → P} {pK : K → P} {μC : C → ℝ}
    {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ}
    {T : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b) (hWf : ∀ c, 0 < Wf c)
    {f : C → 𝕜} {F : ℝ≥0} (hf : ∀ c, Wf c * ‖f c‖ ≤ F) :
    IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs (contractOut μC T f) (F * b) :=
  hT.isKernelBounded_of_norm_le hWf (φ := fun c ↦ ‖f c‖) hf fun x y ↦ by
    simp only [contractOut, of_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_ofReal]

omit [Fintype I] [Fintype J] [Fintype K] in
/-- **Composing the output of a three-index kernel with a kernel, entrywise**: if the columns of
`S` at the normalizer `W_f` have `∑_c |μ_C(c) W_f(c)⁻¹ W_f(c')| ‖S(c, c')‖ ≤ b_S`, then for every
entry `(x, y)` and weight `a`,
`∑_c |μ_C(c) W_f(c)⁻¹ a| ‖(S ⋆ T)(c; x, y)‖ ≤ b_S ∑_c |μ_C(c) W_f(c)⁻¹ a| ‖T(c; x, y)‖`. -/
theorem sum_abs_mul_norm_measuredMul_apply_le [DecidableEq C] {μC Wf : C → ℝ}
    (hWf : ∀ c, Wf c ≠ 0) {S : Matrix C C 𝕜} {bS : ℝ}
    (hS : ∀ c', ∑ c, |μC c / Wf c * Wf c'| * ‖S c c'‖ ≤ bS) (T : Matrix C (J × K) 𝕜) (x : J)
    (y : K) (a : ℝ) :
    ∑ c, |μC c / Wf c * a| * ‖measuredMul μC S T c (x, y)‖ ≤
      bS * ∑ c, |μC c / Wf c * a| * ‖T c (x, y)‖ := by
  calc ∑ c, |μC c / Wf c * a| * ‖measuredMul μC S T c (x, y)‖
      ≤ ∑ c, |μC c / Wf c * a| * ∑ c', ‖S c c'‖ * (|μC c'| * ‖T c' (x, y)‖) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [measuredMul, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ ↦ ?_)
        rw [Matrix.mul_diagonal, norm_mul, norm_mul, norm_algebraMap', Real.norm_eq_abs,
          mul_assoc]
    _ = ∑ c', |μC c' / Wf c' * a| * ‖T c' (x, y)‖ *
          ∑ c, |μC c / Wf c * Wf c'| * ‖S c c'‖ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans
          (Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_)
        have h1 : |Wf c| ≠ 0 := abs_ne_zero.2 (hWf c)
        have h2 : |Wf c'| ≠ 0 := abs_ne_zero.2 (hWf c')
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div]
        field_simp
    _ ≤ ∑ c', |μC c' / Wf c' * a| * ‖T c' (x, y)‖ * bS :=
        Finset.sum_le_sum fun c' _ ↦ mul_le_mul_of_nonneg_left (hS c') (by positivity)
    _ = bS * ∑ c, |μC c / Wf c * a| * ‖T c (x, y)‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

omit [Fintype I] in
/-- **Composing the contracted output with a kernel** (the factor `(1 + C′h)⁻¹` of research note
rs103 §9 (3) in the two-marked-leg norm (6.3)): if `T` is bounded for contractions of its output
by `b` and the square kernel `S` on the output index has paired line at most `b_S` at the
contraction normalizer `W_f` (rate `ρ' ≥ 0`), then the measured product `S ⋆ T` is bounded for
contractions of its output by `b_S b`. Only the paired line of `S` enters (the contracted field
meets the output of `S`). -/
theorem IsContractBounded.measuredMul_left [DecidableEq C] {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ')
    {pJ : J → P} {pK : K → P} {pC : C → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ}
    {W Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ} (hWf : ∀ c, Wf c ≠ 0)
    {S : Matrix C C 𝕜} {bS : ℝ≥0} (hS : IsKernelBounded ρ' pC pC μC μC W Wf W Wf S bS)
    {T : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b) :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs (measuredMul μC S T) (bS * b) := by
  have hS' (c' : C) : ∑ c, |μC c / Wf c * Wf c'| * ‖S c c'‖ ≤ bS := by
    have h := (weightedColNorm_le_iff.1 hS.2) c'
    rw [← NNReal.coe_le_coe] at h
    push_cast at h
    refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_) h
    simp only [pairedKernel, of_apply, norm_smul, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (by positivity) (one_le_exp (mul_nonneg hρ' dist_nonneg))
  constructor
  · intro x
    have key (y : K) : ∑ c, exp (ρ * dist (pJ x) (pK y)) *
        (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖measuredMul μC S T c (x, y)‖) ≤
        bS * ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) := by
      simp only [← Finset.mul_sum]
      rw [mul_left_comm (bS : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_abs_mul_norm_measuredMul_apply_le hWf hS' T x y _)
        (exp_pos _).le
    calc ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖measuredMul μC S T c (x, y)‖)
        = ∑ y, ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖measuredMul μC S T c (x, y)‖) :=
          Finset.sum_comm
      _ ≤ ∑ y, bS * ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) :=
          Finset.sum_le_sum fun y _ ↦ key y
      _ = bS * ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ bS * b := mul_le_mul_of_nonneg_left (hT.1 x) bS.2
  · intro y
    have key (x : J) : ∑ c, exp (ρ * dist (pJ x) (pK y)) *
        (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖measuredMul μC S T c (x, y)‖) ≤
        bS * ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
      simp only [← Finset.mul_sum]
      rw [mul_left_comm (bS : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_abs_mul_norm_measuredMul_apply_le hWf hS' T x y _)
        (exp_pos _).le
    calc ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖measuredMul μC S T c (x, y)‖)
        = ∑ x, ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖measuredMul μC S T c (x, y)‖) :=
          Finset.sum_comm
      _ ≤ ∑ x, bS * ∑ c, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) :=
          Finset.sum_le_sum fun x _ ↦ key x
      _ = bS * ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ bS * b := mul_le_mul_of_nonneg_left (hT.2 y) bS.2

omit [Fintype I] in
/-- **Solving the linearised equation in the contraction norm** (the Neumann step of research
note rs103 §9 (3): `(1 + C′h) D″ = C″(P′·)(P′·)`, `fderiv_fderiv_linearizingChange_apply`, in the
two-marked-leg norm (6.3)): if `(𝟙 + K) ⋆ X = Y` for three-index kernels with output `C`, `K`
two-sided bounded by `q < 1` (normalizers `W`, `W_f`, rate `ρ' ≥ 0`) and `Y` bounded for
contractions of its output by `b` (normalizer `W_f`), then `X` is bounded for contractions of its
output by `(1 - q)⁻¹ b` (`IsKernelBounded.exists_measuredInverse`,
`IsContractBounded.measuredMul_left`). -/
theorem IsContractBounded.of_measuredMul_one_add_eq [DecidableEq C] {ρ ρ' : ℝ} (hρ' : 0 ≤ ρ')
    {pJ : J → P} {pK : K → P} {pC : C → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ}
    {W Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ} (hμC : ∀ c, μC c ≠ 0)
    (hW : ∀ c, W c ≠ 0) (hWf : ∀ c, Wf c ≠ 0) {Kr : Matrix C C 𝕜} {q : ℝ≥0}
    (hK : IsKernelBounded ρ' pC pC μC μC W Wf W Wf Kr q) (hq : q < 1)
    {X Y : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hY : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs Y b)
    (hXY : measuredMul μC (measuredOne μC + Kr) X = Y) :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs X (1 / (1 - q) * b) := by
  obtain ⟨S, hS, -, hSb⟩ := hK.exists_measuredInverse hρ' hμC hW hWf hq
  have hX : X = measuredMul μC S Y := by
    rw [← hXY, ← measuredMul_assoc, hS, measuredOne_measuredMul hμC]
  rw [hX]
  exact IsContractBounded.measuredMul_left hρ' hWf hSb hY

omit [Fintype I] [Fintype J] [Fintype K] [Fintype C] in
/-- **A triple composition of weights**: if `∑_{x'} g(x') ≤ a`, `∑_c ∑_{y'} G(c, x', y') ≤ b` for
every `x'` and `∑_z H(y', z) ≤ e` for every `y'` (`g, G ≥ 0`, `b, e ≥ 0`), then
`∑_c ∑_z ∑_{x'} ∑_{y'} g(x') G(c, x', y') H(y', z) ≤ a b e`. -/
theorem sum_sum_sum_sum_mul_mul_le {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X]
    [Fintype Y] {g : X → ℝ} {G : A → X → Y → ℝ} {H : Y → B → ℝ} {a b e : ℝ}
    (hg : ∀ x, 0 ≤ g x) (hG : ∀ c x y, 0 ≤ G c x y) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hga : ∑ x, g x ≤ a) (hGb : ∀ x, ∑ c, ∑ y, G c x y ≤ b) (hHe : ∀ y, ∑ z, H y z ≤ e) :
    ∑ c, ∑ z, ∑ x, ∑ y, g x * G c x y * H y z ≤ a * b * e := by
  calc ∑ c, ∑ z, ∑ x, ∑ y, g x * G c x y * H y z
      = ∑ c, ∑ x, ∑ y, g x * G c x y * ∑ z, H y z := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ c, ∑ x, ∑ y, g x * G c x y * e :=
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hHe y) (mul_nonneg (hg x) (hG c x y))
    _ = ∑ x, g x * (∑ c, ∑ y, G c x y) * e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ x, g x * b * e :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hGb x) (hg x)) he
    _ = (∑ x, g x) * (b * e) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    _ ≤ a * (b * e) := mul_le_mul_of_nonneg_right hga (mul_nonneg hb he)
    _ = a * b * e := (mul_assoc _ _ _).symm

open scoped Kronecker in
omit [Fintype I] in
/-- **Composing both inputs of a three-index kernel with kernels** (the factor `C″(P′·)(P′·)` of
research note rs103 §9 (3) in the two-marked-leg norm (6.3)): if `T` is bounded for contractions
of its output by `b`, `P` is two-sided bounded by `b_P` on the first input (forward normalizer
`W_J⋆`, paired `W_J`) and `Q` by `b_Q` on the second (forward `W_K`, paired `W_K⋆`), at a rate
`ρ ≥ 0`, then `T(P·, Q·) = T ⋆ (P ⊗ Q)` (measure `μ_J ⊗ μ_K`) is bounded for contractions of its
output by `b_P b b_Q`. -/
theorem IsContractBounded.measuredMul_kronecker [DecidableEq J] [DecidableEq K] {ρ : ℝ}
    (hρ : 0 ≤ ρ) {pJ : J → P} {pK : K → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ}
    {Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ} (hWJ : ∀ x, WJ x ≠ 0)
    (hWJs : ∀ x, WJs x ≠ 0) (hWK : ∀ y, WK y ≠ 0) (hWKs : ∀ y, WKs y ≠ 0)
    {T : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b)
    {Pk : Matrix J J 𝕜} {bP : ℝ≥0} (hP : IsKernelBounded ρ pJ pJ μJ μJ WJs WJ WJs WJ Pk bP)
    {Q : Matrix K K 𝕜} {bQ : ℝ≥0} (hQ : IsKernelBounded ρ pK pK μK μK WK WKs WK WKs Q bQ) :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs
      (measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) T (Pk ⊗ₖ Q)) (bP * b * bQ) := by
  -- the entries of `T ⋆ (P ⊗ Q)`
  have hent (c : C) (x : J) (y : K) :
      ‖measuredMul (fun z : J × K ↦ μJ z.1 * μK z.2) T (Pk ⊗ₖ Q) c (x, y)‖ ≤
        ∑ x', ∑ y', ‖Pk x' x‖ * (|μJ x'| * |μK y'| * ‖T c (x', y')‖) * ‖Q y' y‖ := by
    rw [measuredMul, Matrix.mul_apply, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' _ ↦ le_of_eq ?_))
    rw [Matrix.mul_diagonal, Matrix.kronecker_apply, norm_mul, norm_mul, norm_mul,
      norm_algebraMap', Real.norm_eq_abs, abs_mul]
    ring
  -- the distance weight along `x → x' → y' → y`
  have e3 (x x' : J) (y' y : K) : exp (ρ * dist (pJ x) (pK y)) ≤
      exp (ρ * dist (pJ x') (pJ x)) * exp (ρ * dist (pJ x') (pK y')) *
        exp (ρ * dist (pK y') (pK y)) := by
    rw [← exp_add, ← exp_add, ← mul_add, ← mul_add]
    refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hρ)
    rw [dist_comm (pJ x') (pJ x)]
    exact dist_triangle4 _ _ _ _
  have hP1 := weightedColNorm_le_iff.1 hP.2
  have hP2 := weightedRowNorm_le_iff.1 hP.1
  have hQ1 := weightedRowNorm_le_iff.1 hQ.1
  have hQ2 := weightedColNorm_le_iff.1 hQ.2
  constructor
  · intro x
    have hga : ∑ x', exp (ρ * dist (pJ x') (pJ x)) * (|μJ x' / WJ x' * WJ x| * ‖Pk x' x‖) ≤
        (bP : ℝ) := by
      have h1 := hP1 x
      rw [← NNReal.coe_le_coe] at h1
      push_cast at h1
      simpa only [pairedKernel, of_apply, norm_smul, Real.norm_eq_abs] using h1
    have hHe (y' : K) : ∑ y, exp (ρ * dist (pK y') (pK y)) *
        (|WK y' * μK y / WK y| * ‖Q y' y‖) ≤ (bQ : ℝ) := by
      have h1 := hQ1 y'
      rw [← NNReal.coe_le_coe] at h1
      push_cast at h1
      simpa only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs] using h1
    have h := sum_sum_sum_sum_mul_mul_le (A := C) (B := K) (X := J) (Y := K)
      (g := fun x' ↦ exp (ρ * dist (pJ x') (pJ x)) * (|μJ x' / WJ x' * WJ x| * ‖Pk x' x‖))
      (G := fun c x' y' ↦ exp (ρ * dist (pJ x') (pK y')) *
        (|μC c / Wf c * (WJ x' * μK y' / WK y')| * ‖T c (x', y')‖))
      (H := fun y' y ↦ exp (ρ * dist (pK y') (pK y)) * (|WK y' * μK y / WK y| * ‖Q y' y‖))
      (fun _ ↦ by positivity) (fun _ _ _ ↦ by positivity) b.2 bQ.2 hga (fun x' ↦ hT.1 x') hHe
    calc _ ≤ ∑ c, ∑ y, ∑ x', ∑ y',
          exp (ρ * dist (pJ x') (pJ x)) * (|μJ x' / WJ x' * WJ x| * ‖Pk x' x‖) *
          (exp (ρ * dist (pJ x') (pK y')) *
            (|μC c / Wf c * (WJ x' * μK y' / WK y')| * ‖T c (x', y')‖)) *
          (exp (ρ * dist (pK y') (pK y)) * (|WK y' * μK y / WK y| * ‖Q y' y‖)) :=
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun y _ ↦ by
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hent c x y)
            (abs_nonneg _)) (exp_pos _).le).trans ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y' _ ↦ ?_
          have h1 := hWJ x'
          have h2 := hWK y'
          have hw0 : μC c / Wf c * (WJ x * μK y / WK y) * (μJ x' * μK y') =
              μJ x' / WJ x' * WJ x * (μC c / Wf c * (WJ x' * μK y' / WK y')) *
                (WK y' * μK y / WK y) := by
            field_simp
          have hw : |μC c / Wf c * (WJ x * μK y / WK y)| * (|μJ x'| * |μK y'|) =
              |μJ x' / WJ x' * WJ x| * |μC c / Wf c * (WJ x' * μK y' / WK y')| *
                |WK y' * μK y / WK y| := by
            rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul, hw0]
          calc exp (ρ * dist (pJ x) (pK y)) * (|μC c / Wf c * (WJ x * μK y / WK y)| *
                (‖Pk x' x‖ * (|μJ x'| * |μK y'| * ‖T c (x', y')‖) * ‖Q y' y‖))
              = exp (ρ * dist (pJ x) (pK y)) *
                ((|μC c / Wf c * (WJ x * μK y / WK y)| * (|μJ x'| * |μK y'|)) *
                  (‖Pk x' x‖ * ‖T c (x', y')‖ * ‖Q y' y‖)) := by ring
            _ ≤ exp (ρ * dist (pJ x') (pJ x)) * exp (ρ * dist (pJ x') (pK y')) *
                  exp (ρ * dist (pK y') (pK y)) *
                ((|μC c / Wf c * (WJ x * μK y / WK y)| * (|μJ x'| * |μK y'|)) *
                  (‖Pk x' x‖ * ‖T c (x', y')‖ * ‖Q y' y‖)) :=
              mul_le_mul_of_nonneg_right (e3 x x' y' y) (by positivity)
            _ = _ := by rw [hw]; ring
      _ ≤ bP * b * bQ := h
      _ = ↑(bP * b * bQ) := by rw [NNReal.coe_mul, NNReal.coe_mul]
  · intro y
    have hga : ∑ y', exp (ρ * dist (pK y') (pK y)) * (|μK y' / WKs y' * WKs y| * ‖Q y' y‖) ≤
        (bQ : ℝ) := by
      have h1 := hQ2 y
      rw [← NNReal.coe_le_coe] at h1
      push_cast at h1
      simpa only [pairedKernel, of_apply, norm_smul, Real.norm_eq_abs] using h1
    have hHe (x' : J) : ∑ x, exp (ρ * dist (pJ x') (pJ x)) *
        (|WJs x' * μJ x / WJs x| * ‖Pk x' x‖) ≤ (bP : ℝ) := by
      have h1 := hP2 x'
      rw [← NNReal.coe_le_coe] at h1
      push_cast at h1
      simpa only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs] using h1
    have h := sum_sum_sum_sum_mul_mul_le (A := C) (B := J) (X := K) (Y := J)
      (g := fun y' ↦ exp (ρ * dist (pK y') (pK y)) * (|μK y' / WKs y' * WKs y| * ‖Q y' y‖))
      (G := fun c y' x' ↦ exp (ρ * dist (pJ x') (pK y')) *
        (|μC c / Wf c * (μJ x' / WJs x' * WKs y')| * ‖T c (x', y')‖))
      (H := fun x' x ↦ exp (ρ * dist (pJ x') (pJ x)) * (|WJs x' * μJ x / WJs x| * ‖Pk x' x‖))
      (fun _ ↦ by positivity) (fun _ _ _ ↦ by positivity) b.2 bP.2 hga (fun y' ↦ hT.2 y') hHe
    calc _ ≤ ∑ c, ∑ x, ∑ y', ∑ x',
          exp (ρ * dist (pK y') (pK y)) * (|μK y' / WKs y' * WKs y| * ‖Q y' y‖) *
          (exp (ρ * dist (pJ x') (pK y')) *
            (|μC c / Wf c * (μJ x' / WJs x' * WKs y')| * ‖T c (x', y')‖)) *
          (exp (ρ * dist (pJ x') (pJ x)) * (|WJs x' * μJ x / WJs x| * ‖Pk x' x‖)) :=
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun x _ ↦ by
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hent c x y)
            (abs_nonneg _)) (exp_pos _).le).trans ?_
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun y' _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          have h1 := hWJs x'
          have h2 := hWKs y'
          have hw0 : μC c / Wf c * (μJ x / WJs x * WKs y) * (μJ x' * μK y') =
              μK y' / WKs y' * WKs y * (μC c / Wf c * (μJ x' / WJs x' * WKs y')) *
                (WJs x' * μJ x / WJs x) := by
            field_simp
          have hw : |μC c / Wf c * (μJ x / WJs x * WKs y)| * (|μJ x'| * |μK y'|) =
              |μK y' / WKs y' * WKs y| * |μC c / Wf c * (μJ x' / WJs x' * WKs y')| *
                |WJs x' * μJ x / WJs x| := by
            rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul, hw0]
          calc exp (ρ * dist (pJ x) (pK y)) * (|μC c / Wf c * (μJ x / WJs x * WKs y)| *
                (‖Pk x' x‖ * (|μJ x'| * |μK y'| * ‖T c (x', y')‖) * ‖Q y' y‖))
              = exp (ρ * dist (pJ x) (pK y)) *
                ((|μC c / Wf c * (μJ x / WJs x * WKs y)| * (|μJ x'| * |μK y'|)) *
                  (‖Pk x' x‖ * ‖T c (x', y')‖ * ‖Q y' y‖)) := by ring
            _ ≤ exp (ρ * dist (pJ x') (pJ x)) * exp (ρ * dist (pJ x') (pK y')) *
                  exp (ρ * dist (pK y') (pK y)) *
                ((|μC c / Wf c * (μJ x / WJs x * WKs y)| * (|μJ x'| * |μK y'|)) *
                  (‖Pk x' x‖ * ‖T c (x', y')‖ * ‖Q y' y‖)) :=
              mul_le_mul_of_nonneg_right (e3 x x' y' y) (by positivity)
            _ = _ := by rw [hw]; ring
      _ ≤ bQ * b * bP := h
      _ = ↑(bP * b * bQ) := by rw [NNReal.coe_mul, NNReal.coe_mul]; ring

omit [Fintype I] [Fintype C] in
/-- Scalar multiples of two-sided bounded kernels. -/
theorem IsKernelBounded.smul {ρ : ℝ} {pJ : J → P} {pK : K → P} {μJ : J → ℝ} {μK : K → ℝ}
    {WJ WJs : J → ℝ} {WK WKs : K → ℝ} {T : Matrix J K 𝕜} {b : ℝ≥0}
    (h : IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs T b) (a : 𝕜) :
    IsKernelBounded ρ pJ pK μJ μK WJ WJs WK WKs (a • T) (‖a‖₊ * b) := by
  have hf : ∀ x y, ‖forwardKernel μK WJ WK (a • T) x y‖₊ =
      ‖a‖₊ * ‖forwardKernel μK WJ WK T x y‖₊ := fun x y ↦ by
    simp only [forwardKernel, of_apply, Matrix.smul_apply, smul_eq_mul, nnNorm_smul, nnNorm_mul]
    ring
  have hp : ∀ x y, ‖pairedKernel μJ WJs WKs (a • T) x y‖₊ =
      ‖a‖₊ * ‖pairedKernel μJ WJs WKs T x y‖₊ := fun x y ↦ by
    simp only [pairedKernel, of_apply, Matrix.smul_apply, smul_eq_mul, nnNorm_smul, nnNorm_mul]
    ring
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    simp only [hf, mul_left_comm _ ‖a‖₊, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_weightedRowNorm x).trans h.1) (by positivity)
  · refine weightedColNorm_le_iff.2 fun y ↦ ?_
    simp only [hp, mul_left_comm _ ‖a‖₊, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_weightedColNorm y).trans h.2) (by positivity)

omit [Fintype I] in
/-- Sums of kernels bounded for contractions of their output. -/
theorem IsContractBounded.add {E : Type*} [SeminormedAddCommGroup E] {ρ : ℝ} {pJ : J → P}
    {pK : K → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ}
    {WK WKs : K → ℝ} {T T' : Matrix C (J × K) E} {b b' : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b)
    (hT' : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T' b') :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs (T + T') (b + b') := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · calc ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖(T + T') c (x, y)‖)
        ≤ ∑ c, ∑ y, (exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) +
          exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T' c (x, y)‖)) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun y _ ↦ by
            rw [Matrix.add_apply, ← mul_add, ← mul_add]
            gcongr
            exact norm_add_le _ _
      _ ≤ b + b' := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (hT.1 x) (hT'.1 x)
  · calc ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖(T + T') c (x, y)‖)
        ≤ ∑ c, ∑ x, (exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) +
          exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T' c (x, y)‖)) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun x _ ↦ by
            rw [Matrix.add_apply, ← mul_add, ← mul_add]
            gcongr
            exact norm_add_le _ _
      _ ≤ b + b' := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (hT.2 y) (hT'.2 y)

omit [Fintype I] in
/-- Differences of kernels bounded for contractions of their output. -/
theorem IsContractBounded.sub {E : Type*} [SeminormedAddCommGroup E] {ρ : ℝ} {pJ : J → P}
    {pK : K → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ}
    {WK WKs : K → ℝ} {T T' : Matrix C (J × K) E} {b b' : ℝ≥0}
    (hT : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T b)
    (hT' : IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs T' b') :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs (T - T') (b + b') := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · calc ∑ c, ∑ y, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖(T - T') c (x, y)‖)
        ≤ ∑ c, ∑ y, (exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T c (x, y)‖) +
          exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (WJ x * μK y / WK y)| * ‖T' c (x, y)‖)) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun y _ ↦ by
            rw [Matrix.sub_apply, ← mul_add, ← mul_add]
            gcongr
            exact norm_sub_le _ _
      _ ≤ b + b' := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (hT.1 x) (hT'.1 x)
  · calc ∑ c, ∑ x, exp (ρ * dist (pJ x) (pK y)) *
          (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖(T - T') c (x, y)‖)
        ≤ ∑ c, ∑ x, (exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T c (x, y)‖) +
          exp (ρ * dist (pJ x) (pK y)) *
            (|μC c / Wf c * (μJ x / WJs x * WKs y)| * ‖T' c (x, y)‖)) :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun x _ ↦ by
            rw [Matrix.sub_apply, ← mul_add, ← mul_add]
            gcongr
            exact norm_sub_le _ _
      _ ≤ b + b' := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (hT.2 y) (hT'.2 y)

omit [Fintype J] [Fintype K] [Fintype C] in
/-- **The measured unit is two-sided bounded by one** (equal normalizers on both sides). -/
theorem isKernelBounded_measuredOne {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [DecidableEq I] {ρ : ℝ} {p : I → P} {μ : I → ℝ} {W Ws : I → ℝ}
    (hμ : ∀ x, μ x ≠ 0) (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0) :
    IsKernelBounded ρ p p μ μ W Ws W Ws (measuredOne μ : Matrix I I R) 1 := by
  have hw (x : I) : expWeight ρ (fun x z ↦ dist (p x) (p z)) x x ≤ 1 :=
    le_of_eq (by ext; simp only [expWeight, dist_self, mul_zero, Real.exp_zero]; rfl)
  refine ⟨?_, ?_⟩
  · rw [forwardKernel_measuredOne hμ hW]
    exact weightedRowNorm_one_le hw
  · rw [pairedKernel_measuredOne hμ hWs, weightedColNorm_eq_weightedRowNorm_transpose,
      transpose_one]
    exact weightedRowNorm_one_le hw

omit [Fintype J] [Fintype K] in
/-- **The kernel of `1 - H D′`** (the configuration factor `P′ = 1 - h D′(B)` of the linearising
change, research note rs103 (4.4) `P_* = 1 + h p_*`): if the kernels of `H` and `D′` are
two-sided bounded by `b` and `d₁`, the kernel of `1 - H D′` is two-sided bounded by `1 + b d₁`. -/
theorem isKernelBounded_measuredKernelOf_one_sub_comp [DecidableEq I] [DecidableEq C] {ρ : ℝ}
    (hρ : 0 ≤ ρ) {pI : I → P} {pC : C → P} {μ : I → ℝ} {μC : C → ℝ} {W Ws : I → ℝ}
    {WC WCs : C → ℝ} (hμ : ∀ x, μ x ≠ 0) (hμC : ∀ c, μC c ≠ 0) (hW : ∀ x, W x ≠ 0)
    (hWs : ∀ x, Ws x ≠ 0) (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0)
    {Hm : (C → 𝕜) →L[𝕜] (I → 𝕜)} {Dm : (I → 𝕜) →L[𝕜] (C → 𝕜)} {b d₁ : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC W Ws WC WCs (measuredKernelOf μC Hm) b)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOf μ Dm) d₁) :
    IsKernelBounded ρ pI pI μ μ W Ws W Ws (measuredKernelOf μ (1 - Hm ∘L Dm)) (1 + b * d₁) := by
  rw [measuredKernelOf_sub, ContinuousLinearMap.one_def, measuredKernelOf_id,
    measuredKernelOf_comp hμC]
  exact (isKernelBounded_measuredOne hμ hW hWs).sub (hH.mul hρ hWC hWCs hD)

/-- **Stacked rows** (home: `MeasuredKernel`, next to `IsKernelBounded.sub`): two kernels on the
same columns, stacked (`Matrix.fromRows`), are two-sided bounded by the sum of their bounds (the
rows are those of one of them; a column sums over both). -/
theorem IsKernelBounded.fromRows {I₁ I₂ R : Type*} [Fintype I₁] [Fintype I₂] [NormedRing R]
    [NormedAlgebra ℝ R] {ρ : ℝ} {p₁ : I₁ → P} {p₂ : I₂ → P} {pJ : J → P} {μ₁ : I₁ → ℝ}
    {μ₂ : I₂ → ℝ} {μJ : J → ℝ} {W₁ W₁s : I₁ → ℝ} {W₂ W₂s : I₂ → ℝ} {WJ WJs : J → ℝ}
    {T₁ : Matrix I₁ J R} {T₂ : Matrix I₂ J R} {c₁ c₂ : ℝ≥0}
    (h₁ : IsKernelBounded ρ p₁ pJ μ₁ μJ W₁ W₁s WJ WJs T₁ c₁)
    (h₂ : IsKernelBounded ρ p₂ pJ μ₂ μJ W₂ W₂s WJ WJs T₂ c₂) :
    IsKernelBounded ρ (Sum.elim p₁ p₂) pJ (Sum.elim μ₁ μ₂) μJ (Sum.elim W₁ W₂)
      (Sum.elim W₁s W₂s) WJ WJs (fromRows T₁ T₂) (c₁ + c₂) := by
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    rcases x with x | x
    · exact ((weightedRowNorm_le_iff.1 h₁.1) x).trans le_self_add
    · exact ((weightedRowNorm_le_iff.1 h₂.1) x).trans le_add_self
  · refine weightedColNorm_le_iff.2 fun j ↦ ?_
    rw [Fintype.sum_sum_type]
    exact add_le_add ((weightedColNorm_le_iff.1 h₁.2) j) ((weightedColNorm_le_iff.1 h₂.2) j)

omit [Fintype K] in
/-- **The kernel of `G (1 - H D′)`** (rs103 (6.5): `∇Φ′`, the covariant gradient `G` of the
configuration factor `Φ′ = 1 - h D′` of the linearising change): `K(G (1 - H D′)) = K(G) -
K(G H) ⋆ K(D′)` is two-sided bounded by `g + b′ d₁` when `K(G)`, `K(G H)` and `K(D′)` are bounded
by `g`, `b′` and `d₁`. For `G` the gradient, `b′` is the smoothing of `H` (owed on the source `H`,
rs103 §9 (2)). -/
theorem isKernelBounded_measuredKernelOf_comp_one_sub_comp [DecidableEq I] [DecidableEq C]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {pE : J → P} {pI : I → P} {pC : C → P} {μE : J → ℝ} {μ : I → ℝ}
    {μC : C → ℝ} {WE WEs : J → ℝ} {W Ws : I → ℝ} {WC WCs : C → ℝ} (hμC : ∀ c, μC c ≠ 0)
    (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0) {G : (I → 𝕜) →L[𝕜] (J → 𝕜)}
    {Hm : (C → 𝕜) →L[𝕜] (I → 𝕜)} {Dm : (I → 𝕜) →L[𝕜] (C → 𝕜)} {g b' d₁ : ℝ≥0}
    (hG : IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOf μ G) g)
    (hGH : IsKernelBounded ρ pE pC μE μC WE WEs WC WCs (measuredKernelOf μC (G ∘L Hm)) b')
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOf μ Dm) d₁) :
    IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOf μ (G ∘L (1 - Hm ∘L Dm)))
      (g + b' * d₁) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc, measuredKernelOf_sub, measuredKernelOf_comp hμC]
  exact hG.sub (hGH.mul hρ hWC hWCs hD)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype C] in
/-- **The kernel of a jet**: the map `u ↦ (S u, G (S u))` into the jet space indexed by `I ⊕ J`
(values, then the components of `G`) has the kernel `K(S)` stacked over `K(G S)`. -/
theorem measuredKernelOf_pi_sumElim_comp {I' : Type*} [DecidableEq I'] (μ : I' → ℝ)
    (G : (I → 𝕜) →L[𝕜] (J → 𝕜)) (S : (I' → 𝕜) →L[𝕜] (I → 𝕜)) :
    measuredKernelOf μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → 𝕜) →L[𝕜] 𝕜))
        fun z ↦ (ContinuousLinearMap.proj z : (J → 𝕜) →L[𝕜] 𝕜).comp G)).comp S) =
      fromRows (measuredKernelOf μ S) (measuredKernelOf μ (G.comp S)) := by
  ext (x | z) w <;> rfl

omit [Fintype K] in
/-- **The jet of `Φ′`** (rs103 (6.5): `P`, the covariant jet `(Φ′ u, G Φ′ u)` of the configuration
factor `Φ′ = 1 - H D′`, read by the jet kernel of `N₀″`): with `K(H) ≤ b`, `K(D′) ≤ d₁`,
`K(G) ≤ g` and `K(G H) ≤ b′`, the kernel of `u ↦ (Φ′ u, G Φ′ u)` is two-sided bounded by
`(1 + b d₁) + (g + b′ d₁)` from the normalizers of the direction to the value normalizers on the
first rows and `WE`, `WEs` on the gradient rows. Scalar kernels; the operator-valued composition
with the jet kernel of `FlatCubicJetKernel` is owed (rs103 §8.3). -/
theorem isKernelBounded_measuredKernelOf_jet_one_sub_comp [DecidableEq I] [DecidableEq C]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {pE : J → P} {pI : I → P} {pC : C → P} {μE : J → ℝ} {μ : I → ℝ}
    {μC : C → ℝ} {WE WEs : J → ℝ} {W Ws : I → ℝ} {WC WCs : C → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hμC : ∀ c, μC c ≠ 0) (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0) (hWC : ∀ c, WC c ≠ 0)
    (hWCs : ∀ c, WCs c ≠ 0) {G : (I → 𝕜) →L[𝕜] (J → 𝕜)} {Hm : (C → 𝕜) →L[𝕜] (I → 𝕜)}
    {Dm : (I → 𝕜) →L[𝕜] (C → 𝕜)} {b d₁ g b' : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC W Ws WC WCs (measuredKernelOf μC Hm) b)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOf μ Dm) d₁)
    (hG : IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOf μ G) g)
    (hGH : IsKernelBounded ρ pE pC μE μC WE WEs WC WCs (measuredKernelOf μC (G ∘L Hm)) b') :
    IsKernelBounded ρ (Sum.elim pI pE) pI (Sum.elim μ μE) μ (Sum.elim W WE) (Sum.elim Ws WEs)
      W Ws (measuredKernelOf μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → 𝕜) →L[𝕜] 𝕜))
        fun z ↦ (ContinuousLinearMap.proj z : (J → 𝕜) →L[𝕜] 𝕜).comp G)).comp (1 - Hm ∘L Dm)))
      ((1 + b * d₁) + (g + b' * d₁)) := by
  rw [measuredKernelOf_pi_sumElim_comp]
  exact IsKernelBounded.fromRows
    (isKernelBounded_measuredKernelOf_one_sub_comp hρ hμ hμC hW hWs hWC hWCs hH hD)
    (isKernelBounded_measuredKernelOf_comp_one_sub_comp hρ hμC hWC hWCs hG hGH hD)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype C] in
/-- **A weighted `ℓ¹` mean value inequality**: if every `f i` has derivative `f′ i s` at each
`s ∈ [0, 1]` and `∑_i w_i ‖f′ i s‖ ≤ b` there (`w ≥ 0`), then `∑_i w_i ‖f i 1 - f i 0‖ ≤ b`
(the phases `‖Δ_i‖ / Δ_i` reduce it to `norm_image_sub_le_of_norm_deriv_le_segment_01'`). -/
theorem sum_mul_norm_sub_le_of_hasDerivAt {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f f' : ι → ℝ → 𝕜}
    (hf : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f i) (f' i s) s) {b : ℝ}
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ i, w i * ‖f' i s‖ ≤ b) :
    ∑ i, w i * ‖f i 1 - f i 0‖ ≤ b := by
  set φ : ι → 𝕜 := fun i ↦ (‖f i 1 - f i 0‖ : 𝕜) / (f i 1 - f i 0) with hφdef
  have hφ (i : ι) : ‖φ i‖ ≤ 1 := by
    simp only [φ, norm_div, RCLike.norm_ofReal, abs_norm]
    exact div_self_le_one _
  have hφΔ (i : ι) : φ i * (f i 1 - f i 0) = (‖f i 1 - f i 0‖ : 𝕜) := by
    by_cases h : f i 1 - f i 0 = 0
    · simp [φ, h]
    · exact div_mul_cancel₀ _ h
  have hg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ ∑ i, ((w i : 𝕜) * φ i) * f i s)
        (∑ i, ((w i : 𝕜) * φ i) * f' i s) (Set.Icc 0 1) s :=
    (HasDerivAt.fun_sum fun i _ ↦ (hf i s hs).const_mul ((w i : 𝕜) * φ i)).hasDerivWithinAt
  have hbd (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖∑ i, ((w i : 𝕜) * φ i) * f' i s‖ ≤ b := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (hb s (Set.Ico_subset_Icc_self hs)))
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i) (hφ i)) (norm_nonneg _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbd
  have e : (∑ i, ((w i : 𝕜) * φ i) * f i 1) - ∑ i, ((w i : 𝕜) * φ i) * f i 0 =
      ((∑ i, w i * ‖f i 1 - f i 0‖ : ℝ) : 𝕜) := by
    rw [← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, mul_assoc, hφΔ]
  rw [e, RCLike.norm_ofReal] at key
  exact (le_abs_self _).trans key

omit [Fintype I] in
/-- **The contraction bound along a segment** (the mean value inequality in the two-marked-leg
norm, research note rs103 (4.5) in the norm (6.3)): if every entry of a family `T(s)` of
three-index kernels has derivative `T′(s)` at each `s ∈ [0, 1]` and every `T′(s)` is bounded for
contractions of its output by `b`, then so is `T(1) - T(0)`. -/
theorem IsContractBounded.sub_of_hasDerivAt {ρ : ℝ} {pJ : J → P} {pK : K → P} {μC : C → ℝ}
    {μJ : J → ℝ} {μK : K → ℝ} {Wf : C → ℝ} {WJ WJs : J → ℝ} {WK WKs : K → ℝ}
    {T T' : ℝ → Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : ∀ c z, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ T s c z) (T' s c z) s)
    (hT' : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs (T' s) b) :
    IsContractBounded ρ pJ pK μC μJ μK Wf WJ WJs WK WKs (T 1 - T 0) b := by
  constructor
  · intro x
    have h := sum_mul_norm_sub_le_of_hasDerivAt (ι := C × K)
      (w := fun cy ↦ exp (ρ * dist (pJ x) (pK cy.2)) *
        |μC cy.1 / Wf cy.1 * (WJ x * μK cy.2 / WK cy.2)|) (fun _ ↦ by positivity)
      (f := fun cy s ↦ T s cy.1 (x, cy.2)) (f' := fun cy s ↦ T' s cy.1 (x, cy.2))
      (fun cy s hs ↦ hT _ _ s hs) (b := b) fun s hs ↦ by
        rw [Fintype.sum_prod_type]
        simpa only [mul_assoc] using (hT' s hs).1 x
    rw [Fintype.sum_prod_type] at h
    simpa only [Matrix.sub_apply, mul_assoc] using h
  · intro y
    have h := sum_mul_norm_sub_le_of_hasDerivAt (ι := C × J)
      (w := fun cx ↦ exp (ρ * dist (pJ cx.2) (pK y)) *
        |μC cx.1 / Wf cx.1 * (μJ cx.2 / WJs cx.2 * WKs y)|) (fun _ ↦ by positivity)
      (f := fun cx s ↦ T s cx.1 (cx.2, y)) (f' := fun cx s ↦ T' s cx.1 (cx.2, y))
      (fun cx s hs ↦ hT _ _ s hs) (b := b) fun s hs ↦ by
        rw [Fintype.sum_prod_type]
        simpa only [mul_assoc] using (hT' s hs).2 y
    rw [Fintype.sum_prod_type] at h
    simpa only [Matrix.sub_apply, mul_assoc] using h

/-! #### Contraction of an input slot -/

omit [Fintype I] [Fintype J] [Fintype C] in
/-- **Contracting an input slot is contracting the output slot of the rotated kernel**
`y ↦ ((c, x) ↦ T(c; x, y))`: `contractKernel μ_K T f = contractOut μ_K (rotated T) f`. -/
theorem contractKernel_eq_contractOut (μK : K → ℝ) (T : Matrix C (J × K) 𝕜) (f : K → 𝕜) :
    contractKernel μK T f = contractOut μK (of fun y (z : C × J) ↦ T z.1 (z.2, y)) f := by
  ext c x
  simp only [contractKernel, contractOut, of_apply, RCLike.real_smul_eq_coe_mul]

omit [Fintype I] in
/-- **Contraction of an input slot** (RS6 Lemma 3 with the input `y` contracted and the decay
between the output `c` and the input `x` that stays). The input-contracted norm of `T` is the
output-contracted norm (`Matrix.IsContractBounded`) of the rotated kernel
`y ↦ ((c, x) ↦ T(c; x, y))`: its two lines are
`sup_c ∑_{y,x} e^{ρ d(c,x)} |μ_K(y) W_Z(y)⁻¹ W_C(c) μ_J(x) W_J(x)⁻¹| ‖T(c; x, y)‖ ≤ b` and
`sup_x ∑_{y,c} e^{ρ d(c,x)} |μ_K(y) W_Z(y)⁻¹ μ_C(c) W_C⋆(c)⁻¹ W_J⋆(x)| ‖T(c; x, y)‖ ≤ b`. If
`W_Z(y) ‖f(y)‖ ≤ F`, then `contractKernel μ_K T f` is two-sided bounded by `F b`
(`Matrix.contractKernel_eq_contractOut`, `Matrix.IsContractBounded.isKernelBounded`). -/
theorem IsContractBounded.isKernelBounded_contractKernel {ρ : ℝ} {pC : C → P}
    {pJ : J → P} {μC : C → ℝ} {μJ : J → ℝ} {μK : K → ℝ} {WZ : K → ℝ} {WC WCs : C → ℝ}
    {WJ WJs : J → ℝ} {T : Matrix C (J × K) 𝕜} {b : ℝ≥0}
    (hT : IsContractBounded ρ pC pJ μK μC μJ WZ WC WCs WJ WJs
      (of fun y (z : C × J) ↦ T z.1 (z.2, y)) b) (hWZ : ∀ y, 0 < WZ y) {f : K → 𝕜} {F : ℝ≥0}
    (hf : ∀ y, WZ y * ‖f y‖ ≤ F) :
    IsKernelBounded ρ pC pJ μC μJ WC WCs WJ WJs (contractKernel μK T f) (F * b) := by
  rw [contractKernel_eq_contractOut]
  exact hT.isKernelBounded hWZ hf

end Bounds

/-! ### Kernels of maps at a fixed input -/

section FixedInput

variable [Fintype I] [Fintype J] [Fintype K] [Fintype C] [DecidableEq J] [DecidableEq K]

omit [Fintype I] [Fintype K] [Fintype C] [DecidableEq K] in
/-- **A map acts by its measured kernel**: `measuredApply μ K(T) q = T q`. -/
theorem measuredApply_measuredKernelOf {μ : J → ℝ} (hμ : ∀ z, μ z ≠ 0)
    (T : (J → 𝕜) →L[𝕜] (C → 𝕜)) (q : J → 𝕜) : measuredApply μ (measuredKernelOf μ T) q = T q := by
  funext c
  rw [apply_eq_sum_measuredKernelOf hμ T q c]
  simp only [measuredApply, smul_eq_mul]

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- **A map with a two-sided bounded kernel acts on scaled fields**: if `K(T)` is two-sided
bounded by `c` and `W_J(z) ‖q(z)‖ ≤ Q`, then `|W_C(x)| ‖(T q)(x)‖ ≤ c Q`. -/
theorem IsKernelBounded.mul_norm_apply_le {ρ : ℝ} (hρ : 0 ≤ ρ) {pC : C → P} {pJ : J → P}
    {μC : C → ℝ} {μJ : J → ℝ} {WC WCs : C → ℝ} {WJ WJs : J → ℝ} (hμJ : ∀ z, μJ z ≠ 0)
    (hWJ : ∀ z, 0 < WJ z) {T : (J → 𝕜) →L[𝕜] (C → 𝕜)} {c : ℝ≥0}
    (hT : IsKernelBounded ρ pC pJ μC μJ WC WCs WJ WJs (measuredKernelOf μJ T) c) {q : J → 𝕜}
    {Q : ℝ} (hQ : 0 ≤ Q) (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) (x : C) : |WC x| * ‖T q x‖ ≤ c * Q := by
  have h := hT.mul_norm_measuredApply_le hρ hWJ hQ hq x
  rwa [measuredApply_measuredKernelOf hμJ] at h

omit [Fintype I] in
/-- **The kernel of a bilinear map at a fixed first input** (the input-contracted norm,
`Matrix.IsContractBounded.isKernelBounded_contractKernel`): if the rotated three-index kernel
`y ↦ ((c, x) ↦ K(Φᵀ)(c; x, y))` is bounded for contractions of its output by `b` and
`W_Z(y) ‖f(y)‖ ≤ F`, then the kernel of `Φ f` is two-sided bounded by `F b`
(`Matrix.measuredKernelOf_apply_eq_contractKernel`). -/
theorem isKernelBounded_measuredKernelOf_apply {ρ : ℝ} {pC : C → P} {pJ : J → P} {μC : C → ℝ}
    {μJ : J → ℝ} {μK : K → ℝ} (hμK : ∀ y, μK y ≠ 0) {WZ : K → ℝ} {WC WCs : C → ℝ}
    {WJ WJs : J → ℝ} (Φ : (K → 𝕜) →L[𝕜] (J → 𝕜) →L[𝕜] (C → 𝕜)) {b : ℝ≥0}
    (hT : IsContractBounded ρ pC pJ μK μC μJ WZ WC WCs WJ WJs
      (of fun y (z : C × J) ↦ measuredKernelOf₂ μJ μK Φ.flip z.1 (z.2, y)) b)
    (hWZ : ∀ y, 0 < WZ y) {f : K → 𝕜} {F : ℝ≥0} (hf : ∀ y, WZ y * ‖f y‖ ≤ F) :
    IsKernelBounded ρ pC pJ μC μJ WC WCs WJ WJs (measuredKernelOf μJ (Φ f)) (F * b) := by
  rw [measuredKernelOf_apply_eq_contractKernel hμK μJ Φ f]
  exact hT.isKernelBounded_contractKernel hWZ hf

end FixedInput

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
    refine ⟨_, hs.congr_of_eventuallyEq (.of_forall fun B ↦ by
      simp only [measuredApplyT_apply_eq_sum_mul, of_apply]), fun h ↦ ?_⟩
    simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  choose L hL hLe using hc
  refine ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi'.2 fun z ↦ ?_, fun h ↦ ?_⟩
  · simpa using hL z
  · funext z
    rw [ContinuousLinearMap.pi_apply, hLe]
    simp only [Pi.add_apply, measuredApplyT_apply_eq_sum_mul, of_apply,
      ← Finset.sum_add_distrib]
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

/-- **The Hessian bound at radius `r`** (research note rs103 (6.4)–(6.7); auxiliary toward
T. Bałaban, CMP 102 (1985), 277, (189), NOT the source statement): if the field and the
linearising data are of the orders of rs103 (6.4)–(6.5) in the radius `r` — `‖A‖ ≤ r`, the kernel
of `D′(A)` bounded by `B r`, `‖D(A)‖ ≤ A_D r²`, the remainder tensor `T_r` by `D₃ r`, the
derivative `G₂` of `g₀` by `P₀ r`, `‖g₀(A)‖ ≤ N r²`, `‖J‖ ≤ α` — the Hessian kernel is two-sided
bounded by `r (C₀ + C₁ r)`, `C₀ = b_H α D₃ + 2 b_E B + b_E D₂ + P₀`,
`C₁ = b_F (A_D D₂ + B²) + b_H N D₂ + b_H B P₀` (`b_F` the bound of the quadratic form kernel,
rs103's `b_T`). The orders of the inputs on the source objects are owed (Divergences row
CMP102b-P4-C4). -/
theorem isKernelBounded_remainderHessian_mul_add {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pC : C → P} {μ : I → ℝ} {μC : C → ℝ} {WX WY : I → ℝ} {WC WCs : C → ℝ}
    (hWX : ∀ x, 0 < WX x) (hWY : ∀ x, 0 < WY x) (hWC : ∀ c, 0 < WC c) (hWCs : ∀ c, 0 < WCs c)
    {Hk Ek : Matrix I C 𝕜} {Fk : Matrix C C 𝕜} {Dk : Matrix C I 𝕜} {T Tr : Matrix C (I × I) 𝕜}
    {G₂ : Matrix I I 𝕜} {bH bE bF r α Bd Ad D₂ D₃ P₀ Nd : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC WX WY WC WCs Hk bH)
    (hE : IsKernelBounded ρ pI pC μ μC WY WX WC WCs Ek bE)
    (hF : IsKernelBounded ρ pC pC μC μC WCs WC WC WCs Fk bF)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs WX WY Dk (Bd * r))
    (hT : IsContractBounded ρ pI pI μC μ μ WCs WY WX WX WY T D₂)
    (hTr : IsContractBounded ρ pI pI μC μ μ WCs WY WX WX WY Tr (D₃ * r))
    (hG₂ : IsKernelBounded ρ pI pI μ μ WY WX WX WY G₂ (P₀ * r)) {J A g : I → 𝕜} {Dv : C → 𝕜}
    (hJ : ∀ x, WY x * ‖J x‖ ≤ α) (hA : ∀ x, WX x * ‖A x‖ ≤ r)
    (hDv : ∀ c, WC c * ‖Dv c‖ ≤ Ad * r ^ 2) (hg : ∀ x, WY x * ‖g x‖ ≤ Nd * r ^ 2) :
    IsKernelBounded ρ pI pI μ μ WY WX WX WY
      (remainderHessian μ μC Hk Ek Fk Dk T Tr J A g G₂ Dv)
      (r * ((bH * α * D₃ + 2 * bE * Bd + bE * D₂ + P₀) +
        (bF * (Ad * D₂ + Bd ^ 2) + bH * Nd * D₂ + bH * Bd * P₀) * r)) := by
  refine (isKernelBounded_remainderHessian hρ hWX hWY hWC hWCs hH hE hF hD hT hTr hG₂
    (Jb := α) (a := r) (d₀ := Ad * r ^ 2) (v₀ := Nd * r ^ 2) (by exact_mod_cast hJ)
    (by exact_mod_cast hA) (by exact_mod_cast hDv) (by exact_mod_cast hg)).mono (le_of_eq ?_)
  rw [← NNReal.coe_inj]
  push_cast
  ring

end Hessian

end Matrix
