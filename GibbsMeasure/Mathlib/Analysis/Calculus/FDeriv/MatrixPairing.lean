/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Matrix.Mul

/-!
# The derivative of a matrix trace pairing

For a finite index set `β`, a matrix `Δ` with entries in `𝕜` and a continuous linear form `τ` on a
normed algebra `A`, the pairing `⟨X, Y⟩_Δ = τ (∑ i, X i * ∑ j, Δ i j • Y j)` of `A`-valued fields
is bilinear; along differentiable families `X`, `Y` its derivative is the product rule
`δ ↦ ⟨X, Y′ δ⟩_Δ + ⟨X′ δ, Y⟩_Δ` (`Matrix.hasFDerivAt_map_sum_mul_sum_smul`; no symmetry of `Δ`
and no trace property of `τ` is used; for a symmetric `Δ` and a trace see
`Matrix.IsSymm.hasFDerivAt_map_sum_mul_sum_smul`).
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 β A : Type*} [Fintype β]

/-- **The derivative of a matrix trace pairing** (the product rule): for families `X`, `Y` of
`A`-valued fields with derivatives `X′`, `Y′` at `x`, the map
`z ↦ τ (∑ i, X z i * ∑ j, Δ i j • Y z j)` has at `x` a derivative `ℓ` with
`ℓ δ = τ (∑ i, X x i * ∑ j, Δ i j • Y′ δ j) + τ (∑ i, X′ δ i * ∑ j, Δ i j • Y x j)`. -/
theorem hasFDerivAt_map_sum_mul_sum_smul [NontriviallyNormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Δ : Matrix β β 𝕜) (τ : A →L[𝕜] 𝕜) {X Y : E → β → A} {X' Y' : E →L[𝕜] β → A} {x : E}
    (hX : HasFDerivAt X X' x) (hY : HasFDerivAt Y Y' x) :
    ∃ ℓ : E →L[𝕜] 𝕜, HasFDerivAt (fun z ↦ τ (∑ i, X z i * ∑ j, Δ i j • Y z j)) ℓ x ∧
      ∀ δ, ℓ δ = τ (∑ i, X x i * ∑ j, Δ i j • Y' δ j) +
        τ (∑ i, X' δ i * ∑ j, Δ i j • Y x j) := by
  have hiX : ∀ i, HasFDerivAt (fun z ↦ X z i) ((ContinuousLinearMap.proj i).comp X') x :=
    hasFDerivAt_pi'.1 hX
  have hiY : ∀ i, HasFDerivAt (fun z ↦ Y z i) ((ContinuousLinearMap.proj i).comp Y') x :=
    hasFDerivAt_pi'.1 hY
  have hs : ∀ i, HasFDerivAt (fun z ↦ ∑ j, Δ i j • Y z j)
      (∑ j, Δ i j • (ContinuousLinearMap.proj j).comp Y') x :=
    fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ (hiY j).fun_const_smul (Δ i j)
  have htot := HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (hiX i).fun_mul' (hs i)
  refine ⟨_, τ.hasFDerivAt.comp x htot, fun δ ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, op_smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_add_distrib, map_add]

end Matrix
