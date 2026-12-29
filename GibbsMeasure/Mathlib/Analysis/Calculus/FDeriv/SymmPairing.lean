/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The derivative of a symmetric trace pairing

For a finite index set `β`, a symmetric matrix `Δ` (`Δᵀ = Δ`) with entries in `𝕜` and a linear
form `τ` on an algebra `A` with `τ (a b) = τ (b a)` (a trace), the pairing
`⟨X, Y⟩_Δ = τ (∑ i, X i * ∑ j, Δ i j • Y j)` of `A`-valued fields is symmetric, and the derivative
of the quadratic form `⟨Y, Y⟩_Δ` along a differentiable family `Y` is `δ ↦ 2 ⟨Y, Y′ δ⟩_Δ`.

* `Matrix.IsSymm.map_sum_mul_sum_smul_comm`: the symmetry of the pairing;
* `Matrix.IsSymm.hasFDerivAt_map_sum_mul_sum_smul`: the derivative of the quadratic form.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 β A : Type*} [Fintype β]

/-- **A symmetric matrix gives a symmetric trace pairing**: for `Δᵀ = Δ` and a linear form `τ`
with `τ (a b) = τ (b a)`, `τ (∑ i, X i * ∑ j, Δ i j • Y j) = τ (∑ i, Y i * ∑ j, Δ i j • X j)`. -/
theorem IsSymm.map_sum_mul_sum_smul_comm [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    {Δ : Matrix β β 𝕜} (hΔ : Δ.IsSymm) (τ : A →ₗ[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X Y : β → A) :
    τ (∑ i, X i * ∑ j, Δ i j • Y j) = τ (∑ i, Y i * ∑ j, Δ i j • X j) := by
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hτ, hΔ.apply]

/-- **The derivative of a symmetric quadratic trace form**: for `Δᵀ = Δ`, a continuous linear form
`τ` with `τ (a b) = τ (b a)` and a family `Y` of `A`-valued fields with derivative `Y′` at `x`, the
map `z ↦ τ (∑ i, Y z i * ∑ j, Δ i j • Y z j)` has at `x` a derivative `ℓ` with
`ℓ δ = 2 τ (∑ i, Y x i * ∑ j, Δ i j • Y′ δ j)`: the two terms of the product rule are equal by
`Matrix.IsSymm.map_sum_mul_sum_smul_comm`. -/
theorem IsSymm.hasFDerivAt_map_sum_mul_sum_smul [NontriviallyNormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Δ : Matrix β β 𝕜} (hΔ : Δ.IsSymm) (τ : A →L[𝕜] 𝕜) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {Y : E → β → A} {Y' : E →L[𝕜] β → A} {x : E} (hY : HasFDerivAt Y Y' x) :
    ∃ ℓ : E →L[𝕜] 𝕜, HasFDerivAt (fun z ↦ τ (∑ i, Y z i * ∑ j, Δ i j • Y z j)) ℓ x ∧
      ∀ δ, ℓ δ = 2 * τ (∑ i, Y x i * ∑ j, Δ i j • Y' δ j) := by
  have hi : ∀ i, HasFDerivAt (fun z ↦ Y z i) ((ContinuousLinearMap.proj i).comp Y') x :=
    hasFDerivAt_pi'.1 hY
  have hs : ∀ i, HasFDerivAt (fun z ↦ ∑ j, Δ i j • Y z j)
      (∑ j, Δ i j • (ContinuousLinearMap.proj j).comp Y') x :=
    fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ (hi j).fun_const_smul (Δ i j)
  have htot := HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (hi i).fun_mul' (hs i)
  refine ⟨_, τ.hasFDerivAt.comp x htot, fun δ ↦ ?_⟩
  have key := hΔ.map_sum_mul_sum_smul_comm τ.toLinearMap hτ (Y' δ) (Y x)
  simp only [ContinuousLinearMap.coe_coe] at key
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, op_smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_add_distrib, map_add, key, two_mul]

end Matrix
