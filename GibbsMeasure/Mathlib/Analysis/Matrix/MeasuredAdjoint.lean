/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction

/-!
# The transposed measured action is the adjoint for the measured pairings

A linear map `T : (J → 𝕜) →L[𝕜] (I → 𝕜)` of fields on finite index sets with measures `μ_I`,
`μ_J` acts by its measured kernel `K(T)(x, z) = μ_J(z)⁻¹ (T δ_z)(x)`
(`Matrix.measuredKernelOf`). Its adjoint for the measured pairings
`⟨g, h⟩_I = ∑_x μ_I(x) g(x) h(x)` and `⟨f, f'⟩_J = ∑_z μ_J(z) f(z) f'(z)` is the transposed
measured action of the same kernel, `(K(T)ᵀ g)(z) = ∑_x μ_I(x) K(T)(x, z) g(x)`
(`Matrix.measuredApplyT`):

* `Matrix.sum_mul_apply_eq_sum_mul_measuredApplyT_measuredKernelOf`:
  `∑_x μ_I(x) g(x) (T f)(x) = ∑_z μ_J(z) (K(T)ᵀ g)(z) f(z)`.

With `μ_I = η^d` the volume of a site of the lattice of spacing `η` in dimension `d` and `μ_J` the
volume `s(z)^d` of a block of side `s(z)` (or `η^d` again), these are the pairings of the fields
in physical units, and the paired line of `Matrix.IsKernelBounded` (the paired kernel
`μ_I(x) W_I⋆(x)⁻¹ W_J⋆(z) K(T)(x, z)`) bounds the physical adjoint `T⋆` of `T`
(`Matrix.IsKernelBounded.mul_norm_measuredApplyT_le`). No conversion of the measure is hidden:
the measure of the output pairing enters the transposed action, the measure of the input pairing
the kernel.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J] [DecidableEq J]

/-- **The transposed measured action of the measured kernel is the adjoint for the measured
pairings**: for real measures `μ_I`, `μ_J` with `μ_J` nowhere zero and a linear map `T` of fields,
`∑_x μ_I(x) g(x) (T f)(x) = ∑_z μ_J(z) (K(T)ᵀ g)(z) f(z)`, `K(T) = measuredKernelOf μ_J T` and
`K(T)ᵀ g = measuredApplyT μ_I K(T) g`. -/
theorem sum_mul_apply_eq_sum_mul_measuredApplyT_measuredKernelOf {μI : I → ℝ} {μJ : J → ℝ}
    (hμJ : ∀ z, μJ z ≠ 0) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) (g : I → 𝕜) (f : J → 𝕜) :
    ∑ x, (μI x : 𝕜) * (g x * T f x) =
      ∑ z, (μJ z : 𝕜) * (measuredApplyT μI (measuredKernelOf μJ T) g z * f z) := by
  have hT : T f = measuredApply μJ (measuredKernelOf μJ T) f := by
    funext x
    rw [apply_eq_sum_measuredKernelOf hμJ T f x, measuredApply_apply_eq_sum_mul]
    simp only [RCLike.real_smul_eq_coe_mul]
  rw [hT]
  exact sum_mul_measuredApply_eq μI μJ _ g f

end Matrix

/-- info:
'Matrix.sum_mul_apply_eq_sum_mul_measuredApplyT_measuredKernelOf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.sum_mul_apply_eq_sum_mul_measuredApplyT_measuredKernelOf
