/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel

/-!
# Scalar multiplication of kernel operators

Scalar multiplication of a bounded operator multiplies its integral kernel by the same scalar.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- A scalar multiple of an operator with a kernel has the scaled kernel. -/
theorem HasL2Kernel.smul {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ₁ : Measure X} {μ₂ : Measure Y} {K : Lp ℂ 2 μ₁ →L[ℂ] Lp ℂ 2 μ₂}
    {k : Y × X → ℂ} (hK : HasL2Kernel K k) (a : ℂ) :
    HasL2Kernel (a • K) fun p ↦ a * k p := by
  intro g
  change ((a • K g : Lp ℂ 2 μ₂) : Y → ℂ) =ᵐ[μ₂] _
  filter_upwards [hK g, Lp.coeFn_smul a (K g)] with y hy hs
  rw [hs, Pi.smul_apply, hy, smul_eq_mul, ← integral_const_mul]
  simp only [mul_assoc]

end MeasureTheory
