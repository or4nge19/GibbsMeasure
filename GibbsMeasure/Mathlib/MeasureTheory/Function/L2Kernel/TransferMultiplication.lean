/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferReflection
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication

/-!
# Multiplication on the input of an integral operator

A multiplier on the lower configuration of a slab acts on the right of its transfer
operator. The kernel rule uses the existing essentially bounded multiplication operator.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {η : Measure Y}

/-- Multiplication on the input multiplies the second argument of the kernel.
No integrability of the individual kernel rows is needed for this identity. -/
theorem HasL2Kernel.comp_mulOfMemLpTop {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 η}
    {k : Y × X → ℂ} (hT : HasL2Kernel T k) (s : X → ℂ) (hs : MemLp s ∞ μ) :
    HasL2Kernel (T ∘L Lp.mulOfMemLpTop 2 μ s hs) fun p ↦ k p * s p.2 := by
  intro f
  filter_upwards [hT (Lp.mulOfMemLpTop 2 μ s hs f)] with y hy
  rw [ContinuousLinearMap.comp_apply, hy]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulOfMemLpTop s hs f] with x hx
  rw [hx, mul_assoc]

section Transfer

variable {Z S J : Type*} [MeasurableSpace Z] [MeasurableSpace S]
  [MeasurableSpace J] [Countable J]
  {ν : Measure S} {ζ : Measure Z} [SFinite ζ]

/-- An essentially bounded multiplier of the lower slab configuration is right
multiplication of the transfer operator. The transfer kernel itself need only be in L². -/
theorem transferOp_eq_comp_mulOfMemLpTop {g g' : Z → S → Z → Matrix J J ℂ}
    (s : Z × J → ℂ) (hs : MemLp s ∞ (ζ.prod Measure.count))
    (hrel : ∀ x w x' i' i, g' x w x' i' i = g x w x' i' i * s (x, i))
    (hK : MemLp (transferKernel ν g) 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count))) :
    transferOp ν ζ g' = transferOp ν ζ g ∘L Lp.mulOfMemLpTop 2
      (ζ.prod Measure.count) s hs := by
  have hk' : transferKernel ν g' = fun p ↦ transferKernel ν g p * s p.2 := by
    funext p
    simp only [transferKernel, hrel]
    exact integral_mul_const _ _
  have hm : MemLp (transferKernel ν g') 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hk']
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
      (by simpa only [eLpNorm_exponent_top hs.aestronglyMeasurable] using hs.eLpNorm_lt_top)
    have hCs : ∀ᵐ x ∂(ζ.prod Measure.count), ‖s x‖ ≤ (C : ℝ) :=
      hC.mono fun _ hx ↦ NNReal.coe_le_coe.mpr hx
    have hsp : MemLp (fun p : (Z × J) × (Z × J) ↦ s p.2) ∞
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) :=
      memLp_top_of_bound (hs.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd) (C : ℝ)
        (Measure.quasiMeasurePreserving_snd.ae hCs)
    exact hK.mul hsp
  have hR := (hasL2Kernel_transferOp_of_memLp hK).comp_mulOfMemLpTop s hs
  have hL := hasL2Kernel_transferOp_of_memLp hm
  rw [hk'] at hL
  exact hL.unique hR

end Transfer

end MeasureTheory
