/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniqueness of continuous operator-valued kernels

On a finite-dimensional real vector space with a locally finite measure that charges every
nonempty open set, a jointly continuous bounded kernel `k : V → V → (F →L[ℂ] F)` is determined
everywhere by the almost-everywhere values of its kernel integrals on `L²(μ; F)`
(`MeasureTheory.eq_of_ae_eq_integral_apply_of_continuous`). This is the uniqueness of "the
continuous kernel" of an operator; Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero`
supplies the slice argument and `Continuous.ae_eq_iff_eq` the passage from almost every point to
every point.
-/

@[expose] public section

open Filter

namespace MeasureTheory

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **A continuous bounded operator-valued kernel is determined by its integral operator**:
if `k₁, k₂ : V → V → (F →L[ℂ] F)` are jointly continuous and bounded, and for every `ψ ∈ L²(μ; F)`
the kernel integrals `x ↦ ∫ kᵢ(x, y) ψ(y) dμ(y)` agree `μ`-almost everywhere, then `k₁ = k₂`
everywhere. The test vectors are `y ↦ g(y) v` with `g` smooth and compactly supported, so no
integrability of the kernels against general `L²` vectors is used. -/
theorem eq_of_ae_eq_integral_apply_of_continuous {k₁ k₂ : V → V → F →L[ℂ] F}
    (h₁ : Continuous (Function.uncurry k₁)) (h₂ : Continuous (Function.uncurry k₂))
    {C₁ C₂ : ℝ} (hb₁ : ∀ x y, ‖k₁ x y‖ ≤ C₁) (hb₂ : ∀ x y, ‖k₂ x y‖ ≤ C₂)
    (h : ∀ ψ : Lp F 2 μ,
      (fun x ↦ ∫ y, k₁ x y (ψ y) ∂μ) =ᵐ[μ] fun x ↦ ∫ y, k₂ x y (ψ y) ∂μ) :
    k₁ = k₂ := by
  have hsupp (g : V → ℝ) (hgs : HasCompactSupport g) (v : F) :
      HasCompactSupport fun y ↦ (g y : ℂ) • v :=
    (hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ) • v) (by simp))
  have hcg (g : V → ℝ) (hg : Continuous g) (v : F) : Continuous fun y ↦ (g y : ℂ) • v := by
    fun_prop
  have hcomp (k : V → V → F →L[ℂ] F) (hk : Continuous (Function.uncurry k)) (x : V) :
      Continuous (k x) :=
    hk.comp (continuous_const.prodMk continuous_id)
  have hint (k : V → V → F →L[ℂ] F) (hk : Continuous (Function.uncurry k)) (C : ℝ)
      (hb : ∀ x y, ‖k x y‖ ≤ C) (g : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
      (v : F) (x : V) : Integrable (fun y ↦ k x y ((g y : ℂ) • v)) μ := by
    refine Integrable.mono' (((hcg g hg v).integrable_of_hasCompactSupport
      (hsupp g hgs v)).norm.const_mul C)
      ((hcomp k hk x).clm_apply (hcg g hg v)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    exact ((k x y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _))
  have hcont (k : V → V → F →L[ℂ] F) (hk : Continuous (Function.uncurry k)) (C : ℝ)
      (hb : ∀ x y, ‖k x y‖ ≤ C) (g : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
      (v : F) : Continuous fun x ↦ ∫ y, k x y ((g y : ℂ) • v) ∂μ := by
    refine continuous_of_dominated (bound := fun y ↦ C * ‖(g y : ℂ) • v‖)
      (fun x ↦ ((hcomp k hk x).clm_apply (hcg g hg v)).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ ?_)
      (((hcg g hg v).integrable_of_hasCompactSupport (hsupp g hgs v)).norm.const_mul C)
      (ae_of_all _ fun y ↦ ?_)
    · exact ((k x y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _))
    · exact (hk.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hall (g : V → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (v : F) (x : V) :
      ∫ y, k₁ x y ((g y : ℂ) • v) ∂μ = ∫ y, k₂ x y ((g y : ℂ) • v) ∂μ := by
    have hm : MemLp (fun y ↦ (g y : ℂ) • v) 2 μ :=
      (hcg g hg v).memLp_of_hasCompactSupport (hsupp g hgs v)
    have e := h (hm.toLp _)
    have e₁ (k : V → V → F →L[ℂ] F) : (fun x ↦ ∫ y, k x y ((hm.toLp _ : Lp F 2 μ) y) ∂μ) =
        fun x ↦ ∫ y, k x y ((g y : ℂ) • v) ∂μ :=
      funext fun x ↦ integral_congr_ae (hm.coeFn_toLp.mono fun y hy ↦ congrArg (k x y) hy)
    rw [e₁, e₁] at e
    exact congrFun ((Continuous.ae_eq_iff_eq μ (hcont k₁ h₁ C₁ hb₁ g hg hgs v)
      (hcont k₂ h₂ C₂ hb₂ g hg hgs v)).1 e) x
  funext x y
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hf : Continuous fun y ↦ k₁ x y v - k₂ x y v :=
    ((hcomp k₁ h₁ x).clm_apply continuous_const).sub ((hcomp k₂ h₂ x).clm_apply continuous_const)
  have hae : ∀ᵐ y ∂μ, k₁ x y v - k₂ x y v = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hgs ↦ ?_
    have hpt (y : V) : g y • (k₁ x y v - k₂ x y v) =
        k₁ x y ((g y : ℂ) • v) - k₂ x y ((g y : ℂ) • v) := by
      rw [map_smul, map_smul, ← smul_sub, Complex.coe_smul]
    simp_rw [hpt]
    rw [integral_sub (hint k₁ h₁ C₁ hb₁ g hg.continuous hgs v x)
      (hint k₂ h₂ C₂ hb₂ g hg.continuous hgs v x), hall g hg.continuous hgs v x, sub_self]
  exact sub_eq_zero.1 (congrFun ((Continuous.ae_eq_iff_eq μ hf continuous_const).1 hae) y)

end MeasureTheory
