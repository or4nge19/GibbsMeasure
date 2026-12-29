/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.WeakIntegral
public import Mathlib.Analysis.Convolution

/-!
# Convolution and weak integrals of operator representations

Integrating a uniformly bounded, weakly measurable additive representation carries
convolution to operator composition. The proof uses weak Fubini and the measure-preserving
shear, so it requires no measurability in the operator norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Convolution

namespace ContinuousLinearMap

/-- Integration of a uniformly bounded additive operator representation preserves convolution. -/
theorem weakIntegral_smul_convolution
    {G 𝕜 H : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddRightInvariant] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : G → H →L[𝕜] H} (hadd : ∀ x y, T (x + y) = T x ∘L T y)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C)
    (hm : ∀ v w, StronglyMeasurable fun x ↦ ⟪v, T x w⟫_𝕜)
    {f g : G → 𝕜} (hf : Integrable f μ) (hg : Integrable g μ) :
    weakIntegral μ (fun x ↦ (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) x • T x) =
      weakIntegral μ (fun x ↦ f x • T x) ∘L
        weakIntegral μ (fun x ↦ g x • T x) := by
  have hInt (a : G → 𝕜) (ha : Integrable a μ) :
      WeakIntegrable (fun x ↦ a x • T x) μ := by
    refine .of_bound (ha.norm.mul_const C) (ae_of_all _ fun x ↦ ?_) fun v w ↦ ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    · simp only [_root_.smul_apply, inner_smul_right]
      exact ha.aestronglyMeasurable.mul (hm v w).aestronglyMeasurable
  have hconv := hInt _ (hf.integrable_convolution (ContinuousLinearMap.mul 𝕜 𝕜) hg)
  have hprod : WeakIntegrable (fun p : G × G ↦ (f p.1 * g p.2) • T (p.1 + p.2))
      (μ.prod μ) := by
    refine .of_bound ((hf.mul_prod hg).norm.mul_const C)
      (ae_of_all _ fun p ↦ ?_) fun v w ↦ ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · simp only [_root_.smul_apply, inner_smul_right]
      exact (hf.mul_prod hg).aestronglyMeasurable.mul
        (((hm v w).comp_measurable measurable_add).aestronglyMeasurable)
  have heq (p : G × G) : (f p.1 • T p.1) ∘L (g p.2 • T p.2) =
      (f p.1 * g p.2) • T (p.1 + p.2) := by
    rw [hadd, smul_comp, comp_smul, smul_smul]
  have hcomp := weakIntegral_comp_weakIntegral (hInt f hf) (hInt g hg) (fun v w ↦ by
    simpa only [← comp_apply, heq] using hprod.aestronglyMeasurable_inner v w)
  simp only [heq] at hcomp
  refine (eq_weakIntegral_of_inner hprod fun v w ↦ ?_).trans hcomp.symm
  rw [inner_weakIntegral hconv]
  simp only [_root_.smul_apply, inner_smul_right]
  let F := fun p : G × G ↦ f p.1 * g (p.2 - p.1) * ⟪v, T p.2 w⟫_𝕜
  have hS : MeasurePreserving (MeasurableEquiv.shearAddRight G) (μ.prod μ) (μ.prod μ) := by
    convert measurePreserving_prod_add_right μ μ using 1
    exact funext fun p ↦ congrArg (Prod.mk p.1) (add_comm p.1 p.2)
  have hshear : (∫ p, F (p.1, p.1 + p.2) ∂μ.prod μ) = ∫ p, F p ∂μ.prod μ := by
    exact hS.integral_comp'
      (f := MeasurableEquiv.shearAddRight G) F
  have hFin : Integrable F (μ.prod μ) := by
    have hFcomp : Integrable (fun p : G × G ↦ F (p.1, p.1 + p.2)) (μ.prod μ) := by
      simpa only [F, add_sub_cancel_left, _root_.smul_apply, inner_smul_right]
        using hprod.integrable_inner v w
    exact (hS.integrable_comp_emb
      (MeasurableEquiv.shearAddRight G).measurableEmbedding).mp hFcomp
  calc
    (∫ x, (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) x * ⟪v, T x w⟫_𝕜 ∂μ) =
        ∫ x, ∫ y, F (y, x) ∂μ ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) x * ⟪v, T x w⟫_𝕜 = _
        rw [convolution_def, ← integral_mul_const]
        rfl
    _ = ∫ p, F p ∂μ.prod μ := (integral_prod_symm _ hFin).symm
    _ = ∫ p, f p.1 * g p.2 * ⟪v, T (p.1 + p.2) w⟫_𝕜 ∂μ.prod μ := by
      rw [← hshear]
      simp only [F, add_sub_cancel_left]
end ContinuousLinearMap
