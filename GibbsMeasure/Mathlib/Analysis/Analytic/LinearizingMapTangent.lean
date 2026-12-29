/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapMem

/-!
# Tangency of the linearising change

A strict derivative gives small Lipschitz constants for the nonlinear
remainder. The Picard limit is therefore of smaller order than the input.
Only straightening the constraint requires a right inverse. To preserve
a real subspace, it suffices that its preimage under the lift be closed.
-/

@[expose] public section

open Metric Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Local fixed point, size and invariant subspace for the same Picard iterates.
The ball in the target can be chosen with radius `c * ρ` for inputs of norm at most `ρ / 2`. -/
theorem HasStrictFDerivAt.eventually_linearizingMap_eq_and_norm_le
    {C : E → Y} (hC : HasStrictFDerivAt C (0 : E →L[ℂ] Y) 0)
    (h₀ : C 0 = 0) (H : Y →L[ℂ] E) (S : Submodule ℝ E)
    (hS : IsClosed (H ⁻¹' (S : Set E)))
    (hmem : ∀ᶠ z in 𝓝 0, z ∈ S → H (C z) ∈ S)
    {c : ℝ} (hc : 0 < c) (hcH : c * ‖H‖ ≤ 1 / 2) :
    ∀ᶠ x in 𝓝 0, let w := linearizingMap C H x
      w = C (x - H w) ∧ ‖w‖ ≤ 2 * c * ‖x‖ ∧ (x ∈ S → x - H w ∈ S) := by
  obtain ⟨U, hU, hL⟩ := hC.exists_lipschitzOnWith_of_nnnorm_lt ⟨c, hc.le⟩
    (by rw [nnnorm_zero]; exact hc)
  have lip (z : E) (hz : z ∈ U) (v : E) (hv : v ∈ U) :
      ‖C z - C v‖ ≤ c * ‖z - v‖ := lipschitzOnWith_iff_norm_sub_le.mp hL hz hv
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU hmem)
  let r := c * ρ
  have hr : 0 ≤ r := (mul_pos hc hρ).le
  filter_upwards [closedBall_mem_nhds (0 : E) (half_pos hρ)] with x hx
  have hb (w : Y) (hw : w ∈ closedBall (0 : Y) r) :
      x - H w ∈ closedBall (0 : E) ρ := by
    refine mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans ?_)
    have hh := (H.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (norm_nonneg _))
    unfold r at hh
    linarith only [hh, mem_closedBall_zero_iff.mp hx, mul_le_mul_of_nonneg_right hcH hρ.le]
  have maps (w) (hw : w ∈ closedBall (0 : Y) r) : C (x - H w) ∈ closedBall (0 : Y) r := by
    have h := lip _ (hball (hb w hw)).1 0 (mem_of_mem_nhds hU)
    rw [h₀, sub_zero, sub_zero] at h
    exact mem_closedBall_zero_iff.mpr (h.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hb w hw)) hc.le))
  have hl (w) (hw : w ∈ closedBall (0 : Y) r) (v) (hv : v ∈ closedBall (0 : Y) r) :
      ‖C (x - H w) - C (x - H v)‖ ≤ (1 / 2 : ℝ) * ‖w - v‖ := by
    refine (lip _ (hball (hb w hw)).1 _ (hball (hb v hv)).1).trans ?_
    rw [show x - H w - (x - H v) = -(H (w - v)) by rw [map_sub]; abel, norm_neg]
    refine (mul_le_mul_of_nonneg_left (H.le_opNorm _) hc.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcH (norm_nonneg _)
  obtain ⟨w, hw, hf, -, -⟩ := exists_unique_fixedPoint_closedBall
    (S := fun w ↦ C (x - H w)) hr (by norm_num) (by norm_num) maps hl
  have eq := (linearizingMap_eq_of_contraction (C := C) (h := H) (B := x) (θ := 1/2)
    hr (by norm_num) (by norm_num) maps hl hw hf.symm).1
  dsimp only
  rw [eq]
  refine ⟨hf.symm, ?_, ?_⟩
  · have h := lip _ (hball (hb w hw)).1 0 (mem_of_mem_nhds hU)
    rw [h₀, sub_zero, sub_zero, show C (x - H w) = w from hf] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl (H.le_opNorm _))) hc.le)
    linarith only [hh, mul_le_mul_of_nonneg_right hcH (norm_nonneg w)]
  intro hxs
  apply S.sub_mem hxs
  rw [← eq]
  exact (linearizingMap_mem_of_contraction (C := C) (h := H) (B := x) (θ := 1/2)
    hr (by norm_num) (by norm_num) maps hl hw hf.symm (hS.inter isClosed_closedBall)
    ⟨by simp, mem_closedBall_self hr⟩
    (fun v hv ↦ ⟨(hball (hb v hv.2)).2 (S.sub_mem hxs hv.1), maps v hv.2⟩)).1

/-- Invariance only needs a small local Lipschitz constant for the remainder.
No splitting of the derivative is used. Closedness is needed only in the lift. -/
theorem HasStrictFDerivAt.eventually_sub_linearizingMap_mem
    {C : E → Y} (hC : HasStrictFDerivAt C (0 : E →L[ℂ] Y) 0)
    (h₀ : C 0 = 0) (H : Y →L[ℂ] E) (S : Submodule ℝ E)
    (hS : IsClosed (H ⁻¹' (S : Set E)))
    (hmem : ∀ᶠ z in 𝓝 0, z ∈ S → H (C z) ∈ S) :
    ∀ᶠ x in 𝓝 0, x ∈ S → x - H (linearizingMap C H x) ∈ S := by
  let c := (1 / 2 : ℝ) / (‖H‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  have hcH : c * ‖H‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : ‖H‖ + 1 ≠ 0))
  exact (hC.eventually_linearizingMap_eq_and_norm_le h₀ H S hS hmem hc hcH).mono
    fun _ h ↦ h.2.2

/-- The derivative plus splitting are enough for the actual straightening identity. -/
theorem HasStrictFDerivAt.hasFDerivAt_sub_linearizingMap_zero
    {F : E → Y} {Q : E →L[ℂ] Y} (hF : HasStrictFDerivAt F Q 0)
    (h₀ : F 0 = 0) (H : Y →L[ℂ] E) (hH : ∀ w, Q (H w) = w) :
    let D := linearizingMap (fun x ↦ F x - Q x) H
    let χ := fun x ↦ x - H (D x)
    χ 0 = 0 ∧ HasFDerivAt χ (1 : E →L[ℂ] E) 0 ∧ ∀ᶠ x in 𝓝 0, F (χ x) = Q x := by
  intro D χ
  have est (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in 𝓝 0,
      D x = F (χ x) - Q (χ x) ∧ ‖D x‖ ≤ ε * ‖x‖ := by
    let c := min (ε / 2) ((1 / 2 : ℝ) / (‖H‖ + 1))
    have hc : 0 < c := by unfold c; positivity
    have hcH : c * ‖H‖ ≤ 1 / 2 := by
      refine (mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      exact div_mul_cancel₀ _ (by positivity)
    have hC : HasStrictFDerivAt (fun z ↦ F z - Q z) (0 : E →L[ℂ] Y) 0 :=
      (hF.sub Q.hasStrictFDerivAt).congr_fderiv (sub_self _)
    have h := hC.eventually_linearizingMap_eq_and_norm_le (by simp [h₀]) H
      ⊤ (by simp) (by simp) hc hcH
    filter_upwards [h] with x hx
    refine ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    linarith only [show c ≤ ε / 2 from min_le_left _ _]
  have hD₀ : D 0 = 0 := norm_le_zero_iff.mp (by simpa using (est 1 one_pos).self_of_nhds.2)
  have hd : HasFDerivAt D (0 : E →L[ℂ] Y) 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [est ε hε] with x hx
    simpa [hD₀] using hx.2
  refine ⟨by simp [χ, hD₀], ?_, ?_⟩
  · have h := (hasFDerivAt_id (0 : E)).sub (H.hasFDerivAt.comp 0 hd)
    rw [ContinuousLinearMap.comp_zero, sub_zero] at h
    exact h
  · filter_upwards [est 1 one_pos] with x hx
    have hq : Q (χ x) = Q x - D x := by rw [show χ x = x - H (D x) from rfl, map_sub, hH]
    rw [← (eq_sub_iff_add_eq.mp hx.1), hq]
    abel
