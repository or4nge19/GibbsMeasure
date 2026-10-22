/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A difference localised by a partition of unity

The first localisation of T. Bałaban, *Renormalization group approach to lattice gauge field
theories I*, CMP 109 (1987), (3.4). Let `F` be differentiable along the segment `[0, H]`, with
derivative continuous along it.

* `sub_eq_integral_fderiv_apply`: `F H - F 0 = ∫₀¹ F′(t H) H dt`.
* `sub_eq_sum_integral_fderiv_apply`: for continuous linear maps `P_i` summing to the identity,
  `F H - F 0 = ∑_i ∫₀¹ F′(t H) (P_i H) dt`. In CMP 109, `P_□` is multiplication by the function
  `ζ_□` of a partition of unity.
* `hasDerivAt_comp_add_smul`: each integrand is the derivative
  `d/ds F(t H + s P_i H)` at `s = 0`, which is Bałaban's `d/dt_□ F((t + t_□ ζ_□) H)` at `t_□ = 0`.
-/

@[expose] public section

open Set intervalIntegral

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- The derivative of `t ↦ F(a + t v)` is `F′(a + t v) v`. -/
theorem hasDerivAt_comp_add_smul {F : E → G} {a v : E} {t : ℝ}
    (hF : DifferentiableAt ℝ F (a + t • v)) :
    HasDerivAt (fun s : ℝ ↦ F (a + s • v)) (fderiv ℝ F (a + t • v) v) t := by
  have h : HasDerivAt (fun s : ℝ ↦ a + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  exact hF.hasFDerivAt.comp_hasDerivAt t h

/-- **The difference along a segment**: `F H - F 0 = ∫₀¹ F′(t H) H dt`. -/
theorem sub_eq_integral_fderiv_apply {F : E → G} {H : E}
    (hF : ∀ t ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ F (t • H))
    (hc : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (t • H)) (uIcc 0 1)) :
    F H - F 0 = ∫ t in (0 : ℝ)..1, fderiv ℝ F (t • H) H := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F (s • H)) (fderiv ℝ F (t • H) H) t := fun t ht ↦ by
    have h := hasDerivAt_comp_add_smul (a := 0) (v := H) (t := t) (by simpa using hF t ht)
    simpa using h
  have hi : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ F (t • H) H) MeasureTheory.volume 0 1 :=
    (hc.clm_apply continuousOn_const).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hd hi, one_smul, zero_smul]

/-- **The first localisation** (CMP 109 (3.4)): for continuous linear maps `P_i` summing to the
identity, `F H - F 0 = ∑_i ∫₀¹ F′(t H) (P_i H) dt`. -/
theorem sub_eq_sum_integral_fderiv_apply {κ : Type*} (s : Finset κ) (P : κ → E →L[ℝ] E)
    (hP : ∑ i ∈ s, P i = ContinuousLinearMap.id ℝ E) {F : E → G} {H : E}
    (hF : ∀ t ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ F (t • H))
    (hc : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (t • H)) (uIcc 0 1)) :
    F H - F 0 = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, fderiv ℝ F (t • H) (P i H) := by
  have hH : H = ∑ i ∈ s, P i H := by
    rw [← _root_.sum_apply, hP, ContinuousLinearMap.id_apply]
  have hsplit : ∀ t : ℝ, fderiv ℝ F (t • H) H = ∑ i ∈ s, fderiv ℝ F (t • H) (P i H) :=
    fun t ↦ (congrArg (fderiv ℝ F (t • H)) hH).trans (map_sum _ _ _)
  rw [sub_eq_integral_fderiv_apply hF hc]
  simp_rw [hsplit]
  refine integral_finsetSum fun i _ ↦ ?_
  exact (hc.clm_apply continuousOn_const).intervalIntegrable
