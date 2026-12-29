/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Partial derivatives of jointly analytic functions are analytic in the parameter

* `AnalyticAt.analyticAt_fderiv_fderiv_prodMk_apply`: for `G : ℝ × E → F` analytic at `(0, 0)`
  and directions `Y₁`, `Y₂`, the second derivative of `Z ↦ G(s, Z)` at `0` in the directions
  `Y₁`, `Y₂` is analytic in `s` at `0`.
-/

@[expose] public section

open Filter Topology

/-- **The second partial derivative of a jointly analytic function is analytic in the parameter**:
if `G : ℝ × E → F` is analytic at `(0, 0)`, then for all directions `Y₁`, `Y₂` the second
derivative in the second variable at `0`, `s ↦ D²_Z G(s, ·)(0)(Y₁, Y₂)`, is analytic at `0`: for
`s` near `0` it is `D²G(s, 0)((0, Y₁), (0, Y₂))` (the chain rule along `Z ↦ (s, Z)` on a
neighbourhood where `G` is analytic), and `D²G` is analytic (`AnalyticAt.fderiv`). -/
theorem AnalyticAt.analyticAt_fderiv_fderiv_prodMk_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : ℝ × E → F} (hG : AnalyticAt ℝ G (0, 0)) (Y₁ Y₂ : E) :
    AnalyticAt ℝ (fun s ↦ fderiv ℝ (fderiv ℝ (fun Z ↦ G (s, Z))) 0 Y₁ Y₂) 0 := by
  have hG2 : AnalyticAt ℝ (fderiv ℝ (fderiv ℝ G)) (0, 0) := hG.fderiv.fderiv
  have h₁ : AnalyticAt ℝ
      (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ G) ((s, 0) : ℝ × E) (0, Y₁) (0, Y₂)) 0 := by
    have h₄ : AnalyticAt ℝ (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ G) ((s, 0) : ℝ × E)) 0 :=
      hG2.comp_of_eq (f := fun s : ℝ ↦ ((s, 0) : ℝ × E)) (analyticAt_id.prod analyticAt_const) rfl
    have h₅ : AnalyticAt ℝ (fun T : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] F ↦ T (0, Y₁) (0, Y₂))
        (fderiv ℝ (fderiv ℝ G) ((0 : ℝ), (0 : E))) :=
      (((ContinuousLinearMap.apply ℝ F ((0, Y₂) : ℝ × E)).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] F) ((0, Y₁) : ℝ × E))).analyticAt _).congr
          (Eventually.of_forall fun _ ↦ rfl)
    exact h₅.comp_of_eq h₄ rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hG.eventually_analyticAt
  refine h₁.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  have hs' : dist s 0 < δ := hs
  have hloc : ∀ᶠ Z in 𝓝 (0 : E), fderiv ℝ (fun Z ↦ G (s, Z)) Z =
      (fderiv ℝ G (s, Z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with Z hZ
    have hA : AnalyticAt ℝ G (s, Z) := hball (by rw [Prod.dist_eq]; exact max_lt hs' hZ)
    exact (hA.differentiableAt.hasFDerivAt.comp Z (hasFDerivAt_prodMk_right s Z)).fderiv
  have hA0 : AnalyticAt ℝ G (s, 0) :=
    hball (by rw [Prod.dist_eq, dist_self]; exact max_lt hs' hδ)
  have h1 : HasFDerivAt (fun Z : E ↦ fderiv ℝ G (s, Z))
      ((fderiv ℝ (fderiv ℝ G) (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) 0 :=
    hA0.fderiv.differentiableAt.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right s (0 : E))
  have hD := h1.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ E) (0 : E))
  rw [Filter.EventuallyEq.fderiv_eq hloc, hD.fderiv]
  simp


/-- info:
'AnalyticAt.analyticAt_fderiv_fderiv_prodMk_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticAt.analyticAt_fderiv_fderiv_prodMk_apply
