/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Analytic
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# Holomorphy of the local cluster terms in several complex parameters

If the activities `w x : E → 𝔸` of the polymers of a finite family `Λ`, with values in a complex
Banach algebra, are holomorphic on an open subset `U` of a finite-dimensional complex normed
space and bounded there by a majorant `κ` whose absolute local terms are summable, then every
local term `u ↦ G.localClusterSum supp (w · u) Λ Y` is analytic on `U`
(`SimpleGraph.analyticOnNhd_localClusterSum_of_summable_of_finiteDimensional`): it is bounded by
the absolute local sum, and holomorphic on every complex line by the one-parameter statement
`SimpleGraph.differentiableOn_localClusterSum_of_summable`, so Osgood's lemma for locally bounded
maps (`analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul`) applies.

Home: `GibbsMeasure/Mathlib/Combinatorics/SimpleGraph/ClusterExpansion/Analytic.lean`, after
`SimpleGraph.differentiableOn_localClusterSum_of_summable`. The `_of_finiteDimensional` names keep
the one-parameter names free, as in `GibbsMeasure/Mathlib/Analysis/Complex/Osgood.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} {B : Type*} [DecidableEq B] (supp : α → Finset B)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- **Analyticity of the local terms under a summable majorant, several parameters**: if the
activities of the polymers of `Λ` are holomorphic on an open subset `U` of a finite-dimensional
complex normed space, with values in a complex Banach algebra, and bounded there by `κ`, and the
absolute local terms of `κ` are summable, then `u ↦ G.localClusterSum supp (w · u) Λ Y` is
analytic on `U`. -/
theorem analyticOnNhd_localClusterSum_of_summable_of_finiteDimensional {U : Set E}
    (hU : IsOpen U) {w : α → E → 𝔸} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) {κ : α → ℝ}
    (hw : ∀ x ∈ Λ, ∀ u ∈ U, ‖w x u‖ ≤ κ x) (Y : Finset B)
    (hs : Summable (G.localClusterTermAbs supp κ Λ Y)) :
    AnalyticOnNhd ℂ (fun u ↦ G.localClusterSum supp (fun x ↦ w x u) Λ Y) U := by
  refine analyticOnNhd_of_locallyBounded_of_differentiableAt_add_smul hU (fun u hu ↦ ?_)
    fun u hu v ↦ ?_
  · refine ⟨∑' n, G.localClusterTermAbs supp κ Λ Y n,
      eventually_of_mem (hU.mem_nhds hu) fun u' hu' ↦ ?_⟩
    exact tsum_of_norm_bounded hs.hasSum fun n ↦
      G.norm_localClusterTerm_le_abs supp (fun x hx ↦ hw x hx u' hu') Y n
  · have hl : Differentiable ℂ fun t : ℂ ↦ u + t • v :=
      (differentiable_const u).add (differentiable_id.smul_const v)
    have hV : IsOpen {t : ℂ | u + t • v ∈ U} := hU.preimage hl.continuous
    have h0 : (0 : ℂ) ∈ {t : ℂ | u + t • v ∈ U} := by simpa using hu
    exact (differentiableOn_localClusterSum_of_summable (G := G) supp hV
      (w := fun x t ↦ w x (u + t • v)) (fun x hx ↦ (hdiff x hx).comp hl.differentiableOn
        fun t ht ↦ ht) (fun x hx t ht ↦ hw x hx _ ht) Y hs).differentiableAt (hV.mem_nhds h0)

/-- **Holomorphy of the local terms under a summable majorant, several parameters**: the
differentiable form of `analyticOnNhd_localClusterSum_of_summable_of_finiteDimensional`. -/
theorem differentiableOn_localClusterSum_of_summable_of_finiteDimensional {U : Set E}
    (hU : IsOpen U) {w : α → E → 𝔸} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) {κ : α → ℝ}
    (hw : ∀ x ∈ Λ, ∀ u ∈ U, ‖w x u‖ ≤ κ x) (Y : Finset B)
    (hs : Summable (G.localClusterTermAbs supp κ Λ Y)) :
    DifferentiableOn ℂ (fun u ↦ G.localClusterSum supp (fun x ↦ w x u) Λ Y) U :=
  (analyticOnNhd_localClusterSum_of_summable_of_finiteDimensional supp hU hdiff hw Y
    hs).differentiableOn

end SimpleGraph
