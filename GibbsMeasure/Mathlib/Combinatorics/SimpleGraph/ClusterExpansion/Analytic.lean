/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Local
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic dependence of the cluster series on the activities

If the activities `w x : E → ℂ` of the polymers of a finite family `Λ` are analytic on an open
subset `U` of a complex normed space `E` and dominated there by a majorant `κ` satisfying the
Kotecký–Preiss criterion, then the cluster series `u ↦ ∑ₙ G.clusterTerm (w · u) Λ n` and every
local term `u ↦ G.localClusterSum supp (w · u) Λ Y` are analytic on `U`: each order is a
polynomial in the activities, and the orders are dominated, uniformly on `U`, by the summable
cluster weights `G.clusterWeight κ Λ Λ n` (Weierstrass' theorem, `analyticOnNhd_tsum_of_summable`
in several variables, `Complex.differentiableOn_tsum_of_summable_norm` in one).

* `SimpleGraph.KoteckyPreissCriterion.analyticOnNhd_tsum_clusterTerm`,
  `SimpleGraph.KoteckyPreissCriterion.analyticOnNhd_localClusterSum`: several parameters;
* `SimpleGraph.KoteckyPreissCriterion.differentiableOn_tsum_clusterTerm`,
  `SimpleGraph.KoteckyPreissCriterion.differentiableOn_localClusterSum`: one parameter, for
  activities only differentiable on `U ⊆ ℂ` (the local terms for activities in a complex Banach
  algebra);
* `SimpleGraph.differentiableOn_localClusterSum_of_summable`: one parameter, activities in a
  complex Banach algebra, under any majorant whose absolute local terms are summable;
* `SimpleGraph.norm_clusterTerm_le_clusterWeight`: the uniform domination of each order.

This is Bałaban's analyticity of the effective activities on a complex parameter space
(CMP 116, [CA] A7 (c)), for activities given as analytic functions with a uniform bound.

## Provenance

The holomorphy statements follow scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong),
`Balaban/Polymer/PE.lean` (`pe_differentiableOn`) and `Balaban/Polymer/Holomorphic.lean`
(`pe_analyticOnNhd`, `pe_PY_analyticOnNhd`) at `7721834`, here for the cluster series of
`SimpleGraph.indepPartitionFunction` on a finite family and for its local terms.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α)

/-- Each order of the cluster series is dominated by the absolute cluster weight. -/
theorem norm_clusterTerm_le_clusterWeight {κ : α → ℝ} {w : α → ℂ} (hw : ∀ x, ‖w x‖ ≤ κ x)
    (Λ : Finset α) (n : ℕ) : ‖G.clusterTerm w Λ n‖ ≤ G.clusterWeight κ Λ Λ n := by
  rw [clusterTerm_eq_mul]
  unfold clusterWeight
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun X hX => ?_
  rw [norm_mul, norm_prod, Complex.norm_intCast]
  rcases n with _ | n
  · simp [clusterCoeff_of_isEmpty]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨0, Fintype.mem_piFinset.mp hX 0⟩)]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    (fun i _ => hw _)) (abs_nonneg _)

variable {G}

omit [DecidableEq α] in
theorem differentiableOn_clusterTerm {U : Set ℂ} {w : α → ℂ → ℂ} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) (n : ℕ) :
    DifferentiableOn ℂ (fun u => G.clusterTerm (fun x => w x u) Λ n) U := by
  simp only [clusterTerm_eq_mul]
  refine DifferentiableOn.const_mul ?_ _
  refine DifferentiableOn.fun_sum (fun X hX => ?_)
  refine DifferentiableOn.const_mul ?_ _
  exact DifferentiableOn.fun_finsetProd (fun i _ => hdiff _ (Fintype.mem_piFinset.mp hX i))

variable {B : Type*} [DecidableEq B] (supp : α → Finset B)

omit [DecidableEq α] in
theorem differentiableOn_localClusterTerm {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {U : Set ℂ} {w : α → ℂ → 𝔸} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) (Y : Finset B) (n : ℕ) :
    DifferentiableOn ℂ (fun u => G.localClusterTerm supp (fun x => w x u) Λ Y n) U := by
  unfold localClusterTerm
  refine DifferentiableOn.const_smul (c := ((n.factorial : ℂ)⁻¹)) ?_
  refine DifferentiableOn.fun_sum (fun X hX => ?_)
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd
    (fun i _ => hdiff _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hX).1 i)))

omit [DecidableEq α] in
/-- **Holomorphy of the local terms under a summable majorant**: if the activities of the
polymers of `Λ` are holomorphic on an open `U ⊆ ℂ` with values in a complex Banach algebra and
bounded there by `κ`, and the absolute local terms of `κ` are summable, then
`u ↦ G.localClusterSum supp (w · u) Λ Y` is holomorphic on `U`. -/
theorem differentiableOn_localClusterSum_of_summable {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] {U : Set ℂ} (hU : IsOpen U)
    {w : α → ℂ → 𝔸} {Λ : Finset α} (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) {κ : α → ℝ}
    (hw : ∀ x ∈ Λ, ∀ u ∈ U, ‖w x u‖ ≤ κ x) (Y : Finset B)
    (hs : Summable (G.localClusterTermAbs supp κ Λ Y)) :
    DifferentiableOn ℂ (fun u => G.localClusterSum supp (fun x => w x u) Λ Y) U :=
  Complex.differentiableOn_tsum_of_summable_norm hs
    (differentiableOn_localClusterTerm supp hdiff Y) hU
    fun n u hu => G.norm_localClusterTerm_le_abs supp (fun x hx => hw x hx u hu) Y n

namespace KoteckyPreissCriterion

variable [G.LocallyFinite] {κ a : α → ℝ}

/-- **Holomorphy of the cluster series** in a complex parameter: if the activities of the
polymers of `Λ` are holomorphic on an open `U ⊆ ℂ` and dominated there by a majorant satisfying
the Kotecký–Preiss criterion, then `u ↦ ∑ₙ clusterTerm (w · u) Λ n` is holomorphic on `U`. -/
theorem differentiableOn_tsum_clusterTerm (h : G.KoteckyPreissCriterion κ a) {U : Set ℂ}
    (hU : IsOpen U) {w : α → ℂ → ℂ} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) (hw : ∀ x, ∀ u ∈ U, ‖w x u‖ ≤ κ x) :
    DifferentiableOn ℂ (fun u => ∑' n, G.clusterTerm (fun x => w x u) Λ n) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact differentiableOn_empty
  have hκ : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hw x u₀ hu₀)
  exact Complex.differentiableOn_tsum_of_summable_norm (h.summable_clusterWeight hκ Λ Λ)
    (differentiableOn_clusterTerm hdiff) hU
    (fun n u hu => G.norm_clusterTerm_le_clusterWeight (fun x => hw x u hu) Λ n)

/-- **Holomorphy of the local terms** in a complex parameter. -/
theorem differentiableOn_localClusterSum {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (h : G.KoteckyPreissCriterion κ a) {U : Set ℂ}
    (hU : IsOpen U) {w : α → ℂ → 𝔸} {Λ : Finset α}
    (hdiff : ∀ x ∈ Λ, DifferentiableOn ℂ (w x) U) (hw : ∀ x, ∀ u ∈ U, ‖w x u‖ ≤ κ x)
    (Y : Finset B) :
    DifferentiableOn ℂ (fun u => G.localClusterSum supp (fun x => w x u) Λ Y) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact differentiableOn_empty
  have hκ : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hw x u₀ hu₀)
  exact Complex.differentiableOn_tsum_of_summable_norm (h.summable_clusterWeight hκ Λ Λ)
    (differentiableOn_localClusterTerm supp hdiff Y) hU
    (fun n u hu => norm_localClusterTerm_le supp (fun x => hw x u hu) Λ Y n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Analyticity of the cluster series** in several complex parameters: if the activities of
the polymers of `Λ` are analytic on an open `U` of a complex normed space and dominated there by a
majorant satisfying the Kotecký–Preiss criterion, then `u ↦ ∑ₙ clusterTerm (w · u) Λ n` is
analytic on `U`. -/
theorem analyticOnNhd_tsum_clusterTerm (h : G.KoteckyPreissCriterion κ a) {U : Set E}
    (hU : IsOpen U) {w : α → E → ℂ} {Λ : Finset α}
    (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) U) (hw : ∀ x, ∀ u ∈ U, ‖w x u‖ ≤ κ x) :
    AnalyticOnNhd ℂ (fun u => ∑' n, G.clusterTerm (fun x => w x u) Λ n) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · intro u hu; exact absurd hu (Set.notMem_empty u)
  have hκ : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hw x u₀ hu₀)
  refine analyticOnNhd_tsum_of_summable hU (fun n => ?_) (h.summable_clusterWeight hκ Λ Λ)
    (fun n u hu => G.norm_clusterTerm_le_clusterWeight (fun x => hw x u hu) Λ n)
  simp only [clusterTerm_eq_mul]
  refine analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_sum _ (fun X hX => analyticOnNhd_const.mul ?_)
  exact Finset.analyticOnNhd_fun_prod _ (fun i _ => han _ (Fintype.mem_piFinset.mp hX i))

/-- **Analyticity of the local terms** in several complex parameters. -/
theorem analyticOnNhd_localClusterSum (h : G.KoteckyPreissCriterion κ a) {U : Set E}
    (hU : IsOpen U) {w : α → E → ℂ} {Λ : Finset α}
    (han : ∀ x ∈ Λ, AnalyticOnNhd ℂ (w x) U) (hw : ∀ x, ∀ u ∈ U, ‖w x u‖ ≤ κ x)
    (Y : Finset B) :
    AnalyticOnNhd ℂ (fun u => G.localClusterSum supp (fun x => w x u) Λ Y) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · intro u hu; exact absurd hu (Set.notMem_empty u)
  have hκ : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hw x u₀ hu₀)
  refine analyticOnNhd_tsum_of_summable hU (fun n => ?_) (h.summable_clusterWeight hκ Λ Λ)
    (fun n u hu => norm_localClusterTerm_le supp (fun x => hw x u hu) Λ Y n)
  unfold localClusterTerm
  refine analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_sum _ (fun X hX => analyticOnNhd_const.mul ?_)
  exact Finset.analyticOnNhd_fun_prod _
    (fun i _ => han _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hX).1 i))

end KoteckyPreissCriterion

end SimpleGraph
