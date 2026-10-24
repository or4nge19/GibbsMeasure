/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Interpolation
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GramHadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# The forest interpolation is a Gram matrix

For a forest `K` with weights `x` in `[0, 1]`, let `levelEdges K x u` be its edges of weight above
`u`.

* `forestInterpolation_eq_volume`: `x^K(0)` at `s(a, b)` is the length of the set of levels
  `u ∈ (0, 1]` at which `levelEdges K x u` joins `a` and `b` (the path from `a` to `b` survives
  up to its minimum weight);
* `posSemidef_forestInterpolation`: hence `(x^K(0)_{s(a,b)})_{a,b}` is positive semidefinite, with
  unit diagonal (`forestInterpolation_diag`): it is the integral over the levels of the
  indicators of the component relations, whose quadratic forms are sums of squares
  (`sum_mul_mul_reachable_nonneg`);
* `norm_det_forestInterpolation_mul_inner_le`: the **Gram–Hadamard bound** for the interpolated
  kernel `x^K(0)_{s(a,b)} ⟪f, g⟫`, through `norm_det_mul_inner_le_of_posSemidef`. This is the bound
  of the residual fermionic monomials in the tree expansion of a forest-interpolated Gaussian
  integral (RRM1, proof of prop:interacting-tree-log): its entries are
  `⟪ω_a ⊗ f, ω_b ⊗ g⟫` with unit vectors `ω`, whether or not the interpolated covariance is
  invertible.
-/

@[expose] public section

open Finset Function MeasureTheory Set

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `K` of weight above `u`. -/
noncomputable def levelEdges (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) : Finset (Sym2 V) :=
  open Classical in K.filter fun m ↦ u < x m

omit [Fintype V] [DecidableEq V] in
theorem levelEdges_subset (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) :
    levelEdges K x u ⊆ K := Finset.filter_subset _ _

omit [Fintype V] [DecidableEq V] in
theorem isLowerSet_setOf_reachable_levelEdges (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (a b : V) :
    IsLowerSet {u : ℝ | (ofEdges (levelEdges K x u)).Reachable a b} := by
  intro u u' huu' hu
  refine hu.mono (ofEdges_mono fun m hm ↦ ?_)
  simp only [levelEdges, Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, huu'.trans_lt hm.2⟩

/-- **The forest interpolation as a level-set length**: in a forest with weights in `[0, 1]`,
`x^K(0)` at `s(a, b)` is the length of the set of levels `u ∈ (0, 1]` at which the edges of weight
above `u` still join `a` and `b`. -/
theorem forestInterpolation_eq_volume {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic)
    {x : Sym2 V → ℝ} (hx : ∀ m ∈ K, x m ∈ Set.Icc (0 : ℝ) 1) (a b : V) :
    forestInterpolation K x 0 s(a, b) =
      volume.real {u ∈ Set.Ioc (0 : ℝ) 1 | (ofEdges (levelEdges K x u)).Reachable a b} := by
  by_cases hab : (ofEdges K).Reachable a b
  · obtain ⟨p, hp⟩ := hab.exists_isPath
    by_cases hne : p.edges.toFinset.Nonempty
    · rw [forestInterpolation_eq_inf'_edges hK x 0 p hp hne]
      set μ := p.edges.toFinset.inf' hne x
      obtain ⟨e, he, heμ⟩ := Finset.exists_mem_eq_inf' hne x
      have heK : e ∈ K := mem_of_mem_edges_ofEdges p (List.mem_toFinset.1 he)
      have hμ : μ ∈ Set.Icc (0 : ℝ) 1 := by rw [show μ = x e from heμ]; exact hx e heK
      have hset : {u ∈ Set.Ioc (0 : ℝ) 1 | (ofEdges (levelEdges K x u)).Reachable a b} =
          Set.Ioo 0 μ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨hu0, -⟩, hr⟩
          refine ⟨hu0, lt_of_not_ge fun hμu ↦ ?_⟩
          have hsep : e ∈ separatingEdges K a b := by
            rw [separatingEdges_eq_edges hK p hp]
            exact he
          refine (mem_separatingEdges.1 hsep).2 (hr.mono (ofEdges_mono fun m hm ↦ ?_))
          simp only [levelEdges, Finset.mem_filter] at hm
          refine Finset.mem_erase.2 ⟨?_, hm.1⟩
          rintro rfl
          exact absurd hm.2 (not_lt.2 (heμ ▸ hμu))
        · rintro ⟨hu0, huμ⟩
          refine ⟨⟨hu0, huμ.le.trans hμ.2⟩, ⟨p.transfer _ fun m hm ↦ ?_⟩⟩
          have hmK := mem_of_mem_edges_ofEdges p hm
          have h := p.edges_subset_edgeSet hm
          rw [ofEdges, edgeSet_fromEdgeSet] at h ⊢
          refine ⟨?_, h.2⟩
          simp only [levelEdges, Finset.coe_filter, Set.mem_ofPred_eq]
          exact ⟨hmK, huμ.trans_le (Finset.inf'_le _ (List.mem_toFinset.2 hm))⟩
      rw [hset, Real.volume_real_Ioo_of_le hμ.1, sub_zero]
    · have hpn : p.edges = [] := List.eq_nil_iff_forall_not_mem.2 fun e he ↦
        hne ⟨e, List.mem_toFinset.2 he⟩
      have hab' : a = b := by
        cases p with
        | nil => rfl
        | cons h q => simp at hpn
      subst hab'
      have hset : {u ∈ Set.Ioc (0 : ℝ) 1 | (ofEdges (levelEdges K x u)).Reachable a a} =
          Set.Ioc 0 1 := by
        ext u
        simp
      have hsep : ¬ (separatingEdges K a a).Nonempty := by
        rintro ⟨m, hm⟩
        exact (mem_separatingEdges.1 hm).2 Reachable.rfl
      rw [hset, forestInterpolation_mk, forestValue, ite_eq_left Reachable.rfl, dite_eq_right hsep]
      simp
  · have hset : {u ∈ Set.Ioc (0 : ℝ) 1 | (ofEdges (levelEdges K x u)).Reachable a b} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hr ↦ hab (hr.mono (ofEdges_mono (levelEdges_subset K x u)))
    rw [hset, forestInterpolation_mk, forestValue, ite_eq_right hab]
    simp

omit [Fintype V] in
/-- The quadratic form of the indicator of an equivalence relation is a sum of squares. -/
theorem sum_mul_mul_reachable_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℝ) :
    0 ≤ ∑ a, ∑ b, c a * c b * (if G.Reachable a b then 1 else 0) := by
  classical
  have h : ∀ a, ∑ b, c a * c b * (if G.Reachable a b then 1 else 0) =
      c a * ∑ b ∈ univ.filter (fun b ↦ G.connectedComponentMk b = G.connectedComponentMk a),
        c b := fun a ↦ by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : G.Reachable a b
    · rw [ite_eq_left hab, ite_eq_left (ConnectedComponent.eq.2 hab.symm), mul_one]
    · rw [ite_eq_right hab, ite_eq_right (fun h ↦ hab (ConnectedComponent.eq.1 h).symm)]
      ring
  simp_rw [h]
  rw [← Finset.sum_fiberwise univ G.connectedComponentMk]
  refine Finset.sum_nonneg fun κ _ ↦ ?_
  have : ∑ a ∈ univ.filter (fun a ↦ G.connectedComponentMk a = κ),
      c a * ∑ b ∈ univ.filter (fun b ↦ G.connectedComponentMk b = G.connectedComponentMk a), c b =
      (∑ a ∈ univ.filter (fun a ↦ G.connectedComponentMk a = κ), c a) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [this]
  exact sq_nonneg _

/-- **The forest interpolation matrix is positive semidefinite**: for a forest `K` with weights in
`[0, 1]`, `(x^K(0)_{s(a,b)})_{a,b}` is positive semidefinite, with diagonal `1`: it is the integral
over the levels `u` of the indicators of the components of the edges of weight above `u`. -/
theorem posSemidef_forestInterpolation {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic)
    {x : Sym2 V → ℝ} (hx : ∀ m ∈ K, x m ∈ Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun a b : V ↦ forestInterpolation K x 0 s(a, b)).PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun c ↦ ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
      forestInterpolation_mk]
    exact forestValue_comm _ _ _ _ _
  · set R : ℝ → V → V → ℝ := fun u a b ↦
      if (ofEdges (levelEdges K x u)).Reachable a b then 1 else 0
    have hmeas : ∀ a b, Measurable fun u ↦ R u a b := fun a b ↦ by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (isLowerSet_setOf_reachable_levelEdges K x a b).ordConnected.measurableSet
    have hint : ∀ a b, IntegrableOn (fun u ↦ R u a b) (Set.Ioc (0 : ℝ) 1) := fun a b ↦ by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
        (hmeas a b).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [R]
      split_ifs <;> simp
    have hentry : ∀ a b, forestInterpolation K x 0 s(a, b) = ∫ u in Set.Ioc (0 : ℝ) 1, R u a b :=
      fun a b ↦ by
        have hS : MeasurableSet {u : ℝ | (ofEdges (levelEdges K x u)).Reachable a b} :=
          (isLowerSet_setOf_reachable_levelEdges K x a b).ordConnected.measurableSet
        have hR : (fun u ↦ R u a b) =
            {u : ℝ | (ofEdges (levelEdges K x u)).Reachable a b}.indicator 1 := by
          ext u
          simp only [R, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        rw [forestInterpolation_eq_volume hK hx, hR, integral_indicator_one hS,
          measureReal_restrict_apply hS]
        congr 1
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact and_comm
    have hq : dotProduct (star c)
        ((Matrix.of fun a b : V ↦ forestInterpolation K x 0 s(a, b)).mulVec c) =
        ∫ u in Set.Ioc (0 : ℝ) 1, ∑ a, ∑ b, c a * c b * R u a b := by
      rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        (hint a b).const_mul _]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, hentry]
      ring
    rw [hq]
    exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ sum_mul_mul_reachable_nonneg _ c

theorem forestInterpolation_diag (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) (a : V) :
    forestInterpolation K x u s(a, a) = 1 := by
  have hsep : ¬ (separatingEdges K a a).Nonempty := by
    rintro ⟨m, hm⟩
    exact (mem_separatingEdges.1 hm).2 Reachable.rfl
  rw [forestInterpolation_mk, forestValue, ite_eq_left Reachable.rfl, dite_eq_right hsep]

section GramHadamard

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Gram–Hadamard bound for a forest-interpolated kernel**: for a forest `K` with weights in
`[0, 1]`, `‖det (x^K(0)_{s(aᵢ, bⱼ)} ⟪fᵢ, gⱼ⟫)‖ ≤ ∏ᵢ ‖fᵢ‖ ‖gᵢ‖`, whether or not the interpolated
kernel is invertible. -/
theorem norm_det_forestInterpolation_mul_inner_le {K : Finset (Sym2 V)}
    (hK : (ofEdges K).IsAcyclic) {x : Sym2 V → ℝ} (hx : ∀ m ∈ K, x m ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (a b : Fin n → V) (f g : Fin n → E) :
    ‖(Matrix.of fun i j ↦ (forestInterpolation K x 0 s(a i, b j) : 𝕜) *
        @inner 𝕜 _ _ (f i) (g j)).det‖ ≤ ∏ i, ‖f i‖ * ‖g i‖ :=
  norm_det_mul_inner_le_of_posSemidef
    (S := Matrix.of fun c d : V ↦ forestInterpolation K x 0 s(c, d))
    (posSemidef_forestInterpolation hK hx) (fun c ↦ forestInterpolation_diag K x 0 c) a b f g

end GramHadamard

end SimpleGraph
