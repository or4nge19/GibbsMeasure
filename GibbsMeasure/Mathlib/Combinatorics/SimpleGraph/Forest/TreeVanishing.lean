/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Factorization

/-!
# Tree terms of a function that does not see a vertex

A smooth function of the pair weights `s : Sym2 V → ℝ` that does not depend on the weights of
the pairs at a vertex `w` has vanishing tree terms on every block `B ∋ w` of at least two vertices:
every spanning tree of `B` has an edge at `w`, and the mixed derivative along that edge vanishes.

## Main results

* `DependsOn.iteratedFDeriv_apply_eq_zero`: an iterated derivative of a smooth function of the
  coordinates in `S` vanishes as soon as one of its directions vanishes on `S`;
* `SimpleGraph.exists_mem_of_mem_treesOn`: a spanning tree of `B` has an edge at each vertex of
  `B`, when `B` has another vertex;
* `SimpleGraph.sum_treesOn_setIntegral_iteratedFDeriv_eq_zero`: the tree sum
  `∑_{T spanning tree of B} ∫_{[0,1]^T} ∂^T f (s^T(h)) dh` of a smooth `f` that does not depend on
  the pairs at `w ∈ B`, `1 < #B`, is `0`.

## Searches

`Forest/Factorization.lean` has `DependsOn.iteratedFDeriv`, `DependsOn.fderiv_apply_eq_zero` (the
first derivative only) and `ContDiff.iteratedFDeriv_eq_of_eq_of_vanishing`; `Forest/DegreeSum.lean`
has the positive degrees of the spanning trees of `univ` (`degree_mem_of_mem_treesOn_univ`). No
declaration states the vanishing of an iterated derivative along a direction outside the
dependence set, nor of a tree term (declaration search for `iteratedFDeriv` with `eq_zero`, and
for `treesOn` with `zero`).
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped ContDiff

/-- **A direction outside the dependence set kills the iterated derivative**: if `φ` is smooth
and depends only on the coordinates in `S`, and the direction `v l` vanishes on `S`, then
`D^n φ(y)(v) = 0`. -/
theorem DependsOn.iteratedFDeriv_apply_eq_zero {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : (ι → ℝ) → F} (hφ : ContDiff ℝ ∞ φ) {S : Set ι} (hS : DependsOn φ S)
    (y : ι → ℝ) {n : ℕ} (v : Fin n → ι → ℝ) {l : Fin n} (hl : ∀ i ∈ S, v l i = 0) :
    _root_.iteratedFDeriv ℝ n φ y v = 0 := by
  classical
  let P : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ if i ∈ S then ContinuousLinearMap.proj i else 0
  have hP : ∀ x i, P x i = if i ∈ S then x i else 0 := fun x i ↦ by
    by_cases hi : i ∈ S <;> simp [P, hi]
  have hφP : φ ∘ P = φ := funext fun x ↦ hS fun i hi ↦ by
    simp only [hP, hi, ↓reduceIte]
  rw [← hφP, P.iteratedFDeriv_comp_right hφ y (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ l ?_
  funext i
  simp only [hP, Pi.zero_apply]
  split_ifs with hi
  · exact hl i hi
  · rfl

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- **A spanning tree has an edge at every vertex**: if `T` is a spanning tree of `B` and
`w, u ∈ B` are distinct, some edge of `T` contains `w`. -/
theorem exists_mem_of_mem_treesOn {B : Finset V} {T : Finset (Sym2 V)} (hT : T ∈ treesOn B)
    {w u : V} (hw : w ∈ B) (hu : u ∈ B) (hwu : w ≠ u) : ∃ ℓ ∈ T, w ∈ ℓ := by
  obtain ⟨p⟩ := (mem_treesOn.1 hT).2 w hw u hu
  cases p with
  | nil => exact absurd rfl hwu
  | cons h _ => exact ⟨_, Finset.mem_coe.1 ((fromEdgeSet_adj _).1 h).1, Sym2.mem_mk_left _ _⟩

variable [Fintype V]

/-- **The tree terms of a function that does not see a vertex vanish**: if `f` is smooth and does
not depend on the weights of the pairs containing `w`, then for every block `B ∋ w` of at least
two vertices, `∑_{T spanning tree of B} ∫_{[0,1]^T} ∂^T f (s^T(h)) dh = 0`; each term vanishes,
since `T` has an edge at `w`. -/
theorem sum_treesOn_setIntegral_iteratedFDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Sym2 V → ℝ) → E} (hf : ContDiff ℝ ∞ f) {w : V}
    (hfw : DependsOn f {p | w ∉ p}) {B : Finset V} (hw : w ∈ B) (hB : 1 < #B)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) :
    ∑ T ∈ treesOn B, ∫ h in Set.Icc (0 : T → ℝ) 1, iteratedFDeriv ℝ #T f
      (forestInterpolation T (updateFinset 0 T h) 0) (fun l ↦ Pi.single (e T l : Sym2 V) 1) =
      0 := by
  obtain ⟨u, hu, huw⟩ := exists_mem_ne hB w
  refine sum_eq_zero fun T hT ↦ ?_
  obtain ⟨ℓ, hℓ, hwℓ⟩ := exists_mem_of_mem_treesOn hT hw hu (Ne.symm huw)
  have h0 : ∀ y, iteratedFDeriv ℝ #T f y (fun l ↦ Pi.single (e T l : Sym2 V) 1) = 0 :=
    fun y ↦ DependsOn.iteratedFDeriv_apply_eq_zero hf hfw y _ (l := (e T).symm ⟨ℓ, hℓ⟩)
      fun p hp ↦ by
        simp only [Equiv.apply_symm_apply]
        exact Pi.single_eq_of_ne (fun h ↦ hp (by rw [h]; exact hwℓ)) _
  simp only [h0, integral_zero]

end SimpleGraph
