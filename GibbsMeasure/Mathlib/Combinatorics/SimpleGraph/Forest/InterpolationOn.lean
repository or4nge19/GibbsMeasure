/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Interpolation
public import GibbsMeasure.Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The forest formula on an open set containing the cube

The forest formula `eq_sum_forest_setIntegral_iteratedFDeriv` of Brydges–Kennedy and
Abdesselam–Rivasseau needs `f` smooth on the whole space `Sym2 V → ℝ`. Its evaluation points
`x^F(h)` lie in the cube `[0, 1]^{pairs}` (`forestInterpolation_mem_Icc`), so it holds for every `f`
that is `C^∞` on an open set `U` containing the cube
(`eq_sum_forest_setIntegral_iteratedFDeriv_of_contDiffOn`): a smooth cutoff equal to `1` near the
cube and to `0` near `Uᶜ` (`exists_contDiff_eventually_one_eventually_zero`) makes `f` global
without changing its derivatives on the cube. This covers the logarithms and inverses of
determinants that are analytic only near the cube.

## References

* D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi equation*, J. Stat. Phys. 48
  (1987); A. Abdesselam, V. Rivasseau, *Trees, forests and jungles*, Constructive physics (1995).

## Searches

The carrier's forest formula (`Forest/Interpolation.lean`) assumes `ContDiff ℝ ∞ f`; Mathlib
`d13f23b7` has `Filter.EventuallyEq.iteratedFDeriv` and `nhds_le_nhdsSet`, no forest formula.
-/

@[expose] public section

open Finset Set Filter MeasureTheory
open scoped ContDiff Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The interpolation points lie in the cube**: if `x` takes values in `[0, 1]` on `K` and
`u ∈ [0, 1]`, so does `x^K(u)`. -/
theorem forestInterpolation_mem_Icc {K : Finset (Sym2 V)} {x : Sym2 V → ℝ}
    (hx : ∀ m ∈ K, x m ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Sym2 V) :
    forestInterpolation K x u p ∈ Icc (0 : ℝ) 1 := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [forestInterpolation_mk, forestValue]
    split_ifs with h h'
    · obtain ⟨m, hm, hm'⟩ := (separatingEdges K a b).exists_mem_eq_inf' h' x
      rw [hm']
      exact hx m (mem_separatingEdges.1 hm).1
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The forest formula on an open set containing the cube** (Brydges–Kennedy,
Abdesselam–Rivasseau): if `f` is `C^∞` on an open set `U ⊇ [0, 1]^{pairs}`, then
`f 1 = ∑_F ∫_{[0,1]^F} ∂^F f (x^F(h))`. A smooth cutoff equal to `1` near the cube and to `0`
near `Uᶜ` reduces it to `eq_sum_forest_setIntegral_iteratedFDeriv`: the interpolation points
lie in the cube (`forestInterpolation_mem_Icc`). -/
theorem eq_sum_forest_setIntegral_iteratedFDeriv_of_contDiffOn {f : (Sym2 V → ℝ) → E}
    {U : Set (Sym2 V → ℝ)} (hU : IsOpen U) (hcube : Icc (0 : Sym2 V → ℝ) 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) :
    f 1 = ∑ F ∈ forestsAbove ∅, ∫ h in Icc (0 : F → ℝ) 1,
      iteratedFDeriv ℝ #F f (forestInterpolation F (Function.updateFinset 0 F h) 0)
        (fun l ↦ Pi.single (e F l : Sym2 V) 1) := by
  obtain ⟨χ, hχ, h1, h0⟩ := exists_contDiff_eventually_one_eventually_zero isCompact_Icc hU hcube
  set g : (Sym2 V → ℝ) → E := fun y ↦ χ y • f y
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ U
    · exact (hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy)))
    · have hz : g =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hy))] with z hz
        simp [g, hz]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hfg : ∀ y ∈ Icc (0 : Sym2 V → ℝ) 1, g =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [g, hz]
  have h := eq_sum_forest_setIntegral_iteratedFDeriv hg e
  rw [show g 1 = f 1 from (hfg 1 ⟨zero_le_one, le_rfl⟩).self_of_nhds] at h
  rw [h]
  refine Finset.sum_congr rfl fun F _ ↦ setIntegral_congr_fun measurableSet_Icc fun h hh ↦ ?_
  have hpt : forestInterpolation F (Function.updateFinset 0 F h) 0 ∈ Icc (0 : Sym2 V → ℝ) 1 := by
    refine ⟨fun p ↦ (forestInterpolation_mem_Icc ?_ ⟨le_rfl, zero_le_one⟩ p).1,
      fun p ↦ (forestInterpolation_mem_Icc ?_ ⟨le_rfl, zero_le_one⟩ p).2⟩ <;>
    · intro m _
      by_cases hm : m ∈ F
      · simp only [Function.updateFinset, hm, ↓reduceDIte]
        exact ⟨hh.1 ⟨m, hm⟩, hh.2 ⟨m, hm⟩⟩
      · simp only [Function.updateFinset, hm, ↓reduceDIte, Pi.zero_apply]
        exact ⟨le_rfl, zero_le_one⟩
  have hd := (Filter.EventuallyEq.iteratedFDeriv ℝ (hfg _ hpt) #F).self_of_nhds
  exact congrFun (congrArg DFunLike.coe hd) _

end SimpleGraph
