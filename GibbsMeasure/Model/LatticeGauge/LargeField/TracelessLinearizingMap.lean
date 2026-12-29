/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TracelessLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHHermitian
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapSpecMem

/-!
# The linearising map of the (0.4) chart preserves Hermitian traceless data

At the flat background (`U₀ = 1`), the §F use of CMP 102b, at `𝔤 = su(n)`: on the Hermitian
traceless fields of a layered ball, the linearising map `D` (`towerFlatLinearizingMap`) has
Hermitian traceless rows, and the change of variables `χ(B) = B - H D(B)` has Hermitian traceless
values.

* `exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace`: `D`;
* `exists_sub_towerFlatVariationalH_towerFlatLinearizingMap_isSelfAdjoint_and_trace`: `χ`.
-/

@[expose] public section

open Complex Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Traceless

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The linearising map of the (0.4) chart preserves the Hermitian traceless data** (`D` of
CMP 102b (47)–(50) at `𝔤 = su(n)`, at the flat background): there are `a > 0` and `ϱ₀`, depending on
`d`, `L`, `n` only, such that for every volume, depth, domain sequence separated by `ϱ ≥ ϱ₀` and
complete axial order, `towerFlatLinearizingMap` maps the Hermitian traceless fields of the layered
ball of radius `a` to Hermitian traceless rows: the approximations `X ↦ C(B - H X)` preserve the
closed set of Hermitian traceless rows and converge to `D`
(`linearizingMap_mem_of_spec_of_fderiv`). -/
theorem exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace [Nonempty ι] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        (∀ l, IsSelfAdjoint (ScaledSup.toFun B l) ∧ (ScaledSup.toFun B l).trace = 0) →
        ∀ j c, IsSelfAdjoint (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B j c) ∧
          (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B j c).trace = 0 := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, Hch⟩ :=
    isLayeredChart_structureNewCoordC (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨r, hr, Htl⟩ := exists_isTracelessLayeredChart_structureNewCoordC (ι := ι) (n := n) hL
  obtain ⟨r', hr', M', -, Hst⟩ := exists_structureNewCoordC_star (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = min ρ (min r r') := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; exact lt_min hρ (lt_min hr hr')
  have hρ'ρ : ρ' ≤ ρ := by rw [hρ']; exact min_le_left _ _
  have hρ'r : ρ' ≤ r := by rw [hρ']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ'r' : ρ' ≤ r' := by rw [hρ']; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ' / 8) (1 / (4 * (24 * M / ρ' ^ 2) * η + 1)),
    lt_min (by positivity) (by positivity),
    max ϱ₀ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' B hB hBt ↦ ?_⟩
  have hϱ1 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hch := (Hch ϱ hϱ1 N K Mc Ω hΩ hN o ho ho').1
  have htl := Htl N K Mc ϱ Ω hΩ hN hϱ2
  unfold IsTracelessLayeredChart at htl
  obtain ⟨-, -, -, hst⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ hN hϱ2
  have hS : IsClosed {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ |
      ∀ j c, IsSelfAdjoint (X j c) ∧ (X j c).trace = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun c ↦ IsClosed.inter ?_ ?_
    · have hcj : Continuous fun X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ ↦
          X j c := (continuous_apply c).comp (continuous_apply j)
      exact isClosed_eq hcj.star hcj
    · have hcj : Continuous fun X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ ↦
          X j c := (continuous_apply c).comp (continuous_apply j)
      exact isClosed_eq ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp hcj)
        continuous_const
  have h0 : (0 : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ) ∈
      {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ |
        ∀ j c, IsSelfAdjoint (X j c) ∧ (X j c).trace = 0} := by
    intro j c
    exact ⟨by simp, by simp⟩
  suffices key : towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B ∈
      {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix n n ℂ |
        ∀ j c, IsSelfAdjoint (X j c) ∧ (X j c).trace = 0} from key
  refine linearizingMap_mem_of_spec_of_fderiv (towerFlatVariationalH (Matrix n n ℂ) L K N Ω o)
    hρ'0 (hch.analyticOnNhd.mono (ball_subset_ball hρ'ρ))
    (fun z hz ↦ hch.norm_le z (ball_subset_ball hρ'ρ hz)) hch.map_zero hch.fderiv_apply_H
    hch.norm_H_le hB hS h0 fun X hX _ hXB ↦ ?_
  have hX' : ∀ j c, IsSelfAdjoint (X j c) ∧ (X j c).trace = 0 := hX
  have hHX (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :=
    isHermitian_and_trace_towerFlatVariationalH_apply hΩ o X
      (fun j b ↦ ⟨Matrix.isHermitian_iff_isSelfAdjoint.2 (hX' j b).1, (hX' j b).2⟩) l
  have hW (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      IsSelfAdjoint (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X) l) ∧
        (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X) l).trace = 0 := by
    rw [ScaledSup.toFun_sub, Pi.sub_apply]
    exact ⟨(hBt l).1.sub (Matrix.isHermitian_iff_isSelfAdjoint.1 (hHX l).1),
      by rw [Matrix.trace_sub, (hBt l).2, (hHX l).2, sub_zero]⟩
  have hWn : ‖B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X‖ < r / 2 := by linarith
  have hWn' : ‖B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X‖ < r' := by linarith
  have hq := fun j c ↦ isSelfAdjoint_and_trace_fderiv_structureNewCoordC_apply hL hΩ hN hϱ2 hW j c
  have hst' := hst _ (mem_ball_zero_iff.2 hWn')
  have hWs : star (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X)) =
      ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X) :=
    funext fun l ↦ (hW l).1
  rw [hWs] at hst'
  intro j c
  have htr : (structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω)
      (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X)) j c).trace = 0 :=
    htl _ (mem_ball_zero_iff.2 hWn) (fun l ↦ (hW l).2) j c
  have hsa : IsSelfAdjoint (structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (retainedBonds L N K Ω)
      (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X)) j c) :=
    (congrFun (congrFun hst' j) c).symm
  refine ⟨?_, ?_⟩
  · exact hsa.sub (hq j c).1
  · change (structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
        (retainedBonds L N K Ω)
        (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X)) j c -
      fderiv ℂ (fun Z : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
        (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o X) j c).trace = 0
    rw [Matrix.trace_sub, htr, (hq j c).2, sub_zero]

/-- **The change of variables of the (0.4) chart preserves the Hermitian traceless fields**
(`χ(B) = B - H D(B)` of CMP 102b (157) at `𝔤 = su(n)`, at the flat background): with the
constants of `exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace`, `D(B)` has Hermitian
traceless rows and `H` maps them to Hermitian traceless fields
(`isHermitian_and_trace_towerFlatVariationalH_apply`). -/
theorem exists_sub_towerFlatVariationalH_towerFlatLinearizingMap_isSelfAdjoint_and_trace
    [Nonempty ι] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ B ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)) a,
        (∀ l, IsSelfAdjoint (ScaledSup.toFun B l) ∧ (ScaledSup.toFun B l).trace = 0) →
        ∀ l, IsSelfAdjoint (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
            (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B)) l) ∧
          (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
            (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B)) l).trace = 0 := by
  obtain ⟨a, ha, ϱ₀, HD⟩ :=
    exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace (ι := ι) (n := n) hL
  refine ⟨a, ha, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' B hB hBt l ↦ ?_⟩
  have hD := HD ϱ hϱ N K Mc Ω hΩ hN o ho ho' B hB hBt
  have hH := isHermitian_and_trace_towerFlatVariationalH_apply hΩ o _
    (fun j b ↦ ⟨Matrix.isHermitian_iff_isSelfAdjoint.2 (hD j b).1, (hD j b).2⟩) l
  rw [ScaledSup.toFun_sub, Pi.sub_apply]
  exact ⟨(hBt l).1.sub (Matrix.isHermitian_iff_isSelfAdjoint.1 hH.1),
    by rw [Matrix.trace_sub, (hBt l).2, hH.2, sub_zero]⟩

end Traceless

end LatticeGauge

/-- info:
'LatticeGauge.exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_towerFlatLinearizingMap_apply_isSelfAdjoint_and_trace

/-- info:
'LatticeGauge.exists_sub_towerFlatVariationalH_towerFlatLinearizingMap_isSelfAdjoint_and_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_sub_towerFlatVariationalH_towerFlatLinearizingMap_isSelfAdjoint_and_trace
