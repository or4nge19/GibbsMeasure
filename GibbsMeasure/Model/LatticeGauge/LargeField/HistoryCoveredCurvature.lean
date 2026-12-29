/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvatureEstimate
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity

/-!
# The local curvature iteration over a covered region

YM3/YM3_main.tex @5d883a6, proof of (II-5-41), L34042–34065: for a set `𝖹` of bare sites, a
level-`i` plaquette is **covered** when the bare blocks over its corners lie in `𝖹`
(`∀ y ∈ p.corners, ∀ x, towerIndex K i x = y → x ∈ 𝖹`). Along the tower of the carrier's one-step
maps `𝓜 = stepMean` (`finestAverage … (stepMean D N)`), `G = SU(2)`, three directions:

* `covered_of_mem_corners_of_covered`: "for a covered level-`(n+1)` plaquette, every level-`n`
  plaquette in its four blocks is covered" (L34048–34049);
* `norm_plaquetteHolonomy_finestAverage_sub_one_le_of_covered`: Lemma I-10-97 applies at each
  stage: if the covered plaquettes of level `i + 1` have curvature at most `ϖ ≤ ϖ′_L`, the covered
  plaquettes of level `i` have curvature at most `L² ϖ + C₀^SO ϖ²` (L34049–34053);
* `norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered`: the normalized induction
  (L34055–34065): if the bare plaquettes with corners in `𝖹` have curvature at most `α L^{-2j}`,
  `0 < α ≤ c₂^SO`, then the covered plaquettes of level `K - n`, `n ≤ j`, have curvature
  `< 2 α L^{2(n-j)}`, with no curvature assumption on the field outside `𝖹`.

The tested-orbit datum identity of L34036–34041 (the block holonomy of `V_j` at a plaquette with a
corner in a passed test cube is that of `𝓜^j U` for an element `U` of the tested orbit, whose bare
plaquettes in `□^∼` are bounded by the test), which turns this into (II-5-41) at `1 ≤ j`, is
`HistoryOrbitDatum` (`finestAverage_cubeOrbitRep_eq`,
`norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

namespace LatticeGauge.LargeField

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

/-- **The plaquettes in the four blocks of a covered plaquette are covered** (YM3 L34048–34049). -/
theorem covered_of_mem_corners_of_covered {i : ℕ} (hik : i + 1 ≤ K)
    {Z : Set (ι → ZMod (towerSize D.L N K))}
    {p' : LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι}
    (hp' : ∀ y ∈ p'.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z)
    {p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι}
    (hp : ∀ y ∈ p.corners (Pi.single · 1),
      torusBlockIndex D.L (towerSize D.L N i) y ∈ p'.corners (Pi.single · 1)) :
    ∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y → x ∈ Z := by
  intro y hy x hx
  refine hp' _ (hp y hy) x ?_
  rw [← hx, torusBlockIndex_towerIndex_succ hik]

/-- **Lemma I-10-97 at each stage of the tower** (YM3 L34049–34053): if every covered plaquette of
level `i + 1` has curvature at most `ϖ ≤ ϖ′_L`, every covered plaquette of level `i` has curvature
at most `L² ϖ + C₀^SO ϖ²` (`N ≥ 3`). -/
theorem norm_plaquetteHolonomy_finestAverage_sub_one_le_of_covered (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {i : ℕ} (hik : i + 1 ≤ K) (U : LevelField ι (Fin 2) D.L N K)
    {Z : Set (ι → ZMod (towerSize D.L N K))} {ϖ : ℝ}
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
      (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y → x ∈ Z) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage D.L N (i + 1) U b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ϖ)
    (hϖ : ϖ ≤ oneStepCurvatureRadius (Fintype.card ι) D.L)
    (p' : LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι)
    (hp' : ∀ y ∈ p'.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p' :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      (D.L : ℝ) ^ 2 * ϖ + oneStepCurvatureConstant (Fintype.card ι) D.L * ϖ ^ 2 := by
  rw [finestAverage_succ hik U (stepMean D N)]
  exact norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_sq hd hL
    (hN.trans (le_towerSize i)) p'
    (fun p hp ↦ hW p (D.covered_of_mem_corners_of_covered hik hp' hp)) hϖ

/-- **The local curvature iteration** (YM3 proof of (II-5-41), L34042–34065): if the bare
plaquettes with corners in `𝖹` have curvature at most `α L^{-2j}`, `0 < α ≤ c₂^SO`, `j ≤ K`, then
for `n ≤ j` every covered plaquette of level `K - n` has curvature `< 2 α L^{2n} L^{-2j}` (three
directions, `G = SU(2)`, `N ≥ 3`). -/
theorem norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {j : ℕ} (hjK : j ≤ K) (U : LevelField ι (Fin 2) D.L N K)
    {Z : Set (ι → ZMod (towerSize D.L N K))} {α : ℝ} (hα : 0 < α)
    (hαc : α ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N K)) ι,
      p.corners (Pi.single · 1) ⊆ Z →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α * ((D.L : ℝ) ^ 2)⁻¹ ^ j) :
    ∀ m ≤ j, ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - m))) ι,
      (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (K - m) x = y → x ∈ Z) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage D.L N (K - m) U b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
          2 * α * ((D.L : ℝ) ^ 2) ^ m * ((D.L : ℝ) ^ 2)⁻¹ ^ j := by
  classical
  -- the maximal covered curvature of level `i`
  let γ' : ℕ → ℝ := fun i ↦
    (((univ : Finset (LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι)).filter fun p ↦
      ∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z).sup
      fun p ↦ ‖((plaquetteHolonomy (Pi.single · 1)
        (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖₊ : ℝ≥0)
  have hle : ∀ i (p : LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι),
      (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ γ' i := by
    intro i p hp
    have h := Finset.le_sup (f := fun p : LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι ↦
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖₊)
      (s := (univ : Finset (LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι)).filter fun p ↦
        ∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z)
      (mem_filter.2 ⟨mem_univ p, hp⟩)
    exact (coe_nnnorm _).symm.trans_le (NNReal.coe_le_coe.2 h)
  have hsup : ∀ i (c : ℝ), 0 ≤ c → (∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι,
      (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ c) →
        γ' i ≤ c := by
    intro i c hc h
    have : (((univ : Finset (LatticePlaquette (ι → ZMod (towerSize D.L N i)) ι)).filter
        fun p ↦ ∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K i x = y → x ∈ Z).sup
          fun p ↦ ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage D.L N i U b (stepMean D N)) p :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖₊) ≤
        ⟨c, hc⟩ :=
      Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.1
        ((coe_nnnorm _).trans_le (h p (mem_filter.1 hp).2))
    exact NNReal.coe_le_coe.2 this
  -- the constants (L34063–34065)
  have hLr : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hC0 := one_le_oneStepCurvatureConstant (d := Fintype.card ι) (L := D.L) (by omega)
  have hαϖ : 2 * α ≤ oneStepCurvatureRadius (Fintype.card ι) D.L :=
    (mul_le_mul_of_nonneg_left hαc (by norm_num)).trans (two_mul_iteratedCurvatureRadius_le _ _)
  have hCα : oneStepCurvatureConstant (Fintype.card ι) D.L * α ≤ (D.L : ℝ) ^ 2 / 4 :=
    (mul_le_mul_of_nonneg_left hαc (by linarith)).trans
      (oneStepCurvatureConstant_mul_iteratedCurvatureRadius_le (by omega))
  -- the base: the bare plaquettes with corners in `𝖹`
  have h0 : γ' (K - 0) ≤ α * ((D.L : ℝ) ^ 2)⁻¹ ^ j := by
    rw [Nat.sub_zero]
    refine hsup K _ (by positivity) fun p hp ↦ ?_
    have hfin : (fun b ↦ finestAverage D.L N K U b (stepMean D N)) = U :=
      funext fun b ↦ finestAverage_self_apply_of_map U b (stepMean D N)
    rw [hfin]
    refine hU p fun y hy ↦ hp y hy y ?_
    exact towerIndex_self y
  -- the recursion (L34049–34053)
  have hrec : ∀ m < j, γ' (K - m) ≤ oneStepCurvatureRadius (Fintype.card ι) D.L →
      γ' (K - (m + 1)) ≤ (D.L : ℝ) ^ 2 * γ' (K - m) +
        oneStepCurvatureConstant (Fintype.card ι) D.L * γ' (K - m) ^ 2 := by
    intro m hm hγ
    have hik : K - (m + 1) + 1 ≤ K := by omega
    have hi : K - (m + 1) + 1 = K - m := by omega
    have hγ0 : 0 ≤ γ' (K - m) := NNReal.coe_nonneg _
    refine hsup _ _ (by positivity) fun p' hp' ↦ ?_
    refine D.norm_plaquetteHolonomy_finestAverage_sub_one_le_of_covered hd hL hN hik U
      (ϖ := γ' (K - m)) (fun p hp ↦ ?_) hγ p' hp'
    have h := hle (K - (m + 1) + 1) p hp
    rwa [show γ' (K - (m + 1) + 1) = γ' (K - m) from congrArg γ' hi] at h
  have key := le_and_lt_of_curvature_recursion hLr hα hαϖ hCα (by linarith)
    (γ := fun m ↦ γ' (K - m)) (fun m ↦ NNReal.coe_nonneg _) h0 hrec
  intro m hm p hp
  exact (hle (K - m) p hp).trans_lt (key m hm).2

end ConstructionData

end LatticeGauge.LargeField
