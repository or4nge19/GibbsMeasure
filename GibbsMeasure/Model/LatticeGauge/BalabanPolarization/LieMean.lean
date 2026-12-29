/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanPolarization
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean

/-!
# The polarisation kernel of the first level at the Lie-mean `𝓜`

`IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap` reads the
polarisation kernel of the first level of a representation whose one-step maps are the carrier's
extended block average at a pair of tolerances `(r, ε)` and any later threshold `ω`. [CA]
I:L808–842 fixes the threshold `ω_M(L)` once and `𝓜` is one map of it. Here:

* `IsBalabanRepresentation.exists_isPolarizationKernel_one_of_mem_curry`: the same in [CA]'s order
  of choice (all small chart radii `r`, then all small thresholds `ω`) at a tolerance-free map `𝓜`
  (the extended block average at every pair of a set `G` of tolerances at which the threshold is
  admissible), the competitor conditions discharged by `ω` small
  (`competitorBound_lt_mul_threshold`);
* `IsBalabanRepresentation.exists_isPolarizationKernel_one_lieMean_fin_two`: its instance AT [CA]'s
  map `lieMeanExtendedBlockAverageMap ω` for `SU(2)`
  (`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`).

The chart radius `r` of the constraint (0.12) is formalization data absent from the source; one
averaging step, `SU(2)` in the instance: NOT the source statement (Divergences
DEF-AVERAGE-BRANCH).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {N : ℕ}

open scoped ComplexOrder in
/-- **The polarisation kernel of the first level at a tolerance-free averaging map, in [CA]'s
order of choice** (CMP 109 (5.7)–(5.9) at one averaging step, `SU(N)`, `N ≥ 2`, odd `L`; [CA]
(4.2:eq-increment-1..3) at `T = 𝓜`, I:L808–842). For a map `𝓜` of the threshold that is the
extended block average at every pair of a set `G` of tolerances (all small `r`, then all small
`ε`) at which the threshold is admissible: for all small chart radii `r` and then all small
thresholds `ω`, for every level `m` and every representation of the Wilson torus whose one-step
maps are `𝓜 ω` (on any domains), with `0 < 𝔭.ε₀`, `𝔭.ε₀ L⁻² < ω` and the hypotheses of
`IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq`, the coefficient `π` of the
polarisation tensor of the level-1 term sum through the `SU(N)` chart of
`barycentricCoarseLogC r` exists, is a polarisation kernel, and the coupling kernel of the first
level at `𝓜 ω` is read off it
(`IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap` at the pair
`(r, κ_L ω)`, `eventually_and_extendedBlockAverageMap_eq_of_mem_curry`). One averaging step: NOT
the source statement. -/
theorem IsBalabanRepresentation.exists_isPolarizationKernel_one_of_mem_curry
    [NeZero N] (hN : 2 ≤ N) {L : ℕ} [NeZero L] (hLodd : Odd L) {o : List (Fin 4)}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {𝓜 : ℝ → ∀ M : ℕ,
      (LatticeLink (Fin 4 → ZMod (L * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ) →
        LatticeLink (Fin 4 → ZMod M) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ}
    {G : Set (ℝ × ℝ)} (hG : G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)))
    (hGeq : ∀ p ∈ G, ∀ ω : ℝ, IsBarycentricThreshold (Fin 4) (Fin N) L p.1 p.2 ω →
      ∀ (M : ℕ) [NeZero M], torusSpecialUnitaryExtendedBlockAverageMap p.1 p.2 ω L M = 𝓜 ω M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))),
      IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦ 𝓜 ω (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      0 < 𝔭.cubeGauge → 0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) → 𝔭.RegularPairsInDomains N L (m + 1) →
      ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
        (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
          (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
          polarization (specialUnitaryChartComp
              (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r))
              ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
            π (x - x') μ ν * (a * b).trace) ∧
        IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
        ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦ 𝓜 ω (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
            ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
              (Matrix.tracelessPart (Fin N) (colourDirection N) :
                Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hsmall : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω) < 1 / 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ω : ℝ ↦
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * ω)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [eventually_and_extendedBlockAverageMap_eq_of_mem_curry hG hGeq
    (IsBalabanRepresentation.exists_isPolarizationKernel_one_extendedBlockAverageMap hN hLodd ho
      ho')] with r hr
  filter_upwards [hr, hsmall] with ω ⟨hP, he⟩ hω2 m 𝔭 γ g₀ x D Dom hR hε₀ hκω hcG hγ k hk hreg
    hp hpairs
  have hpos : 0 < 𝔭.ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have e : (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦ 𝓜 ω (towerSize L 2 j) U) =
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryExtendedBlockAverageMap r
          ((((2 * Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * √(Fintype.card (Fin N)) + 1) * ω) ω L
          (towerSize L 2 j) U :=
    funext fun j ↦ funext fun U ↦ (congrFun (he (towerSize L 2 j)) U).symm
  rw [e] at hR ⊢
  exact hP ω m 𝔭 γ g₀ x D Dom hR hε₀ hκω (competitorBound_lt_mul_threshold hpos.le hκω)
    ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_lt hω2) hcG hγ k hk hreg hp
    hpairs

open scoped ComplexOrder in
/-- **The polarisation kernel of the first level at the Lie-mean `𝓜`, for `SU(2)`**
(CMP 109 (5.7)–(5.9) at one averaging step, odd `L`; [CA] (4.2:eq-increment-1..3) at
`T = 𝓜 = lieMeanExtendedBlockAverageMap ω`, I:L808–842): for all small chart radii `r` and then
all small thresholds `ω`, for every level `m` and every representation of the Wilson torus whose
one-step maps are the Lie-mean `𝓜 ω` (on any domains), with `0 < 𝔭.ε₀`, `𝔭.ε₀ L⁻² < ω` and the
hypotheses of `IsBalabanRepresentation.exists_couplingKernelOnTorus_one_eq`, the coefficient `π`
of the polarisation tensor of the level-1 term sum through the `SU(2)` chart of
`barycentricCoarseLogC r` exists, is a polarisation kernel, and the coupling kernel of the first
level at `𝓜 ω` is read off it
(`IsBalabanRepresentation.exists_isPolarizationKernel_one_of_mem_curry` at
`exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two`). The chart radius `r` is
formalization data absent from the source; one averaging step, `SU(2)`: NOT the source
statement. -/
theorem IsBalabanRepresentation.exists_isPolarizationKernel_one_lieMean_fin_two {L : ℕ}
    [NeZero L] (hLodd : Odd L) {o : List (Fin 4)} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ω in 𝓝[>] (0 : ℝ), ∀ (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin 2) L 2 (j + 1))),
      IsBalabanRepresentation 2 L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin 2) L 2 (j + 1)) ↦
          lieMeanExtendedBlockAverageMap ω L (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      0 < 𝔭.cubeGauge → 0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) → 𝔭.RegularPairsInDomains 2 L (m + 1) →
      ∃ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
        (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
          (a b : Matrix (Fin 2) (Fin 2) ℂ), b.trace = 0 →
          polarization (specialUnitaryChartComp
              (specialUnitaryBackgroundField (Fin 2) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r))
              ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
            π (x - x') μ ν * (a * b).trace) ∧
        IsPolarizationKernel (Pi.single · 1) (fun μ ν y ↦ π y μ ν) ∧
        ∀ u : Fin 4 → ℤ, couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin 2) L 2 (j + 1)) ↦
              lieMeanExtendedBlockAverageMap ω L (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
            ((Matrix.tracelessPart (Fin 2) (colourDirection 2) : Matrix (Fin 2) (Fin 2) ℂ) *
              (Matrix.tracelessPart (Fin 2) (colourDirection 2) :
                Matrix (Fin 2) (Fin 2) ℂ)).trace).re / colourNormSq 2 := by
  obtain ⟨G, hG, -, hGeq⟩ := exists_mem_curry_extendedBlockAverageMap_eq_lieMean_fin_two
    (ι := Fin 4) (L := L)
  exact IsBalabanRepresentation.exists_isPolarizationKernel_one_of_mem_curry le_rfl hLodd ho ho'
    (𝓜 := fun ω M ↦ lieMeanExtendedBlockAverageMap ω L M) hG hGeq

end LatticeGauge
