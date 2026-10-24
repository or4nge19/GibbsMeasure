/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalAverageBound
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# CMP 98 Proposition 1 for the special unitary block average, locally

The carrier's averaging map of `SU(n)` fields (`torusSpecialUnitaryBlockAverageMap`) is
`exp (i Y₀) U(c)` with `Y₀` the **traceless part** of the generator of the double-contour average;
CMP 98 Proposition 1 (`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`) is about
the double-contour average itself (`torusBlockAverageMap`). The two agree when the generator is
traceless (`toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero`). This file proves that
it is, from the plaquettes near the block centre only (research note RS11 `box_average.md` §5,
the special-unitary correction to the box leaf `BoxAverageCompatibility`):

* `exists_trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near`: there is `r > 0` (depending on
  `n`) such that if the plaquettes within `2 (d + 1) L + 1` of the centre of the block of `c` are
  within `δ` of `1` and `(2 (d + 1) L)² δ < r`, the generator of the average on `c` is traceless:
  its loops are special unitary and within `(2 (d + 1) L)² δ` of `1`
  (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`), so their arguments are traceless
  (`Matrix.exists_trace_argSelfAdjoint_eq_zero`).
* `exists_norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near`: **CMP 98
  Proposition 1 for `SU(n)`**, with the hypotheses of the `U(n)` statement on the plaquettes
  within `(2 d + 3) L + 1` of the centre and `(2 (d + 1) L)² δ < r`: the four links of the coarse
  plaquette are the double-contour averages, and the coarse plaquette is within
  `L² δ + C₀ (L² δ)²` of `1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The generator of the special unitary average is traceless near its block centre**: there is
`r > 0` such that if the plaquettes within `2 (d + 1) L + 1` of the centre of the block of `c` are
within `δ` of `1`, with `(2 (d + 1) L)² δ < r`, the generator on `c` is traceless. -/
theorem exists_trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near :
    ∃ r > 0, ∀ {L N : ℕ} [NeZero L] [NeZero N]
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (c : LatticeLink (ι → ZMod N) ι) {δ : ℝ}, 0 ≤ δ →
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) →
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < r →
      ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
        Matrix n n ℂ).trace = 0 := by
  obtain ⟨r, hr, h⟩ := Matrix.exists_trace_argSelfAdjoint_eq_zero (n := n)
  refine ⟨r, hr, fun {L N} _ _ U c δ hδ hRM hp hr' ↦ ?_⟩
  rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Matrix.trace_smul, h _ ?_ ?_, smul_zero]
  · rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  · exact (norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ _ hRM hp c.dir ht).trans_lt hr'

/-- **CMP 98 Proposition 1 for the special unitary block average** (T. Bałaban, CMP 98 (1985),
17, (51), for the averaging map of `SU(n)` fields `torusSpecialUnitaryBlockAverageMap`): there is
`r > 0` such that, under the hypotheses of the `U(n)` statement
(`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`) on the plaquettes within
`(2 d + 3) L + 1` of the centre `y` of the block `z`, and `(2 (d + 1) L)² δ < r`, the coarse
plaquette `(z; μ ν)` is within `L² δ + C₀ (L² δ)²` of `1`, `C₀ = 432 κ²`,
`κ = π (d + 1) (2 d + 3)`. -/
theorem exists_norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near :
    ∃ r > 0, ∀ {L N : ℕ} [NeZero L] [NeZero N]
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν) {δ : ℝ},
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        torusDist p.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1 →
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < r →
      ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U)
          ⟨z, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
          (L ^ 2 * δ) ^ 2 := by
  obtain ⟨r, hr, htr⟩ := exists_trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near
    (ι := ι) (n := n)
  refine ⟨r, hr, fun {L N} _ _ U z μ ν hμν δ hp hN hδ hr' ↦ ?_⟩
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hp ⟨torusBlockCenter L N z, μ, ν, hμν⟩ (by
      rw [torusDist_self]
      positivity))
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by
    refine le_trans ?_ hN
    have := NeZero.pos L
    nlinarith
  -- the averages on the links whose block centre is within `L` of `y` are double-contour averages
  have hlink (c : LatticeLink (ι → ZMod N) ι)
      (hc : torusDist (torusBlockCenter L N c.site) (torusBlockCenter L N z) ≤ L) :
      Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
        torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c := by
    refine toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c
      (htr U c hδ0 hRM (fun p hp' ↦ hp p ?_) hr')
    calc torusDist p.site (torusBlockCenter L N z)
        ≤ torusDist p.site (torusBlockCenter L N c.site) +
          torusDist (torusBlockCenter L N c.site) (torusBlockCenter L N z) :=
          torusDist_triangle _ _ _
      _ ≤ (2 * (Fintype.card ι + 1) * L + 1 : ℝ) + L := by
          exact_mod_cast add_le_add hp' hc
      _ = (2 * Fintype.card ι + 3) * L + 1 := by ring
  have h0 : torusDist (torusBlockCenter L N z) (torusBlockCenter L N z) ≤ L := by
    rw [torusDist_self]
    positivity
  have hcoe : ((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U)
      ⟨z, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N (toUnitaryField U))
        ⟨z, μ, ν, hμν⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    change ((Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1)
      (torusSpecialUnitaryBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩) : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) = _
    rw [plaquetteHolonomy_eq_pathHolonomy, map_pathHolonomy, ← plaquetteHolonomy_eq_pathHolonomy]
    simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply]
    rw [hlink ⟨z, μ⟩ h0,
      hlink ⟨z + Pi.single μ 1, ν⟩ (torusDist_torusBlockCenter_add_single_le z μ),
      hlink ⟨z + Pi.single ν 1, μ⟩ (torusDist_torusBlockCenter_add_single_le z ν),
      hlink ⟨z, ν⟩ h0]
  rw [hcoe]
  exact norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near (toUnitaryField U) z hμν
    hp hN hδ

end LatticeGauge
