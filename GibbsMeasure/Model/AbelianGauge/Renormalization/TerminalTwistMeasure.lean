/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBackgroundBridge

/-!
# The normalized twist measure and the twisted tower integrals

Inputs of QED3.tex 31a47c5 eq:term-partition-free-bound (prop:term-partition-bounds,
l.15031–15037, proof l.15060–15091) at the carrier objects; the partition-free bound itself is NOT
stated here (owed: its assembly from r1's `abs_log_partition_sub_le_of_twistAverage`, next round).

* `integral_cond_twistBox`: the normalized twist measure `volume[|[-π, π]³]` is a probability
  measure, and its integrals are the twist averages `∫_{[-π, π]³} g dθ/(2π)³` (the measure of
  the twists in the print's `ν̄ = ∫ ν^θ dθ/(2π)³`, l.14551–14556, l.16855).
* `integrable_cond_twistBox_of_continuous`: continuous functions of the twist are integrable.
* `continuous_integral_mul_fineWeight`: for bounded measurable `Φ`, the twisted tower integral
  `θ ↦ ∫ Φ(F) w_N(A(F) + H_θ) dγ_{N'}(F)` is continuous (the print: "all integrands are
  continuous in θ", l.15074).
* `setIntegral_towerGood_fineWeight_eq_integral_indicator`: the small-field mass of
  `re_setIntegral_towerGood_fineWeight_bounds` (terminal twist `L^{-k} c_θ`, `c_θ = θ/(qN)`) is the
  integral of `1_𝔊` times the fine weight at `A(F) + H_θ`, `H_θ = θ/(qN')`, `N' = L^k N`: the form
  of `TerminalBackgroundBridge`.

The fine weight here is the carrier's `fineWeight` (periodic denominator); the print's
normalisation is the antiperiodic one, and these lemmas are linear in `w_N` (any normalisation).

## References

* QED3.tex 31a47c5 §subsec:term-partition-bounds l.15000–15095.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The normalized twist measure** `volume[|[-π, π]³]` is a probability measure, and its
integrals are the twist averages `∫_{[-π, π]³} g dθ/(2π)³`. -/
theorem integral_cond_twistBox (g : (Fin 3 → ℝ) → ℝ) :
    IsProbabilityMeasure (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) ∧
      ∫ θ, g θ ∂(volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) =
        ((2 * Real.pi) ^ 3)⁻¹ * ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          g θ := by
  have hvol : volume.real (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) =
      (2 * Real.pi) ^ 3 := measureReal_twistBox (n := 2)
  have hpos : 0 < (volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).toReal := by
    rw [← measureReal_def, hvol]
    positivity
  obtain ⟨h0, htop⟩ := ENNReal.toReal_pos_iff.1 hpos
  refine ⟨cond_isProbabilityMeasure_of_finite h0.ne' htop.ne, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, hvol,
    smul_eq_mul]

section Tower

variable {L : ℕ} [NeZero L]

/-- A continuous function of the twist is integrable for the normalized twist measure. -/
theorem integrable_cond_twistBox_of_continuous {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) :
    Integrable g (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) := by
  have hvol : volume.real (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) =
      (2 * Real.pi) ^ 3 := measureReal_twistBox (n := 2)
  have hpos : 0 < (volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi)).toReal := by
    rw [← measureReal_def, hvol]
    positivity
  obtain ⟨h0, -⟩ := ENNReal.toReal_pos_iff.1 hpos
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).smul_measure (ENNReal.inv_ne_top.2 h0.ne')

/-- **The twisted tower integrals are continuous in the twist**: for bounded measurable `Φ`,
`θ ↦ ∫ Φ(F) w_N(A(F) + H_θ) dγ_{N'}(F)` is continuous (dominated by `C · sup |w_N|`). -/
theorem continuous_integral_mul_fineWeight (k N : ℕ) [NeZero N] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ εv q M m : ℝ)
    {Φ : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) → ℂ}
    (hΦm : Measurable Φ) {C : ℝ} (hΦ : ∀ G, ‖Φ G‖ ≤ C) :
    Continuous fun θ : Fin 3 → ℝ ↦ ∫ G, Φ G *
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
      ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  obtain ⟨Cw, hCw⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hΦ 0)
  have hθc : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      Continuous fun θ : Fin 3 → ℝ ↦ fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) := fun G ↦ by
    refine (continuous_fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m).comp ?_
    refine continuous_pi fun l ↦ ?_
    exact Complex.continuous_ofReal.comp (continuous_const.add ((continuous_apply _).div_const _))
  have hGc : ∀ θ : Fin 3 → ℝ, Continuous fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
          θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) := fun θ ↦ by
    refine (continuous_fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m).comp ?_
    refine continuous_pi fun l ↦ ?_
    exact Complex.continuous_ofReal.comp (((continuous_apply l).comp
      (continuous_towerTransversePotential k N)).add continuous_const)
  refine continuous_of_dominated (bound := fun _ ↦ C * Cw) (fun θ ↦ ?_) (fun θ ↦ ?_)
    (integrable_const _) ?_
  · exact hΦm.aestronglyMeasurable.mul (hGc θ).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun G ↦ (norm_mul_le _ _).trans
      (mul_le_mul (hΦ G) ?_ (norm_nonneg _) hC0)
    have h := hCw fun l ↦ towerTransversePotential (Fin 3) L k N G l +
      θ l.dir / (q * (towerSize L N k : ℕ))
    rwa [add_zero] at h
  · exact Filter.Eventually.of_forall fun G ↦ continuous_const.mul (hθc G)

/-- **The small-field mass of the tower's measure in the twist-average form**: the fine-weight
integral over `𝔊` at `A(F) + L^{-k} c_θ`, `c_θ = θ/(qN)`, is the integral of `1_𝔊` times the fine
weight at `A(F) + H_θ`, `H_θ = θ/(qN')`, `N' = L^k N`. -/
theorem setIntegral_towerGood_fineWeight_eq_integral_indicator (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) (t : ℝ) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ εv q M m : ℝ)
    (θ : Fin 3 → ℝ) :
    ∫ F in towerGood (Fin 3) L b k N qb t,
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
            ((L : ℝ) ^ k)⁻¹ * (fun μ ↦ θ μ / (q * N)) l.dir : ℝ) : ℂ)) + 0)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ G, (((towerGood (Fin 3) L b k N qb t).indicator 1 G : ℝ) : ℂ) *
        fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
  have hN' : ((towerSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by
    rw [towerSize_eq]
    push_cast
    ring
  have hm : MeasurableSet (towerGood (Fin 3) L b k N qb t) :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N qb t).measurableSet
  rw [← integral_indicator hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  have harg : ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
      ((L : ℝ) ^ k)⁻¹ * (fun μ ↦ θ μ / (q * N)) l.dir : ℝ) : ℂ)) + 0 :
        LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) =
      fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
        θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ) := by
    rw [add_zero]
    funext l
    congr 2
    rw [hN', inv_mul_eq_div, div_div]
    ring
  dsimp only
  by_cases hG : G ∈ towerGood (Fin 3) L b k N qb t
  · rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG, Pi.one_apply, harg]
    simp
  · rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG]
    simp

end Tower

end AbelianGauge
