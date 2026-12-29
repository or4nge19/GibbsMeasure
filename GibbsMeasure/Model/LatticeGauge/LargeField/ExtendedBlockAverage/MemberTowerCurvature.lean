/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OneStepClassAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration

/-!
# Intermediate plaquette bounds at the extended tower

CMP 98 (52)-(54) for the actual extended average, with the printed factor two.
The existing member estimate is applied at each target level. Its side-at-least-three
guard includes every positive level of the tower over base side two when `L ≥ 2`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- Finest plaquette control implies the scale-dependent intermediate bound for the actual
extended average. Constants are chosen before the volume, depth and field. The guard
`3 ≤ towerSize L N i` is precisely that of the existing member curvature theorem. -/
theorem eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K, 3 ≤ towerSize L N i →
            ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) (finestAverageTower L 𝓐 N K U i) p :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                  2 * εᵥ / (L : ℝ) ^ (2 * i) := by
  apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
    (Q := fun L rB εB εᵥ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB
          (thresholdOfTolerance (Fin 4) (Fin n) L εB) L
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K, 3 ≤ towerSize L N i →
            ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) (finestAverageTower L 𝓐 N K U i) p :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                  2 * εᵥ / (L : ℝ) ^ (2 * i))
  intro L hLp
  have : NeZero L := ⟨hLp.ne'⟩
  by_cases hL : 2 ≤ L
  · filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap
      (ι := Fin 4) (n := Fin n) (L := L)] with rB hrB
    filter_upwards [hrB, self_mem_nhdsWithin] with εB hεB hεB₀
    let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
    have hω : 0 < ω :=
      mul_pos (inv_pos.2 (contourToleranceFactor_pos (ι := Fin 4) (n := Fin n) L)) hεB₀
    obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
      (hεB ω hω).exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
    have hbudget : 0 < min (ϖ₀ / 2) ((1 / 3) / (C₀ + 1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hbudget] with εᵥ hεᵥ
    intro _ _ N K _ 𝓐 U hU i hi hside p
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hL₀ : (0 : ℝ) < L := by positivity
    have hεϖ : 2 * εᵥ ≤ ϖ₀ := by
      have h := hεᵥ.2.trans_le (min_le_left _ _)
      linarith
    have hCε : C₀ * εᵥ ≤ 1 / 3 := by
      have h := (lt_div_iff₀ (by linarith : 0 < C₀ + 1)).1
        (hεᵥ.2.trans_le (min_le_right _ _))
      nlinarith [hεᵥ.1]
    let β := εᵥ / (L : ℝ) ^ (2 * i)
    have hβ₀ : 0 ≤ β := div_nonneg hεᵥ.1.le (pow_nonneg hL₀.le _)
    have hβε : β ≤ εᵥ := div_le_self hεᵥ.1.le (one_le_pow₀ hL₁)
    have hquot : β / (L : ℝ) ^ (2 * (K - i)) = εᵥ / (L : ℝ) ^ (2 * K) := by
      dsimp only [β]
      rw [div_div, ← pow_add]
      congr 2
      omega
    have hp := H N K i hi hside hside U β hβ₀
      ((mul_le_mul_of_nonneg_left hβε hC₀).trans hCε)
      ((mul_le_mul_of_nonneg_left hβε zero_le_two).trans hεϖ) p
      (fun q _ ↦ by rw [hquot]; exact hU q)
    exact hp.1.trans (hp.2.trans_eq (by dsimp only [β]; ring))
  · refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ ↦ ?_
    intro _ h
    exact False.elim (hL h)

/-- On the base-side-two tower, the finest class of (52) implies the intermediate
input-level premise of `MemberTowerAnalytic`. Every such level has side at least four;
no curvature estimate on the terminal side-two plaquettes is used. -/
theorem eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_inputs_le
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L → ∀ K : ℕ,
      let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
        (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
      ∀ U : LevelField (Fin 4) (Fin n) L 2 K,
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * K)) →
        ∀ j < K, ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) (finestAverageTower L 𝓐 2 K U (j + 1)) p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ := by
  refine (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n).mono
    fun L 𝔭 εᵥ _ H ↦ ?_
  intro _ hL K 𝓐 U hU j hj p
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by positivity
  have hL₁ : (1 : ℝ) ≤ L := by linarith
  have hside : 3 ≤ towerSize L 2 (j + 1) := by
    rw [towerSize_eq]
    have hp : L ^ 1 ≤ L ^ (j + 1) :=
      pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
    simp only [pow_one] at hp
    omega
  have h := H hL 2 K U hU (j + 1) (by omega) hside p
  have hε₀ : 0 ≤ εᵥ := by
    have hp := (norm_nonneg _).trans (hU ⟨0, 0, 1, by decide⟩)
    have hm := mul_le_mul_of_nonneg_right hp (pow_nonneg hL₀.le (2 * K))
    simpa only [zero_mul, div_mul_cancel₀ εᵥ (pow_ne_zero _ hL₀.ne')] using hm
  have hp : 2 ≤ (L : ℝ) ^ (2 * (j + 1)) := by
    have hpow : (L : ℝ) ^ 1 ≤ (L : ℝ) ^ (2 * (j + 1)) :=
      pow_le_pow_right₀ hL₁ (by omega)
    simp only [pow_one] at hpow
    exact hL₂.trans hpow
  exact h.trans ((div_le_iff₀ (pow_pos hL₀ _)).2
    (by nlinarith [mul_nonneg hε₀ (sub_nonneg.2 hp)]))

end LatticeGauge
