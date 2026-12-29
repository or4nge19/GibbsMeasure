/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRealTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTowerTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerCurvature

/-!
# Uniform transported coordinates at the extended-average tower

The finest plaquette bound supplies the scale-dependent estimates at the actual extended
backgrounds. The common host composition theorem includes the bottom side-two step.
`eventuallyChosenAt_finestComplexAverageDefined_of_finest` (`MemberTowerDomain`)
supplies the native plain domains, the domain premise of CMP 99b (3.115) at every depth
(`straightenedLinearization_gaugeDirection`), of the tower bridge between the plain and
straightened derivatives (`straightenedLinearization_eq_root_sub_gauge`) and of the
CMP 99b (3.14) normalisation (`hasFDerivAt_straightenedIterate_normalized`).
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- On the finest plaquette class, the actual extended background tower is the native
plain complex tower. Every colour rank and every base side at least two is included. -/
theorem eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K,
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U i) =
              fun c ↦ finestComplexAverage L N K i
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) c := by
  let P := fun (L : ℕ) (rB εB εᵥ : ℝ) ↦ ∀ [NeZero L], 0 ≤ εᵥ ∧
    ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * εᵥ) →
        ∀ c,
          (torusSpecialUnitaryExtendedBlockAverageMap rB εB
            (thresholdOfTolerance (Fin 4) (Fin n) L εB) L N U c :
              Matrix (Fin n) (Fin n) ℂ) =
            (complexBlockAverage L N
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) c :
                Matrix (Fin n) (Fin n) ℂ)
  have HP : EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ @P L 𝔭.rBary 𝔭.εBary εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := P)
    intro L hLp
    have : NeZero L := ⟨hLp.ne'⟩
    filter_upwards
      [eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_eq_complexBlockAverage
        (ι := Fin 4) (n := Fin n) (L := L)] with rB hrB
    filter_upwards [hrB, self_mem_nhdsWithin] with εB hεB hεB₀
    let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
    have hω : 0 < ω :=
      mul_pos (inv_pos.2 (contourToleranceFactor_pos (ι := Fin 4) (n := Fin n) L)) hεB₀
    obtain ⟨κ, hκ, hκ₀⟩ := ((hεB ω hω).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (half_pos hκ₀)] with εᵥ hεᵥ
    intro _
    refine ⟨hεᵥ.1.le, fun N _ U hU c ↦ hκ N U (fun p ↦ ?_) c⟩
    exact (hU p).trans (by linarith [hεᵥ.2])
  refine (HP.and
    (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 𝒯 U hU i hi
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  induction hi using Nat.decreasingInduction with
  | self =>
    funext c
    rw [finestComplexAverage_self]
    apply Units.ext
    change (𝒯 N K U K c : Matrix (Fin n) (Fin n) ℂ) = (U c : Matrix (Fin n) (Fin n) ℂ)
    exact congrArg (fun u : Matrix.specialUnitaryGroup (Fin n) ℂ ↦
      (u : Matrix (Fin n) (Fin n) ℂ))
        (finestAverage_self_apply_of_map U c (fun j ↦ 𝓐 (towerSize L N j)))
  | of_succ j hj ih =>
    have hrec : 𝒯 N K U j = 𝓐 (towerSize L N j) (𝒯 N K U (j + 1)) :=
      finestAverage_succ (by omega) U (fun j ↦ 𝓐 (towerSize L N j))
    have hcoarse :
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
          𝒯 N K U j) =
        complexBlockAverage L (towerSize L N j)
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
            𝒯 N K U (j + 1)) := by
      rw [hrec]
      funext c
      apply Units.ext
      apply (@h.1 hinst).2 (towerSize L N j) (𝒯 N K U (j + 1)) _ c
      intro p
      have hside : 3 ≤ towerSize L N (j + 1) := by
        rw [towerSize_eq]
        have hp : L ^ 1 ≤ L ^ (j + 1) :=
          pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
        simp only [pow_one] at hp
        nlinarith
      have hb := @h.2 hinst hL N K _ U hU (j + 1) (by omega) hside p
      exact hb.trans (div_le_self (mul_nonneg zero_le_two (@h.1 hinst).1)
        (one_le_pow₀ hL₁))
    exact hcoarse.trans ((congrArg (complexBlockAverage L (towerSize L N j)) ih).trans
      (finestComplexAverage_succ (by omega)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)).symm)

/-- The transported double-bar coordinates at the actual extended-average backgrounds
have a holomorphic radius and normalized bound independent of depth and volume on CMP 98 (52).
The base torus may have side two. -/
theorem exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_extended_of_finest
    (n : ℕ) :
    ∃ r C : ℕ → ℝ, (∀ L, 0 < r L ∧ 1 ≤ C L) ∧
      EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K,
            let f := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
              towerNewCoordOf L N K
                (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
                (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                (fun _ _ ↦ [complexContourTransport L])
                (fun j ↦ Unitary.toUnits ∘
                  (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U j)
                (((L : ℝ) ^ K)⁻¹ • a) i
            AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 (r L)) ∧
              ∀ a ∈ Metric.ball 0 (r L), ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖ := by
  let P := fun (L : ℕ) (r C εᵥ : ℝ) ↦ ∀ [NeZero L], 2 ≤ L →
    ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ W : (j : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N j)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ j < K, ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) (W (j + 1)) p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              2 * εᵥ / (L : ℝ) ^ (2 * (j + 1))) →
        ∀ i ≤ K,
          let f := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
            towerNewCoordOf L N K
              (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
              (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L])
              (fun j ↦ Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W j)
              (((L : ℝ) ^ K)⁻¹ • a) i
          AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
            ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖
  have Hbase (L : ℕ) : ∃ r > 0, ∃ C ≥ 1, ∃ δ > 0,
      @P L r C (δ / 2) := by
    by_cases hL : 2 ≤ L
    · have : NeZero L := ⟨by omega⟩
      obtain ⟨δ, hδ, r, hr, C, hC, H⟩ :=
        exists_analyticOnNhd_smul_towerNewCoordOf_of_plaquette_le
          (ι := Fin 4) (n := Fin n) hL
      refine ⟨r, hr, C, hC, δ, hδ, ?_⟩
      intro _ _ N K _ hN W hW
      apply H N K hN W
      intro j hj p
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hW j hj p
    · refine ⟨1, zero_lt_one, 1, le_rfl, 1, zero_lt_one, ?_⟩
      intro _ h
      exact (hL h).elim
  choose r hr C hC δ hδ H using Hbase
  refine ⟨r, C, fun L ↦ ⟨hr L, hC L⟩, ?_⟩
  have HP : EventuallyChosenAt fun L _ εᵥ _ ↦ @P L (r L) (C L) εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun L _ _ εᵥ ↦ @P L (r L) (C L) εᵥ)
    intro L _
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hδ L))] with εᵥ hεᵥ
    intro hinst hL N K _ hN W hW
    apply H L hL N K hN W
    intro j hj p
    exact (hW j hj p).trans (div_le_div_of_nonneg_right
      (by linarith [hεᵥ.2]) (by positivity))
  refine (HP.and
    (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 𝒯 U hU
  apply @h.1 hinst hL N K _ hN (fun j ↦ 𝒯 N K U j)
  intro j hj p
  have hside : 3 ≤ towerSize L N (j + 1) := by
    rw [towerSize_eq]
    have hp : L ^ 1 ≤ L ^ (j + 1) :=
      pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
    simp only [pow_one] at hp
    nlinarith
  exact @h.2 hinst hL N K _ U hU (j + 1) (by omega) hside p

/-- Inside-order corollary of the radius and bound chosen as functions of `L` alone. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_smul_towerNewCoordOf_extended_of_finest
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (r : ℝ), 0 < r ∧ ∃ (C : ℝ), 1 ≤ C ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K,
            let f := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
              towerNewCoordOf L N K
                (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
                (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                (fun _ _ ↦ [complexContourTransport L])
                (fun j ↦ Unitary.toUnits ∘
                  (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U j)
                (((L : ℝ) ^ K)⁻¹ • a) i
            AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
              ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  obtain ⟨r, C, hpos, H⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_extended_of_finest n
  exact H.mono fun L _ _ _ h hinst hL ↦
    ⟨r L, (hpos L).1, C L, (hpos L).2, @h hinst hL⟩

/-- Real traceless transported coordinates at the actual extended-average backgrounds,
on the same finest plaquette class and including the bottom side-two step. The constants
precede the volume and depth. -/
theorem exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_real_extended_of_finest
    (n : ℕ) :
    ∃ r C : ℕ → ℝ, (∀ L, 0 < r L ∧ 1 ≤ C L) ∧
      EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K,
            let f := fun a :
                (LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)) ↦
              towerNewCoordOf L N K
                (fun x : Matrix.tracelessSelfAdjoint (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
                ((Matrix.tracelessPart (Fin n)).comp
                  (selfAdjointPartL ℝ (Matrix (Fin n) (Fin n) ℂ)))
                (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                (fun _ _ ↦ [complexContourTransport L])
                (fun j ↦ Unitary.toUnits ∘
                  (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U j)
                (((L : ℝ) ^ K)⁻¹ • a) i
            AnalyticOnNhd ℝ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 (r L)) ∧
              ∀ a ∈ Metric.ball 0 (r L), ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖ := by
  let P := fun (L : ℕ) (r C εᵥ : ℝ) ↦ ∀ [NeZero L], 2 ≤ L →
    ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ W : (j : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N j)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ j < K, ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) (W (j + 1)) p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              2 * εᵥ / (L : ℝ) ^ (2 * (j + 1))) →
        ∀ i ≤ K,
          let f := fun a :
                (LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)) ↦
            towerNewCoordOf L N K
              (fun x : Matrix.tracelessSelfAdjoint (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
              ((Matrix.tracelessPart (Fin n)).comp
                  (selfAdjointPartL ℝ (Matrix (Fin n) (Fin n) ℂ)))
                (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L])
              (fun j ↦ Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W j)
              (((L : ℝ) ^ K)⁻¹ • a) i
          AnalyticOnNhd ℝ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
            ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖
  have Hbase (L : ℕ) : ∃ r > 0, ∃ C ≥ 1, ∃ δ > 0,
      @P L r C (δ / 2) := by
    by_cases hL : 2 ≤ L
    · have : NeZero L := ⟨by omega⟩
      obtain ⟨δ, hδ, r, hr, C, hC, H⟩ :=
        exists_analyticOnNhd_smul_towerNewCoordOf_real_of_plaquette_le
          (ι := Fin 4) (n := Fin n) hL
      refine ⟨r, hr, C, hC, δ, hδ, ?_⟩
      intro _ _ N K _ hN W hW
      apply H N K hN W
      intro j hj p
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hW j hj p
    · refine ⟨1, zero_lt_one, 1, le_rfl, 1, zero_lt_one, ?_⟩
      intro _ h
      exact (hL h).elim
  choose r hr C hC δ hδ H using Hbase
  refine ⟨r, C, fun L ↦ ⟨hr L, hC L⟩, ?_⟩
  have HP : EventuallyChosenAt fun L _ εᵥ _ ↦ @P L (r L) (C L) εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun L _ _ εᵥ ↦ @P L (r L) (C L) εᵥ)
    intro L _
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hδ L))] with εᵥ hεᵥ
    intro hinst hL N K _ hN W hW
    apply H L hL N K hN W
    intro j hj p
    exact (hW j hj p).trans (div_le_div_of_nonneg_right
      (by linarith [hεᵥ.2]) (by positivity))
  refine (HP.and
    (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 𝒯 U hU
  apply @h.1 hinst hL N K _ hN (fun j ↦ 𝒯 N K U j)
  intro j hj p
  have hside : 3 ≤ towerSize L N (j + 1) := by
    rw [towerSize_eq]
    have hp : L ^ 1 ≤ L ^ (j + 1) :=
      pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
    simp only [pow_one] at hp
    nlinarith
  exact @h.2 hinst hL N K _ U hU (j + 1) (by omega) hside p

/-- Inside-order corollary of the radius and bound chosen as functions of `L` alone. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_smul_towerNewCoordOf_real_extended_of_finest
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (r : ℝ), 0 < r ∧ ∃ (C : ℝ), 1 ≤ C ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K,
            let f := fun a :
                (LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)) ↦
              towerNewCoordOf L N K
                (fun x : Matrix.tracelessSelfAdjoint (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
                ((Matrix.tracelessPart (Fin n)).comp
                  (selfAdjointPartL ℝ (Matrix (Fin n) (Fin n) ℂ)))
                (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                (fun _ _ ↦ [complexContourTransport L])
                (fun j ↦ Unitary.toUnits ∘
                  (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U j)
                (((L : ℝ) ^ K)⁻¹ • a) i
            AnalyticOnNhd ℝ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
              ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  obtain ⟨r, C, hpos, H⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_real_extended_of_finest n
  exact H.mono fun L _ _ _ h hinst hL ↦
    ⟨r L, (hpos L).1, C L, (hpos L).2, @h hinst hL⟩

/-- The native straightened iterate of the finest field has the depth independent
bound on the actual extended class. The background identification and the transported
signature discharge the reduction to the source's existing complex iterate. -/
theorem exists_eventuallyChosenAt_analyticOnNhd_smul_straightenedIterate_extended_of_finest
    (n : ℕ) :
    ∃ r C : ℕ → ℝ, (∀ L, 0 < r L ∧ 1 ≤ C L) ∧
      EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
            let f := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
              straightenedIterate L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) Uc)
                (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a))
            AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 (r L)) ∧
              ∀ a ∈ Metric.ball 0 (r L), ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖ := by
  obtain ⟨r, C, hpos, H⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_extended_of_finest n
  refine ⟨r, C, hpos, ?_⟩
  refine (H.and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
    𝔭.rBary 𝔭.εBary
    (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
  let 𝒯 := finestAverageTower L 𝓐
  let Uc := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
  let W := fun j ↦ Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U j
  let Wc := fun j c ↦ finestComplexAverage L N K j Uc c
  let F := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
    towerNewCoordOf L N K
      (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
      (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
      (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • a) i
  let G := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
    straightenedIterate L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) Uc)
      (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a))
  have heq : F = G := by
    funext a
    exact (towerNewCoordOf_congr_background (L := L) (N := N) (K := K)
      (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
      (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
      (fun _ _ ↦ [complexContourTransport L]) W Wc
      (((L : ℝ) ^ K)⁻¹ • a) hi
      (fun j _ hj ↦ @h.2 hinst hL N K _ hN U hU j hj)).trans
        (towerNewCoordOf_eq_straightenedIterate Uc _ hi)
  change AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • G a) (Metric.ball 0 (r L)) ∧
    ∀ a ∈ Metric.ball 0 (r L), ‖G a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖
  rw [← heq]
  exact @h.1 hinst hL N K _ hN U hU i hi

/-- Inside-order corollary of the radius and bound chosen as functions of `L` alone. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_smul_straightenedIterate_extended_of_finest
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (r : ℝ), 0 < r ∧ ∃ (C : ℝ), 1 ≤ C ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
            let f := fun a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K)) ↦
              straightenedIterate L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi) Uc)
                (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a))
            AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • f a) (Metric.ball 0 r) ∧
              ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖a‖ := by
  obtain ⟨r, C, hpos, H⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_straightenedIterate_extended_of_finest n
  exact H.mono fun L _ _ _ h hinst hL ↦
    ⟨r L, (hpos L).1, C L, (hpos L).2, @h hinst hL⟩

end LatticeGauge
