/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerStraightening
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTowerBridge
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningGaugeDerivative

/-!
# Plain complex tower domains on the finest plaquette class

The actual extended backgrounds supply each native one-step domain, including the bottom
side-two step. Their complex branch identity gives the domain premise of the normalized
derivative (CMP 99b (3.14), `hasFDerivAt_straightenedIterate_normalized`), of CMP 99b (3.115)
at every depth (`straightenedLinearization_gaugeDirection`) and of the tower bridge between
the plain and straightened derivatives (`straightenedLinearization_eq_root_sub_gauge`).
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- Finest plaquette control places the native plain complex average on its domain at
every level. The actual extended backgrounds discharge all one-step domain clauses. -/
theorem eventuallyChosenAt_finestComplexAverageDefined_of_finest (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K, ∀ c, finestComplexAverageDefined L N K i
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) c := by
  let P := fun (L : ℕ) (εᵥ : ℝ) ↦ ∀ [NeZero L], 0 ≤ εᵥ ∧
    ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * εᵥ) →
        ∀ c, (Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) ∈
            complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ) L N c
  have HP : EventuallyChosenAt fun L _ εᵥ _ ↦ P L εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun L _ _ εᵥ ↦ P L εᵥ)
    intro L hL
    have : NeZero L := ⟨hL.ne'⟩
    obtain ⟨δ, hδ, r, hr, C, _, H⟩ :=
      exists_analyticOnNhd_straighteningStep_of_plaquette_le
        (ι := Fin 4) (n := Fin n) (L := L)
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with εᵥ hεᵥ
    intro _
    refine ⟨hεᵥ.1.le, fun N _ U hU c ↦ ?_⟩
    have hb : ∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1)
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘ U) p :
            unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ := by
      intro p
      rw [coe_plaquetteHolonomy_comp_toUnitary]
      exact (hU p).trans (by linarith [hεᵥ.2])
    exact ((H N (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘ U) hb).2 0
      (by simpa only [mem_ball_zero_iff, norm_zero] using hr)).1 c |>.1
  refine (HP.and
    ((eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n).and
      (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage n))).mono
        fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
    𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
  let 𝒯 := finestAverageTower L 𝓐
  let Uc := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
  let W := fun j c ↦ finestComplexAverage L N K j Uc c
  have hrec (j : ℕ) (hj : j < K) :
      W j = complexBlockAverage L (towerSize L N j) (W (j + 1)) :=
    finestComplexAverage_succ (by omega) Uc
  have hdom (j : ℕ) (hj : j < K) : ∀ c,
      W (j + 1) ∈ complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ)
        L (towerSize L N j) c := by
    have heq := @h.2.2 hinst hL N K _ hN U hU (j + 1) (by omega)
    refine (congrArg (fun V : LatticeLink (Fin 4 → ZMod (L * towerSize L N j)) (Fin 4) →
      (Matrix (Fin n) (Fin n) ℂ)ˣ ↦ ∀ c, V ∈
        complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ) L (towerSize L N j) c) heq).mp ?_
    apply (@h.1 hinst).2 (towerSize L N j) (𝒯 N K U (j + 1))
    intro p
    have hside : 3 ≤ towerSize L N (j + 1) := by
      rw [towerSize_eq]
      have hp : L ^ 1 ≤ L ^ (j + 1) :=
        pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
      simp only [pow_one] at hp
      nlinarith
    have hb := @h.2.1 hinst hL N K _ U hU (j + 1) (by omega) hside p
    exact hb.trans (div_le_self (mul_nonneg zero_le_two (@h.1 hinst).1)
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))))
  intro i hi c
  have hf := complexLevelAverageDefined_of_sequence W hrec hdom i (K - i) (by omega) c
  have htop : W K = Uc := funext fun l ↦ finestComplexAverage_self Uc l
  have hcast {s t : ℕ} (ht : s = t) : W s =
      cast (congrArg (fun q ↦ LatticeLink (Fin 4 → ZMod (towerSize L N q)) (Fin 4) →
        (Matrix (Fin n) (Fin n) ℂ)ˣ) ht.symm) (W t) := by subst ht; rfl
  rw [hcast (Nat.add_sub_cancel' hi), htop] at hf
  unfold finestComplexAverageDefined
  rw [dite_eq_left hi]
  exact hf

/-- On one radius chosen from `L` alone, both transported class coordinates have their
analytic estimates and every perturbed step lies in the native straightening domain. The real
input is included in the complex traceless space before applying the existing domain predicate. -/
theorem exists_eventuallyChosenAt_straighteningStepDefined_towerNewCoordOf_extended_of_finest
    (n : ℕ) :
    ∃ r C : ℕ → ℝ, (∀ L, 0 < r L ∧ 1 ≤ C L) ∧
      EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let W := fun U j ↦ Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ finestAverageTower L 𝓐 N K U j
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          let fℂ := fun i (a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K))) ↦
            towerNewCoordOf L N K
              (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
              (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L]) (W U) (((L : ℝ) ^ K)⁻¹ • a) i
          let fℝ := fun i (a : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
              Matrix.tracelessSelfAdjoint (Fin n)) ↦
            towerNewCoordOf L N K
              (fun x : Matrix.tracelessSelfAdjoint (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
              ((Matrix.tracelessPart (Fin n)).comp
                (selfAdjointPartL ℝ (Matrix (Fin n) (Fin n) ℂ)))
              (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
              (fun _ _ ↦ [complexContourTransport L]) (W U) (((L : ℝ) ^ K)⁻¹ • a) i
          (∀ i ≤ K, AnalyticOnNhd ℂ (fun a ↦ (L : ℝ) ^ i • fℂ i a)
              (Metric.ball 0 (r L)) ∧
            ∀ a ∈ Metric.ball 0 (r L), ‖fℂ i a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖) ∧
          (∀ i ≤ K, AnalyticOnNhd ℝ (fun a ↦ (L : ℝ) ^ i • fℝ i a)
              (Metric.ball 0 (r L)) ∧
            ∀ a ∈ Metric.ball 0 (r L), ‖fℝ i a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖) ∧
          (∀ a, ‖a‖ < r L → ∀ j < K, ∀ c,
            straighteningStepDefined L (towerSize L N j) (W U (j + 1)) (fℂ (j + 1) a) c) ∧
          (∀ a, ‖a‖ < r L → ∀ j < K, ∀ c,
            let b := fℝ (j + 1) a
            straighteningStepDefined L (towerSize L N j) (W U (j + 1))
              (fun l ↦ ⟨(b l : Matrix (Fin n) (Fin n) ℂ), (b l).2.2⟩) c) := by
  obtain ⟨rℂ, Cℂ, hℂ, Hℂ⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_extended_of_finest n
  obtain ⟨rℝ, Cℝ, hℝ, Hℝ⟩ :=
    exists_eventuallyChosenAt_analyticOnNhd_smul_towerNewCoordOf_real_extended_of_finest n
  have Hbase (L : ℕ) : ∃ t > 0, ∃ δ > 0,
      ∀ [NeZero L], 2 ≤ L → ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ) →
        ∀ a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (L * N)), ‖a‖ < t → ∀ c,
          straighteningStepDefined L N
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) a c := by
    by_cases hL : 2 ≤ L
    · have : NeZero L := ⟨by omega⟩
      obtain ⟨δ, hδ, t, ht, C, _, H⟩ :=
        exists_analyticOnNhd_straighteningStep_of_plaquette_le
          (ι := Fin 4) (n := Fin n) (L := L)
      refine ⟨t, ht, δ, hδ, ?_⟩
      intro _ _ N _ U hU a ha c
      exact ((H N (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘ U)
        (fun p ↦ by rw [coe_plaquetteHolonomy_comp_toUnitary]; exact hU p)).2 a
          (mem_ball_zero_iff.2 ha)).1 c
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
      intro _ h
      exact (hL h).elim
  choose t ht δ hδ Hbase using Hbase
  let r := fun L ↦ min (min (rℂ L) (rℝ L)) (t L / max (Cℂ L) (Cℝ L))
  have hr (L : ℕ) : 0 < r L := by
    exact lt_min (lt_min (hℂ L).1 (hℝ L).1)
      (div_pos (ht L) (lt_of_lt_of_le zero_lt_one ((hℂ L).2.trans (le_max_left _ _))))
  let C := fun L ↦ max (Cℂ L) (Cℝ L)
  refine ⟨r, C, fun L ↦ ⟨hr L, (hℂ L).2.trans (le_max_left _ _)⟩, ?_⟩
  have Hδ : EventuallyChosenAt fun L _ εᵥ _ ↦ 2 * εᵥ ≤ δ L := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun L _ _ εᵥ ↦ 2 * εᵥ ≤ δ L)
    intro L _
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hδ L))] with εᵥ hεᵥ
    linarith [hεᵥ.2]
  refine (Hℂ.and (Hℝ.and (Hδ.and
    ((eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le n).and
      (EventuallyChosenAt.radii_lt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)))))).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 W U hU fℂ fℝ
  have hstep (j : ℕ) (hj : j < K) (b : Form (Fin 4) (Fin n)
      (Fin 4 → ZMod (towerSize L N (j + 1)))) (hb : ‖b‖ < t L) (c) :
      straighteningStepDefined L (towerSize L N j) (W U (j + 1)) b c := by
    apply Hbase L hL (towerSize L N j) _ _ b hb c
    intro p
    have hside : 3 ≤ towerSize L N (j + 1) := by
      rw [towerSize_eq]
      have hp : L ^ 1 ≤ L ^ (j + 1) :=
        pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
      simp only [pow_one] at hp
      nlinarith
    have hb := @h.2.2.2.1 hinst hL N K _ U hU (j + 1) (by omega) hside p
    exact hb.trans ((div_le_self (mul_nonneg zero_le_two h.2.2.2.2.1.le)
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)))).trans h.2.2.1)
  have hsmall {j : ℕ} {aNorm bNorm C : ℝ} (hC : C ≤ max (Cℂ L) (Cℝ L))
      (ha : aNorm < r L) (hb : bNorm ≤ ((L : ℝ) ^ j)⁻¹ * C * aNorm)
      (ha₀ : 0 ≤ aNorm) : bNorm < t L := by
    have hM : 0 < max (Cℂ L) (Cℝ L) :=
      lt_of_lt_of_le zero_lt_one ((hℂ L).2.trans (le_max_left _ _))
    have hp : ((L : ℝ) ^ j)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)))
    have hha : max (Cℂ L) (Cℝ L) * aNorm < t L := by
      have hh := (lt_div_iff₀ hM).1 (ha.trans_le (min_le_right _ _))
      simpa only [mul_comm] using hh
    have hh : ((L : ℝ) ^ j)⁻¹ * C ≤ max (Cℂ L) (Cℝ L) := by
      calc _ ≤ ((L : ℝ) ^ j)⁻¹ * max (Cℂ L) (Cℝ L) :=
              mul_le_mul_of_nonneg_left hC (by positivity)
           _ ≤ max (Cℂ L) (Cℝ L) := mul_le_of_le_one_left hM.le hp
    exact (hb.trans (mul_le_mul_of_nonneg_right hh ha₀)).trans_lt hha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have H := @h.1 hinst hL N K _ hN U hU i hi
    have hsub : Metric.ball (0 : Form (Fin 4) (Fin n)
        (Fin 4 → ZMod (towerSize L N K))) (r L) ⊆ Metric.ball 0 (rℂ L) :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨H.1.mono hsub, fun a ha ↦ (H.2 a (hsub ha)).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (norm_nonneg a)
  · intro i hi
    have H := @h.2.1 hinst hL N K _ hN U hU i hi
    have hsub : Metric.ball (0 : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin n)) (r L) ⊆ Metric.ball 0 (rℝ L) :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨H.1.mono hsub, fun a ha ↦ (H.2 a (hsub ha)).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (norm_nonneg a)
  · intro a ha j hj c
    apply hstep j hj _ _ c
    refine hsmall (j := j + 1) (le_max_left _ _) ha ?_ (norm_nonneg a)
    exact (@h.1 hinst hL N K _ hN U hU (j + 1) (by omega)).2 a
      (mem_ball_zero_iff.2 (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  · intro a ha j hj c b
    apply hstep j hj _ _ c
    change ‖b‖ < t L
    refine hsmall (j := j + 1) (le_max_right _ _) ha ?_ (norm_nonneg a)
    exact (@h.2.1 hinst hL N K _ hN U hU (j + 1) (by omega)).2 a
      (mem_ball_zero_iff.2 (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))))

/-- The perturbed native iterate is defined at every level on one radius chosen before
all class constants. This packages every determining-link clause of the existing recursive
domain, using the actual extended backgrounds and their native plain-tower identity. -/
theorem exists_eventuallyChosenAt_straightenedIterateDefined_extended_of_finest (n : ℕ) :
    ∃ r : ℕ → ℝ, (∀ L, 0 < r L) ∧
      EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ (a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N K))), ‖a‖ < r L →
            ∀ i (hi : i ≤ K), ∀ c,
              straightenedIterateDefined L N i (K - i)
                (cast (levelFieldUnits_cast_eq L N hi)
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                (cast (by rw [Nat.add_sub_cancel' hi]) (((L : ℝ) ^ K)⁻¹ • a)) c := by
  obtain ⟨r, C, hpos, HD⟩ :=
    exists_eventuallyChosenAt_straighteningStepDefined_towerNewCoordOf_extended_of_finest n
  refine ⟨r, fun L ↦ (hpos L).1, ?_⟩
  refine (HD.and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU a ha
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
    𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
  let W := fun j ↦ Unitary.toUnits ∘
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ finestAverageTower L 𝓐 N K U j
  let Uc := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
  let b := fun j ↦ towerNewCoordOf L N K
    (fun x : tracelessSubmodule (Fin n) ↦ (x : Matrix (Fin n) (Fin n) ℂ))
    (toTraceless (Fin n)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
    (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • a) j
  have heq (j : ℕ) (hj : j ≤ K) : W j = fun c ↦ finestComplexAverage L N K j Uc c :=
    @h.2 hinst hL N K _ hN U hU j hj
  have hW (j : ℕ) (hj : j < K) :
      W j = complexBlockAverage L (towerSize L N j) (W (j + 1)) :=
    (heq j hj.le).trans ((finestComplexAverage_succ (by omega) Uc).trans
      (congrArg (complexBlockAverage L (towerSize L N j)) (heq (j + 1) (by omega))).symm)
  have hb (j : ℕ) (hj : j < K) :
      b j = straighteningStep L (towerSize L N j) (W (j + 1)) (b (j + 1)) := by
    dsimp only [b]
    rw [towerNewCoordOf_of_lt _ _ _ _ _ _ _ hj]
    erw [stepNewCoordOf_complexContourTransport]
  have hd := (@h.1 hinst hL N K _ hN U hU).2.2.1 a ha
  have htop : W K = Uc := (heq K le_rfl).trans
    (funext fun l ↦ finestComplexAverage_self Uc l)
  have hbtop : b K = ((L : ℝ) ^ K)⁻¹ • a := towerNewCoordOf_self _ _ _ _ _ W _
  intro i hi c
  have H := straightenedIterateDefined_of_sequence W b hW hb hd i (K - i) (by omega) c
  have hcastW {s t : ℕ} (ht : s = t) : W s =
      cast (congrArg (fun q ↦ LatticeLink (Fin 4 → ZMod (towerSize L N q)) (Fin 4) →
        (Matrix (Fin n) (Fin n) ℂ)ˣ) ht.symm) (W t) := by subst ht; rfl
  have hcastb {s t : ℕ} (ht : s = t) : b s =
      cast (congrArg (fun q ↦ Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N q))) ht.symm)
        (b t) := by subst ht; rfl
  rw [hcastW (Nat.add_sub_cancel' hi), hcastb (Nat.add_sub_cancel' hi), htop, hbtop] at H
  exact H

/-- The finest class supplies the native plain domain at base `i` and height `K - i`.
This is the direct domain premise of CMP 99b (3.14), (3.115), and the tower derivative bridge. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_finest (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ c, complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ)
              L N i (K - i) Uc c := by
  refine (eventuallyChosenAt_finestComplexAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc c
  have hd := @h hinst hL N K _ hN U hU i hi c
  unfold finestComplexAverageDefined at hd
  rw [dite_eq_left hi] at hd
  exact hd

/-- CMP 99b (3.115), the covariant-gradient identity (L2), on the finest plaquette class.
The scalar operator is the existing ordered averaged-contour product. -/
theorem eventuallyChosenAt_straightenedLinearization_gaugeDirection_of_finest (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ lam : (Fin 4 → ZMod (towerSize L N (i + (K - i)))) →
                tracelessSubmodule (Fin n),
              straightenedLinearization L N i (K - i) Uc
                  (fun b ↦ lam b.site - tracelessConj (Fin n) (Uc b : Matrix (Fin n) (Fin n) ℂ)
                    (lam (b.site + Pi.single b.dir 1))) =
                fun c ↦ orderedScalarProduct L N i (K - i) Uc lam c.site -
                  tracelessConj (Fin n) (complexLevelAverage L N i (K - i) Uc c :
                    Matrix (Fin n) (Fin n) ℂ)
                    (orderedScalarProduct L N i (K - i) Uc lam (c.site + Pi.single c.dir 1)) := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc lam
  exact straightenedLinearization_gaugeDirection i (K - i) Uc
    (@h hinst hL N K _ hN U hU i hi) lam

/-- The plain/straightened derivative bridge (L3) on the finest plaquette class, with
its actual accumulated straightening gauge and the native iterated complex average. -/
theorem eventuallyChosenAt_straightenedLinearization_eq_root_sub_gauge_of_finest (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ (a : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (i + (K - i))))) (c),
              let Λ := fun y ↦ (-Complex.I) • fderiv ℂ
                (fun b : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (i + (K - i)))) ↦
                  (straighteningGauge L N i (K - i) b 1 y Uc : Matrix (Fin n) (Fin n) ℂ)) 0 a
              straightenedLinearization L N i (K - i) Uc a c =
                fderiv ℂ (fun b : Form (Fin 4) (Fin n)
                    (Fin 4 → ZMod (towerSize L N (i + (K - i)))) ↦
                  toTraceless (Fin n) ((-Complex.I) • seriesLog ℂ
                    ((complexLevelAverage L N i (K - i)
                      (expField (fun l ↦ (b l : Matrix (Fin n) (Fin n) ℂ)) * Uc) c *
                      (complexLevelAverage L N i (K - i) Uc c)⁻¹ :
                        (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))) 0 a -
                toTraceless (Fin n) (Λ c.site -
                  (complexLevelAverage L N i (K - i) Uc c : Matrix (Fin n) (Fin n) ℂ) *
                    Λ (c.site + Pi.single c.dir 1) *
                      (↑(complexLevelAverage L N i (K - i) Uc c)⁻¹ :
                        Matrix (Fin n) (Fin n) ℂ)) := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc a c
  exact straightenedLinearization_eq_root_sub_gauge i (K - i) Uc
    (@h hinst hL N K _ hN U hU i hi) a c

/-- CMP 99b (3.14) on the finest plaquette class: the input/output perturbation scale
cancels, and the derivative is the existing linearisation normalized by `L ^ (K - i)`. -/
theorem eventuallyChosenAt_hasFDerivAt_straightenedIterate_normalized_of_finest (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ {η : ℝ}, η ≠ 0 →
              HasFDerivAt (fun a : Form (Fin 4) (Fin n)
                  (Fin 4 → ZMod (towerSize L N (i + (K - i)))) ↦
                (((L : ℝ) ^ (K - i) * η)⁻¹ •
                  straightenedIterate L N i (K - i) Uc (η • a)))
                (((L : ℝ) ^ (K - i))⁻¹ • straightenedLinearization L N i (K - i) Uc) 0 := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc η hη
  exact hasFDerivAt_straightenedIterate_normalized i (K - i) Uc
    (@h hinst hL N K _ hN U hU i hi) hη

/-- The source-normalized CMP 99b (3.115) identity (L2) on the finest plaquette class.
The fine covariant difference has spacing `L ^ (-(K - i))`, the coarse difference spacing one. -/
theorem eventuallyChosenAt_straightenedLinearization_normalized_gaugeDirection_of_finest
    (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ lam : (Fin 4 → ZMod (towerSize L N (i + (K - i)))) →
                tracelessSubmodule (Fin n),
              (((L : ℝ) ^ (K - i))⁻¹ • straightenedLinearization L N i (K - i) Uc)
                ((L : ℝ) ^ (K - i) • (fun b ↦
                  tracelessConj (Fin n) (Uc b : Matrix (Fin n) (Fin n) ℂ)
                    (lam (b.site + Pi.single b.dir 1)) - lam b.site)) =
                fun c ↦ tracelessConj (Fin n)
                    (complexLevelAverage L N i (K - i) Uc c : Matrix (Fin n) (Fin n) ℂ)
                    (orderedScalarProduct L N i (K - i) Uc lam (c.site + Pi.single c.dir 1)) -
                  orderedScalarProduct L N i (K - i) Uc lam c.site := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc lam
  exact straightenedLinearization_normalized_gaugeDirection i (K - i) Uc
    (@h hinst hL N K _ hN U hU i hi) lam

/-- The (L2) kernel consequence on the finest plaquette class: the actual ordered scalar
mean's kernel supplies invariant directions for the native straightened linearisation. -/
theorem eventuallyChosenAt_straightenedLinearization_gaugeDirection_eq_zero_of_mem_ker_of_finest
    (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i (hi : i ≤ K),
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ lam : (Fin 4 → ZMod (towerSize L N (i + (K - i)))) →
                tracelessSubmodule (Fin n),
              lam ∈ LinearMap.ker (orderedScalarProduct L N i (K - i) Uc) →
                straightenedLinearization L N i (K - i) Uc
                  (fun b ↦ lam b.site - tracelessConj (Fin n) (Uc b : Matrix (Fin n) (Fin n) ℂ)
                    (lam (b.site + Pi.single b.dir 1))) = 0 := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_finest n).mono
    fun L _ εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U hU i hi Uc lam hlam
  exact straightenedLinearization_gaugeDirection_eq_zero_of_mem_ker i (K - i) Uc
    (@h hinst hL N K _ hN U hU i hi) lam hlam

end LatticeGauge
