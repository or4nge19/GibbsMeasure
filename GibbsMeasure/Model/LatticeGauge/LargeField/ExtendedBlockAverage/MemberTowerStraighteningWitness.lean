/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSpecialUnitaryWitness
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerLinearization
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis

/-!
# Curved joint data for the transported extended-average estimates

Small noncommuting homogeneous SU(2) fields satisfy the finest plaquette bound at every
positive depth. At these fields the actual extended-average backgrounds are the native plain
complex averages, on their native recursive domains at every level, with the scale-dependent
curvature bounds on the levels of side at least three. The complex estimate on complex
traceless forms and the real estimate on real traceless data (through the real traceless
readout) hold at every level on balls of one radius `r`, with one constant `C`; `r` and `C`
are chosen as functions of `L` before the entire order of choice. The same real datum
has nonzero derivative at the fully blocked level zero. Its complex inclusion and every
intermediate real and complex perturbation lie in the native straightening domains.
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- Arbitrarily small homogeneous SU(2) fields can have nonidentity plaquettes. This works
on any additive site space and in any two distinct ordered directions. -/
theorem exists_specialUnitaryField_norm_plaquette_le_and_ne_one
    {ι X : Type*} [LinearOrder ι] [Add X] [Zero X] {μ ν : ι} (hμν : μ < ν)
    (e : ι → X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : LatticeLink X ι → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ p, ‖((plaquetteHolonomy e U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ) ∧
      plaquetteHolonomy e U ⟨0, μ, ν, hμν⟩ ≠ 1 := by
  let t := min (δ / 4) 1 / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  have htδ : 4 * t ≤ δ := by
    have := min_le_left (δ / 4) 1
    dsimp only [t]
    linarith
  have htπ : t < Real.pi := by
    have := min_le_right (δ / 4) 1
    dsimp only [t]
    linarith [Real.pi_gt_three]
  let R : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨!![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)],
      rotation_mem_specialUnitaryGroup t⟩
  let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨!![(Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I, 0;
        0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I],
      phase_mem_specialUnitaryGroup t⟩
  let U := fun l : LatticeLink X ι ↦ if l.dir = μ then R else D
  have hU (l : LatticeLink X ι) : ‖(U l : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ t := by
    dsimp only [U]
    split_ifs
    · exact norm_rotation_sub_one_le ht.le
    · exact norm_phase_sub_one_le ht.le
  refine ⟨U, fun p ↦ ?_, ?_⟩
  · have H := norm_plaquetteHolonomy_sub_one_le_four_mul e
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2) ∘ U) hU p
    have heq : plaquetteHolonomy e
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2) ∘ U) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy e U p) := by
      simp [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [heq] at H
    exact H.trans htδ
  · intro h
    have hc : R * D * R⁻¹ * D⁻¹ = 1 := by
      simpa [plaquetteHolonomy, squareHolonomy, U, hμν.ne'] using h
    have hRD : R * D = D * R := by
      have := congrArg (fun u ↦ u * D * R) hc
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using this
    exact rotation_mul_phase_ne ht htπ (congrArg Subtype.val hRD)

/-- The real and complex class estimates hold together at curved SU(2) fields and nonzero
real traceless data, at every positive depth and every base side at least two. The actual
extended backgrounds, their scale-dependent curvature bounds and their complex-branch
identification and native recursive domains are supplied in the same conclusion. -/
theorem exists_eventuallyChosenAt_curved_towerNewCoordOf_joint
    {s : ℝ} (hs0 : 0 < s) (hsπ : s ≤ Real.pi)
    (hs : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < s →
      Matrix.tracelessToSelfAdjoint (Fin 2) (Matrix.tracelessPart (Fin 2)
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
          Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)
    let j := Matrix.tracelessToSelfAdjoint (Fin 2)
    let p := Matrix.tracelessPart (Fin 2)
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hsπ hs
    ∃ r C : ℕ → ℝ, (∀ L, 0 < r L ∧ 1 ≤ C L) ∧
      EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
          ∃ U : LevelField (Fin 4) (Fin 2) L N K,
            (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) U p :
                Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
                  εᵥ / (L : ℝ) ^ (2 * K)) ∧
            plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
            ∃ a : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin 2),
              0 < ‖a‖ ∧ ‖a‖ < r L ∧
              let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap
                (ι := Fin 4) (n := Fin 2) 𝔭.rBary 𝔭.εBary
                (thresholdOfTolerance (Fin 4) (Fin 2) L 𝔭.εBary) L
              let 𝒯 := finestAverageTower L 𝓐
              let W := fun j ↦ Unitary.toUnits ∘
                (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ 𝒯 N K U j
              let read := (Matrix.tracelessPart (Fin 2)).comp
                (selfAdjointPartL ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              let aℂ : Form (Fin 4) (Fin 2) (Fin 4 → ZMod (towerSize L N K)) :=
                fun l ↦ ⟨(a l : Matrix (Fin 2) (Fin 2) ℂ), (a l).2.2⟩
              towerAverageDerivOfTower e 𝒯 U 0 a ≠ 0 ∧
              (∀ j < K, ∀ c,
                straighteningStepDefined L (towerSize L N j) (W (j + 1))
                  (towerNewCoordOf L N K
                    (fun x : tracelessSubmodule (Fin 2) ↦ (x : Matrix (Fin 2) (Fin 2) ℂ))
                    (toTraceless (Fin 2)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                    (fun _ _ ↦ [complexContourTransport L]) W
                    (((L : ℝ) ^ K)⁻¹ • aℂ) (j + 1)) c) ∧
              (∀ j < K, ∀ c,
                let b := towerNewCoordOf L N K
                  (fun x : Matrix.tracelessSelfAdjoint (Fin 2) ↦
                    (x : Matrix (Fin 2) (Fin 2) ℂ))
                  read (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                  (fun _ _ ↦ [complexContourTransport L]) W
                  (((L : ℝ) ^ K)⁻¹ • a) (j + 1)
                straighteningStepDefined L (towerSize L N j) (W (j + 1))
                  (fun l ↦ ⟨(b l : Matrix (Fin 2) (Fin 2) ℂ), (b l).2.2⟩) c) ∧
              ∀ i (hi : i ≤ K),
                W i = (fun c ↦ finestComplexAverage L N K i
                  (Unitary.toUnits ∘
                    (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U) c) ∧
                (∀ c, finestComplexAverageDefined L N K i
                  (Unitary.toUnits ∘
                    (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U) c) ∧
                (3 ≤ towerSize L N i →
                  ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
                    ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U i) p :
                      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
                        2 * εᵥ / (L : ℝ) ^ (2 * i)) ∧
                let fℂ := fun b : Form (Fin 4) (Fin 2)
                    (Fin 4 → ZMod (towerSize L N K)) ↦
                  towerNewCoordOf L N K
                    (fun x : tracelessSubmodule (Fin 2) ↦ (x : Matrix (Fin 2) (Fin 2) ℂ))
                    (toTraceless (Fin 2)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                    (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • b) i
                let fℝ := fun b : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                    Matrix.tracelessSelfAdjoint (Fin 2) ↦
                  towerNewCoordOf L N K
                    (fun x : Matrix.tracelessSelfAdjoint (Fin 2) ↦
                      (x : Matrix (Fin 2) (Fin 2) ℂ))
                    read (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                    (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • b) i
                AnalyticOnNhd ℂ (fun b ↦ (L : ℝ) ^ i • fℂ b) (Metric.ball 0 (r L)) ∧
                (∀ b ∈ Metric.ball 0 (r L), ‖fℂ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖b‖) ∧
                AnalyticOnNhd ℝ (fun b ↦ (L : ℝ) ^ i • fℝ b) (Metric.ball 0 (r L)) ∧
                (∀ b ∈ Metric.ball 0 (r L), ‖fℝ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖b‖) ∧
                ‖fℂ aℂ‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖ ∧
                ‖fℝ a‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖a‖ ∧
                ∀ c, straightenedIterateDefined L N i (K - i)
                  (cast (levelFieldUnits_cast_eq L N hi)
                    (Unitary.toUnits ∘
                      (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U))
                  (cast (by rw [Nat.add_sub_cancel' hi])
                    (((L : ℝ) ^ K)⁻¹ • aℂ)) c := by
  intro φ j p e
  obtain ⟨rD, CD, hDpos, HD⟩ :=
    exists_eventuallyChosenAt_straighteningStepDefined_towerNewCoordOf_extended_of_finest 2
  obtain ⟨rI, hrI, HI⟩ :=
    exists_eventuallyChosenAt_straightenedIterateDefined_extended_of_finest 2
  let r := fun L ↦ min (rD L) (rI L)
  let C := CD
  have hr (L : ℕ) : 0 < r L :=
    lt_min (hDpos L).1 (hrI L)
  refine ⟨r, C, fun L ↦ ⟨hr L, (hDpos L).2⟩, ?_⟩
  have HP := EventuallyChosenAt.radii_lt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have HLin := eventuallyChosenAt_hasFDerivAt_levelCoordOfTower_extended_and_gaugeDirection
    2 hs0 hsπ hs
  refine (HD.and
    ((eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage 2).and
      ((eventuallyChosenAt_finestComplexAverageDefined_of_finest 2).and
        ((eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le 2).and
          (HLin.and (HI.and HP)))))).mono fun L 𝔭 εᵥ _ HH ↦ ?_
  rcases HH with ⟨HDom, HE, HPlain, HCurv, HL, HIt, hεᵥ, _⟩
  intro hinst hL N K _ hN hK
  have hrL := hr L
  classical
  have hδ : 0 < εᵥ / (L : ℝ) ^ (2 * K) := div_pos hεᵥ (by positivity)
  obtain ⟨U, hU, hcurve⟩ := exists_specialUnitaryField_norm_plaquette_le_and_ne_one
    (X := Fin 4 → ZMod (towerSize L N K)) (by decide : (0 : Fin 4) < 1)
    (Pi.single · 1) hδ
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap
    (ι := Fin 4) (n := Fin 2) 𝔭.rBary 𝔭.εBary
    (thresholdOfTolerance (Fin 4) (Fin 2) L 𝔭.εBary) L
  let 𝒯 := finestAverageTower L 𝓐
  have hinter : ∀ l < K,
      ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (l + 1))) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (l + 1)) q :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ εᵥ := by
    intro l hl q
    have hside : 3 ≤ towerSize L N (l + 1) := by
      rw [towerSize_eq]
      have hp : L ^ 1 ≤ L ^ (l + 1) :=
        pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
      simp only [pow_one] at hp
      nlinarith
    have hb := @HCurv hinst hL N K _ U hU (l + 1) (by omega) hside q
    apply hb.trans
    rw [div_le_iff₀ (by positivity)]
    have hp : (2 : ℝ) ≤ (L : ℝ) ^ (2 * (l + 1)) := by
      have hp := pow_le_pow_right₀
        (by exact_mod_cast (by omega : 1 ≤ L) : (1 : ℝ) ≤ L)
        (by omega : 1 ≤ 2 * (l + 1))
      simp only [pow_one] at hp
      exact (by exact_mod_cast hL : (2 : ℝ) ≤ L).trans hp
    nlinarith
  have hlin := @HL hinst N K _ U hinter 0 (Nat.zero_le K)
  let ω : (Fin 4 → ZMod (towerSize L N K)) → Matrix.tracelessSelfAdjoint (Fin 2) :=
    fun x ↦ if x = levelEmbedN L N K 0 0 then Matrix.pauliTracelessBasis 0 else 0
  let a₀ := fun l ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ U) (fun x ↦ j (ω x)) l)
  have htarget : (Pi.single (0 : Fin 4) 1 : Fin 4 → ZMod (towerSize L N 0)) ≠ 0 := by
    intro hzero
    have hh := congrFun hzero 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at hh
    have hh' := ZMod.one_eq_zero_iff.mp hh
    simpa only [towerSize_zero] using (show N ≠ 1 by omega) hh'
  have hω0 : ω (levelEmbedN L N K 0 0) = Matrix.pauliTracelessBasis 0 := by
    simp only [ω, ite_true]
  have hω1 : ω (levelEmbedN L N K 0 (Pi.single 0 1)) = 0 := by
    exact ite_eq_right ((levelEmbedN_injective (Nat.zero_le K)).ne htarget)
  have hD : towerAverageDerivOfTower e 𝒯 U 0 a₀ ≠ 0 := by
    intro hzero
    have hc := congrFun (hlin.2 ω) ⟨0, 0⟩
    rw [hzero] at hc
    have hread : p (gaugeDirection (Pi.single · 1) (φ ∘ 𝒯 N K U 0)
        (fun x ↦ j (ω (levelEmbedN L N K 0 x))) ⟨0, 0⟩) =
          Matrix.pauliTracelessBasis 0 := by
      apply j.injective
      rw [tracelessToSelfAdjoint_gaugeDirection]
      apply Subtype.ext
      simp only [coe_gaugeDirection_apply, LatticeLink.target, zero_add, hω0, hω1,
        map_zero, ZeroMemClass.coe_zero, mul_zero, zero_mul, sub_zero]
      rfl
    rw [hread] at hc
    exact Matrix.pauliTracelessBasis.ne_zero 0 hc.symm
  have ha₀ : a₀ ≠ 0 := fun hzero ↦ hD (by rw [hzero, map_zero])
  have hn : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀
  let a := (r L / (2 * ‖a₀‖)) • a₀
  have hna : ‖a‖ = r L / 2 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hn.ne']
  have ha : ‖a‖ < r L := by rw [hna]; linarith [hr L]
  refine ⟨U, hU, hcurve, a, by rw [hna]; positivity, ha, ?_⟩
  intro 𝓐' 𝒯' W read aℂ
  have haℂ : ‖aℂ‖ = ‖a‖ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change towerAverageDerivOfTower e 𝒯 U 0 a ≠ 0
    rw [map_smul]
    exact smul_ne_zero (ne_of_gt (by positivity)) hD
  · exact (@HDom hinst hL N K _ hN U hU).2.2.1 aℂ
      (by rw [haℂ]; exact ha.trans_le (min_le_left _ _))
  · exact (@HDom hinst hL N K _ hN U hU).2.2.2 a
      (ha.trans_le (min_le_left _ _))
  intro i hi
  refine ⟨@HE hinst hL N K _ hN U hU i hi,
    @HPlain hinst hL N K _ hN U hU i hi,
    fun hside ↦ @HCurv hinst hL N K _ U hU i hi hside, ?_⟩
  intro fℂ fℝ
  have hc := (@HDom hinst hL N K _ hN U hU).1 i hi
  have hr' := (@HDom hinst hL N K _ hN U hU).2.1 i hi
  have hsubℂ : Metric.ball (0 : Form (Fin 4) (Fin 2)
      (Fin 4 → ZMod (towerSize L N K))) (r L) ⊆ Metric.ball 0 (rD L) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubℝ : Metric.ball (0 : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
      Matrix.tracelessSelfAdjoint (Fin 2)) (r L) ⊆ Metric.ball 0 (rD L) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hcB : ∀ b ∈ Metric.ball 0 (r L), ‖fℂ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖b‖ := by
    intro b hb
    exact hc.2 b (hsubℂ hb)
  have hrB : ∀ b ∈ Metric.ball 0 (r L), ‖fℝ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C L * ‖b‖ := by
    intro b hb
    exact hr'.2 b (hsubℝ hb)
  refine ⟨hc.1.mono hsubℂ, hcB, hr'.1.mono hsubℝ, hrB, ?_, hrB a
    (mem_ball_zero_iff.2 ha), ?_⟩
  · simpa only [haℂ] using hcB aℂ (mem_ball_zero_iff.2 (by rw [haℂ]; exact ha))
  · exact @HIt hinst hL N K _ hN U hU aℂ
      (by rw [haℂ]; exact ha.trans_le (min_le_right _ _)) i hi

/-- Inside-order estimate corollary of the non-degenerate joint witness. -/
theorem eventuallyChosenAt_exists_curved_towerNewCoordOf_joint :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ (r : ℝ), 0 < r ∧ ∃ (C : ℝ), 1 ≤ C ∧
        ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
          ∃ U : LevelField (Fin 4) (Fin 2) L N K,
            (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) U p :
                Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
                  εᵥ / (L : ℝ) ^ (2 * K)) ∧
            plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
            ∃ a : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin 2),
              0 < ‖a‖ ∧ ‖a‖ < r ∧
              let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap
                (ι := Fin 4) (n := Fin 2) 𝔭.rBary 𝔭.εBary
                (thresholdOfTolerance (Fin 4) (Fin 2) L 𝔭.εBary) L
              let 𝒯 := finestAverageTower L 𝓐
              let W := fun j ↦ Unitary.toUnits ∘
                (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ 𝒯 N K U j
              let read := (Matrix.tracelessPart (Fin 2)).comp
                (selfAdjointPartL ℝ (Matrix (Fin 2) (Fin 2) ℂ))
              ∀ i ≤ K,
                W i = (fun c ↦ finestComplexAverage L N K i
                  (Unitary.toUnits ∘
                    (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U) c) ∧
                (∀ c, finestComplexAverageDefined L N K i
                  (Unitary.toUnits ∘
                    (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U) c) ∧
                (3 ≤ towerSize L N i →
                  ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
                    ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U i) p :
                      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
                        2 * εᵥ / (L : ℝ) ^ (2 * i)) ∧
                let fℂ := fun b : Form (Fin 4) (Fin 2)
                    (Fin 4 → ZMod (towerSize L N K)) ↦
                  towerNewCoordOf L N K
                    (fun x : tracelessSubmodule (Fin 2) ↦ (x : Matrix (Fin 2) (Fin 2) ℂ))
                    (toTraceless (Fin 2)) (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                    (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • b) i
                let fℝ := fun b : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
                    Matrix.tracelessSelfAdjoint (Fin 2) ↦
                  towerNewCoordOf L N K
                    (fun x : Matrix.tracelessSelfAdjoint (Fin 2) ↦
                      (x : Matrix (Fin 2) (Fin 2) ℂ))
                    read (seriesLog ℂ) (fun M ↦ complexBlockAverage L M)
                    (fun _ _ ↦ [complexContourTransport L]) W (((L : ℝ) ^ K)⁻¹ • b) i
                AnalyticOnNhd ℂ (fun b ↦ (L : ℝ) ^ i • fℂ b) (Metric.ball 0 r) ∧
                (∀ b ∈ Metric.ball 0 r, ‖fℂ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖b‖) ∧
                AnalyticOnNhd ℝ (fun b ↦ (L : ℝ) ^ i • fℝ b) (Metric.ball 0 r) ∧
                (∀ b ∈ Metric.ball 0 r, ‖fℝ b‖ ≤ ((L : ℝ) ^ i)⁻¹ * C * ‖b‖) := by
  obtain ⟨s, hs0, hsπ, hs⟩ := exists_specialUnitary_subgroupExpChart_radius 2
  obtain ⟨r, C, hpos, H⟩ :=
    exists_eventuallyChosenAt_curved_towerNewCoordOf_joint hs0 hsπ hs
  refine H.mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  refine ⟨r L, (hpos L).1, C L, (hpos L).2, ?_⟩
  intro N K _ hN hK
  obtain ⟨U, hU, hcurve, a, hapos, ha, H⟩ := @h hinst hL N K _ hN hK
  refine ⟨U, hU, hcurve, a, hapos, ha, ?_⟩
  intro 𝓐 𝒯 W read i hi
  have H' := H.2.2.2 i hi
  exact ⟨H'.1, H'.2.1, H'.2.2.1, H'.2.2.2.1, H'.2.2.2.2.1,
    H'.2.2.2.2.2.1, H'.2.2.2.2.2.2.1⟩

end LatticeGauge
