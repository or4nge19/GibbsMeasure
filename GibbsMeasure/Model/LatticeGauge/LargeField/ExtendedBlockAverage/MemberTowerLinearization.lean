/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationSubgroup
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerMap

/-!
# The kernel identity at the tower of the extended block average

The tower is `finestAverageTower L 𝓜`, with exactly the steps of `caStepMap` over base side two.
The exponential chart uses `Matrix.tracelessSelfAdjoint`, the Lie algebra of the source group
SU(N). The chart and its inverse are identified explicitly, and the argument on its source is
traceless. `eventuallyChosenAt_towerAverageDerivOfTower_extended_gaugeDirection` applies
the generic kernel identity to the covariance supplied by `MemberTowerMap`.

The root-fixing kernel identity holds at every background. The final theorem
`eventuallyChosenAt_hasFDerivAt_levelCoordOfTower_extended_and_gaugeDirection_of_finest`
gives a genuine derivative and the full projected covariant gradient identity on the finest
plaquette class, using the intermediate curvature bridge.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- The projected covariant gradient is the same gradient in the traceless source space.
The inclusion recovers the entire ambient gradient. -/
theorem tracelessToSelfAdjoint_gaugeDirection {ι X n : Type*} [Fintype n] [DecidableEq n]
    [AddGroup X] (e : ι → X) (U : LatticeLink X ι → unitary (Matrix n n ℂ))
    (ω : X → Matrix.tracelessSelfAdjoint n) (l : LatticeLink X ι) :
    Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n
      (gaugeDirection e U (fun x ↦ Matrix.tracelessToSelfAdjoint n (ω x)) l)) =
        gaugeDirection e U (fun x ↦ Matrix.tracelessToSelfAdjoint n (ω x)) l := by
  apply Matrix.tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero
  rw [coe_gaugeDirection_apply, Matrix.trace_sub]
  simp only [Matrix.coe_tracelessToSelfAdjoint]
  have hconj : Matrix.trace ((U l : Matrix n n ℂ) *
      (ω (l.target e) : Matrix n n ℂ) * star (U l : Matrix n n ℂ)) =
      Matrix.trace (ω (l.target e) : Matrix n n ℂ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hconj, (ω l.site).2.2, (ω (l.target e)).2.2, sub_self]

/-- There is a positive radius on which the principal argument of SU(n) is in its
traceless Lie algebra. These are precisely the hypotheses of `Unitary.subgroupExpChart`. -/
theorem exists_specialUnitary_subgroupExpChart_radius (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi ∧
      ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
        ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < r →
        Matrix.tracelessToSelfAdjoint (Fin n) (Matrix.tracelessPart (Fin n)
          (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
          Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g) := by
  obtain ⟨r, hr, harg⟩ :=
    Matrix.specialUnitaryGroup.exists_tracelessToSelfAdjoint_tracelessPart_argSelfAdjoint
      (n := Fin n)
  exact ⟨min r Real.pi, lt_min hr Real.pi_pos, min_le_right _ _,
    fun g hg ↦ harg g (hg.trans_le (min_le_left _ _))⟩

/-- At the constants of the order of choice, the linearisation of the extended tower
annihilates every root-fixing gauge direction in the traceless source space, in every
admissible exponential chart. Such charts exist by
`exists_specialUnitary_subgroupExpChart_radius`. -/
theorem eventuallyChosenAt_towerAverageDerivOfTower_extended_gaugeDirection (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < r →
      Matrix.tracelessToSelfAdjoint (Fin n) (Matrix.tracelessPart (Fin n)
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
        Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := Fin n)
    let j := Matrix.tracelessToSelfAdjoint (Fin n)
    let p := Matrix.tracelessPart (Fin n)
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hrπ hr
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], ∀ (N K : ℕ) [NeZero N],
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) {m : ℕ}, m ≤ K →
      ∀ ω : (Fin 4 → ZMod (towerSize L N K)) → Matrix.tracelessSelfAdjoint (Fin n),
        (∀ x ∈ towerRoots L N K m, ω x = 0) →
        towerAverageDerivOfTower e
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap
            𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L))
          U (K - m) (fun l ↦ p (gaugeDirection (Pi.single · 1)
            (fun l ↦ φ (U l)) (fun x ↦ j (ω x)) l)) = 0 := by
  exact (eventuallyChosenAt_towerCovariant_finestAverageTower_extended n).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL N K hN U m hm ω hω
      exact towerAverageDerivOfTower_subgroup_gaugeDirection
        (ι := Fin 4) (G := Matrix.specialUnitaryGroup (Fin n) ℂ)
        (A := Matrix (Fin n) (Fin n) ℂ) (E := Matrix.tracelessSelfAdjoint (Fin n))
        (L := L) (N := N) (K := K)
        (𝒯 := finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap
          (ι := Fin 4) (n := Fin n) 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L))
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin n))
        (Matrix.tracelessToSelfAdjoint (Fin n)) (Matrix.tracelessPart (Fin n))
        (Matrix.specialUnitaryGroup.isEmbedding_toUnitary (n := Fin n))
        (Matrix.tracelessPart_tracelessToSelfAdjoint (n := Fin n))
        (Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary (n := Fin n))
        hr0 hrπ hr (@h hL) U hm ω hω

/-- The actual extended tower has a genuine derivative and the full gauge covariance
identity in its native special-unitary chart on the analytic class. The intermediate
plaquette premise follows from (52) at base side two by `MemberTowerCurvature`. -/
theorem eventuallyChosenAt_hasFDerivAt_levelCoordOfTower_extended_and_gaugeDirection (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < r →
      Matrix.tracelessToSelfAdjoint (Fin n) (Matrix.tracelessPart (Fin n)
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
        Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := Fin n)
    let j := Matrix.tracelessToSelfAdjoint (Fin n)
    let p := Matrix.tracelessPart (Fin n)
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hrπ hr
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], ∀ (N K : ℕ) [NeZero N],
      let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
        (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
      let 𝒯 := finestAverageTower L 𝓐
      ∀ U : LevelField (Fin 4) (Fin n) L N K,
        (∀ l < K, ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (l + 1))) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (l + 1)) q :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
        ∀ i ≤ K, HasFDerivAt (levelCoordOfTower e 𝒯 U i)
          (towerAverageDerivOfTower e 𝒯 U i) 0 ∧
          ∀ ω : (Fin 4 → ZMod (towerSize L N K)) → Matrix.tracelessSelfAdjoint (Fin n),
            towerAverageDerivOfTower e 𝒯 U i
              (fun l ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ U) (fun x ↦ j (ω x)) l)) =
                fun c ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ 𝒯 N K U i)
                  (fun x ↦ j (ω (levelEmbedN L N K i x))) c) := by
  intro φ j p e
  refine ((eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended n
    hr0 hrπ hr).and (eventuallyChosenAt_towerCovariant_finestAverageTower_extended n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hL N K _ 𝓐 𝒯 U hU i hi
  obtain ⟨ρ, hρ, C, hC, H⟩ := @h.1 hL
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hd : DifferentiableAt ℝ (levelCoordOfTower e 𝒯 U i) 0 :=
    ((H N K U hU i hi).1 0
      (Metric.mem_ball_self (div_pos hρ (pow_pos hC0 _)))).differentiableAt
  refine ⟨hasFDerivAt_levelCoordOfTower e 𝒯 U i hd, fun ω ↦ ?_⟩
  exact towerAverageDerivOfTower_subgroup_gaugeDirection_of_differentiable
    φ j p Matrix.specialUnitaryGroup.isEmbedding_toUnitary
    Matrix.tracelessPart_tracelessToSelfAdjoint
    Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hr0 hrπ hr (@h.2 hL) U hi hd ω

/-- The genuine derivative and full subgroup gauge identity on the finest plaquette
class (52), at the actual extended tower over base side two. -/
theorem eventuallyChosenAt_hasFDerivAt_levelCoordOfTower_extended_and_gaugeDirection_of_finest
    (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hrπ : r ≤ Real.pi)
    (hr : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < r →
      Matrix.tracelessToSelfAdjoint (Fin n) (Matrix.tracelessPart (Fin n)
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
        Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := Fin n)
    let j := Matrix.tracelessToSelfAdjoint (Fin n)
    let p := Matrix.tracelessPart (Fin n)
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hrπ hr
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L → ∀ K : ℕ,
      let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
        (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
      let 𝒯 := finestAverageTower L 𝓐
      ∀ U : LevelField (Fin 4) (Fin n) L 2 K,
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * K)) →
        ∀ i ≤ K, HasFDerivAt (levelCoordOfTower e 𝒯 U i)
          (towerAverageDerivOfTower e 𝒯 U i) 0 ∧
          ∀ ω : (Fin 4 → ZMod (towerSize L 2 K)) → Matrix.tracelessSelfAdjoint (Fin n),
            towerAverageDerivOfTower e 𝒯 U i
              (fun l ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ U) (fun x ↦ j (ω x)) l)) =
                fun c ↦ p (gaugeDirection (Pi.single · 1) (φ ∘ 𝒯 2 K U i)
                  (fun x ↦ j (ω (levelEmbedN L 2 K i x))) c) := by
  intro φ j p e
  refine ((eventuallyChosenAt_hasFDerivAt_levelCoordOfTower_extended_and_gaugeDirection n
    hr0 hrπ hr).and
      (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_inputs_le n)).mono
        fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL K 𝓐 𝒯 U hU i hi
  exact @h.1 hinst 2 K inferInstance U (@h.2 hinst hL K U hU) i hi

end LatticeGauge
