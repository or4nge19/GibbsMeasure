/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeBlockSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeContourRowWitness

/-!
# A joint witness of the block-sum identification and the row bound on the cone

* `exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball_curved` — a curved background and a
  non-zero Hermitian field.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **A joint witness of `exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball`
and `exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball` at a curved background**, at
their constants, on every torus and depth: for directions `μ < ν` there is a unitary background
with the plaquette `⟨0, μ, ν⟩` different from `1` such that for every link `c₀` at the origin the
fine plaquettes of its ball are within `a₀ L^{-2K}` of `1`, the plaquette `⟨0, μ, ν⟩` lies in that
ball, and a Hermitian field `Y ≠ 0` has `a_m(c) Y = Q^B_m(U) Y (c)` and the row bound at the links
of the cone of `c₀`.
Exercises: (iii) non-degeneracy: a plaquette in the ball is not `1`, the field is not `0`. -/
theorem exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball_curved [FiniteDimensional ℂ A]
    [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (μ ν : ι) (hμν : μ < ν), ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι), c₀.site = 0 →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site (towerCorner L N K j c₀.site) ≤
              (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
            ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
              a₀ * (1 * ((L : ℝ) ^ K)⁻¹) ^ 2) ∧
          torusDist (0 : ι → ZMod (towerSize L N K)) (towerCorner L N K j c₀.site) ≤
            (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) ∧
          ∃ Y : FineField ι A L N K, Y ≠ 0 ∧
          ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
            fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 (fun l ↦ (Y l : A)) =
                (towerBlockSumAverage contourFamily U m Y c : A) ∧
              ‖(towerBlockSumAverage contourFamily U m Y c : A)‖ ≤
                2 * ((L : ℝ) ^ (K - m) *
                  Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * ‖Y‖ := by
  obtain ⟨α₀, hα₀, C₁', hC₁', a₁, ha₁, HB⟩ :=
    exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨a₂, ha₂, HI⟩ :=
    exists_fderiv_towerNewCoordC_coe_eq_towerBlockSumAverage_of_cone_of_ball (ι := ι) A hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨α₀, hα₀, C₁', hC₁', min a₁ a₂, lt_min ha₁ ha₂, fun M₀ hM₀ hM₀4 N K _ hN μ ν hμν ↦ ?_⟩
  have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
  have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hq0 : 0 < min (min a₁ a₂) 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 :=
    mul_pos (lt_min (lt_min ha₁ ha₂) one_pos) (pow_pos hη0 2)
  have hq1 : min (min a₁ a₂) 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 :=
    (mul_le_mul (min_le_right _ _) (pow_le_one₀ hη0.le hη1) (pow_nonneg hη0.le 2)
      zero_le_one).trans_eq (one_mul 1)
  have hq2 : min (min a₁ a₂) 1 * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤
      min a₁ a₂ * (1 * ((L : ℝ) ^ K)⁻¹) ^ 2 := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hη0.le 2)
  have hM2 : 2 ≤ towerSize L N K := by
    have h := Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
    rw [towerSize_eq]
    exact le_trans (by omega : 2 ≤ N) h
  obtain ⟨U, hne, hplaq⟩ :=
    exists_plaquetteHolonomy_ne_one_and_norm_sub_one_le (A := A) hM2 hμν hq0 hq1
  have hone : (1 : selfAdjoint A) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun x : selfAdjoint A ↦ (x : A)) h
  refine ⟨U, hne, fun j c₀ hc₀ ↦ ⟨fun p _ ↦ (hplaq p).trans hq2, ?_, fun _ ↦ 1,
    fun h ↦ hone (congrFun h ⟨0, μ⟩), fun m hjm hmK c hc ↦ ⟨?_, ?_⟩⟩⟩
  · have h0 : towerCorner L N K j c₀.site = 0 := by
      rw [hc₀]
      funext κ
      simp [towerCorner]
    rw [h0, torusDist_self]
    positivity
  · exact HI M₀ hM₀ hM₀4 N K hN U j c₀ (min a₁ a₂) 1 (lt_min ha₁ ha₂).le (min_le_right _ _)
      one_pos (one_le_pow₀ hL1) (fun p _ ↦ (hplaq p).trans hq2) m hjm hmK c hc _
  · exact HB M₀ hM₀ hM₀4 N K hN U j c₀ (min a₁ a₂) 1 (lt_min ha₁ ha₂).le (min_le_left _ _)
      one_pos (one_le_pow₀ hL1) (fun p _ ↦ (hplaq p).trans hq2) _ _ (norm_nonneg _)
      (fun l _ _ ↦ norm_le_pi_norm (fun _ ↦ (1 : selfAdjoint A)) l) m hjm hmK c hc

end LatticeGauge

/-- info:
'LatticeGauge.exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball_curved' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball_curved
