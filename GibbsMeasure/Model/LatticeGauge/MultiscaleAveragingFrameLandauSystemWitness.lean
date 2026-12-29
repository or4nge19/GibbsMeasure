/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSystem
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation

/-!
# A curved field in the premises of the contour-frame Landau system

A curved field and a geometry meeting the premises of
`LatticeGauge.exists_norm_multiscaleLandauSystem_contourFrame_le`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]

/-- **A curved joint witness of the field and geometry premises** of
`exists_norm_multiscaleLandauSystem_contourFrame_le` (colour group `U(κ)`, `ρ` the identity): for
`ε₂ > 0`, `ϱ₀`, `ν` and depths `k ≤ K`, some `N ≥ ν` carries the multiscale geometry of the whole
torus, separated at `ϱ₀`, and a field all of whose plaquettes are within `ε₂ ℓ⁻²` of `1`, one of
them `≠ 1`.
Exercises: (iii) non-degeneracy: the field is curved (the last conjunct, in the same statement);
(i) premise satisfiability of the geometry, the separation and the plaquette bound together. -/
theorem exists_ne_one_premises_multiscaleLandauSystem_contourFrame [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 1 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {ε₂ : ℝ} (hε₂ : 0 < ε₂) (ϱ₀ : ℝ)
    (ν K k : ℕ) (hkK : k ≤ K) :
    ∃ N : ℕ, ∃ _ : NeZero N, ν ≤ N ∧
      IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ (univ : Finset (ι → ZMod (towerSize L N K))),
        ∀ y ∈ (univ : Finset (ι → ZMod (towerSize L N K))), ϱ₀ * (L : ℝ) ^ j <
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) ∧
      ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U pl :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε₂ / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
              pl.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / ε₂)
  have hN0 : ν + m + 3 ≠ 0 := by omega
  have : NeZero (ν + m + 3) := ⟨hN0⟩
  refine ⟨ν + m + 3, inferInstance, by omega, ?_, fun _ _ _ x hx ↦ absurd (mem_univ x) hx, ?_⟩
  · refine isMultiscaleGeometry_const_univ hL ?_
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) _
  · have hM : 3 ≤ towerSize L (ν + m + 3) K := by
      rw [towerSize_eq]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) K))
    have hκ : 4 * Real.pi * ((L : ℝ) ^ k) ^ 2 ≤
        ε₂ * ((towerSize L (ν + m + 3) K : ℕ) : ℝ) ^ 2 := by
      have hN : (m : ℝ) ≤ ((ν + m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ ν + m + 3)
      have hN1 : (1 : ℝ) ≤ ((ν + m + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ν + m + 3)
      have hsq : ((ν + m + 3 : ℕ) : ℝ) ≤ ((ν + m + 3 : ℕ) : ℝ) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (by linarith) hN1
      have h4 : 4 * Real.pi < m * ε₂ := (div_lt_iff₀ hε₂).1 hm
      have h6 : (m : ℝ) * ε₂ ≤ ((ν + m + 3 : ℕ) : ℝ) ^ 2 * ε₂ :=
        mul_le_mul_of_nonneg_right (hN.trans hsq) hε₂.le
      have h5 : 4 * Real.pi ≤ ε₂ * ((ν + m + 3 : ℕ) : ℝ) ^ 2 := by linarith
      have hLk : ((L : ℝ) ^ k) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 := by
        have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h1 hkK) 2
      have h0 : 0 ≤ ((L : ℝ) ^ k) ^ 2 := by positivity
      rw [towerSize_eq, Nat.cast_mul, Nat.cast_pow, mul_pow]
      calc 4 * Real.pi * ((L : ℝ) ^ k) ^ 2
          ≤ ε₂ * ((ν + m + 3 : ℕ) : ℝ) ^ 2 * ((L : ℝ) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_right h5 h0
        _ ≤ ε₂ * ((ν + m + 3 : ℕ) : ℝ) ^ 2 * ((L : ℝ) ^ K) ^ 2 :=
            mul_le_mul_of_nonneg_left hLk (by positivity)
        _ = ε₂ * (((L : ℝ) ^ K) ^ 2 * ((ν + m + 3 : ℕ) : ℝ) ^ 2) := by ring
    exact exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one (κ := κ) hM hμν hL
      _ hκ

end LatticeGauge

/-- info:
'LatticeGauge.exists_ne_one_premises_multiscaleLandauSystem_contourFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_ne_one_premises_multiscaleLandauSystem_contourFrame
