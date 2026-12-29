/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageSpecialUnitaryTower

/-!
# The (0.4) tower at Hermitian traceless fields near the flat field

At the flat background (`U₀ = 1`), the §F use of CMP 102b. On `SU(n)` fields `exp (i Z)`, `Z`
Hermitian traceless with `L^{K-j} ‖Z‖ ≤ ρ`, every level `m ∈ [j, K]` of the carrier's (0.4) new
average is `exp (i a_m)` with `a_m` Hermitian traceless: the chart of the class step
(`exists_towerStepUnits_eq_torusSpecialUnitaryBlockAverageMap`) carried through the tower
identification of `NewAverageSpecialUnitaryTower`.

* `exists_towerNewAverageUnits_one_expField_eq_expField`;
* `exists_towerNewCoordC_one_mem_of_tracelessFields`: the rows of the continued chart are
  Hermitian traceless there.
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The (0.4) tower of a small `SU(n)` field is the exponential of a Hermitian traceless
field** (CMP 98 (90)–(91), (127) at `U = 1`; CMP 109 (0.4); at the flat background): for a radius
`ρ` fixed before the torus, the depth and the level, at every Hermitian traceless `Z` with
`L^{K-j} ‖Z‖ ≤ ρ` and every level `m ∈ [j, K]`,
`towerNewAverageUnits contourFamily 1 (exp (i Z)) m = exp (i a)` with `a` Hermitian traceless and
`‖a‖ ≤ 2 L^{K-m} ‖Z‖`. -/
theorem exists_towerNewAverageUnits_one_expField_eq_expField (hL : 2 ≤ L) :
    ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], ∀ j, j ≤ K →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
        (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
          ∃ a : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ, fieldStar a = a ∧
            a ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι) ∧
            ‖a‖ ≤ 2 * (L : ℝ) ^ (K - m) * ‖Z‖ ∧
            towerNewAverageUnits contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (expField Z) m = expField a := by
  obtain ⟨S, r, B, hS, ⟨ρc, hρc, hcl⟩, ρ₁, hρ₁, hO3⟩ :=
    exists_towerStepUnits_eq_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L) hL
  obtain ⟨s, hs, Hs⟩ := exists_coe_stepNewAverageUnits_one_expField_eq (ι := ι) (n := n) (L := L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρ₁ (min ρc s / 4) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min hρ₁ (by have := lt_min hρc hs; linarith)
  have hρ₁' : ρ ≤ ρ₁ := by
    rw [hρ]
    exact min_le_left _ _
  have hρ4 : 4 * ρ ≤ min ρc s := by
    have h : ρ ≤ min ρc s / 4 := by
      rw [hρ]
      exact min_le_right _ _
    linarith
  refine ⟨ρ, hρ0, fun N K _ j hj Z hZ htr hZρ m hjm hmK ↦ ?_⟩
  have h1N : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have key : towerStepUnits S (expField Z) m = towerNewAverageUnits contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (expField Z) m := by
    rw [← towerStepUnits_stepNewAverageUnits contourFamily (expField Z) hmK]
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      rw [towerStepUnits_self, towerStepUnits_self]
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨hs1, ht1, hn1, hu1, -⟩ :=
        hO3 N K h1N j hj Z hZ htr (hZρ.trans hρ₁') (m + 1) (by omega) hmK
      have hM : 1 ≤ towerSize L N m := by
        rw [towerSize_eq]
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L))
          (NeZero.ne N))
      have hTn : ‖towerStepChart S Z (m + 1)‖ ≤ 2 * ρ := by
        have hp : (L : ℝ) ^ (K - (m + 1)) ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 (by omega)
        calc ‖towerStepChart S Z (m + 1)‖ ≤ 2 * (L : ℝ) ^ (K - (m + 1)) * ‖Z‖ := hn1
          _ ≤ 2 * ((L : ℝ) ^ (K - j) * ‖Z‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Z)
          _ ≤ 2 * ρ := by linarith
      have hTc : ‖towerStepChart S Z (m + 1)‖ < ρc := by
        have := min_le_left ρc s
        linarith
      have hTs : ∀ l, ‖towerStepChart S Z (m + 1) l‖ ≤ s := fun l ↦ by
        have := min_le_right ρc s
        exact (norm_le_pi_norm _ l).trans (by linarith)
      have hstep : S (towerSize L N m) (expField (towerStepChart S Z (m + 1))) =
          stepNewAverageUnits contourFamily L (towerSize L N m) 1
            (expField (towerStepChart S Z (m + 1))) :=
        funext fun c ↦ Units.ext ((hcl (towerSize L N m) hM (towerStepChart S Z (m + 1)) hs1 ht1
          hTc c).trans (Hs (towerSize L N m) (towerStepChart S Z (m + 1)) hs1 ht1 hTs c).symm)
      rw [towerStepUnits_of_lt S _ hmK, towerStepUnits_of_lt _ _ hmK]
      exact ((congrArg (S (towerSize L N m)) hu1).trans hstep).trans
        ((congrArg (stepNewAverageUnits contourFamily L (towerSize L N m) 1) hu1.symm).trans
          (congrArg (stepNewAverageUnits contourFamily L (towerSize L N m) 1) (ih (by omega))))
  obtain ⟨hsm, htm, hnm, hum, -⟩ := hO3 N K h1N j hj Z hZ htr (hZρ.trans hρ₁') m hjm hmK
  exact ⟨towerStepChart S Z m, hsm, htm, hnm, key.symm.trans hum⟩

/-- **The continued (0.4) chart of a small `SU(n)` field has Hermitian traceless rows** (at the flat
background; CMP 99 (1985) 389, (3.13), at `𝔤 = su(n)`): for a radius `ρ` fixed before the torus,
the depth and the level, at every Hermitian traceless `Z` with `L^{K-j} ‖Z‖ ≤ ρ`, every level
`m ∈ [j, K]` and every link `c` of it, `towerNewCoordC contourFamily 1 m Z c` is Hermitian with
trace `0`. -/
theorem exists_towerNewCoordC_one_mem_of_tracelessFields (hL : 2 ≤ L) :
    ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], ∀ j, j ≤ K →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
        (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
          ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
            star (towerNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) m Z c) =
              towerNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) m Z c ∧
            (towerNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              m Z c).trace = 0 := by
  obtain ⟨ρ, hρ, H⟩ := exists_towerNewAverageUnits_one_expField_eq_expField (ι := ι) (n := n) hL
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.eventually_nhds_iff.1 (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨min ρ (δ / 4), lt_min hρ (by positivity),
    fun N K _ j hj Z hZ htr hZρ m hjm hmK c ↦ ?_⟩
  obtain ⟨a, ha, hat, han, heq⟩ :=
    H N K j hj Z hZ htr (hZρ.trans (min_le_left _ _)) m hjm hmK
  have hac : ‖a c‖ < δ := by
    have hp : (L : ℝ) ^ (K - m) ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 (by omega)
    have h1 : ‖a c‖ ≤ 2 * ((L : ℝ) ^ (K - j) * ‖Z‖) := (norm_le_pi_norm a c).trans
      (han.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Z)))
    have h2 := min_le_right ρ (δ / 4)
    linarith
  have hdist : dist (I • a c) 0 < δ := by
    rw [dist_zero_right, norm_smul, Complex.norm_I, one_mul]
    exact hac
  have hcoord : towerNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) m Z c = a c := by
    rw [towerNewCoordC_one_eq_towerStepUnits contourFamily hmK Z]
    beta_reduce
    rw [towerStepUnits_stepNewAverageUnits contourFamily (expField Z) hmK, heq, coe_expField,
      hlog hdist, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [hcoord]
  exact ⟨by simpa using congrFun ha c, mem_tracelessFields.1 hat c⟩

end SpecialUnitary

end LatticeGauge
