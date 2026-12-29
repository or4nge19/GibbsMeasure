/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageSpecialUnitary

/-!
# The (0.4) tower identification

At the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.
The step `S` of the class theorem at the member (0.4) of CMP 109
(`torusSpecialUnitaryBlockAverageMap`, `M₀ = 1`; the step of O3,
`exists_towerStepUnits_eq_torusSpecialUnitaryBlockAverageMap`) has, on `SU(n)` fields `exp (i Z)`
with `Z` Hermitian traceless and `L^{K-j} ‖Z‖ ≤ ρ`, the composite of the carrier's (0.4) new
averages as its composite on every level `m ∈ [j, K]`:
`towerStepUnits S (exp (i Z)) m = towerNewAverageUnits contourFamily 1 (exp (i Z)) m` (CMP 98
(90)–(91), (127) at `U = 1`; CMP 109 (0.4)). So on that set of fields the rows of the composite of
the class step at (0.4), whose T1 and T2 are
`exists_isLayeredChart_torusSpecialUnitaryBlockAverageMap` and
`exists_isLayeredLinkAveraging_torusSpecialUnitaryBlockAverageMap`, are the rows of the carrier's
(0.4) tower, whose T1 and T2 are `isLayeredChart_structureNewCoordC` and
`isLayeredLinkAveraging_structureNewCoordC`. The two charts are holomorphic maps that agree on
these `SU(n)` fields only; nothing is asserted at complex fields.

* `exists_isStepChart_towerStepUnits_eq_towerNewAverageUnits`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The (0.4) tower identification** (CMP 98 (90)–(91), (127) at `U = 1`; CMP 109 (0.4); at the
flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): the step
`S` of the class theorem at the member `torusSpecialUnitaryBlockAverageMap` (`M₀ = 1`, with the
agreement clause of `exists_towerStepUnits_eq_torusSpecialUnitaryBlockAverageMap`) has, for a
radius `ρ` fixed before the torus, the depth and the level, at every Hermitian traceless field `Z`
of the finest torus with `L^{K-j} ‖Z‖ ≤ ρ` and every level `m ∈ [j, K]`,
`towerStepUnits S (exp (i Z)) m = towerNewAverageUnits contourFamily 1 (exp (i Z)) m`. Proof:
decreasing induction; at a level `m < K` the composite of `S` at the level `m + 1` is
`exp (i a_{m+1})` with `a_{m+1}` Hermitian traceless and small (O3), where `S` is the carrier's
(0.4) step (the agreement clause and `exists_coe_stepNewAverageUnits_one_expField_eq`), and
`towerStepUnits_stepNewAverageUnits`. -/
theorem exists_isStepChart_towerStepUnits_eq_towerNewAverageUnits (hL : 2 ≤ L) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧
      (∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1))))) ∧
      ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N], ∀ j, j ≤ K →
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
          (L : ℝ) ^ (K - j) * ‖Z‖ ≤ ρ → ∀ m, j ≤ m → m ≤ K →
            towerStepUnits S (expField Z) m =
              towerNewAverageUnits contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
                (expField Z) m := by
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
  refine ⟨S, r, B, hS, ⟨ρc, hρc, hcl⟩, ρ, hρ0,
    fun N K _ j hj Z hZ htr hZρ m hjm hmK ↦ ?_⟩
  have h1N : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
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
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne N))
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

end SpecialUnitary

end LatticeGauge
