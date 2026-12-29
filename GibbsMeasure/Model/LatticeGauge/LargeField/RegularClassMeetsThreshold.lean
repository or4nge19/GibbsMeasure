/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularClassMeetsWallConnectedOrbit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The threshold of companion 4 is met: the F3 pair at `‖w - 1‖ = 2`

Review RV117 (A1 (iii), finding 9) and coordinator ruling 38 item 2 / ruling (2) of the brief of
BAL-RG r41. A READING throughout: the class `IsRegularDecompositionMeets` is the reading R3 of
CMP 109 (1.11)–(1.14) on the plaquettes intersecting the domain; the statement below is about the
Lean class. Companion 4 at a general `w`
(`exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets`) excludes the F3 pair
once `2 α₀ ξ² + e^{6 |ξ| α₁} - 1 ≤ ‖w - 1‖`; here that threshold is shown to be met.

* `two_mul_mul_sq_add_exp_sub_one_lt_two`: if `α₀ ξ² ≤ 1/2` and `|ξ| α₁ ≤ 1/10`, then
  `2 α₀ ξ² + e^{6 |ξ| α₁} - 1 < 2` (`e^{0.6} < 2`, since `log 2 > 0.6931`).
* `exists_wallConnected_forall_not_isRegularDecompositionMeets_of_le`: on at least two colours
  there is `w ∈ SU(n)` with `‖w - 1‖ = 2`
  (`Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two`) such that the F3 pair of `w` has
  no representative of its orbit and no decomposition in the class, for all constants with
  `α₀ ξ² ≤ 1/2` and `|ξ| α₁ ≤ 1/10`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **The threshold of companion 4 is below `2` at small constants**: if `α₀ ξ² ≤ 1/2` and
`|ξ| α₁ ≤ 1/10`, then `2 α₀ ξ² + (e^{6 |ξ| α₁} - 1) < 2` (`e^{0.6} < e^{log 2} = 2`). -/
theorem two_mul_mul_sq_add_exp_sub_one_lt_two {ξ α₀ α₁ : ℝ} (h₀ : α₀ * ξ ^ 2 ≤ 1 / 2)
    (h₁ : |ξ| * α₁ ≤ 1 / 10) : 2 * (α₀ * ξ ^ 2) + (Real.exp (6 * (|ξ| * α₁)) - 1) < 2 := by
  have he : Real.exp (6 * (|ξ| * α₁)) < 2 := by
    calc Real.exp (6 * (|ξ| * α₁)) ≤ Real.exp 0.6 := Real.exp_le_exp.2 (by linarith)
      _ < Real.exp (Real.log 2) :=
          Real.exp_lt_exp.2 (lt_trans (by norm_num) Real.log_two_gt_d9)
      _ = 2 := Real.exp_log (by norm_num)
  linarith

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The threshold of companion 4 is met at the F3 pair** (RV117 A1 (iii), finding 9; ruling
(2) of the brief of BAL-RG r41). A READING throughout: `IsRegularDecompositionMeets` is the reading
R3 of CMP 109 (1.11)–(1.14) on the intersecting plaquettes; the statement is about the Lean class.
On at least two colours (`Nontrivial n`), on the torus `(ℤ/T)^ι`, `T = towerSize L N K`, cubes of
side `M L^j ≥ 2`, `3 M L^j ≤ T`, `μ < ν < κ`: there are `w ∈ SU(n)` with `‖w - 1‖ = 2` (`L²`
operator norm), five cubes `Xc` forming a localization domain and a field `V` with a plaquette of
holonomy `w` meeting the domain, such that for ALL constants with `α₀ ξ² ≤ 1/2` and
`|ξ| α₁ ≤ 1/10` no gauge transformation `u` with values in the units and no decomposition
`U`, `A′` makes the transformed pair a member of `IsRegularDecompositionMeets`. -/
theorem exists_wallConnected_forall_not_isRegularDecompositionMeets_of_le [Nontrivial n]
    {μ ν κ : ι} (hμν : μ < ν) (hνκ : ν < κ) {M j : ℕ} (hs : 2 ≤ M * L ^ j)
    (hT : 3 * (M * L ^ j) ≤ towerSize L N K) :
    ∃ (w : Matrix.specialUnitaryGroup n ℂ)
      (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) (V : LevelField ι n L N K),
      ‖(w : Matrix n n ℂ) - 1‖ = 2 ∧
      IsLocalizationDomain (cubeCount (towerSize L N K) M L j) Xc ∧
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V p = w) ∧
      ∀ (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ), α₀ * ξ ^ 2 ≤ 1 / 2 → |ξ| * α₁ ≤ 1 / 10 →
        ∀ (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ)
          (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ),
          ¬ IsRegularDecompositionMeets (Pi.single · 1) (specialUnitarySubgroup n)
            (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc) ξ α₀ α₁
            γ₀ side b U A' (pairGaugeTransform (Pi.single · 1) u
              (Unitary.toUnits ∘ toUnitaryLevelField V, 0)) := by
  obtain ⟨w, hw, hw2⟩ := Matrix.exists_mem_specialUnitaryGroup_norm_sub_one_eq_two (n := n)
  obtain ⟨Xc, V, hXc, -, hp, -, h4, -⟩ :=
    exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets (N := N) (K := K)
      hμν hνκ hs hT ⟨w, hw⟩
  exact ⟨⟨w, hw⟩, Xc, V, hw2, hXc, hp, fun ξ α₀ α₁ γ₀ side b h₀ h₁ ↦ h4 ξ α₀ α₁ γ₀ side b
    (lt_of_lt_of_eq (two_mul_mul_sq_add_exp_sub_one_lt_two h₀ h₁) hw2.symm).le⟩

end LatticeGauge.LargeField
