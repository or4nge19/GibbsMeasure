/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.FreeNet
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The diameter of a set of torus cubes

`abs_valMinAbs_sub_le_of_torusFreeTreeLength_le`: if a set `X` of cubes of the discrete torus
`(ℤ/N)^ι` has free-net size at most `L ≥ 0` ([RN1, App. B]: networks anywhere), any two of its
cubes differ in each coordinate by at most `L + 1`, measured by the periodic absolute value
`ZMod.valMinAbs`. For every `δ > 0` a lift of `X` has free-net length `< L + δ`; its coordinates
spread by at most that length plus one (`ofReal_abs_sub_le_treeLength_add_one`), and the periodic
absolute value is at most the absolute value of any integer representative
(`ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq`). Networks inside the cubes are free networks, so
the same holds for the torus tree length (`abs_valMinAbs_sub_le_of_torusTreeLength_le`). No size
condition on `N` is needed.
-/

@[expose] public section

open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- **The diameter of a set of torus cubes**: the cubes of a set of free-net size at most `L ≥ 0`
differ in each coordinate by at most `L + 1` (periodic absolute value). -/
theorem abs_valMinAbs_sub_le_of_torusFreeTreeLength_le {X : Finset (ι → ZMod N)} {L : ℝ}
    (hL : 0 ≤ L) (hX : torusFreeTreeLength N X ≤ ENNReal.ofReal L) {x x₀ : ι → ZMod N}
    (hx : x ∈ X) (hx₀ : x₀ ∈ X) (i : ι) : |((x i - x₀ i).valMinAbs : ℝ)| ≤ L + 1 := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hlt : torusFreeTreeLength N X < ENNReal.ofReal (L + δ) :=
    hX.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨Z, hZ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hZX, hZ⟩ := iInf_lt_iff.1 hZ
  obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.1 (hZX ▸ hx : x ∈ Z.image fun n i ↦ (n i : ZMod N))
  obtain ⟨z₀, hz₀Z, rfl⟩ :=
    Finset.mem_image.1 (hZX ▸ hx₀ : x₀ ∈ Z.image fun n i ↦ (n i : ZMod N))
  have h1 := ofReal_abs_sub_le_treeLength_add_one Set.univ hzZ hz₀Z i
  have h2 : ENNReal.ofReal |(z i : ℝ) - z₀ i| < ENNReal.ofReal (L + δ + 1) := by
    rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one]
    exact h1.trans_lt (ENNReal.add_lt_add_right ENNReal.one_ne_top hZ)
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h2
  have h3 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq
    (a := ((z i : ℤ) : ZMod N) - ((z₀ i : ℤ) : ZMod N)) (k := z i - z₀ i) (by push_cast; rfl)
  have h4 : (((((z i : ℤ) : ZMod N) - ((z₀ i : ℤ) : ZMod N)).valMinAbs.natAbs : ℕ) : ℝ) ≤
      ((z i - z₀ i).natAbs : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_natAbs, Nat.cast_natAbs] at h4
  push_cast at h4 h2 ⊢
  linarith

/-- **The diameter of a set of torus cubes**: the cubes of a set of torus tree length at most
`L ≥ 0` differ in each coordinate by at most `L + 1` (periodic absolute value). -/
theorem abs_valMinAbs_sub_le_of_torusTreeLength_le {X : Finset (ι → ZMod N)} {L : ℝ}
    (hL : 0 ≤ L) (hX : torusTreeLength N X ≤ ENNReal.ofReal L) {x x₀ : ι → ZMod N} (hx : x ∈ X)
    (hx₀ : x₀ ∈ X) (i : ι) : |((x i - x₀ i).valMinAbs : ℝ)| ≤ L + 1 :=
  abs_valMinAbs_sub_le_of_torusFreeTreeLength_le hL
    ((torusFreeTreeLength_le_torusTreeLength X).trans hX) hx hx₀ i

end EuclideanSpace
