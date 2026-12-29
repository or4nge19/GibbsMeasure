/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Points of a covering torus at small distance with one reduction

On `(ℤ/m)^ι`, two points at sup-norm distance less than a divisor `n` of `m` whose reductions to
`(ℤ/n)^ι` agree are equal: the difference of a coordinate is its periodic representative, which is
a multiple of `n` of absolute value less than `n`.

* `ZMod.eq_of_torusSupDist_lt_of_castHom_eq`.
-/

@[expose] public section

namespace ZMod

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- **Two points with one reduction at distance less than the divisor are equal**: for `n ∣ m`,
if `b, c ∈ (ℤ/m)^ι` are at sup-norm distance less than `n` and have the same reduction modulo `n`
in every coordinate, then `b = c`. -/
theorem eq_of_torusSupDist_lt_of_castHom_eq (h : n ∣ m) {b c : ι → ZMod m}
    (hd : torusSupDist b c < n)
    (he : ∀ μ, castHom h (ZMod n) (b μ) = castHom h (ZMod n) (c μ)) : b = c := by
  funext μ
  have hz : (((b μ - c μ).valMinAbs : ℤ) : ZMod n) = 0 := by
    rw [← map_intCast (castHom h (ZMod n)), coe_valMinAbs, map_sub, he μ, sub_self]
  rw [intCast_zmod_eq_zero_iff_dvd] at hz
  have hlt : |(b μ - c μ).valMinAbs| < n := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (natAbs_valMinAbs_le_torusSupDist b c μ).trans_lt hd
  have h0 := Int.eq_zero_of_abs_lt_dvd hz hlt
  have hv := coe_valMinAbs (b μ - c μ)
  rw [h0, Int.cast_zero] at hv
  exact sub_eq_zero.1 hv.symm

end ZMod
