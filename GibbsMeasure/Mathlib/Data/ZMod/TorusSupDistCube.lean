/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Two points of one corner cube of a discrete torus

On `(ℤ/n)^ι`, the cube of side `s` of a point `x` (corners on the multiples of `s` in the natural
coordinates `(x μ).val`) is the set of `y` with `(y μ).val / s = (x μ).val / s` for every `μ`.

* `ZMod.torusSupDist_le_sub_one_of_div_eq`: two points of one such cube are at sup-norm torus
  distance at most `s - 1`.

## Searches

Mathlib `d13f23b7` has no distance on `(ℤ/n)^ι`; the carrier's `ZMod.torusSupDist`
(`GibbsMeasure/Mathlib/Data/ZMod/TorusSupDist.lean`) has no cube bound (searched
`torusSupDist` with `div`, `cube`, `block`, `index` in `GibbsMeasure/`).
-/

@[expose] public section

namespace ZMod

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

/-- **Two points of one cube of side `s`** (corners on the multiples of `s`) are at sup-norm
torus distance at most `s - 1`. -/
theorem torusSupDist_le_sub_one_of_div_eq {s : ℕ} (hs : 0 < s) {x y : ι → ZMod n}
    (h : ∀ μ, (y μ).val / s = (x μ).val / s) : torusSupDist x y ≤ s - 1 := by
  rw [torusSupDist_le_iff]
  intro μ
  refine (natAbs_valMinAbs_le_natAbs_of_intCast_eq
    (k := ((x μ).val : ℤ) - (y μ).val) ?_).trans ?_
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, natCast_zmod_val, natCast_zmod_val]
  · have hx := Nat.div_add_mod (x μ).val s
    have hy := Nat.div_add_mod (y μ).val s
    have hx' := Nat.mod_lt (x μ).val hs
    have hy' := Nat.mod_lt (y μ).val hs
    rw [h μ] at hy
    omega

end ZMod
