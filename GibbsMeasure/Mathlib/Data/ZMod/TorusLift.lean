/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# The integer lift of a point of a discrete torus

For moduli `m : ι → ℕ`, the **integer lift** `ZMod.torusLift x : ι → ℤ` of a point
`x : ∀ i, ZMod (m i)` of the discrete torus `∏ i, ℤ/mᵢ` is its representative `((x i).val)ᵢ` in
the fundamental domain `∏ i, [0, mᵢ)`. The constant modulus `ι → ZMod N` is the case
`m = fun _ ↦ N`.

## Main results

* `ZMod.intCast_torusLift`, `ZMod.intCast_comp_torusLift`: the lift is a section of the
  reduction `ℤ^ι → ∏ i, ℤ/mᵢ`;
* `ZMod.torusLift_nonneg`, `ZMod.torusLift_lt`: it takes values in `∏ i, [0, mᵢ)`;
* `ZMod.eq_torusLift_add_mul`: every integer point is the lift of its reduction plus the period
  `(mᵢ ⌊vᵢ / mᵢ⌋)ᵢ`.

Searched: Mathlib `d13f23b7` has `ZMod.val`, `ZMod.val_intCast`, `ZMod.intCast_cast`,
`ZMod.natCast_val` for one modulus and no lift of `∀ i, ZMod (m i)` to `ι → ℤ`.
-/

@[expose] public section

namespace ZMod

variable {ι : Type*} {m : ι → ℕ}

/-- **The integer lift of a point of the torus `∏ i, ℤ/mᵢ`**: its representative `((x i).val)ᵢ`
in the fundamental domain `∏ i, [0, mᵢ)`. -/
def torusLift (x : ∀ i, ZMod (m i)) : ι → ℤ := fun i ↦ ((x i).val : ℤ)

theorem torusLift_apply (x : ∀ i, ZMod (m i)) (i : ι) : torusLift x i = ((x i).val : ℤ) := rfl

@[simp]
theorem torusLift_zero : torusLift (0 : ∀ i, ZMod (m i)) = 0 := by
  funext i
  simp [torusLift]

theorem torusLift_nonneg (x : ∀ i, ZMod (m i)) (i : ι) : 0 ≤ torusLift x i :=
  Int.natCast_nonneg _

theorem torusLift_lt [∀ i, NeZero (m i)] (x : ∀ i, ZMod (m i)) (i : ι) :
    torusLift x i < m i := by
  rw [torusLift_apply]
  exact_mod_cast (x i).val_lt

/-- **The integer lift is a section of the reduction.** -/
@[simp]
theorem intCast_torusLift (x : ∀ i, ZMod (m i)) (i : ι) [NeZero (m i)] :
    ((torusLift x i : ℤ) : ZMod (m i)) = x i := by
  simp [torusLift]

theorem intCast_comp_torusLift [∀ i, NeZero (m i)] (x : ∀ i, ZMod (m i)) :
    (fun i ↦ ((torusLift x i : ℤ) : ZMod (m i))) = x :=
  funext fun i ↦ intCast_torusLift x i

/-- **Every integer point is the lift of its reduction plus a period.** -/
theorem eq_torusLift_add_mul [∀ i, NeZero (m i)] (v : ι → ℤ) :
    v = torusLift (fun i ↦ (v i : ZMod (m i))) + fun i ↦ (m i : ℤ) * (v i / m i) := by
  funext i
  simp only [Pi.add_apply, torusLift, ZMod.val_intCast]
  exact (Int.emod_add_mul_ediv (v i) (m i)).symm

end ZMod
