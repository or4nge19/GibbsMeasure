/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Unit steps of the floor quotient

For `m > 0` the floor quotient `u / m` (`Int.ediv`) jumps under a unit step exactly when the step
crosses a multiple of `m`: `(u + 1) / m = u / m + [u ≡ -1]` (`Int.add_one_ediv_eq_ite`) and
`(u - 1) / m = u / m - [u ≡ 0]` (`Int.sub_one_ediv_eq_ite`), the congruences read in `ZMod m`.
They write the level seam of a torus coordinate (`-1` on the links crossing a level) as the
coboundary of the parity of the floor quotient on the covering lattice.
-/

@[expose] public section

namespace Int

variable {m : ℕ} [NeZero m]

/-- `u ≡ -1 (mod m)` reads `u % m + 1 = m`. -/
theorem intCast_zmod_eq_neg_one_iff_emod (u : ℤ) :
    ((u : ZMod m) = -1) ↔ u % m + 1 = m := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hr0 := Int.emod_nonneg u hm.ne'
  have hr1 := Int.emod_lt_of_pos u hm
  have hu : u + 1 = (u % m + 1) + m * (u / m) := by have := Int.emod_add_mul_ediv u m; omega
  rw [eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.dvd_iff_emod_eq_zero, hu, Int.add_mul_emod_self_left]
  rcases lt_or_eq_of_le (show u % m + 1 ≤ m by omega) with h | h
  · rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · rw [h, Int.emod_self]
    simp

/-- **A unit step up crosses a multiple of `m` exactly from `u ≡ -1`**:
`(u + 1) / m = u / m + [u ≡ -1 (mod m)]`. -/
theorem add_one_ediv_eq_ite (u : ℤ) :
    (u + 1) / m = u / m + if ((u : ZMod m) = -1) then 1 else 0 := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hr0 := Int.emod_nonneg u hm.ne'
  have hr1 := Int.emod_lt_of_pos u hm
  have hu : u + 1 = (u % m + 1) + m * (u / m) := by have := Int.emod_add_mul_ediv u m; omega
  rw [hu, Int.add_mul_ediv_left _ _ hm.ne', add_comm]
  congr 1
  by_cases h : u % m + 1 = m
  · rw [ite_eq_left ((intCast_zmod_eq_neg_one_iff_emod u).2 h), h, Int.ediv_self hm.ne']
  · rw [ite_eq_right (fun h' ↦ h ((intCast_zmod_eq_neg_one_iff_emod u).1 h'))]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- **A unit step down crosses a multiple of `m` exactly from `u ≡ 0`**:
`(u - 1) / m = u / m - [u ≡ 0 (mod m)]`. -/
theorem sub_one_ediv_eq_ite (u : ℤ) :
    (u - 1) / m = u / m - if ((u : ZMod m) = 0) then 1 else 0 := by
  have h := add_one_ediv_eq_ite (m := m) (u - 1)
  rw [sub_add_cancel] at h
  have h' : (((u - 1 : ℤ) : ZMod m) = -1) ↔ ((u : ZMod m) = 0) := by
    push_cast
    exact sub_eq_neg_self
  by_cases hu : ((u : ZMod m) = 0)
  · rw [ite_eq_left (h'.2 hu)] at h
    rw [ite_eq_left hu]
    omega
  · rw [ite_eq_right (fun h'' ↦ hu (h'.1 h''))] at h
    rw [ite_eq_right hu]
    omega

end Int
