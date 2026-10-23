/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Reflections of `ZMod n` in natural-number coordinates

The map `z ↦ -1 - z` is the involution of `ZMod n` that exchanges `{0, …, n/2 - 1}` and
`{n/2, …, n - 1}`; in natural-number coordinates it is `j ↦ n - 1 - j`
(`ZMod.neg_one_sub_natCast`, `ZMod.val_neg_one_sub`).  These are the elementary facts needed
whenever a cyclic group is used as a discrete torus with a reflection. On `ZMod (2 * N)` it
exchanges the halves `{0, …, N - 1}` and `{N, …, 2N - 1}` of a torus cut by a plane through no
site, and a unit step crosses between them only at the two cuts
(`ZMod.two_mul_add_one_eq_zero_of_not_iff`). A difference `z = c - w` reads in natural-number
coordinates as `z.val = c - w.val` modulo `n`, in any commutative ring
(`ZMod.exists_val_eq_intCast_sub`).
-/

@[expose] public section

namespace ZMod

variable {n : ℕ} [NeZero n]

/-- **Natural-number coordinates of a difference**: if `z = c - w` in `ZMod n`, then
`z.val = c - w.val` up to an integer multiple of `n`, read in any commutative ring. -/
theorem exists_val_eq_intCast_sub {R : Type*} [CommRing R] {z w : ZMod n} {c : ℤ}
    (h : z = (c : ZMod n) - w) : ∃ m : ℤ, (z.val : R) = c - w.val + n * m := by
  have h0 : (((z.val : ℤ) - (c - w.val) : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
    exact sub_self _
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h0
  refine ⟨m, ?_⟩
  have hz : (z.val : ℤ) = c - w.val + n * m := sub_eq_iff_eq_add'.1 hm
  have := congrArg (fun t : ℤ ↦ (t : R)) hz
  push_cast at this
  exact this

/-- `n - 1` is `-1` in `ZMod n`. -/
theorem natCast_pred_eq_neg_one : ((n - 1 : ℕ) : ZMod n) = -1 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have h : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hn, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h

/-- The reflection `z ↦ -1 - z` of `ZMod n` in natural-number coordinates. -/
theorem neg_one_sub_natCast {j : ℕ} (hj : j < n) :
    -1 - (j : ZMod n) = ((n - 1 - j : ℕ) : ZMod n) := by
  have h : ((n - 1 - j : ℕ) : ZMod n) + (j : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  rw [natCast_pred_eq_neg_one] at h
  exact (eq_sub_of_add_eq h).symm

/-- Every element of `ZMod n` is the cast of its own `val`. -/
theorem natCast_val_self (z : ZMod n) : ((z.val : ℕ) : ZMod n) = z := by
  simp

theorem val_neg_one_sub (z : ZMod n) : (-1 - z).val = n - 1 - z.val := by
  have hz := z.val_lt
  have h : (-1 - z : ZMod n) = ((n - 1 - z.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val, Nat.cast_one, zero_sub]
  rw [h, ZMod.val_natCast_of_lt (by omega)]

/-- A step `z ↦ z + 1` of `ZMod (2 * N)` crosses between the halves `{0, …, N - 1}` and
`{N, …, 2N - 1}` only at `z + 1 ∈ {0, N}`, where `2 * (z + 1) = 0`. -/
theorem two_mul_add_one_eq_zero_of_not_iff {N : ℕ} [NeZero N] {z : ZMod (2 * N)}
    (h : ¬(z.val < N ↔ (z + 1).val < N)) : 2 * (z + 1) = 0 := by
  have hz := z.val_lt
  have : Fact (1 < 2 * N) := ⟨by have := NeZero.pos N; omega⟩
  have h₁ : (z + 1).val = (z.val + 1) % (2 * N) := by rw [ZMod.val_add, ZMod.val_one]
  rcases Nat.lt_or_ge (z.val + 1) (2 * N) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h₁
    have hN : (z + 1).val = N := by omega
    have h₂ : ((2 * N : ℕ) : ZMod (2 * N)) = 0 := ZMod.natCast_self _
    push_cast at h₂
    rw [← ZMod.natCast_zmod_val (z + 1), hN, h₂]
  · rw [show z.val + 1 = 2 * N by omega, Nat.mod_self] at h₁
    rw [(ZMod.val_eq_zero _).1 h₁, mul_zero]

end ZMod
