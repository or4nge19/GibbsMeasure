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
(`ZMod.exists_val_eq_intCast_sub`). The fold `ZMod.reflectFold H` of `ZMod (2 * H)` onto
`{0, …, H - 1}` is the identity there and the reflection on the other half; it maps a unit step
to a unit step, a reversed unit step, or one site across the planes of the fold
(`ZMod.val_reflectFold_add_one_of_lt`, `ZMod.val_reflectFold_add_one_of_le`,
`ZMod.reflectFold_add_one_of_eq`), and aligned blocks onto aligned blocks
(`ZMod.val_reflectFold_div`).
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

/-- `z + 1` in natural-number coordinates, below the top. -/
theorem val_add_one_of_lt {z : ZMod n} (hz : z.val + 1 < n) : (z + 1).val = z.val + 1 := by
  rw [val_add, val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hz]

/-- `z + 1` in natural-number coordinates, at the top. -/
theorem val_add_one_of_eq {z : ZMod n} (hz : z.val + 1 = n) : (z + 1).val = 0 := by
  rw [val_add, val_one_eq_one_mod]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h, hz, Nat.mod_self]
  · have : n = 1 := by have := NeZero.pos n; omega
    subst this
    exact Nat.mod_one _

/-- **The reflection fold of `ZMod (2 * H)` onto `{0, …, H - 1}`**: the identity there and the
reflection `z ↦ -1 - z` on `{H, …, 2H - 1}`, so that the torus is folded across the planes
through `-1/2` and `H - 1/2`. -/
def reflectFold (H : ℕ) (z : ZMod n) : ZMod n := if z.val < H then z else -1 - z

omit [NeZero n] in
theorem reflectFold_of_lt {H : ℕ} {z : ZMod n} (hz : z.val < H) : reflectFold H z = z := by
  simp [reflectFold, hz]

theorem val_reflectFold {H : ℕ} (hn : n = 2 * H) (z : ZMod n) :
    (reflectFold H z).val = if z.val < H then z.val else 2 * H - 1 - z.val := by
  unfold reflectFold
  split_ifs
  · rfl
  · rw [val_neg_one_sub]
    omega

theorem val_reflectFold_lt {H : ℕ} (hn : n = 2 * H) (z : ZMod n) : (reflectFold H z).val < H := by
  have hz := z.val_lt
  rw [val_reflectFold hn]
  split_ifs <;> omega

/-- **The fold of a unit step inside `{0, …, H - 1}`** is a unit step. -/
theorem val_reflectFold_add_one_of_lt {H : ℕ} (hn : n = 2 * H) {z : ZMod n}
    (hz : z.val + 1 < H) : (reflectFold H (z + 1)).val = (reflectFold H z).val + 1 := by
  rw [val_reflectFold hn, val_reflectFold hn, val_add_one_of_lt (by omega)]
  simp [show z.val < H by omega, hz]

/-- **The fold of a unit step outside `{0, …, H - 1}`** is a reversed unit step. -/
theorem val_reflectFold_add_one_of_le {H : ℕ} (hn : n = 2 * H) {z : ZMod n} (h1 : H ≤ z.val)
    (h2 : z.val + 1 < n) : (reflectFold H z).val = (reflectFold H (z + 1)).val + 1 := by
  rw [val_reflectFold hn, val_reflectFold hn, val_add_one_of_lt h2]
  simp only [show ¬ z.val < H by omega, show ¬ z.val + 1 < H by omega, ite_false]
  omega

/-- **The two steps across the planes of the fold** join one site. -/
theorem reflectFold_add_one_of_eq {H : ℕ} (hn : n = 2 * H) {z : ZMod n}
    (hz : z.val + 1 = H ∨ z.val + 1 = n) : reflectFold H (z + 1) = reflectFold H z := by
  apply val_injective
  rw [val_reflectFold hn, val_reflectFold hn]
  rcases hz with hz | hz
  · rw [val_add_one_of_lt (by omega)]
    simp only [show ¬ z.val + 1 < H by omega, show z.val < H by omega, ite_false, ite_true]
    omega
  · rw [val_add_one_of_eq hz]
    have hH : 0 < H := by have := NeZero.pos n; omega
    simp only [hH, show ¬ z.val < H by omega, ite_true, ite_false]
    omega

/-- **The fold maps aligned blocks of side `b ∣ H` onto aligned blocks.** -/
theorem val_reflectFold_div {H : ℕ} (hn : n = 2 * H) {b : ℕ} (hb : 0 < b) (hbH : b ∣ H)
    (z : ZMod n) : (reflectFold H z).val / b =
      if z.val < H then z.val / b else 2 * (H / b) - 1 - z.val / b := by
  rw [val_reflectFold hn]
  have ht : z.val < 2 * H := by have := z.val_lt; omega
  obtain ⟨c, rfl⟩ := hbH
  split_ifs with h
  · rfl
  · rw [Nat.mul_div_cancel_left _ hb]
    have e := Nat.div_add_mod z.val b
    have r := Nat.mod_lt z.val hb
    have hq : z.val / b < 2 * c := by
      rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_assoc, Nat.mul_comm c b]; exact ht
    have hq' : c ≤ z.val / b := by
      rw [Nat.le_div_iff_mul_le hb, Nat.mul_comm c b]; exact Nat.le_of_not_lt h
    have h1 : (2 * c - 1 - z.val / b) * b + z.val / b * b + b = 2 * c * b := by
      rw [← add_mul, ← add_one_mul]; congr 1; omega
    rw [mul_comm b (z.val / b)] at e
    rw [show 2 * (b * c) = 2 * c * b by rw [Nat.mul_comm b c, ← Nat.mul_assoc]] at ht ⊢
    refine Nat.div_eq_of_lt_le ?_ ?_
    · generalize (2 * c - 1 - z.val / b) * b = X at *
      generalize z.val / b * b = Z at *
      generalize 2 * c * b = Y at *
      omega
    · rw [add_one_mul]
      generalize (2 * c - 1 - z.val / b) * b = X at *
      generalize z.val / b * b = Z at *
      generalize 2 * c * b = Y at *
      omega

end ZMod
