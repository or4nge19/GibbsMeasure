/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The periodic distance on `ZMod n` in natural-number coordinates

The periodic distance of `x y : ZMod n` is `|(x - y).valMinAbs|`, the length of the shorter arc
between them on the cycle of length `n`. In the coordinates `0 ≤ x.val, y.val < n` it is
`min |x.val - y.val| (n - |x.val - y.val|)` (`ZMod.abs_valMinAbs_sub`).

Also here (homes of inputs): `ZMod.valMinAbs_intCast_of_eq`.
-/

@[expose] public section

namespace ZMod

variable {n : ℕ} [NeZero n]

/-- **The periodic distance in natural-number coordinates**:
`|(x - y).valMinAbs| = min |x.val - y.val| (n - |x.val - y.val|)`. -/
theorem abs_valMinAbs_sub (x y : ZMod n) :
    |(x - y).valMinAbs| = min |(x.val : ℤ) - y.val| (n - |(x.val : ℤ) - y.val|) := by
  rw [← Int.natCast_natAbs, valMinAbs_natAbs_eq_min]
  have hx := x.val_lt
  have hy := y.val_lt
  rcases le_or_gt y.val x.val with h | h
  · rw [val_sub h, abs_of_nonneg (by omega)]
    push_cast [Nat.sub_sub_self hx.le, h, (by omega : x.val - y.val ≤ n)]
    rfl
  · have hne : y - x ≠ 0 := fun h0 ↦ by
      have := val_sub (n := n) h.le
      rw [h0, val_zero] at this
      omega
    have hval : (x - y).val = n - (y.val - x.val) := by
      have : NeZero (y - x) := ⟨hne⟩
      rw [← neg_sub, val_neg_of_ne_zero, val_sub h.le]
    rw [hval, abs_of_neg (by omega)]
    have h₁ : y.val - x.val ≤ n := by omega
    have h₂ : n - (y.val - x.val) ≤ n := by omega
    push_cast [h₁, h₂, h.le, Nat.sub_sub_self h₁]
    rw [min_comm]
    congr 1 <;> omega

/-- The minimal absolute residue of an integer depends only on the value of the modulus. -/
theorem valMinAbs_intCast_of_eq {m m' : ℕ} (h : m = m') (z : ℤ) :
    ((z : ZMod m)).valMinAbs = ((z : ZMod m')).valMinAbs := by
  subst h
  rfl

end ZMod
