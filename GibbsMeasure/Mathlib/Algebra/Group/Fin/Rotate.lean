/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Abel

/-!
# Integer coordinates of a cyclic additive chart

A finite chart whose rotation subtracts a fixed group element constructs integer
multiples representing every element of the group. No coordinate section is assumed.
-/

@[expose] public section

/-- A cyclic time chart constructs integer coordinates; no coordinate section is supplied. -/
theorem Equiv.zsmul_coordinates_of_finRotate
    {T : Type*} [AddCommGroup T] {τ : T} {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i) :
    ∀ time, (((e.symm 0).val : ℤ) - (e.symm time).val) • τ = time := by
  have hcoord (i : Fin (steps + 2)) : e i = e 0 - (i.val : ℤ) • τ := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hrot : finRotate (steps + 2) i.castSucc = i.succ := by
        apply Fin.ext
        exact coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne
      have hx := he i.castSucc
      rw [hrot] at hx
      calc
        e i.succ = e i.castSucc - τ := eq_sub_of_add_eq hx
        _ = e 0 - (i.val : ℤ) • τ - τ := congrArg (· - τ) ih
        _ = e 0 - ((i.succ.val : ℤ) • τ) := by
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
          abel
  intro time
  have hz := hcoord (e.symm 0)
  have ht := hcoord (e.symm time)
  simp only [Equiv.apply_symm_apply] at hz ht
  have he0 : e 0 = ((e.symm 0).val : ℤ) • τ := sub_eq_zero.mp hz.symm
  rw [sub_zsmul]
  simpa only [sub_eq_add_neg] using
    (ht.trans (congrArg (· - ((e.symm time).val : ℤ) • τ) he0)).symm

