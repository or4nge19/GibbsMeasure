/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# The sup-norm distance of a discrete torus

On `(ℤ/n)^ι` the periodic distance of two points in the coordinate `μ` is
`|(x μ - y μ).valMinAbs|`, the shorter arc of the cycle of length `n`; the **sup-norm torus
distance** `torusSupDist x y` is the largest of these, and `setTorusSupDist A B` the least
distance between points of two finite sets (`0` if one is empty).

## Main results

* `torusSupDist_le_iff`, `natAbs_valMinAbs_le_torusSupDist`, `exists_eq_torusSupDist`;
  `torusSupDist_self`, `torusSupDist_comm`, `torusSupDist_triangle`,
  `torusSupDist_add_right`, `torusSupDist_le_div_two`;
* `natAbs_valMinAbs_le_natAbs_of_intCast_eq`: the periodic absolute value is at most the
  absolute value of every integer representative;
* `natAbs_valMinAbs_castHom_le`, `torusSupDist_castHom_le`: the covering projection
  `(ℤ/m)^ι → (ℤ/n)^ι`, `n ∣ m`, does not increase distances;
* `card_filter_torusSupDist_le_one_le`: at most `3^#ι` points lie within distance `1` of a
  point;
* `setTorusSupDist_le`, `exists_eq_setTorusSupDist`, `le_setTorusSupDist`.

## Searches

Mathlib `d13f23b7` has `ZMod.valMinAbs` with `natAbs_valMinAbs_le`, `natAbs_min_of_le_div_two`,
`natAbs_valMinAbs_add_le`, `natAbs_valMinAbs_neg`, and no distance on `(ℤ/n)^ι`. The carrier has
the `ℓ¹` distance `LatticeGauge.torusDist` (`Model/LatticeGauge/LocalGreen.lean`) and the periodic
distance of one coordinate in natural-number coordinates (`ZMod.abs_valMinAbs_sub`); no sup-norm
distance (searched `supDist`, `torusSup`, `valMinAbs` with `sup` in `GibbsMeasure/`).

Also here (homes of inputs): `ZMod.natAbs_valMinAbs_intCast_sub_mul_add_le` (a fine offset is
bounded by its block offset).
-/

@[expose] public section

open Finset

namespace ZMod

variable {n : ℕ}

/-- The periodic absolute value is at most the absolute value of any integer representative. -/
theorem natAbs_valMinAbs_le_natAbs_of_intCast_eq [NeZero n] {a : ZMod n} {k : ℤ}
    (h : (k : ZMod n) = a) : a.valMinAbs.natAbs ≤ k.natAbs :=
  natAbs_min_of_le_div_two n _ _ (by rw [coe_valMinAbs, h]) (natAbs_valMinAbs_le a)

/-- **The covering projection is `1`-Lipschitz on one coordinate**: reducing `x : ℤ/m` modulo a
divisor `n` does not increase its periodic absolute value. -/
theorem natAbs_valMinAbs_castHom_le [NeZero n] {m : ℕ} (h : n ∣ m) (x : ZMod m) :
    (castHom h (ZMod n) x).valMinAbs.natAbs ≤ x.valMinAbs.natAbs := by
  refine natAbs_valMinAbs_le_natAbs_of_intCast_eq ?_
  conv_rhs => rw [← coe_valMinAbs x]
  rw [map_intCast]

variable {ι : Type*} [Fintype ι]

/-- **The sup-norm torus distance** `max_μ |(x μ - y μ).valMinAbs|` of `(ℤ/n)^ι`. -/
def torusSupDist (x y : ι → ZMod n) : ℕ :=
  univ.sup fun μ ↦ (x μ - y μ).valMinAbs.natAbs

theorem torusSupDist_le_iff {x y : ι → ZMod n} {r : ℕ} :
    torusSupDist x y ≤ r ↔ ∀ μ, (x μ - y μ).valMinAbs.natAbs ≤ r := by
  simp [torusSupDist, Finset.sup_le_iff]

theorem natAbs_valMinAbs_le_torusSupDist (x y : ι → ZMod n) (μ : ι) :
    (x μ - y μ).valMinAbs.natAbs ≤ torusSupDist x y :=
  Finset.le_sup (f := fun μ ↦ (x μ - y μ).valMinAbs.natAbs) (mem_univ μ)

theorem exists_eq_torusSupDist [Nonempty ι] (x y : ι → ZMod n) :
    ∃ μ, (x μ - y μ).valMinAbs.natAbs = torusSupDist x y := by
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup univ univ_nonempty
    (fun μ ↦ (x μ - y μ).valMinAbs.natAbs)
  exact ⟨μ, hμ.symm⟩

@[simp]
theorem torusSupDist_self (x : ι → ZMod n) : torusSupDist x x = 0 := by
  simp [torusSupDist]

theorem torusSupDist_comm (x y : ι → ZMod n) : torusSupDist x y = torusSupDist y x := by
  simp only [torusSupDist]
  congr 1
  funext μ
  rw [← neg_sub, natAbs_valMinAbs_neg]

theorem torusSupDist_triangle (x y z : ι → ZMod n) :
    torusSupDist x z ≤ torusSupDist x y + torusSupDist y z := by
  rw [torusSupDist_le_iff]
  intro μ
  have h := natAbs_valMinAbs_add_le (x μ - y μ) (y μ - z μ)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((Int.natAbs_add_le _ _).trans (add_le_add
    (natAbs_valMinAbs_le_torusSupDist x y μ) (natAbs_valMinAbs_le_torusSupDist y z μ)))

@[simp]
theorem torusSupDist_add_right (x y z : ι → ZMod n) :
    torusSupDist (x + z) (y + z) = torusSupDist x y := by
  simp [torusSupDist]

theorem torusSupDist_le_div_two [NeZero n] (x y : ι → ZMod n) : torusSupDist x y ≤ n / 2 :=
  torusSupDist_le_iff.2 fun _ ↦ natAbs_valMinAbs_le _

/-- **The covering projection does not increase the sup-norm distance.** -/
theorem torusSupDist_castHom_le [NeZero n] {m : ℕ} (h : n ∣ m) (x y : ι → ZMod m) :
    torusSupDist (fun μ ↦ castHom h (ZMod n) (x μ)) (fun μ ↦ castHom h (ZMod n) (y μ)) ≤
      torusSupDist x y :=
  torusSupDist_le_iff.2 fun μ ↦ by
    rw [← map_sub]
    exact (natAbs_valMinAbs_castHom_le h _).trans (natAbs_valMinAbs_le_torusSupDist x y μ)

/-- A point at periodic distance at most `1` is a neighbour: `y = x - k`, `k ∈ {-1, 0, 1}`. -/
theorem mem_of_natAbs_valMinAbs_sub_le_one {x y : ZMod n}
    (h : (x - y).valMinAbs.natAbs ≤ 1) : y ∈ ({x - 1, x, x + 1} : Finset (ZMod n)) := by
  have hy : y = x - ((x - y).valMinAbs : ZMod n) := by rw [coe_valMinAbs, sub_sub_cancel]
  have hk : (x - y).valMinAbs = -1 ∨ (x - y).valMinAbs = 0 ∨ (x - y).valMinAbs = 1 := by omega
  simp only [mem_insert, mem_singleton]
  rcases hk with hk | hk | hk <;> rw [hy, hk] <;> push_cast <;> simp [sub_neg_eq_add]

/-- **At most `3^#ι` points lie within sup-norm distance `1`.** -/
theorem card_filter_torusSupDist_le_one_le [NeZero n] [DecidableEq ι] (x : ι → ZMod n) :
    #{y | torusSupDist x y ≤ 1} ≤ 3 ^ Fintype.card ι := by
  calc #{y | torusSupDist x y ≤ 1} ≤
        #(Fintype.piFinset fun μ ↦ ({x μ - 1, x μ, x μ + 1} : Finset (ZMod n))) :=
        card_le_card fun y hy ↦ Fintype.mem_piFinset.2 fun μ ↦
          mem_of_natAbs_valMinAbs_sub_le_one
            ((natAbs_valMinAbs_le_torusSupDist x y μ).trans (mem_filter.1 hy).2)
    _ = ∏ μ, #({x μ - 1, x μ, x μ + 1} : Finset (ZMod n)) := Fintype.card_piFinset _
    _ ≤ ∏ _μ : ι, 3 := prod_le_prod fun _ _ ↦ card_le_three
    _ = 3 ^ Fintype.card ι := by simp

/-! ### The distance of two finite sets -/

/-- The least sup-norm distance between points of two finite sets (`0` if one is empty). -/
def setTorusSupDist (A B : Finset (ι → ZMod n)) : ℕ :=
  if h : (A ×ˢ B).Nonempty then (A ×ˢ B).inf' h fun p ↦ torusSupDist p.1 p.2 else 0

theorem setTorusSupDist_le {A B : Finset (ι → ZMod n)} {a b : ι → ZMod n} (ha : a ∈ A)
    (hb : b ∈ B) : setTorusSupDist A B ≤ torusSupDist a b := by
  have hab : (a, b) ∈ A ×ˢ B := mem_product.2 ⟨ha, hb⟩
  have h : (A ×ˢ B).Nonempty := ⟨_, hab⟩
  rw [setTorusSupDist, dite_eq_left_of_eq_true (eq_true h)]
  exact Finset.inf'_le (fun p : (ι → ZMod n) × (ι → ZMod n) ↦ torusSupDist p.1 p.2) hab

theorem exists_eq_setTorusSupDist {A B : Finset (ι → ZMod n)} (hA : A.Nonempty)
    (hB : B.Nonempty) : ∃ a ∈ A, ∃ b ∈ B, setTorusSupDist A B = torusSupDist a b := by
  have h : (A ×ˢ B).Nonempty := hA.product hB
  obtain ⟨p, hp, hp'⟩ := Finset.exists_mem_eq_inf' h fun p ↦ torusSupDist p.1 p.2
  rw [mem_product] at hp
  exact ⟨p.1, hp.1, p.2, hp.2, by rw [setTorusSupDist, dite_eq_left_of_eq_true (eq_true h), hp']⟩

theorem le_setTorusSupDist {A B : Finset (ι → ZMod n)} {r : ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ B, r ≤ torusSupDist a b) (hA : A.Nonempty) (hB : B.Nonempty) :
    r ≤ setTorusSupDist A B := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_setTorusSupDist hA hB
  rw [hab]
  exact h a ha b hb

/-- **A fine offset from a block offset**: if the block `⌊Y / n⌋` of `Y` differs from `C` by `d`
modulo `N`, then `Y - (n C + ⌊n/2⌋)` has periodic absolute value at most `n |d| + ⌊n/2⌋` modulo
`n N`. -/
theorem natAbs_valMinAbs_intCast_sub_mul_add_le {n N : ℕ} [NeZero n] [NeZero N] (Y : ℕ)
    (C d : ℤ) (hd : (((Y / n : ℕ) : ℤ) : ZMod N) - (C : ZMod N) = (d : ZMod N)) :
    ((((Y : ℤ) - ((n : ℤ) * C + ((n / 2 : ℕ) : ℤ)) : ℤ) : ZMod (n * N))).valMinAbs.natAbs ≤
      n * d.natAbs + n / 2 := by
  have hd' : ((((Y / n : ℕ) : ℤ) - C : ℤ) : ZMod N) = (d : ZMod N) := by
    rw [Int.cast_sub]
    exact hd
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub d (((Y / n : ℕ) : ℤ) - C) N).1 hd'.symm
  have hY : (Y : ℤ) = (n : ℤ) * ((Y / n : ℕ) : ℤ) + ((Y % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod Y n).symm
  have hrep : (Y : ℤ) - ((n : ℤ) * C + ((n / 2 : ℕ) : ℤ)) =
      ((n : ℤ) * d + (((Y % n : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ))) + ((n * N : ℕ) : ℤ) * j := by
    rw [Nat.cast_mul]
    linear_combination hY + (n : ℤ) * hj
  have hcast : ((((n : ℤ) * d + (((Y % n : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ))) : ℤ) : ZMod (n * N)) =
      (((Y : ℤ) - ((n : ℤ) * C + ((n / 2 : ℕ) : ℤ)) : ℤ) : ZMod (n * N)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨j, by linear_combination hrep⟩
  refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hcast).trans ?_
  have hr : Y % n < n := Nat.mod_lt _ (NeZero.pos n)
  have hr' : (((Y % n : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ)).natAbs ≤ n / 2 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> omega
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.add_le_add_left hr' _

end ZMod
