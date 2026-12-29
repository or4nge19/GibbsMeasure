/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Distances of finite sets of a discrete torus

On `(ℤ/n)^ι` with the sup-norm torus distance `ZMod.torusSupDist`: the distance
`ZMod.setTorusSupDist A B` of two finite sets (`0` if one is empty), the closed `R`-neighbourhood
`{y | ∃ a ∈ A, d(y, a) ≤ R}` of a set and its diameter `sup_{(a, a') ∈ A × A} d(a, a')`.

* `setTorusSupDist_comm`, `setTorusSupDist_singleton_singleton`;
* `subset_filter_exists_torusSupDist_le`: a set lies in its closed `R`-neighbourhood;
* `setTorusSupDist_le_setTorusSupDist_filter_add`: the closed `R`-neighbourhoods of two nonempty
  sets are at distance at least `d(A, B) - 2R`;
* `torusSupDist_le_sup_of_mem`, `setTorusSupDist_le_add_sup_add`: the triangle inequality through
  a nonempty set, `d(B, C) ≤ d(B, A) + diam A + d(A, C)`;
* `exists_mem_setTorusSupDist_singleton_le`: some point `z` of `B` has `d({z}, A) ≤ d(A, B)`.

## Searches

The carrier has `setTorusSupDist_le`, `exists_eq_setTorusSupDist`, `le_setTorusSupDist`
(`TorusSupDist.lean`) and `torusSupDist_le_setTorusSupDist_add` (two points of two sets at bounded
radius, `PhotonWeakenedBounds`); no symmetry, no neighbourhood and no diameter statement for
`setTorusSupDist` (declaration grep of `setTorusSupDist`, `thicken`, `neighbo` in `GibbsMeasure/`
at f76ee5abc and in the sibling worktrees).
-/

@[expose] public section

open Finset

namespace ZMod

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The distance of two finite sets is symmetric.** -/
theorem setTorusSupDist_comm (A B : Finset (ι → ZMod n)) :
    setTorusSupDist A B = setTorusSupDist B A := by
  by_cases h : (A ×ˢ B).Nonempty
  · obtain ⟨hA, hB⟩ := Finset.nonempty_product.1 h
    refine le_antisymm ?_ ?_
    · obtain ⟨b, hb, a, ha, hba⟩ := exists_eq_setTorusSupDist hB hA
      rw [hba, torusSupDist_comm]
      exact setTorusSupDist_le ha hb
    · obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_setTorusSupDist hA hB
      rw [hab, torusSupDist_comm]
      exact setTorusSupDist_le hb ha
  · have h' : ¬(B ×ˢ A).Nonempty := fun h' ↦
      h (Finset.nonempty_product.2 ⟨(Finset.nonempty_product.1 h').2,
        (Finset.nonempty_product.1 h').1⟩)
    rw [setTorusSupDist, setTorusSupDist, dite_eq_right h, dite_eq_right h']

/-- **The distance of two points as sets** is their distance. -/
theorem setTorusSupDist_singleton_singleton (a b : ι → ZMod n) :
    setTorusSupDist {a} {b} = torusSupDist a b := by
  obtain ⟨a', ha', b', hb', h⟩ := exists_eq_setTorusSupDist (singleton_nonempty a)
    (singleton_nonempty b)
  rw [h, mem_singleton.1 ha', mem_singleton.1 hb']

/-- **A set lies in its closed `R`-neighbourhood.** -/
theorem subset_filter_exists_torusSupDist_le [DecidableEq ι] [NeZero n]
    (A : Finset (ι → ZMod n)) (R : ℕ) :
    A ⊆ univ.filter fun y ↦ ∃ a ∈ A, torusSupDist y a ≤ R :=
  fun a ha ↦ mem_filter.2 ⟨mem_univ _, a, ha, by rw [torusSupDist_self]; exact Nat.zero_le R⟩

/-- **The closed `R`-neighbourhoods of two nonempty sets are at distance at least
`d(A, B) - 2R`**: `d(A, B) ≤ d(A_R, B_R) + 2R`. -/
theorem setTorusSupDist_le_setTorusSupDist_filter_add [DecidableEq ι] [NeZero n]
    {A B : Finset (ι → ZMod n)} (hA : A.Nonempty) (hB : B.Nonempty) (R : ℕ) :
    setTorusSupDist A B ≤
      setTorusSupDist (univ.filter fun y ↦ ∃ a ∈ A, torusSupDist y a ≤ R)
        (univ.filter fun y ↦ ∃ b ∈ B, torusSupDist y b ≤ R) + 2 * R := by
  obtain ⟨y, hy, y', hy', h⟩ := exists_eq_setTorusSupDist
    (hA.mono (subset_filter_exists_torusSupDist_le A R))
    (hB.mono (subset_filter_exists_torusSupDist_le B R))
  obtain ⟨a, ha, hya⟩ := (mem_filter.1 hy).2
  obtain ⟨b, hb, hyb⟩ := (mem_filter.1 hy').2
  have h1 := setTorusSupDist_le ha hb
  have h2 := torusSupDist_triangle a y b
  have h3 := torusSupDist_triangle y y' b
  rw [torusSupDist_comm a y] at h2
  omega

/-- **Two points of a set are within its diameter.** -/
theorem torusSupDist_le_sup_of_mem {A : Finset (ι → ZMod n)} {a a' : ι → ZMod n} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    torusSupDist a a' ≤ (A ×ˢ A).sup fun p ↦ torusSupDist p.1 p.2 := by
  have h := Finset.le_sup (f := fun p : (ι → ZMod n) × (ι → ZMod n) ↦ torusSupDist p.1 p.2)
    (s := A ×ˢ A) (b := (a, a')) (mem_product.2 ⟨ha, ha'⟩)
  exact h

/-- **The triangle inequality through a nonempty set**:
`d(B, C) ≤ d(B, A) + diam A + d(A, C)`. -/
theorem setTorusSupDist_le_add_sup_add {A : Finset (ι → ZMod n)} (hA : A.Nonempty)
    (B C : Finset (ι → ZMod n)) :
    setTorusSupDist B C ≤
      setTorusSupDist B A + ((A ×ˢ A).sup fun p ↦ torusSupDist p.1 p.2) +
        setTorusSupDist A C := by
  by_cases hBC : B.Nonempty ∧ C.Nonempty
  · obtain ⟨b, hb, a, ha, hba⟩ := exists_eq_setTorusSupDist hBC.1 hA
    obtain ⟨a', ha', c, hc, hac⟩ := exists_eq_setTorusSupDist hA hBC.2
    have h1 := setTorusSupDist_le hb hc
    have h2 := torusSupDist_triangle b a c
    have h3 := torusSupDist_triangle a a' c
    have h4 := torusSupDist_le_sup_of_mem ha ha'
    omega
  · have h0 : ¬(B ×ˢ C).Nonempty := fun h ↦ hBC (Finset.nonempty_product.1 h)
    rw [setTorusSupDist, dite_eq_right h0]
    exact Nat.zero_le _

/-- **A point of `B` realises the distance from `A`**: for nonempty `A`, `B` some `z ∈ B` has
`d({z}, A) ≤ d(A, B)`. -/
theorem exists_mem_setTorusSupDist_singleton_le {A B : Finset (ι → ZMod n)} (hA : A.Nonempty)
    (hB : B.Nonempty) : ∃ z ∈ B, setTorusSupDist {z} A ≤ setTorusSupDist A B := by
  obtain ⟨a, ha, z, hz, h⟩ := exists_eq_setTorusSupDist hA hB
  refine ⟨z, hz, ?_⟩
  rw [h, torusSupDist_comm]
  exact setTorusSupDist_le (mem_singleton_self z) ha

end ZMod

/-- info:
'ZMod.setTorusSupDist_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.setTorusSupDist_comm

/-- info:
'ZMod.setTorusSupDist_singleton_singleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.setTorusSupDist_singleton_singleton

/-- info:
'ZMod.subset_filter_exists_torusSupDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.subset_filter_exists_torusSupDist_le

/-- info:
'ZMod.setTorusSupDist_le_setTorusSupDist_filter_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.setTorusSupDist_le_setTorusSupDist_filter_add

/-- info:
'ZMod.torusSupDist_le_sup_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.torusSupDist_le_sup_of_mem

/-- info:
'ZMod.setTorusSupDist_le_add_sup_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.setTorusSupDist_le_add_sup_add

/-- info:
'ZMod.exists_mem_setTorusSupDist_singleton_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZMod.exists_mem_setTorusSupDist_singleton_le
