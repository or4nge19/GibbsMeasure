/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

/-!
# Coordinate boxes in integer lattices

This file defines half-open coordinate boxes in `ι → ℤ` and their coordinatewise thickenings.
The main estimate bounds the coordinate span of a thickened box by the original width plus twice
the thickening radius.
-/

@[expose] public section

namespace Int

variable {ι : Type*}

/-- The half-open integer coordinate box with lower corner `a` and upper corner `b`. -/
def coordinateBox (a b : ι → ℤ) : Set (ι → ℤ) :=
  {x | ∀ μ, a μ ≤ x μ ∧ x μ < b μ}

/-- Coordinatewise thickening of a half-open integer box by an integer radius. -/
def thickenedCoordinateBox (a b : ι → ℤ) (r : ℤ) : Set (ι → ℤ) :=
  coordinateBox (fun μ ↦ a μ - r) (fun μ ↦ b μ + r)

/-- Any two points of a coordinate box differ in coordinate `μ` by less than its width there. -/
theorem abs_sub_lt_width_of_mem_coordinateBox {a b x y : ι → ℤ}
    (hx : x ∈ coordinateBox a b) (hy : y ∈ coordinateBox a b) (μ : ι) :
    |x μ - y μ| < b μ - a μ := by
  change (∀ ν, a ν ≤ x ν ∧ x ν < b ν) at hx
  change (∀ ν, a ν ≤ y ν ∧ y ν < b ν) at hy
  have hxμ := hx μ
  have hyμ := hy μ
  rw [abs_lt]
  exact ⟨by omega, by omega⟩

/-- Thickening a box by `r ≥ 0` adds at most `2r` to each coordinate span. -/
theorem abs_sub_lt_width_add_two_mul_of_mem_thickenedCoordinateBox
    {a b x y : ι → ℤ} {r : ℤ}
    (hx : x ∈ thickenedCoordinateBox a b r)
    (hy : y ∈ thickenedCoordinateBox a b r) (μ : ι) :
    |x μ - y μ| < b μ - a μ + 2 * r := by
  change (∀ ν, a ν - r ≤ x ν ∧ x ν < b ν + r) at hx
  change (∀ ν, a ν - r ≤ y ν ∧ y ν < b ν + r) at hy
  have hxμ := hx μ
  have hyμ := hy μ
  rw [abs_lt]
  exact ⟨by omega, by omega⟩

end Int
