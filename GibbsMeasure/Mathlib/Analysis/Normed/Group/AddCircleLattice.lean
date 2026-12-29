/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Lattice points of the circle `ℝ/mℤ` and of the torus `(ℝ/mℤ)^ι`

The circle norm `‖(x : AddCircle p)‖` (`AddCircle.norm_eq`) at the lattice points of the circle
of integer period `m`, and the embedding of the discrete torus `(ℤ/m)^ι` in the real torus
`(ℝ/mℤ)^ι` with the sup distance of the product.

* `AddCircle.norm_coe_le_abs_sub_mul`: `‖x‖ ≤ |x - j p|` for every integer `j`;
* `AddCircle.min_le_norm_coe_add`: for an integer `c` and `0 ≤ u ≤ 1`,
  `min ‖c‖ ‖c + 1‖ ≤ ‖c + u‖` on `ℝ/mℤ`: along a unit step from a lattice point the circle norm
  is least at an end (the nearest multiple of `m` is an integer);
* `AddCircle.norm_intCast_eq_natAbs_valMinAbs`: at an integer the circle norm is the periodic
  absolute value `|(c : ℤ/m).valMinAbs|`; `AddCircle.coe_intCast_eq_of_cast_eq`: integers with
  the same residue are the same point;
* `ZMod.torusPoint`: the lattice point of a site of `(ℤ/m)^ι` in `(ℝ/mℤ)^ι`;
  `ZMod.dist_torusPoint`: the sup distance of two lattice points is `torusSupDist`.

## Searches

Mathlib `d13f23b7` has `AddCircle.norm_eq`, `AddCircle.norm_eq'`, `AddCircle.norm_coe_eq_abs_iff`,
`AddCircle.norm_le_half_period`, `round_le`; no comparison of the circle norm with the periodic
absolute value `ZMod.valMinAbs` and no embedding of `(ℤ/m)^ι` in `(ℝ/mℤ)^ι` (searched
`valMinAbs`, `AddCircle` with `ZMod`; `ZMod.toAddCircle` is the additive embedding in the circle
of period `1`, not of period `m`).
-/

@[expose] public section

open Set

namespace AddCircle

/-- **The circle norm is at most the distance to any multiple of the period.** -/
theorem norm_coe_le_abs_sub_mul {p : ℝ} (hp : 0 < p) (x : ℝ) (j : ℤ) :
    ‖(x : AddCircle p)‖ ≤ |x - j * p| := by
  rw [AddCircle.norm_eq' p hp]
  have h := round_le (p⁻¹ * x) j
  have e : |x - j * p| = p * |p⁻¹ * x - j| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h hp.le

/-- **Along a unit step from a lattice point the circle norm is least at an end**: for an integer
`c` and `0 ≤ u ≤ 1`, `min ‖c‖ ‖c + 1‖ ≤ ‖c + u‖` on `ℝ/mℤ` (the nearest multiple of `m` to
`c + u` is an integer, hence `≤ c` or `≥ c + 1`). -/
theorem min_le_norm_coe_add {m : ℕ} (hm : 0 < m) (c : ℤ) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    min ‖((c : ℝ) : AddCircle (m : ℝ))‖ ‖(((c : ℝ) + 1 : ℝ) : AddCircle (m : ℝ))‖ ≤
      ‖(((c : ℝ) + u : ℝ) : AddCircle (m : ℝ))‖ := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  set k : ℤ := round ((m : ℝ)⁻¹ * ((c : ℝ) + u))
  rw [AddCircle.norm_eq (p := (m : ℝ)) (x := (c : ℝ) + u)]
  have hkm : ((k : ℝ) * m) = ((k * m : ℤ) : ℝ) := by push_cast; ring
  rcases le_or_gt (k * (m : ℤ)) c with h | h
  · refine (min_le_left _ _).trans ?_
    refine (norm_coe_le_abs_sub_mul hp _ k).trans ?_
    have h' : ((k * m : ℤ) : ℝ) ≤ c := by exact_mod_cast h
    rw [hkm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · refine (min_le_right _ _).trans ?_
    refine (norm_coe_le_abs_sub_mul hp _ k).trans ?_
    have h' : (c : ℝ) + 1 ≤ ((k * m : ℤ) : ℝ) := by exact_mod_cast h
    rw [hkm, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- **Integers with the same residue modulo `m` are the same point of `ℝ/mℤ`.** -/
theorem coe_intCast_eq_of_cast_eq {m : ℕ} {i j : ℤ} (h : (i : ZMod m) = (j : ZMod m)) :
    ((i : ℝ) : AddCircle (m : ℝ)) = ((j : ℝ) : AddCircle (m : ℝ)) := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i j m).1 h
  have hj : (j : ℝ) = i + q * m := by
    have : (j : ℝ) - i = m * q := by exact_mod_cast hq
    linarith
  rw [hj, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]

/-- **At an integer the circle norm is the periodic absolute value** of its residue. -/
theorem norm_intCast_eq_natAbs_valMinAbs {m : ℕ} [NeZero m] (c : ℤ) :
    ‖((c : ℝ) : AddCircle (m : ℝ))‖ = ((c : ZMod m).valMinAbs.natAbs : ℝ) := by
  set v := (c : ZMod m).valMinAbs
  have hp : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have hcoe : ((c : ℝ) : AddCircle (m : ℝ)) = ((v : ℝ) : AddCircle (m : ℝ)) :=
    coe_intCast_eq_of_cast_eq (by rw [ZMod.coe_valMinAbs])
  rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (p := (m : ℝ)) hp.ne').2, Nat.cast_natAbs,
    Int.cast_abs]
  rw [abs_of_pos hp]
  have h := ZMod.natAbs_valMinAbs_le (c : ZMod m)
  have h2 : ((v.natAbs : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast h
  have h3 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self m 2
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  linarith

end AddCircle

namespace ZMod

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- **The lattice point of a site** of `(ℤ/m)^ι` in the real torus `(ℝ/mℤ)^ι`. -/
noncomputable def torusPoint (x : ι → ZMod m) : ι → AddCircle (m : ℝ) :=
  fun ν ↦ (((x ν).val : ℝ) : AddCircle (m : ℝ))

/-- **The sup distance of two lattice points of the real torus is `torusSupDist`.** -/
theorem dist_torusPoint [NeZero m] (x y : ι → ZMod m) :
    dist (torusPoint x) (torusPoint y) = torusSupDist x y := by
  have hcoord (ν : ι) : dist (torusPoint x ν) (torusPoint y ν) =
      ((x ν - y ν).valMinAbs.natAbs : ℝ) := by
    rw [dist_eq_norm, torusPoint, torusPoint, ← AddCircle.coe_sub,
      show ((x ν).val : ℝ) - (y ν).val = (((x ν).val - (y ν).val : ℤ) : ℝ) by push_cast; ring,
      AddCircle.norm_intCast_eq_natAbs_valMinAbs]
    push_cast
    simp
  refine le_antisymm ((dist_pi_le_iff (Nat.cast_nonneg _)).2 fun ν ↦ ?_) ?_
  · rw [hcoord]
    exact_mod_cast natAbs_valMinAbs_le_torusSupDist x y ν
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have : torusSupDist x y = 0 := by simp [torusSupDist]
      rw [this, Nat.cast_zero]
      exact dist_nonneg
    · obtain ⟨μ, hμ⟩ := exists_eq_torusSupDist x y
      rw [← hμ, ← hcoord]
      exact dist_le_pi_dist _ _ μ

end ZMod
