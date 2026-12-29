/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSymmetry
public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry

/-!
# Lattice covariance of the nested contour sums

FBM1's averaging phase `τ_k A(z, c)` (`nestedContourSumₗ`) sums contour averages along the centres
`c_j` of the nested blocks of sides `L^j`, `j ≤ k`, containing `c`. For odd `L`, the block
symmetries `g = blockSymm (L^k) r a` of the unit blocks (side `L^k`) permute the blocks of every
side `L^j`, `j ≤ k`, together with their centres:

* `blockCenter_blockIndex_blockSymm_smul`: for odd `t ∣ S` (`S` odd), the centre of the `t`-block
  of `g y` is `g` of the centre of the `t`-block of `y`, `g = blockSymm S r a`;
* `nestedContourSumₗ_blockSymm_smul_fieldAct`: hence, with the contour covariance
  `contourSumₗ_fieldAct`, the nested contour sum of the moved field `fieldAct φ A` from `g y` is
  the nested contour sum of `A` from `y`, for every cubical bijection `φ` of the lattice with
  linear part `r` and `φ (p y) = p (g y)`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the averaging phases), §6,
  Proposition 6.1 (covariance under the lattice step group).
-/

@[expose] public section

noncomputable section

open Finset AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*}

/-- **The block symmetries of the unit blocks permute the finer blocks and their centres**: for
odd `S`, odd `t ∣ S` and `g = blockSymm S r a`, the centre of the `t`-block of `g y` is `g` of
the centre of the `t`-block of `y`. -/
theorem blockCenter_blockIndex_blockSymm_smul {S t : ℕ} (hS : Odd S) (ht : Odd t) (hts : t ∣ S)
    (r : SignedPerm ι) (a : ι → ℤ) (y : ι → ℤ) :
    blockCenter t (blockIndex t (blockSymm S r a • y)) =
      blockSymm S r a • blockCenter t (blockIndex t y) := by
  obtain ⟨m, rfl⟩ := hts
  have hS' : (2 : ℤ) * ((t * m / 2 : ℕ) : ℤ) + 1 = (t : ℤ) * m := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hS
  have ht' : (2 : ℤ) * ((t / 2 : ℕ) : ℤ) + 1 = t := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd ht
  have htpos : (0 : ℤ) < t := by exact_mod_cast ht.pos
  funext i
  simp only [blockCenter, blockIndex, blockSymm_smul_apply, Int.cast_id]
  generalize ((t * m / 2 : ℕ) : ℤ) = h at hS' ⊢
  generalize ((t / 2 : ℕ) : ℤ) = c at ht' ⊢
  generalize y (r.right⁻¹ i) = u
  have hu := Int.mul_ediv_add_emod u t
  have hρ0 := Int.emod_nonneg u htpos.ne'
  have hρt := Int.emod_lt_of_pos u htpos
  generalize u / t = q at hu ⊢
  generalize u % t = ρ at hu hρ0 hρt
  subst hu
  push_cast
  rcases Int.units_eq_one_or (r.left i) with hε | hε <;> rw [hε]
  · have e1 : ((1 : ℤˣ) : ℤ) * (t * q + ρ - h) + h + t * m * a i = ρ + t * (q + m * a i) := by
      push_cast
      ring
    rw [e1, Int.add_mul_ediv_left _ _ htpos.ne', Int.ediv_eq_zero_of_lt hρ0 hρt]
    push_cast
    ring
  · have e1 : ((-1 : ℤˣ) : ℤ) * (t * q + ρ - h) + h + t * m * a i =
        (t - 1 - ρ) + t * (m - q - 1 + m * a i) := by
      push_cast
      linear_combination hS'
    rw [e1, Int.add_mul_ediv_left _ _ htpos.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    push_cast
    linear_combination ht' - hS'

/-- **Translating by `L^k w` translates the centres** of the blocks of every side `L^j`, `j ≤ k`. -/
theorem blockCenter_blockIndex_add_pow_smul {L j k : ℕ} (hL : 0 < L) (hjk : j ≤ k)
    (y w : ι → ℤ) :
    blockCenter (L ^ j) (blockIndex (L ^ j) (y + ((L ^ k : ℕ) : ℤ) • w)) =
      blockCenter (L ^ j) (blockIndex (L ^ j) y) + ((L ^ k : ℕ) : ℤ) • w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hpos : ((L : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  funext μ
  simp only [blockCenter, blockIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add,
    Nat.cast_mul, Nat.cast_pow]
  rw [show y μ + (L : ℤ) ^ j * (L : ℤ) ^ d * w μ = y μ + (L : ℤ) ^ j * ((L : ℤ) ^ d * w μ) by
    ring, Int.add_mul_ediv_left _ _ hpos]
  ring

variable {X : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The nested contour sums are periodic**: translating the site by `L^k w` with
`p (L^k w) = 0` (a period of the lattice `X`) does not change the nested contour sum. -/
theorem nestedContourSumₗ_add_pow_smul (p : (ι → ℤ) →+ X) {L k : ℕ} (hL : 0 < L)
    (y w : ι → ℤ) (hw : p (((L ^ k : ℕ) : ℤ) • w) = 0) :
    nestedContourSumₗ p L k (y + ((L ^ k : ℕ) : ℤ) • w) = nestedContourSumₗ p L k y := by
  simp only [nestedContourSumₗ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [blockCenter_blockIndex_add_pow_smul hL hj'.le, blockCenter_blockIndex_add_pow_smul hL hj',
    map_add, hw, add_zero, add_sub_add_right_eq_sub]

/-- **Covariance of the nested contour sums under the block symmetries** (FBM1's `τ_k`): for odd
`L`, `g = blockSymm (L^k) r a` and a cubical bijection `φ` of the lattice with linear part `r`
(directions `r.right`, signs `r.left (r.right μ)`) and `φ (p y) = p (g y)`, the nested contour
sum of the moved field from `g y` is the nested contour sum of the field from `y`. -/
theorem nestedContourSumₗ_blockSymm_smul_fieldAct (p : (ι → ℤ) →+ X) {L k : ℕ} (hL : Odd L)
    (r : SignedPerm ι) (a : ι → ℤ) {φ : X ≃ X}
    (hφ : ∀ x i, φ (x + p (Pi.single i 1)) =
      φ x + ((r.left (r.right i) : ℤˣ) : ℤ) • p (Pi.single (r.right i) 1))
    (hp : ∀ y, φ (p y) = p (blockSymm (L ^ k) r a • y)) (A : LatticeLink X ι → ℝ)
    (y : ι → ℤ) :
    nestedContourSumₗ p L k (blockSymm (L ^ k) r a • y)
        (fieldAct (fun ν ↦ p (Pi.single ν 1)) φ r.right (fun μ ↦ r.left (r.right μ)) A) =
      nestedContourSumₗ p L k y A := by
  have hc : ∀ j ≤ k, blockCenter (L ^ j) (blockIndex (L ^ j) (blockSymm (L ^ k) r a • y)) =
      blockSymm (L ^ k) r a • blockCenter (L ^ j) (blockIndex (L ^ j) y) := fun j hj ↦
    blockCenter_blockIndex_blockSymm_smul hL.pow hL.pow (pow_dvd_pow L hj) r a y
  simp only [nestedContourSumₗ]
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [hc j hj'.le, hc (j + 1) hj', ← hp]
  have hoff : blockSymm (L ^ k) r a • blockCenter (L ^ j) (blockIndex (L ^ j) y) -
      blockSymm (L ^ k) r a • blockCenter (L ^ (j + 1)) (blockIndex (L ^ (j + 1)) y) =
      fun ν ↦ ((r.left (r.right (r.right.symm ν)) : ℤˣ) : ℤ) *
        (blockCenter (L ^ j) (blockIndex (L ^ j) y) -
          blockCenter (L ^ (j + 1)) (blockIndex (L ^ (j + 1)) y)) (r.right.symm ν) := by
    rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, add_sub_add_left_eq_sub, ← smul_sub]
    funext ν
    rw [SignedPerm.smul_apply, Equiv.apply_symm_apply, Units.smul_def, smul_eq_mul,
      Equiv.Perm.inv_def, blockSymm_right]
  rw [hoff]
  exact contourSumₗ_fieldAct hφ A _ _

end LatticeGauge.Abelian
