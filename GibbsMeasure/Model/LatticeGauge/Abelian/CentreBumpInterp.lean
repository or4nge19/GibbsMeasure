/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.AverageTransfer
public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.CubicSmoothstep

/-!
# The centre interpolation with a `C¹` profile

The gauge transfer `T = 1 + ∇ E P` (`contourTransfer`, `iterContourTransfer`) spreads the contour
potential `P` of a block from its centre by an interpolation `E` with `E φ (c z) = φ z`. With the
tent profile (`centreInterp`, `centreTent`: `∏_ν (1 - |o_ν| / (h + 1))`, `h = ⌊n/2⌋`) the
first differences of `E φ` are of order `|φ| / h`, but so are its second differences: at every
block centre, exactly,

  `E φ (c + e_ν) - 2 E φ (c) + E φ (c - e_ν) = -(2 / (h + 1)) φ(z)`

(`centreInterp_second_sub_torusBlockCenter`, `n ≥ 3`). For `φ = P A` with `|A| ≤ M` near the
block, `|P A| ≤ d n M` (`abs_contourPotential_le`), so these second differences are of order `M`,
where the profile below gives order `M / n`: the tent loses a factor of the block side `ℓ = n`.

**The `C¹` profile.** Here `E φ (x) = φ(⌊x⌋) ∏_ν β(o_ν(x))` (`centreBumpInterp`) with
`β(o) = φ_b(3 o / (4 h))` (`centreBumpFactor`), `φ_b` the smoothstep bump of
`Real.smoothstepBump` (`1` on `|t| ≤ 1/4`, `0` on `|t| ≥ 3/4`, `|φ_b'| ≤ 3`, `φ_b'` 24-Lipschitz).
For odd `n > 1` the profile vanishes on the faces `|o| = h` of the block and one step beyond, so
a step from `y` is read in the block of `y` also when it crosses a face
(`centreBumpInterp_add_single`, `centreBumpInterp_eq_of_add_single`,
`centreBumpInterp_add_single_add_single`). Hence, with `p = |φ(⌊y⌋)|`:

* `abs_centreBumpInterp_add_single_sub_le`: first differences `≤ 9 / (4 h) · p`;
* `abs_centreBumpInterp_second_sub_le`: pure second differences `≤ 27 / (2 h²) · p`;
* `abs_centreBumpInterp_mixed_sub_le`: mixed second differences `≤ (9 / (4 h))² · p`;
* `centreBumpInterp_torusBlockCenter`: the given values at the centres.

**What the `C¹` profile gains** (`abs_centreBumpInterp_second_sub_le_of_torusBlockIndex_eq`): at
every site of a block its second difference is at most `27 / (2 h)` times the modulus of the tent's
at the block centre, `27 / (2 h²) ≤ (27 / (2 h)) · 2 / (h + 1)`: a factor `2 h / 27` (`> 1` for
`h ≥ 14`), of order `ℓ = n`, in the second differences; the first differences keep the order `1 / h`
of the tent's. (`abs_centreBumpInterp_second_sub_torusBlockCenter_le` is the comparison at the
centres, where the bump is flat.)
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

/-! ### The profile in one direction -/

section Factor

/-- **The `C¹` profile of the block centre in one direction**: `β(o) = φ_b(3 o / (4 h))`,
`h = ⌊n/2⌋`, `φ_b` the smoothstep bump (`Real.smoothstepBump`): `1` at the centre and `0` from
the faces `|o| = h` on (`centreBumpFactor_zero`, `centreBumpFactor_eq_zero`). -/
noncomputable def centreBumpFactor (n : ℕ) (o : ℝ) : ℝ :=
  Real.smoothstepBump (3 * o / (4 * ((n / 2 : ℕ) : ℝ)))

/-- info:
'LatticeGauge.Abelian.centreBumpFactor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpFactor

theorem centreBumpFactor_zero (n : ℕ) : centreBumpFactor n 0 = 1 := by
  rw [centreBumpFactor, mul_zero, zero_div]
  exact Real.smoothstepBump_eq_one (by norm_num)

/-- info:
'LatticeGauge.Abelian.centreBumpFactor_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpFactor_zero

theorem centreBumpFactor_nonneg (n : ℕ) (o : ℝ) : 0 ≤ centreBumpFactor n o :=
  Real.smoothstepBump_nonneg _

/-- info:
'LatticeGauge.Abelian.centreBumpFactor_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpFactor_nonneg

theorem centreBumpFactor_le_one (n : ℕ) (o : ℝ) : centreBumpFactor n o ≤ 1 :=
  Real.smoothstepBump_le_one _

/-- info:
'LatticeGauge.Abelian.centreBumpFactor_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpFactor_le_one

/-- **The profile vanishes from the faces on**: `β(o) = 0` for `|o| ≥ ⌊n/2⌋`, `n > 1`. -/
theorem centreBumpFactor_eq_zero {n : ℕ} (hn : 1 < n) {o : ℝ} (ho : ((n / 2 : ℕ) : ℝ) ≤ |o|) :
    centreBumpFactor n o = 0 := by
  have hh : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  refine Real.smoothstepBump_eq_zero ?_
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hh, le_div_iff₀ (by positivity)]
  linarith

/-- info:
'LatticeGauge.Abelian.centreBumpFactor_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpFactor_eq_zero

/-- **The profile is Lipschitz at the block scale**: `|β(o + 1) - β(o)| ≤ 9 / (4 h)`. -/
theorem abs_centreBumpFactor_add_one_sub_le {n : ℕ} (hn : 1 < n) (o : ℝ) :
    |centreBumpFactor n (o + 1) - centreBumpFactor n o| ≤ 9 / (4 * ((n / 2 : ℕ) : ℝ)) := by
  have hh : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  refine (Real.abs_smoothstepBump_sub_le _ _).trans (le_of_eq ?_)
  rw [← sub_div, show 3 * (o + 1) - 3 * o = (3 : ℝ) by ring, abs_of_pos (by positivity)]
  ring

/-- info:
'LatticeGauge.Abelian.abs_centreBumpFactor_add_one_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpFactor_add_one_sub_le

/-- **The second differences of the profile are of order `h⁻²`**:
`|β(o + 1) - β(o) - (β(o) - β(o - 1))| ≤ 27 / (2 h²)`, from the `24`-Lipschitz derivative of the
bump (`Real.abs_smoothstepBump_sub_sub_le`). -/
theorem abs_centreBumpFactor_second_le {n : ℕ} (hn : 1 < n) (o : ℝ) :
    |centreBumpFactor n (o + 1) - centreBumpFactor n o -
        (centreBumpFactor n o - centreBumpFactor n (o - 1))| ≤
      27 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2) := by
  have hh : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  simp only [centreBumpFactor]
  set h : ℝ := ((n / 2 : ℕ) : ℝ)
  have e1 : 3 * (o + 1) / (4 * h) = 3 * o / (4 * h) + 3 / (4 * h) := by
    rw [← add_div]
    ring
  have e2 : 3 * o / (4 * h) = 3 * (o - 1) / (4 * h) + 3 / (4 * h) := by
    rw [← add_div]
    ring
  have key := Real.abs_smoothstepBump_sub_sub_le (3 * o / (4 * h)) (3 * (o - 1) / (4 * h))
    (3 / (4 * h))
  rw [← e1, ← e2, ← sub_div, show 3 * o - 3 * (o - 1) = (3 : ℝ) by ring,
    abs_of_pos (by positivity : (0 : ℝ) < 3 / (4 * h))] at key
  refine key.trans (le_of_eq ?_)
  ring

/-- info:
'LatticeGauge.Abelian.abs_centreBumpFactor_second_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpFactor_second_le

end Factor

/-! ### The interpolation -/

section Interp

variable {ι : Type*} [Fintype ι] {n N : ℕ}

variable (n N) in
/-- **The `C¹` profile of the block centre**: `∏_ν β(o_ν(x))`, `o(x)` the offset of `x` from the
centre of its block (`centreBumpFactor`). -/
noncomputable def centreBump (x : ι → ZMod (n * N)) : ℝ :=
  ∏ ν, centreBumpFactor n (torusBlockOffset n N x ν)

/-- info:
'LatticeGauge.Abelian.centreBump'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBump

variable (n N) in
/-- **The centre interpolation with a `C¹` profile**: `E φ (x) = φ(⌊x⌋) ∏_ν β(o_ν(x))`, the value
of the block at its centre spread by the profile `centreBump`. -/
noncomputable def centreBumpInterp : ((ι → ZMod N) → ℝ) →ₗ[ℝ] (ι → ZMod (n * N)) → ℝ where
  toFun φ x := φ (torusBlockIndex n N x) * centreBump n N x
  map_add' φ ψ := by
    funext x
    simp only [Pi.add_apply, add_mul]
  map_smul' r φ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp

theorem centreBumpInterp_apply (φ : (ι → ZMod N) → ℝ) (x : ι → ZMod (n * N)) :
    centreBumpInterp n N φ x = φ (torusBlockIndex n N x) * centreBump n N x :=
  rfl

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_apply

theorem centreBump_nonneg (x : ι → ZMod (n * N)) : 0 ≤ centreBump n N x :=
  prod_nonneg fun _ _ ↦ centreBumpFactor_nonneg n _

/-- info:
'LatticeGauge.Abelian.centreBump_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBump_nonneg

theorem centreBump_le_one (x : ι → ZMod (n * N)) : centreBump n N x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ centreBumpFactor_nonneg n _) fun _ _ ↦ centreBumpFactor_le_one n _

/-- info:
'LatticeGauge.Abelian.centreBump_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBump_le_one

theorem centreBump_torusBlockCenter [NeZero n] [NeZero N] (z : ι → ZMod N) :
    centreBump n N (torusBlockCenter n N z) = 1 := by
  simp only [centreBump, torusBlockOffset_torusBlockCenter, Pi.zero_apply, Int.cast_zero,
    centreBumpFactor_zero, prod_const_one]

/-- info:
'LatticeGauge.Abelian.centreBump_torusBlockCenter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBump_torusBlockCenter

/-- **The interpolation takes the given values at the centres.** -/
theorem centreBumpInterp_torusBlockCenter [NeZero n] [NeZero N] (φ : (ι → ZMod N) → ℝ)
    (z : ι → ZMod N) : centreBumpInterp n N φ (torusBlockCenter n N z) = φ z := by
  rw [centreBumpInterp_apply, torusBlockIndex_torusBlockCenter, centreBump_torusBlockCenter,
    mul_one]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_torusBlockCenter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_torusBlockCenter

/-- The interpolation with the factor of one direction split off. -/
theorem centreBumpInterp_eq_mul_prod_erase [DecidableEq ι] (φ : (ι → ZMod N) → ℝ)
    (w : ι → ZMod (n * N)) (ν : ι) :
    centreBumpInterp n N φ w = φ (torusBlockIndex n N w) *
      (centreBumpFactor n (torusBlockOffset n N w ν) *
        ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N w κ)) := by
  rw [centreBumpInterp_apply, centreBump, mul_prod_erase univ
    (fun κ ↦ centreBumpFactor n (torusBlockOffset n N w κ)) (mem_univ ν)]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_eq_mul_prod_erase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_eq_mul_prod_erase

omit [Fintype ι] in
/-- A step along `ν` does not change the offsets along the other directions. -/
theorem torusBlockOffset_add_single_of_ne [DecidableEq ι] (x : ι → ZMod (n * N)) {ν κ : ι}
    (h : κ ≠ ν) : torusBlockOffset n N (x + Pi.single ν 1) κ = torusBlockOffset n N x κ := by
  simp only [torusBlockOffset, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- info:
'LatticeGauge.Abelian.torusBlockOffset_add_single_of_ne'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusBlockOffset_add_single_of_ne

omit [Fintype ι] in
/-- **One step across a face**, for odd `n`: the offset along the step goes from `⌊n/2⌋` to
`-⌊n/2⌋`. -/
theorem torusBlockOffset_add_single_of_not_lt [NeZero n] [NeZero N] [DecidableEq ι]
    (hno : Odd n) (y : ι → ZMod (n * N)) (ν : ι)
    (hx : ¬torusBlockOffset n N y ν + 1 < n - (n / 2 : ℕ)) :
    torusBlockOffset n N y ν = (n / 2 : ℕ) ∧
      torusBlockOffset n N (y + Pi.single ν 1) ν = -((n / 2 : ℕ) : ℤ) := by
  have hbox := torusBlockOffset_mem_box (L := n) (N := N) y ν
  have ho := Nat.odd_iff.1 hno
  have hx' : torusBlockOffset n N y ν + 1 = n - (n / 2 : ℕ) := by omega
  obtain ⟨-, h2⟩ := torusBlock_add_single_of_eq y ν hx'
  refine ⟨by omega, ?_⟩
  rw [h2]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  omega

/-- info:
'LatticeGauge.Abelian.torusBlockOffset_add_single_of_not_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusBlockOffset_add_single_of_not_lt

/-- **One step from `y`, read in the block of `y`** (odd `n > 1`): the profile vanishes on the
faces and one step beyond, so `E φ (y + e_ν) = φ(⌊y⌋) β(o_ν(y) + 1) ∏_{κ ≠ ν} β(o_κ(y))` also
when the step crosses a face. -/
theorem centreBumpInterp_add_single [NeZero n] [NeZero N] [DecidableEq ι] (hno : Odd n)
    (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) (ν : ι) :
    centreBumpInterp n N φ (y + Pi.single ν 1) =
      φ (torusBlockIndex n N y) * (centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) + 1) *
        ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ)) := by
  have hrest : ∏ κ ∈ univ.erase ν,
      centreBumpFactor n (torusBlockOffset n N (y + Pi.single ν 1) κ) =
        ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ) :=
    prod_congr rfl fun κ hκ ↦ by rw [torusBlockOffset_add_single_of_ne y (ne_of_mem_erase hκ)]
  rw [centreBumpInterp_eq_mul_prod_erase φ (y + Pi.single ν 1) ν, hrest]
  by_cases hx : torusBlockOffset n N y ν + 1 < n - (n / 2 : ℕ)
  · obtain ⟨h1, h2⟩ := torusBlock_add_single_of_lt y ν hx
    rw [h1, h2, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
  · obtain ⟨h1, h2⟩ := torusBlockOffset_add_single_of_not_lt hno y ν hx
    have e1 : ((torusBlockOffset n N y ν : ℤ) : ℝ) + 1 = ((n / 2 : ℕ) : ℝ) + 1 := by
      rw [h1, Int.cast_natCast]
    have e2 : ((torusBlockOffset n N (y + Pi.single ν 1) ν : ℤ) : ℝ) = -((n / 2 : ℕ) : ℝ) := by
      rw [h2, Int.cast_neg, Int.cast_natCast]
    have hh : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e1, e2,
      centreBumpFactor_eq_zero hn (o := -((n / 2 : ℕ) : ℝ)) (by rw [abs_neg, Nat.abs_cast]),
      centreBumpFactor_eq_zero hn (o := ((n / 2 : ℕ) : ℝ) + 1)
        ((by linarith : ((n / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1).trans (le_abs_self _))]
    simp only [zero_mul, mul_zero]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_add_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_add_single

/-- **One step back to `y`, read in the block of `y + e_ν`** (odd `n > 1`):
`E φ (y) = φ(⌊y + e_ν⌋) β(o_ν(y + e_ν) - 1) ∏_{κ ≠ ν} β(o_κ(y + e_ν))`. -/
theorem centreBumpInterp_eq_of_add_single [NeZero n] [NeZero N] [DecidableEq ι] (hno : Odd n)
    (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) (ν : ι) :
    centreBumpInterp n N φ y =
      φ (torusBlockIndex n N (y + Pi.single ν 1)) *
        (centreBumpFactor n ((torusBlockOffset n N (y + Pi.single ν 1) ν : ℝ) - 1) *
          ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N (y + Pi.single ν 1) κ)) := by
  have hrest : ∏ κ ∈ univ.erase ν,
      centreBumpFactor n (torusBlockOffset n N (y + Pi.single ν 1) κ) =
        ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ) :=
    prod_congr rfl fun κ hκ ↦ by rw [torusBlockOffset_add_single_of_ne y (ne_of_mem_erase hκ)]
  rw [hrest, centreBumpInterp_eq_mul_prod_erase φ y ν]
  by_cases hx : torusBlockOffset n N y ν + 1 < n - (n / 2 : ℕ)
  · obtain ⟨h1, h2⟩ := torusBlock_add_single_of_lt y ν hx
    rw [h1, h2, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  · obtain ⟨h1, h2⟩ := torusBlockOffset_add_single_of_not_lt hno y ν hx
    have e1 : ((torusBlockOffset n N y ν : ℤ) : ℝ) = ((n / 2 : ℕ) : ℝ) := by
      rw [h1, Int.cast_natCast]
    have e2 : ((torusBlockOffset n N (y + Pi.single ν 1) ν : ℤ) : ℝ) - 1 =
        -((n / 2 : ℕ) : ℝ) - 1 := by
      rw [h2, Int.cast_neg, Int.cast_natCast]
    have hh : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e1, e2, centreBumpFactor_eq_zero hn (o := ((n / 2 : ℕ) : ℝ)) (by rw [Nat.abs_cast]),
      centreBumpFactor_eq_zero hn (o := -((n / 2 : ℕ) : ℝ) - 1)
        ((by linarith : ((n / 2 : ℕ) : ℝ) ≤ -(-((n / 2 : ℕ) : ℝ) - 1)).trans (neg_le_abs _))]
    simp only [zero_mul, mul_zero]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_eq_of_add_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_eq_of_add_single

/-- **Two steps in two directions from `y`, read in the block of `y`** (odd `n > 1`, `μ ≠ ν`):
`E φ (y + e_μ + e_ν) = φ(⌊y⌋) β(o_μ(y) + 1) β(o_ν(y) + 1) ∏_{κ ≠ μ, ν} β(o_κ(y))`. -/
theorem centreBumpInterp_add_single_add_single [NeZero n] [NeZero N] [DecidableEq ι]
    (hno : Odd n) (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) {μ ν : ι}
    (hμν : μ ≠ ν) :
    centreBumpInterp n N φ (y + Pi.single μ 1 + Pi.single ν 1) =
      φ (torusBlockIndex n N y) * (centreBumpFactor n ((torusBlockOffset n N y μ : ℝ) + 1) *
        (centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) + 1) *
          ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ))) := by
  have hsplit : ∏ κ ∈ univ.erase ν,
      centreBumpFactor n (torusBlockOffset n N (y + Pi.single μ 1) κ) =
        centreBumpFactor n (torusBlockOffset n N (y + Pi.single μ 1) μ) *
          ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ) := by
    refine (mul_prod_erase (univ.erase ν)
      (fun κ ↦ centreBumpFactor n (torusBlockOffset n N (y + Pi.single μ 1) κ))
      (mem_erase.2 ⟨hμν, mem_univ μ⟩)).symm.trans ?_
    rw [erase_right_comm (s := (univ : Finset ι)) (a := ν) (b := μ)]
    congr 1
    refine prod_congr rfl fun κ hκ ↦ ?_
    show centreBumpFactor n (torusBlockOffset n N (y + Pi.single μ 1) κ) = _
    rw [torusBlockOffset_add_single_of_ne y (ne_of_mem_erase (mem_of_mem_erase hκ))]
  rw [centreBumpInterp_add_single hno hn φ (y + Pi.single μ 1) ν,
    torusBlockOffset_add_single_of_ne y (Ne.symm hμν), hsplit]
  by_cases hx : torusBlockOffset n N y μ + 1 < n - (n / 2 : ℕ)
  · obtain ⟨h1, h2⟩ := torusBlock_add_single_of_lt y μ hx
    rw [h1, h2, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
    ring
  · obtain ⟨h1, h2⟩ := torusBlockOffset_add_single_of_not_lt hno y μ hx
    have e1 : ((torusBlockOffset n N y μ : ℤ) : ℝ) + 1 = ((n / 2 : ℕ) : ℝ) + 1 := by
      rw [h1, Int.cast_natCast]
    have e2 : ((torusBlockOffset n N (y + Pi.single μ 1) μ : ℤ) : ℝ) = -((n / 2 : ℕ) : ℝ) := by
      rw [h2, Int.cast_neg, Int.cast_natCast]
    have hh : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [e1, e2,
      centreBumpFactor_eq_zero hn (o := -((n / 2 : ℕ) : ℝ)) (by rw [abs_neg, Nat.abs_cast]),
      centreBumpFactor_eq_zero hn (o := ((n / 2 : ℕ) : ℝ) + 1)
        ((by linarith : ((n / 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1).trans (le_abs_self _))]
    simp only [zero_mul, mul_zero]

/-- info:
'LatticeGauge.Abelian.centreBumpInterp_add_single_add_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_add_single_add_single

/-- **First differences** (odd `n > 1`): `|E φ (y + e_ν) - E φ (y)| ≤ 9 / (4 h) · |φ(⌊y⌋)|`,
`h = ⌊n/2⌋`; only the block of `y` enters. -/
theorem abs_centreBumpInterp_add_single_sub_le [NeZero n] [NeZero N] [DecidableEq ι]
    (hno : Odd n) (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) (ν : ι) :
    |centreBumpInterp n N φ (y + Pi.single ν 1) - centreBumpInterp n N φ y| ≤
      9 / (4 * ((n / 2 : ℕ) : ℝ)) * |φ (torusBlockIndex n N y)| := by
  rw [centreBumpInterp_add_single hno hn φ y ν, centreBumpInterp_eq_mul_prod_erase φ y ν]
  set P := ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ)
  have hP0 : 0 ≤ P := prod_nonneg fun κ _ ↦ centreBumpFactor_nonneg n _
  have hP1 : P ≤ 1 :=
    prod_le_one₀ (fun κ _ ↦ centreBumpFactor_nonneg n _) fun κ _ ↦ centreBumpFactor_le_one n _
  have key := abs_centreBumpFactor_add_one_sub_le hn (torusBlockOffset n N y ν : ℝ)
  set a := centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) + 1)
  set b := centreBumpFactor n (torusBlockOffset n N y ν : ℝ)
  set p := φ (torusBlockIndex n N y)
  rw [show p * (a * P) - p * (b * P) = p * P * (a - b) by ring, abs_mul, abs_mul,
    abs_of_nonneg hP0]
  calc |p| * P * |a - b| ≤ |p| * 1 * (9 / (4 * ((n / 2 : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)) key (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- info:
'LatticeGauge.Abelian.abs_centreBumpInterp_add_single_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpInterp_add_single_sub_le

/-- **Pure second differences are of order `h⁻²`** (odd `n > 1`):
`|E φ (y + e_ν) - E φ (y) - (E φ (y) - E φ (y - e_ν))| ≤ 27 / (2 h²) · |φ(⌊y⌋)|`. -/
theorem abs_centreBumpInterp_second_sub_le [NeZero n] [NeZero N] [DecidableEq ι]
    (hno : Odd n) (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) (ν : ι) :
    |centreBumpInterp n N φ (y + Pi.single ν 1) - centreBumpInterp n N φ y -
        (centreBumpInterp n N φ y - centreBumpInterp n N φ (y - Pi.single ν 1))| ≤
      27 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2) * |φ (torusBlockIndex n N y)| := by
  have hB := centreBumpInterp_eq_of_add_single hno hn φ (y - Pi.single ν 1) ν
  rw [sub_add_cancel] at hB
  rw [centreBumpInterp_add_single hno hn φ y ν, hB, centreBumpInterp_eq_mul_prod_erase φ y ν]
  set P := ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ)
  have hP0 : 0 ≤ P := prod_nonneg fun κ _ ↦ centreBumpFactor_nonneg n _
  have hP1 : P ≤ 1 :=
    prod_le_one₀ (fun κ _ ↦ centreBumpFactor_nonneg n _) fun κ _ ↦ centreBumpFactor_le_one n _
  have key := abs_centreBumpFactor_second_le hn (torusBlockOffset n N y ν : ℝ)
  set a := centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) + 1)
  set b := centreBumpFactor n (torusBlockOffset n N y ν : ℝ)
  set c := centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) - 1)
  set p := φ (torusBlockIndex n N y)
  rw [show p * (a * P) - p * (b * P) - (p * (b * P) - p * (c * P)) = p * P * (a - b - (b - c)) by
    ring, abs_mul, abs_mul, abs_of_nonneg hP0]
  calc |p| * P * |a - b - (b - c)| ≤ |p| * 1 * (27 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)) key (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- info:
'LatticeGauge.Abelian.abs_centreBumpInterp_second_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpInterp_second_sub_le

/-- **Mixed second differences are of order `h⁻²`** (odd `n > 1`, `μ ≠ ν`):
`|E φ (y + e_μ + e_ν) - E φ (y + e_μ) - (E φ (y + e_ν) - E φ (y))| ≤ (9 / (4 h))² · |φ(⌊y⌋)|`. -/
theorem abs_centreBumpInterp_mixed_sub_le [NeZero n] [NeZero N] [DecidableEq ι]
    (hno : Odd n) (hn : 1 < n) (φ : (ι → ZMod N) → ℝ) (y : ι → ZMod (n * N)) {μ ν : ι}
    (hμν : μ ≠ ν) :
    |centreBumpInterp n N φ (y + Pi.single μ 1 + Pi.single ν 1) -
        centreBumpInterp n N φ (y + Pi.single μ 1) -
        (centreBumpInterp n N φ (y + Pi.single ν 1) - centreBumpInterp n N φ y)| ≤
      (9 / (4 * ((n / 2 : ℕ) : ℝ))) ^ 2 * |φ (torusBlockIndex n N y)| := by
  have hμ : ∏ κ ∈ univ.erase μ, centreBumpFactor n (torusBlockOffset n N y κ) =
      centreBumpFactor n (torusBlockOffset n N y ν) *
        ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ) :=
    (mul_prod_erase (univ.erase μ) (fun κ ↦ centreBumpFactor n (torusBlockOffset n N y κ))
      (mem_erase.2 ⟨Ne.symm hμν, mem_univ ν⟩)).symm
  have hν : ∏ κ ∈ univ.erase ν, centreBumpFactor n (torusBlockOffset n N y κ) =
      centreBumpFactor n (torusBlockOffset n N y μ) *
        ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ) := by
    rw [← erase_right_comm (s := (univ : Finset ι)) (a := ν) (b := μ)]
    exact (mul_prod_erase (univ.erase ν) (fun κ ↦ centreBumpFactor n (torusBlockOffset n N y κ))
      (mem_erase.2 ⟨hμν, mem_univ μ⟩)).symm
  rw [centreBumpInterp_add_single_add_single hno hn φ y hμν,
    centreBumpInterp_add_single hno hn φ y μ, centreBumpInterp_add_single hno hn φ y ν,
    centreBumpInterp_eq_mul_prod_erase φ y μ, hμ, hν]
  have hT0 : 0 ≤ ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ) :=
    prod_nonneg fun κ _ ↦ centreBumpFactor_nonneg n _
  have hT1 : ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ) ≤ 1 :=
    prod_le_one₀ (fun κ _ ↦ centreBumpFactor_nonneg n _) fun κ _ ↦ centreBumpFactor_le_one n _
  have k1 := abs_centreBumpFactor_add_one_sub_le hn (torusBlockOffset n N y μ : ℝ)
  have k2 := abs_centreBumpFactor_add_one_sub_le hn (torusBlockOffset n N y ν : ℝ)
  set T := ∏ κ ∈ (univ.erase μ).erase ν, centreBumpFactor n (torusBlockOffset n N y κ)
  set a₁ := centreBumpFactor n ((torusBlockOffset n N y μ : ℝ) + 1)
  set b₁ := centreBumpFactor n ((torusBlockOffset n N y ν : ℝ) + 1)
  set a₀ := centreBumpFactor n (torusBlockOffset n N y μ : ℝ)
  set b₀ := centreBumpFactor n (torusBlockOffset n N y ν : ℝ)
  set p := φ (torusBlockIndex n N y)
  rw [show p * (a₁ * (b₁ * T)) - p * (a₁ * (b₀ * T)) - (p * (b₁ * (a₀ * T)) -
      p * (a₀ * (b₀ * T))) = p * T * ((a₁ - a₀) * (b₁ - b₀)) by ring, abs_mul, abs_mul,
    abs_mul, abs_of_nonneg hT0]
  calc |p| * T * (|a₁ - a₀| * |b₁ - b₀|) ≤
        |p| * 1 * (9 / (4 * ((n / 2 : ℕ) : ℝ)) * (9 / (4 * ((n / 2 : ℕ) : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT1 (abs_nonneg _))
          (mul_le_mul k1 k2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- info:
'LatticeGauge.Abelian.abs_centreBumpInterp_mixed_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpInterp_mixed_sub_le

end Interp

/-! ### What the `C¹` profile gains over the tent -/

section Gain

variable {ι : Type*} [Fintype ι] {n N : ℕ} [NeZero n] [NeZero N]

/-- **The tent loses a factor `ℓ`**: at every block centre the pure second difference of the tent
interpolation `centreInterp` is exactly `-(2 / (h + 1)) φ(z)`, `h = ⌊n/2⌋`, `n ≥ 3`. -/
theorem centreInterp_second_sub_torusBlockCenter [DecidableEq ι] (hn : 3 ≤ n)
    (φ : (ι → ZMod N) → ℝ) (z : ι → ZMod N) (ν : ι) :
    centreInterp n N φ (torusBlockCenter n N z + Pi.single ν 1) -
        centreInterp n N φ (torusBlockCenter n N z) -
        (centreInterp n N φ (torusBlockCenter n N z) -
          centreInterp n N φ (torusBlockCenter n N z - Pi.single ν 1)) =
      -(2 / ((n / 2 : ℕ) + 1 : ℝ)) * φ z := by
  have hside (s : ℤ) (hs : s = 1 ∨ s = -1) :
      centreInterp n N φ (torusBlockCenter n N z +
          fun κ ↦ ((Pi.single ν s : ι → ℤ) κ : ZMod (n * N))) =
        φ z * (1 - 1 / ((n / 2 : ℕ) + 1 : ℝ)) := by
    obtain ⟨h1, h2⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := n) (N := N) z
      (m := Pi.single ν s) fun κ ↦ by
        by_cases hκ : κ = ν
        · subst hκ
          rw [Pi.single_eq_same]
          omega
        · rw [Pi.single_eq_of_ne hκ]
          omega
    change φ (torusBlockIndex n N _) * centreTent n N _ = _
    rw [h1, centreTent, h2]
    congr 1
    refine (Fintype.prod_eq_single ν fun κ hκ ↦ ?_).trans ?_
    · simp [Pi.single_eq_of_ne hκ]
    · rcases hs with rfl | rfl <;> simp
  have hp : torusBlockCenter n N z + Pi.single ν 1 = torusBlockCenter n N z +
      fun κ ↦ ((Pi.single ν (1 : ℤ) : ι → ℤ) κ : ZMod (n * N)) := by
    congr 1
    funext κ
    by_cases hκ : κ = ν
    · subst hκ
      simp
    · simp [Pi.single_eq_of_ne hκ]
  have hm : torusBlockCenter n N z - Pi.single ν 1 = torusBlockCenter n N z +
      fun κ ↦ ((Pi.single ν (-1 : ℤ) : ι → ℤ) κ : ZMod (n * N)) := by
    rw [sub_eq_add_neg]
    congr 1
    funext κ
    by_cases hκ : κ = ν
    · subst hκ
      simp
    · simp [Pi.single_eq_of_ne hκ]
  rw [hp, hm, hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl), centreInterp_torusBlockCenter]
  ring

/-- info:
'LatticeGauge.Abelian.centreInterp_second_sub_torusBlockCenter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreInterp_second_sub_torusBlockCenter

/-- **What the `C¹` profile gains, at the centres** (odd `n ≥ 3`): at every block centre the pure
second difference of `centreBumpInterp` is at most `27 / (2 h)` times the modulus of that of the
tent, `h = ⌊n/2⌋`. At the centre the bump is flat, so this comparison has slack; the comparison at
every site of the block is `abs_centreBumpInterp_second_sub_le_of_torusBlockIndex_eq`. The factor
`2 h / 27` exceeds `1` only for `h ≥ 14`. -/
theorem abs_centreBumpInterp_second_sub_torusBlockCenter_le [DecidableEq ι] (hno : Odd n)
    (hn : 3 ≤ n) (φ : (ι → ZMod N) → ℝ) (z : ι → ZMod N) (ν : ι) :
    |centreBumpInterp n N φ (torusBlockCenter n N z + Pi.single ν 1) -
        centreBumpInterp n N φ (torusBlockCenter n N z) -
        (centreBumpInterp n N φ (torusBlockCenter n N z) -
          centreBumpInterp n N φ (torusBlockCenter n N z - Pi.single ν 1))| ≤
      27 / (2 * ((n / 2 : ℕ) : ℝ)) *
        |centreInterp n N φ (torusBlockCenter n N z + Pi.single ν 1) -
          centreInterp n N φ (torusBlockCenter n N z) -
          (centreInterp n N φ (torusBlockCenter n N z) -
            centreInterp n N φ (torusBlockCenter n N z - Pi.single ν 1))| := by
  have hh : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by omega
    exact_mod_cast this
  have h := abs_centreBumpInterp_second_sub_le hno (by omega) φ (torusBlockCenter n N z) ν
  rw [torusBlockIndex_torusBlockCenter] at h
  rw [centreInterp_second_sub_torusBlockCenter hn, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / ((n / 2 : ℕ) + 1 : ℝ))]
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  set h' : ℝ := ((n / 2 : ℕ) : ℝ)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- info:
'LatticeGauge.Abelian.abs_centreBumpInterp_second_sub_torusBlockCenter_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpInterp_second_sub_torusBlockCenter_le

/-- **What the `C¹` profile gains, at every site of the block** (odd `n ≥ 3`): for every `y` in the
block `z`, the pure second difference of `centreBumpInterp` at `y` is at most `27 / (2 h)` times
the modulus of the tent's at the centre of `z`, `h = ⌊n/2⌋` (a factor `2 h / 27`, `> 1` for
`h ≥ 14`). -/
theorem abs_centreBumpInterp_second_sub_le_of_torusBlockIndex_eq [DecidableEq ι] (hno : Odd n)
    (hn : 3 ≤ n) (φ : (ι → ZMod N) → ℝ) {y : ι → ZMod (n * N)} {z : ι → ZMod N}
    (hy : torusBlockIndex n N y = z) (ν : ι) :
    |centreBumpInterp n N φ (y + Pi.single ν 1) - centreBumpInterp n N φ y -
        (centreBumpInterp n N φ y - centreBumpInterp n N φ (y - Pi.single ν 1))| ≤
      27 / (2 * ((n / 2 : ℕ) : ℝ)) *
        |centreInterp n N φ (torusBlockCenter n N z + Pi.single ν 1) -
          centreInterp n N φ (torusBlockCenter n N z) -
          (centreInterp n N φ (torusBlockCenter n N z) -
            centreInterp n N φ (torusBlockCenter n N z - Pi.single ν 1))| := by
  have hh : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by omega
    exact_mod_cast this
  have h := abs_centreBumpInterp_second_sub_le hno (by omega) φ y ν
  rw [hy] at h
  rw [centreInterp_second_sub_torusBlockCenter hn, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / ((n / 2 : ℕ) + 1 : ℝ))]
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  set h' : ℝ := ((n / 2 : ℕ) : ℝ)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- info:
'LatticeGauge.Abelian.abs_centreBumpInterp_second_sub_le_of_torusBlockIndex_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_centreBumpInterp_second_sub_le_of_torusBlockIndex_eq

end Gain

end LatticeGauge.Abelian
