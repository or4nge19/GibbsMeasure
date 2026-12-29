/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Path
public import GibbsMeasure.Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Blocks of a lattice and the axial contours inside them

**Blocks.** The blocks of side `L` of `ℤ^ι` are the cubes `L z + {0, …, L - 1}^ι`, `z ∈ ℤ^ι`; the
block containing `x` is `⌊x / L⌋` coordinatewise (`blockIndex`), the coarse-graining map
`ℤ^ι → ℤ^ι`. The centre of the block `z` is `L z + ⌊L / 2⌋` (`blockCenter`), and the position of
`x` relative to the centre of its block is `blockOffset L x = (x mod L) - ⌊L / 2⌋`. Every site is
the centre of its block plus its offset (`blockCenter_blockIndex_add_blockOffset`); a centre lies
in its own block (`blockIndex_blockCenter`) with offset `0` (`blockOffset_blockCenter`). For odd
`L`, the blocking factor of a renormalization group, the centre is the site at the centre of the
cube, and every offset coordinate has absolute value at most `(L - 1) / 2`
(`abs_blockOffset_le`). Nested indices and odd-sided centres compose by multiplying sides;
the accumulated centre displacement in one coordinate is at most `(L^k - 1) / 2`
(`two_mul_sum_abs_blockCenter_sub_le`). On the torus `(ℤ/LN)^ι` the same formulas in the coordinates
`0 ≤ x < LN` give the coarse-graining `(ℤ/LN)^ι → (ℤ/N)^ι` (`torusBlockIndex`), with the same
properties (`torusBlockCenter_torusBlockIndex_add_torusBlockOffset`,
`torusBlockIndex_torusBlockCenter`, `torusBlockOffset_torusBlockCenter`,
`abs_torusBlockOffset_le`). With the fine lattice of spacing `δ` and the coordinates shifted by
`(L - 1) / 2`, these are the blocks `B(y) = {y + δ ∑ nᵥ eᵥ : |nᵥ| ≤ (L - 1)/2}` around the sites
`y` of the coarse lattice.

**Distance compression.** Blocking divides distances by `L` up to `L - 1`: along each direction
`L |⌊x/L⌋ - ⌊y/L⌋| ≤ |x - y| + L - 1` and `|x - y| ≤ L |⌊x/L⌋ - ⌊y/L⌋| + L - 1`
(`mul_abs_blockIndex_sub_le`, `abs_sub_le_mul_abs_blockIndex_sub`, both from
`x = L ⌊x/L⌋ + (x mod L)`). Summing over the directions gives the graph distance of `ℤ^ι`
(`mul_sum_abs_blockIndex_sub_le`, `sum_abs_sub_le_mul_sum_abs_blockIndex_sub`), and its divided
form `⌊d(x, y) / L⌋ ≤ d(⌊x/L⌋, ⌊y/L⌋) + d` (`sum_natAbs_sub_div_le`, `d` the dimension); the sup
norm versions are `mul_norm_blockIndex_sub_le`, `norm_sub_le_mul_norm_blockIndex_sub`. On the torus
the same two bounds hold in the periodic distance `|(a - b).valMinAbs|` of `ZMod (L * N)` and
`ZMod N` (`mul_natAbs_valMinAbs_torusBlockIndex_sub_le`,
`natAbs_valMinAbs_sub_le_mul_torusBlockIndex`): either the shorter arc between `x` and `y` does not
wrap, or it does, and then the complementary arcs are compared.

**Axial contours.** For an ordering `o` of the directions and an offset `n : ι → ℤ`, the axial
word runs, for each direction `μ` of `o` in turn, `|n μ|` steps along `e μ` if `n μ ≥ 0` and
against it otherwise (`axialWord`); on a commutative lattice it ends at `y + ∑ n μ • e μ`
(`pathEnd_axialWord_of_nodup`) and has length `∑ |n μ|` (`length_axialWord`). The axial words of
all orderings form the contour family `contourFamily n` (`mem_contourFamily`): the lattice paths
from `y` to `y + ∑ n μ e μ` made of one straight segment along each coordinate axis, taken in some
order.

**Axial gauge on blocks.** Every gauge field on `ℤ^ι` or on a torus is gauge equivalent, by a
transformation equal to `1` at the block centres, to one whose transport along the axial contour
from the centre of each block to each of its sites is `1` (`exists_blockAxialGauge`,
`exists_torusBlockAxialGauge`): the frames are the cumulative transports along the contours
(`exists_gaugeTransform_pathHolonomy_eq_one`). No condition on the topology of the torus enters,
because a block contains no non-contractible loop.

## References

* T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, Comm. Math.
  Phys. 109 (1987), §0: the blocks (0.3) and the contour families `𝐆(y, x)`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

variable {ι G : Type*} [Group G]

/-! ### Blocks of `ℤ^ι` -/

section Int

/-- The block of side `L` containing the site `x` of `ℤ^ι`: `⌊x / L⌋` coordinatewise. This is the
coarse-graining map `ℤ^ι → ℤ^ι`. -/
def blockIndex (L : ℕ) (x : ι → ℤ) : ι → ℤ :=
  fun μ ↦ x μ / L

/-- The centre `L z + ⌊L / 2⌋` of the block `z` of side `L`. -/
def blockCenter (L : ℕ) (z : ι → ℤ) : ι → ℤ :=
  fun μ ↦ L * z μ + (L / 2 : ℕ)

/-- The position `(x mod L) - ⌊L / 2⌋` of the site `x` relative to the centre of its block. -/
def blockOffset (L : ℕ) (x : ι → ℤ) : ι → ℤ :=
  fun μ ↦ x μ % L - (L / 2 : ℕ)

/-- Every site is the centre of its block plus its offset. -/
theorem blockCenter_blockIndex_add_blockOffset (L : ℕ) (x : ι → ℤ) :
    blockCenter L (blockIndex L x) + blockOffset L x = x := by
  ext μ
  simp only [blockCenter, blockIndex, blockOffset, Pi.add_apply]
  have := Int.mul_ediv_add_emod (x μ) L
  omega

/-- The centre of a block lies in that block. -/
theorem blockIndex_blockCenter {L : ℕ} (hL : 0 < L) (z : ι → ℤ) :
    blockIndex L (blockCenter L z) = z := by
  ext μ
  simp only [blockCenter, blockIndex]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hL'.ne', Int.ediv_eq_zero_of_lt (by positivity)
    (by have : L / 2 < L := Nat.div_lt_self hL one_lt_two; exact_mod_cast this), zero_add]

/-- The centre of a block has offset `0`. -/
theorem blockOffset_blockCenter {L : ℕ} (hL : 0 < L) (z : ι → ℤ) :
    blockOffset L (blockCenter L z) = 0 := by
  ext μ
  simp only [blockCenter, blockOffset, Pi.zero_apply]
  have hlt : ((L / 2 : ℕ) : ℤ) < L := by exact_mod_cast Nat.div_lt_self hL one_lt_two
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hlt, sub_self]

/-- The offsets of the sites of a block of odd side `L` range over `{-(L-1)/2, …, (L-1)/2}`. -/
theorem abs_blockOffset_le {L : ℕ} (hL : Odd L) (x : ι → ℤ) (μ : ι) :
    |blockOffset L x μ| ≤ (L / 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := hL
  have hpos : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by positivity
  have h₀ := Int.emod_nonneg (x μ) hpos.ne'
  have h₁ := Int.emod_lt_of_pos (x μ) hpos
  simp only [blockOffset, abs_le]
  generalize x μ % ((2 * k + 1 : ℕ) : ℤ) = m at h₀ h₁ ⊢
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h2]
  push_cast at h₁ ⊢
  constructor <;> omega

/-- Successive block indices compose by multiplying the block sides. -/
theorem blockIndex_mul (a b : ℕ) (x : ι → ℤ) :
    blockIndex (a * b) x = blockIndex b (blockIndex a x) := by
  funext μ
  simp only [blockIndex, Nat.cast_mul]
  exact (Int.ediv_ediv_of_nonneg (by positivity)).symm

/-- For odd sides, the centre of a composite block is the centre of its central subblock. -/
theorem blockCenter_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) (z : ι → ℤ) :
    blockCenter (a * b) z = blockCenter a (blockCenter b z) := by
  have ha' : (2 : ℤ) * (a / 2 : ℕ) + 1 = a := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd ha
  have hb' : (2 : ℤ) * (b / 2 : ℕ) + 1 = b := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hb
  have hab : (2 : ℤ) * (a * b / 2 : ℕ) + 1 = (a : ℤ) * b := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd (ha.mul hb)
  funext μ
  simp only [blockCenter, Nat.cast_mul]
  nlinarith

/-- The displacement between nested block centres is the finer side times the coarse offset. -/
theorem blockCenter_blockIndex_sub_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) (x : ι → ℤ) :
    blockCenter a (blockIndex a x) - blockCenter (a * b) (blockIndex (a * b) x) =
      (a : ℤ) • blockOffset b (blockIndex a x) := by
  rw [blockIndex_mul, blockCenter_mul ha hb]
  have h := blockCenter_blockIndex_add_blockOffset b (blockIndex a x)
  funext μ
  have hμ := congrFun h μ
  simp only [Pi.add_apply] at hμ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, blockCenter]
  rw [← hμ]
  simp only [blockCenter]
  ring

/-- The total variation of nested block centres in one coordinate is at most half the final
side minus one. This is the accumulated length, so it also controls nonconstant connections. -/
theorem two_mul_sum_abs_blockCenter_sub_le {L : ℕ} (hL : Odd L) (k : ℕ)
    (x : ι → ℤ) (μ : ι) :
    2 * ∑ j ∈ range k, |blockCenter (L ^ j) (blockIndex (L ^ j) x) μ -
        blockCenter (L ^ (j + 1)) (blockIndex (L ^ (j + 1)) x) μ| ≤ (L : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq := congrFun (blockCenter_blockIndex_sub_mul (hL.pow (n := k)) hL x) μ
    rw [← pow_succ] at heq
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_pow] at heq
    have hoff := abs_blockOffset_le hL (blockIndex (L ^ k) x) μ
    have hhalf : (2 : ℤ) * (L / 2 : ℕ) + 1 = L := by
      exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hL
    rw [sum_range_succ, heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L : ℤ) ^ k)]
    have hm := mul_le_mul_of_nonneg_left hoff (by positivity : 0 ≤ (L : ℤ) ^ k)
    have hhalf' := congrArg (fun z : ℤ ↦ (L : ℤ) ^ k * z) hhalf
    rw [pow_succ]
    nlinarith

/-- **Distance compression by blocking**, along one direction: the blocks of side `L` of two sites
are at most `(|x μ - y μ| + L - 1) / L` apart, `|⌊x/L⌋ - ⌊y/L⌋| ≤ |x - y| / L + (L - 1) / L`. -/
theorem mul_abs_blockIndex_sub_le {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) (μ : ι) :
    (L : ℤ) * |blockIndex L x μ - blockIndex L y μ| ≤ |x μ - y μ| + (L - 1) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h₁ := Int.mul_ediv_add_emod (x μ) L
  have h₂ := Int.mul_ediv_add_emod (y μ) L
  have h₃ := Int.emod_nonneg (x μ) hL'.ne'
  have h₄ := Int.emod_lt_of_pos (x μ) hL'
  have h₅ := Int.emod_nonneg (y μ) hL'.ne'
  have h₆ := Int.emod_lt_of_pos (y μ) hL'
  simp only [blockIndex]
  rw [← abs_of_pos hL', ← abs_mul, abs_of_pos hL', mul_sub]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self (x μ - y μ), neg_abs_le (x μ - y μ)]

/-- **Distance expansion bound**: sites whose blocks of side `L` are `k` apart along `μ` are at
most `L k + L - 1` apart. -/
theorem abs_sub_le_mul_abs_blockIndex_sub {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) (μ : ι) :
    |x μ - y μ| ≤ (L : ℤ) * |blockIndex L x μ - blockIndex L y μ| + (L - 1) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h₁ := Int.mul_ediv_add_emod (x μ) L
  have h₂ := Int.mul_ediv_add_emod (y μ) L
  have h₃ := Int.emod_nonneg (x μ) hL'.ne'
  have h₄ := Int.emod_lt_of_pos (x μ) hL'
  have h₅ := Int.emod_nonneg (y μ) hL'.ne'
  have h₆ := Int.emod_lt_of_pos (y μ) hL'
  simp only [blockIndex]
  rw [← abs_of_pos hL', ← abs_mul, abs_of_pos hL', mul_sub]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [le_abs_self ((L : ℤ) * (x μ / L) - L * (y μ / L)),
      neg_abs_le ((L : ℤ) * (x μ / L) - L * (y μ / L))]

section Fintype

variable [Fintype ι]

/-- **Distance compression by blocking in the graph distance** `∑ μ, |x μ - y μ|` of `ℤ^ι`. -/
theorem mul_sum_abs_blockIndex_sub_le {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) :
    (L : ℤ) * ∑ μ, |blockIndex L x μ - blockIndex L y μ| ≤
      ∑ μ, |x μ - y μ| + Fintype.card ι * (L - 1) := by
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ ↦ mul_abs_blockIndex_sub_le hL x y μ

/-- **Distance expansion bound in the graph distance** of `ℤ^ι`. -/
theorem sum_abs_sub_le_mul_sum_abs_blockIndex_sub {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) :
    ∑ μ, |x μ - y μ| ≤
      (L : ℤ) * ∑ μ, |blockIndex L x μ - blockIndex L y μ| + Fintype.card ι * (L - 1) := by
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ ↦ abs_sub_le_mul_abs_blockIndex_sub hL x y μ

/-- **Divided form of the graph-distance bound**: the graph distance of two sites divided by `L`
is at most the graph distance of their blocks plus the dimension. -/
theorem sum_natAbs_sub_div_le {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) :
    (∑ μ, (x μ - y μ).natAbs) / L ≤
      ∑ μ, (blockIndex L x μ - blockIndex L y μ).natAbs + Fintype.card ι := by
  refine Nat.div_le_of_le_mul ?_
  have h := sum_abs_sub_le_mul_sum_abs_blockIndex_sub hL x y
  have hc : (0 : ℤ) ≤ Fintype.card ι := Nat.cast_nonneg _
  zify
  try simp only [Int.natCast_natAbs]
  linarith

/-- **Distance compression by blocking in the sup norm** of `ℤ^ι`. -/
theorem mul_norm_blockIndex_sub_le {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) :
    (L : ℝ) * ‖blockIndex L x - blockIndex L y‖ ≤ ‖x - y‖ + (L - 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine (le_div_iff₀' hL').1 ((pi_norm_le_iff_of_nonneg
    (div_nonneg (by linarith [norm_nonneg (x - y)]) hL'.le)).2 fun μ ↦ ?_)
  refine (le_div_iff₀' hL').2 ?_
  have h : ((L : ℤ) * |blockIndex L x μ - blockIndex L y μ| : ℝ) ≤
      ((|x μ - y μ| + (L - 1) : ℤ) : ℝ) := by
    exact_mod_cast mul_abs_blockIndex_sub_le hL x y μ
  have h' := norm_le_pi_norm (x - y) μ
  simp only [Pi.sub_apply, Int.norm_eq_abs] at h' ⊢
  push_cast at h h' ⊢
  linarith

/-- **Distance expansion bound in the sup norm** of `ℤ^ι`. -/
theorem norm_sub_le_mul_norm_blockIndex_sub {L : ℕ} (hL : 0 < L) (x y : ι → ℤ) :
    ‖x - y‖ ≤ (L : ℝ) * ‖blockIndex L x - blockIndex L y‖ + (L - 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine (pi_norm_le_iff_of_nonneg (by
    nlinarith [norm_nonneg (blockIndex L x - blockIndex L y)])).2 fun μ ↦ ?_
  have h : ((|x μ - y μ| : ℤ) : ℝ) ≤
      (((L : ℤ) * |blockIndex L x μ - blockIndex L y μ| + (L - 1) : ℤ) : ℝ) := by
    exact_mod_cast abs_sub_le_mul_abs_blockIndex_sub hL x y μ
  have h' := norm_le_pi_norm (blockIndex L x - blockIndex L y) μ
  simp only [Pi.sub_apply, Int.norm_eq_abs] at h' ⊢
  push_cast at h h' ⊢
  nlinarith

end Fintype

end Int

/-! ### The tower of tori -/

section TowerSize

/-- **The tower of tori** `n₀ = N`, `n_{k+1} = L n_k`: the torus `(ℤ/n_{k+1})^ι` is blocked to
`(ℤ/n_k)^ι` by blocks of side `L`, so that `(ℤ/n_k)^ι` lies `k` blockings above `(ℤ/N)^ι`. -/
def towerSize (L N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => L * towerSize L N k

@[simp]
theorem towerSize_zero (L N : ℕ) : towerSize L N 0 = N :=
  rfl

theorem towerSize_succ (L N k : ℕ) : towerSize L N (k + 1) = L * towerSize L N k :=
  rfl

/-- `L^{k+1} N = L^k (L N)`: the tower above `(ℤ/LN)^ι` is the tower above `(ℤ/N)^ι` shifted. -/
theorem towerSize_succ' {L N : ℕ} (k : ℕ) : towerSize L N (k + 1) = towerSize L (L * N) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (L * ·) ih

theorem towerSize_eq {L N : ℕ} (k : ℕ) : towerSize L N k = L ^ k * N := by
  induction k with
  | zero => simp
  | succ k ih => rw [towerSize_succ, ih, pow_succ]; ring

/-- `towerSize L N k = towerSize (L^k) N 1`. -/
theorem towerSize_eq_towerSize_pow {L N : ℕ} (k : ℕ) : towerSize L N k = towerSize (L ^ k) N 1 :=
  towerSize_eq k

theorem towerSize_pos {L N : ℕ} [NeZero L] [NeZero N] (k : ℕ) : 0 < towerSize L N k := by
  rw [towerSize_eq]
  exact Nat.mul_pos (pow_pos (NeZero.pos L) k) (NeZero.pos N)

instance (L N : ℕ) [NeZero L] [NeZero N] (k : ℕ) : NeZero (towerSize L N k) :=
  ⟨(towerSize_pos k).ne'⟩

end TowerSize

/-! ### Blocks of the torus `(ℤ/LN)^ι` -/

section Torus

variable {L N : ℕ}

/-- The block of side `L` containing the site `x` of the torus `(ℤ/LN)^ι`, a site of `(ℤ/N)^ι`:
`⌊x / L⌋` in the coordinates `0 ≤ x < LN`. This is the coarse-graining map of the torus. -/
def torusBlockIndex (L N : ℕ) (x : ι → ZMod (L * N)) : ι → ZMod N :=
  fun μ ↦ ((x μ).val / L : ℕ)

/-- The centre `L z + ⌊L / 2⌋` of the block `z` of side `L` of the torus. -/
def torusBlockCenter (L N : ℕ) (z : ι → ZMod N) : ι → ZMod (L * N) :=
  fun μ ↦ ((L * (z μ).val + L / 2 : ℕ) : ZMod (L * N))

/-- The position `(x mod L) - ⌊L / 2⌋` of the site `x` of the torus relative to the centre of its
block, in the coordinates `0 ≤ x < LN`. -/
def torusBlockOffset (L N : ℕ) (x : ι → ZMod (L * N)) : ι → ℤ :=
  fun μ ↦ ((x μ).val % L : ℕ) - (L / 2 : ℕ)

variable [NeZero L] [NeZero N]

theorem val_torusBlockIndex (x : ι → ZMod (L * N)) (μ : ι) :
    (torusBlockIndex L N x μ).val = (x μ).val / L := by
  have hv := (x μ).val_lt
  have hL := NeZero.pos L
  exact ZMod.val_natCast_of_lt
    ((Nat.div_lt_iff_lt_mul hL).2 (lt_of_lt_of_eq hv (mul_comm L N)))

theorem val_torusBlockCenter (z : ι → ZMod N) (μ : ι) :
    (torusBlockCenter L N z μ).val = L * (z μ).val + L / 2 := by
  have hz := (z μ).val_lt
  have hL := NeZero.pos L
  refine ZMod.val_natCast_of_lt ?_
  have h2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  calc L * (z μ).val + L / 2 < L * (z μ).val + L := by omega
    _ = L * ((z μ).val + 1) := by ring
    _ ≤ L * N := Nat.mul_le_mul_left _ hz

/-- Every site of the torus is the centre of its block plus its offset. -/
theorem torusBlockCenter_torusBlockIndex_add_torusBlockOffset (x : ι → ZMod (L * N)) :
    torusBlockCenter L N (torusBlockIndex L N x) +
      (fun μ ↦ (torusBlockOffset L N x μ : ZMod (L * N))) = x := by
  ext μ
  simp only [Pi.add_apply, torusBlockCenter, val_torusBlockIndex, torusBlockOffset, Int.cast_sub,
    Int.cast_natCast, Nat.cast_add]
  rw [add_add_sub_cancel, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- The centre of a block of the torus lies in that block. -/
theorem torusBlockIndex_torusBlockCenter (z : ι → ZMod N) :
    torusBlockIndex L N (torusBlockCenter L N z) = z := by
  ext μ
  have hL := NeZero.pos L
  simp only [torusBlockIndex, val_torusBlockCenter]
  rw [add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (Nat.div_lt_self hL one_lt_two),
    zero_add, ZMod.natCast_zmod_val]

/-- The centre of a block of the torus has offset `0`. -/
theorem torusBlockOffset_torusBlockCenter (z : ι → ZMod N) :
    torusBlockOffset L N (torusBlockCenter L N z) = 0 := by
  ext μ
  have hL := NeZero.pos L
  simp only [torusBlockOffset, val_torusBlockCenter, Pi.zero_apply]
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.div_lt_self hL one_lt_two),
    sub_self]

/-- **The block chart of the torus.** The site at offset `m` from the centre of the block `z`,
with `-⌊L/2⌋ ≤ m < L - ⌊L/2⌋`, lies in the block `z` at offset `m`. -/
theorem torusBlockIndex_torusBlockOffset_torusBlockCenter_add (z : ι → ZMod N) {m : ι → ℤ}
    (hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ)) :
    torusBlockIndex L N (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) = z ∧
      torusBlockOffset L N (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) = m := by
  have hL := NeZero.pos L
  have key (ν : ι) : ∃ k : ℕ, k < L ∧ (k : ℤ) = m ν + (L / 2 : ℕ) ∧
      (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) ν =
        ((L * (z ν).val + k : ℕ) : ZMod (L * N)) := by
    obtain ⟨h₀, h₁⟩ := hm ν
    refine ⟨(m ν + (L / 2 : ℕ)).toNat, by omega, Int.toNat_of_nonneg (by omega), ?_⟩
    have hk : (((m ν + (L / 2 : ℕ)).toNat : ℕ) : ZMod (L * N)) =
        ((m ν + (L / 2 : ℕ) : ℤ) : ZMod (L * N)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.add_apply, torusBlockCenter, Nat.cast_add, hk, Int.cast_add, Int.cast_natCast]
    ring
  have hval (ν : ι) {k : ℕ} (hk : k < L) :
      (((L * (z ν).val + k : ℕ) : ZMod (L * N))).val = L * (z ν).val + k := by
    refine ZMod.val_natCast_of_lt ?_
    calc L * (z ν).val + k < L * (z ν).val + L := by omega
      _ = L * ((z ν).val + 1) := by ring
      _ ≤ L * N := Nat.mul_le_mul_left _ (z ν).val_lt
  constructor
  · ext ν
    obtain ⟨k, hk, -, he⟩ := key ν
    simp only [torusBlockIndex, he, hval ν hk, Nat.mul_add_div hL, Nat.div_eq_of_lt hk, add_zero,
      ZMod.natCast_zmod_val]
  · ext ν
    obtain ⟨k, hk, hkm, he⟩ := key ν
    simp only [torusBlockOffset, he, hval ν hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    omega

omit [NeZero N] in
/-- The offsets of the sites of a block of odd side `L` of the torus range over
`{-(L-1)/2, …, (L-1)/2}`. -/
theorem abs_torusBlockOffset_le (hL : Odd L) (x : ι → ZMod (L * N)) (μ : ι) :
    |torusBlockOffset L N x μ| ≤ (L / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := hL
  have h₁ := Nat.mod_lt (x μ).val (NeZero.pos L)
  simp only [torusBlockOffset, abs_le]
  generalize (x μ).val % L = m at h₁ ⊢
  have h2 : L / 2 = k := by omega
  rw [h2]
  constructor <;> omega

/-- **Distance compression by blocking on the torus**, along one direction, in the periodic
distance `|(a - b).valMinAbs|` of `ZMod (L * N)` and of `ZMod N`:
`L d_N(⌊x/L⌋, ⌊y/L⌋) ≤ d_{LN}(x, y) + L - 1`. -/
theorem mul_natAbs_valMinAbs_torusBlockIndex_sub_le (x y : ι → ZMod (L * N)) (μ : ι) :
    L * (torusBlockIndex L N x μ - torusBlockIndex L N y μ).valMinAbs.natAbs ≤
      (x μ - y μ).valMinAbs.natAbs + (L - 1) := by
  have hL := NeZero.pos L
  have hL1 : 1 ≤ L := hL
  have hb := mul_abs_blockIndex_sub_le hL (fun _ : ι ↦ ((x μ).val : ℤ)) (fun _ ↦ (y μ).val) μ
  have hb' := abs_sub_le_mul_abs_blockIndex_sub hL (fun _ : ι ↦ ((x μ).val : ℤ))
    (fun _ ↦ (y μ).val) μ
  zify [hL1]
  rw [ZMod.abs_valMinAbs_sub, ZMod.abs_valMinAbs_sub, val_torusBlockIndex,
    val_torusBlockIndex]
  simp only [blockIndex] at hb hb'
  push_cast at hb hb' ⊢
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have hE₁ := mul_le_mul_of_nonneg_left (min_le_left |((x μ).val : ℤ) / L - (y μ).val / L|
    (N - |((x μ).val : ℤ) / L - (y μ).val / L|)) hL0
  have hE₂ := mul_le_mul_of_nonneg_left (min_le_right |((x μ).val : ℤ) / L - (y μ).val / L|
    (N - |((x μ).val : ℤ) / L - (y μ).val / L|)) hL0
  rcases min_choice |((x μ).val : ℤ) - (y μ).val| (L * N - |((x μ).val : ℤ) - (y μ).val|) with
    h | h <;> rw [h] <;> nlinarith

/-- **Distance expansion bound on the torus**, in the periodic distance:
`d_{LN}(x, y) ≤ L d_N(⌊x/L⌋, ⌊y/L⌋) + L - 1`. -/
theorem natAbs_valMinAbs_sub_le_mul_torusBlockIndex (x y : ι → ZMod (L * N)) (μ : ι) :
    (x μ - y μ).valMinAbs.natAbs ≤
      L * (torusBlockIndex L N x μ - torusBlockIndex L N y μ).valMinAbs.natAbs + (L - 1) := by
  have hL := NeZero.pos L
  have hL1 : 1 ≤ L := hL
  have hb := mul_abs_blockIndex_sub_le hL (fun _ : ι ↦ ((x μ).val : ℤ)) (fun _ ↦ (y μ).val) μ
  have hb' := abs_sub_le_mul_abs_blockIndex_sub hL (fun _ : ι ↦ ((x μ).val : ℤ))
    (fun _ ↦ (y μ).val) μ
  zify [hL1]
  rw [ZMod.abs_valMinAbs_sub, ZMod.abs_valMinAbs_sub, val_torusBlockIndex,
    val_torusBlockIndex]
  simp only [blockIndex] at hb hb'
  push_cast at hb hb' ⊢
  have hD₁ := min_le_left |((x μ).val : ℤ) - (y μ).val| (L * N - |((x μ).val : ℤ) - (y μ).val|)
  have hD₂ := min_le_right |((x μ).val : ℤ) - (y μ).val| (L * N - |((x μ).val : ℤ) - (y μ).val|)
  rcases min_choice |((x μ).val : ℤ) / L - (y μ).val / L|
    (N - |((x μ).val : ℤ) / L - (y μ).val / L|) with h | h <;> rw [h] <;> nlinarith

end Torus

/-! ### Axial contours -/

section Axial

/-- The axial word with offset `n` in the order `o`: for each direction `μ` of `o` in turn,
`|n μ|` steps along `e μ` if `n μ ≥ 0`, against it otherwise. -/
def axialWord (o : List ι) (n : ι → ℤ) : List (ι × Bool) :=
  o.flatMap fun μ ↦ List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))

@[simp]
theorem axialWord_zero (o : List ι) : axialWord o 0 = [] := by
  simp [axialWord]

theorem length_axialWord (o : List ι) (n : ι → ℤ) :
    (axialWord o n).length = (o.map fun μ ↦ (n μ).natAbs).sum := by
  simp [axialWord, List.length_flatMap]

/-- An axial word of a duplicate-free ordering of the directions with coordinates at most `L` has
at most `d L` steps. -/
theorem length_axialWord_le [Fintype ι] {o : List ι} (ho : o.Nodup) {L : ℕ} {n : ι → ℤ}
    (hn : ∀ ν, (n ν).natAbs ≤ L) : (axialWord o n).length ≤ Fintype.card ι * L := by
  rw [length_axialWord]
  calc (o.map fun μ ↦ (n μ).natAbs).sum ≤ (o.map fun μ ↦ (n μ).natAbs).length • L :=
        List.sum_le_length_nsmul _ _ fun k hk ↦ by
          obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
          exact hn μ
    _ ≤ Fintype.card ι * L := by
        rw [smul_eq_mul, List.length_map]
        exact Nat.mul_le_mul_right _ ho.length_le_card

variable {X : Type*} [AddCommGroup X] {e : ι → X}

theorem natAbs_smul_ite (k : ℤ) (a : X) :
    k.natAbs • (if decide (0 ≤ k) then a else -a) = k • a := by
  rcases le_or_gt 0 k with h | h
  · simp only [h, decide_true, ite_true]
    rw [← natCast_zsmul, Int.natAbs_of_nonneg h]
  · simp only [not_le.2 h, decide_false, Bool.false_eq_true, ite_false]
    rw [← natCast_zsmul, Int.ofNat_natAbs_of_nonpos h.le, neg_smul, smul_neg, neg_neg]

/-- The axial word with offset `n` in the order `o` from `x` ends at `x + ∑_{μ ∈ o} n μ • e μ`. -/
theorem pathEnd_axialWord (x : X) (o : List ι) (n : ι → ℤ) :
    pathEnd e x (axialWord o n) = x + (o.map fun μ ↦ n μ • e μ).sum := by
  induction o generalizing x with
  | nil => simp [axialWord]
  | cons μ o ih =>
    have h := pathEnd_eq_add_sum (e := e) x (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)))
    simp only [List.map_replicate, List.sum_replicate, natAbs_smul_ite] at h
    rw [axialWord, List.flatMap_cons, pathEnd_append, ← axialWord, h, ih, List.map_cons,
      List.sum_cons, add_assoc]

/-- For an ordering `o` of all directions, the axial word with offset `n` from `x` ends at
`x + ∑ μ, n μ • e μ`. -/
theorem pathEnd_axialWord_of_nodup [Fintype ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (x : X) (n : ι → ℤ) : pathEnd e x (axialWord o n) = x + ∑ μ, n μ • e μ := by
  classical
  have hp : o.Perm (Finset.univ : Finset ι).toList :=
    (List.perm_ext_iff_of_nodup ho (Finset.nodup_toList _)).2 fun μ ↦ by simp [ho' μ]
  rw [pathEnd_axialWord, (hp.map _).sum_eq, Finset.sum_map_toList]

variable [Fintype ι] [DecidableEq ι]

/-- **The contour family** with offset `n`: the axial words of all orderings of the directions.
From `y`, these are the lattice paths to `y + ∑ n μ e μ` made of one straight segment along each
coordinate axis, taken in some order. -/
noncomputable def contourFamily (n : ι → ℤ) : Finset (List (ι × Bool)) :=
  ((Finset.univ : Finset ι).toList.permutations.toFinset).image (axialWord · n)

theorem mem_contourFamily {n : ι → ℤ} {w : List (ι × Bool)} :
    w ∈ contourFamily n ↔ ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧ axialWord o n = w := by
  simp only [contourFamily, Finset.mem_image, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact ⟨o, ho.nodup_iff.2 (Finset.nodup_toList _), fun μ ↦ ho.mem_iff.2 (by simp), rfl⟩
  · rintro ⟨o, ho, ho', rfl⟩
    exact ⟨o, (List.perm_ext_iff_of_nodup ho (Finset.nodup_toList _)).2 fun μ ↦ by simp [ho' μ],
      rfl⟩

/-- Every coordinate-order contour has the Manhattan length of its offset. -/
theorem length_of_mem_contourFamily {m : ι → ℤ} {w : List (ι × Bool)}
    (hw : w ∈ contourFamily m) : w.length = ∑ μ, (m μ).natAbs := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw
  have hp : o.Perm (univ : Finset ι).toList :=
    (List.perm_ext_iff_of_nodup ho (nodup_toList _)).2 fun μ ↦ by simp [ho' μ]
  rw [length_axialWord, (hp.map _).sum_eq, sum_map_toList]

theorem pathEnd_of_mem_contourFamily {n : ι → ℤ} {w : List (ι × Bool)}
    (hw : w ∈ contourFamily n) (x : X) : pathEnd e x w = x + ∑ μ, n μ • e μ := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw
  exact pathEnd_axialWord_of_nodup ho ho' x n

end Axial

/-! ### The axial gauge on blocks -/

section AxialGauge

variable [DecidableEq ι]

theorem sum_zsmul_single_one [Fintype ι] {A : Type*} [AddCommGroupWithOne A] (n : ι → ℤ) :
    ∑ μ, n μ • (Pi.single μ (1 : A) : ι → A) = fun ν ↦ (n ν : A) := by
  ext ν
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The axial gauge on the blocks of `ℤ^ι`.** For an ordering `o` of the directions, every
gauge field is gauge equivalent, by a transformation equal to `1` at every block centre, to one
whose transport along the axial contour from the centre of each block to each of its sites is
`1`. -/
theorem exists_blockAxialGauge [Finite ι] {L : ℕ} (hL : 0 < L) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (U : LatticeLink (ι → ℤ) ι → G) :
    ∃ u : (ι → ℤ) → G, (∀ z, u (blockCenter L z) = 1) ∧ ∀ x,
      pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (blockCenter L (blockIndex L x)) (axialWord o (blockOffset L x)) = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu₁, hu⟩ := exists_gaugeTransform_pathHolonomy_eq_one (Pi.single · (1 : ℤ))
    (fun x ↦ blockCenter L (blockIndex L x)) (fun x ↦ axialWord o (blockOffset L x))
    (fun x ↦ by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
      simpa using blockCenter_blockIndex_add_blockOffset L x)
    (fun x ↦ by rw [blockOffset_blockCenter hL, axialWord_zero]) U
  refine ⟨u, fun z ↦ ?_, hu⟩
  simpa [blockIndex_blockCenter hL] using hu₁ (blockCenter L z)

/-- **The axial gauge on the blocks of the torus `(ℤ/LN)^ι`.** For an ordering `o` of the
directions, every gauge field is gauge equivalent, by a transformation equal to `1` at every
block centre, to one whose transport along the axial contour from the centre of each block to
each of its sites is `1`. -/
theorem exists_torusBlockAxialGauge [Finite ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (U : LatticeLink (ι → ZMod (L * N)) ι → G) :
    ∃ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) ∧ ∀ x,
      pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) =
        1 := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu₁, hu⟩ := exists_gaugeTransform_pathHolonomy_eq_one (Pi.single · 1)
    (fun x ↦ torusBlockCenter L N (torusBlockIndex L N x))
    (fun x ↦ axialWord o (torusBlockOffset L N x))
    (fun x ↦ by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
      exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x)
    (fun x ↦ by rw [torusBlockOffset_torusBlockCenter, axialWord_zero]) U
  refine ⟨u, fun z ↦ ?_, hu⟩
  simpa [torusBlockIndex_torusBlockCenter] using hu₁ (torusBlockCenter L N z)

/-- **The axial frames of a background put it in the block axial gauge**, and with it every field
with the same transports along the axial contours: gauge transforming by the frames
`g(x) = V₀(Γ_{y,x})`, the transport of `V₀` along the axial contour from the centre `y` of the
block of `x` to `x`, makes the transport of `W` along every axial contour `1`. -/
theorem pathHolonomy_gaugeTransform_torusAxialFrame_eq_one [Finite ι] {L N : ℕ} [NeZero L]
    [NeZero N] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {V₀ W : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hW : ∀ x, pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)))
    (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x))
            (axialWord o (torusBlockOffset L N x))) W)
        (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) =
      1 := by
  have := Fintype.ofFinite ι
  simp only [pathHolonomy_gaugeTransform, torusBlockIndex_torusBlockCenter,
    torusBlockOffset_torusBlockCenter, axialWord_zero, pathHolonomy_nil, one_mul, hW,
    pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset, mul_inv_cancel]

end AxialGauge

end LatticeGauge
