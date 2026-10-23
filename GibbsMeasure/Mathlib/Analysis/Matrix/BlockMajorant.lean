/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Basic
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# Block majorants of matrices

For a matrix `A : Matrix m n R` whose row and column indices are grouped into blocks by maps
`p : m → Y`, `q : n → Y`, the **block majorant** is the matrix of the `∞ → ∞` operator norms of
its blocks,

  `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖`

(`Matrix.blockMajorant`): the localized operator norm `sup_{‖v‖_∞ ≤ 1} ‖1_y A 1_{y'} v‖_∞` of
[TP1, §6] (interacting-operator-majorants) with the maximum-modulus norm on the components. It is
submultiplicative after summing over the intermediate blocks,
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (`Matrix.blockMajorant_mul_le`), subadditive
(`Matrix.blockMajorant_add_le`), and homogeneous (`Matrix.blockMajorant_smul_le`). A bound on the
weighted row sums `∑_b w a b ‖A a b‖ ≤ K` with `w ≥ W(y, y')` across the blocks `y, y'` gives
`|A|(y, y') ≤ K / W(y, y')` (`Matrix.blockMajorant_le_of_sum_mul_le`): the exponentially
weighted row norms of [FBM1] become pointwise block decay,
`|A|(y, y') ≤ K e^{α D} e^{-α ℓ d_Y(y, y')}` when `ℓ d_Y(p a, q b) ≤ d(a, b) + D`
(`Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le`).

**Chain kernels.** A kernel with `0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}`, for
a symmetric `d ≥ 0` with the triangle inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, has Schur
norm weighted by `e^{(γ/2) d}` at most `K κ²` (`Matrix.weightedSchurNorm_expWeight_le_of_le_chain`,
from the row sums `Matrix.sum_mul_exp_le_of_le_chain`) and total sum at most `K κ² |P|`
(`Matrix.sum_sum_le_of_le_chain`).

Searched (pin `d13f23b7`): `Matrix.linfty_opNorm` is the row-sum norm of the whole matrix; there
is no blockwise version.

## References

* [TP1] *Terminal measure and pressure*, §6, (interacting-operator-majorants).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Y l m n R : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y]

section Def

variable [SeminormedAddCommGroup R]

/-- **The block majorant** `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖` of a matrix whose
rows and columns are grouped into blocks by `p` and `q`. -/
noncomputable def blockMajorant (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) : ℝ :=
  (((univ.filter fun a ↦ p a = y).sup fun a ↦
    ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊ : ℝ≥0) : ℝ)

theorem blockMajorant_nonneg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    0 ≤ blockMajorant p q A y y' :=
  NNReal.coe_nonneg _

/-- A row sum over a block is at most the block majorant. -/
theorem sum_norm_le_blockMajorant (p : m → Y) (q : n → Y) (A : Matrix m n R) {a : m} {y : Y}
    (ha : p a = y) (y' : Y) :
    ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ ≤ blockMajorant p q A y y' := by
  have h := le_sup (f := fun a ↦ ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊)
    (s := univ.filter fun a ↦ p a = y) (mem_filter.2 ⟨mem_univ a, ha⟩)
  have h' := NNReal.coe_le_coe.2 h
  push_cast at h'
  exact h'

/-- **The block majorant is at most `c`** if every row sum over the block is. -/
theorem blockMajorant_le {p : m → Y} {q : n → Y} {A : Matrix m n R} {y y' : Y} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, p a = y → ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ ≤ c) :
    blockMajorant p q A y y' ≤ c := by
  rw [blockMajorant, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]
  push_cast
  exact h a (mem_filter.1 ha).2

/-- **Weighted row sums give block decay**: if `∑_b w a b ‖A a b‖ ≤ K` for every row, `w ≥ 0`,
and the weight is at least `W > 0` between the blocks `y` and `y'`, then
`|A|(y, y') ≤ K / W`. -/
theorem blockMajorant_le_of_sum_mul_le {p : m → Y} {q : n → Y} {A : Matrix m n R}
    {w : m → n → ℝ} {K W : ℝ} {y y' : Y} (hW : 0 < W) (hK0 : 0 ≤ K) (hw0 : ∀ a b, 0 ≤ w a b)
    (hw : ∀ a b, p a = y → q b = y' → W ≤ w a b) (hK : ∀ a, ∑ b, w a b * ‖A a b‖ ≤ K) :
    blockMajorant p q A y y' ≤ K / W := by
  refine blockMajorant_le (div_nonneg hK0 hW.le) fun a ha ↦ ?_
  rw [le_div_iff₀ hW, sum_mul]
  calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ * W
      ≤ ∑ b ∈ univ.filter (fun b ↦ q b = y'), w a b * ‖A a b‖ :=
        sum_le_sum fun b hb ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hw a b ha (mem_filter.1 hb).2) (norm_nonneg _)
    _ ≤ ∑ b, w a b * ‖A a b‖ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ ↦
          mul_nonneg (hw0 a b) (norm_nonneg _)
    _ ≤ K := hK a

/-- **Exponentially weighted row norms give exponential block decay**: if the row norm weighted
by `e^{α d}` is at most `K` (`Matrix.weightedRowNorm`, `Matrix.expWeight`) and the distance of the
blocks is controlled by that of the entries, `ℓ d_Y(p a, q b) ≤ d(a, b) + D`, then
`|A|(y, y') ≤ K e^{α D} e^{-α ℓ d_Y(y, y')}`. For the blocks of side `ℓ` of a torus
(`LatticeGauge.torusBlockIndex`) the comparison holds with `D = d (ℓ - 1)`
(`LatticeGauge.mul_torusDist_torusBlockIndex_le`). -/
theorem blockMajorant_le_of_weightedRowNorm_expWeight_le {p : m → Y} {q : n → Y}
    {A : Matrix m n R} {α ℓ D K : ℝ} (hα : 0 ≤ α) {d : m → n → ℝ} {dY : Y → Y → ℝ}
    (hd : ∀ a b, ℓ * dY (p a) (q b) ≤ d a b + D)
    (hK : (weightedRowNorm (expWeight α d) A : ℝ) ≤ K) (y y' : Y) :
    blockMajorant p q A y y' ≤ K * Real.exp (α * D) * Real.exp (-(α * ℓ * dY y y')) := by
  have hK0 : 0 ≤ K := (NNReal.coe_nonneg _).trans hK
  have h := blockMajorant_le_of_sum_mul_le (p := p) (q := q) (A := A)
    (w := fun a b ↦ Real.exp (α * d a b)) (K := K) (W := Real.exp (α * (ℓ * dY y y' - D)))
    (y := y) (y' := y') (Real.exp_pos _) hK0 (fun _ _ ↦ (Real.exp_pos _).le)
    (fun a b ha hb ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by have := hd a b; rw [ha, hb] at this; linarith) hα)) fun a ↦ by
      have h' := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := expWeight α d) (A := A) a)
      push_cast [coe_expWeight] at h'
      exact h'.trans hK
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **The block majorant is subadditive.** -/
theorem blockMajorant_add_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A + B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' :=
  blockMajorant_le (add_nonneg (blockMajorant_nonneg _ _ _ _ _)
    (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦
    (sum_le_sum fun b _ ↦ norm_add_le (A a b) (B a b)).trans (by
      rw [sum_add_distrib]
      exact add_le_add (sum_norm_le_blockMajorant p q A ha y')
        (sum_norm_le_blockMajorant p q B ha y'))

theorem blockMajorant_neg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (-A) y y' = blockMajorant p q A y y' := by
  simp [blockMajorant]

theorem blockMajorant_sub_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A - B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' := by
  rw [sub_eq_add_neg]
  exact (blockMajorant_add_le p q A (-B) y y').trans (by rw [blockMajorant_neg])

end Def

section Ring

variable [NormedRing R]

/-- **The block majorant is submultiplicative**:
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')`. -/
theorem blockMajorant_mul_le (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y]
    (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockMajorant p r (A * B) y y'' ≤
      ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' := by
  refine blockMajorant_le (sum_nonneg fun y' _ ↦ mul_nonneg (blockMajorant_nonneg _ _ _ _ _)
    (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦ ?_
  calc ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖(A * B) a c‖
      ≤ ∑ c ∈ univ.filter (fun c ↦ r c = y''), ∑ b, ‖A a b‖ * ‖B b c‖ :=
        sum_le_sum fun c _ ↦ by
          rw [mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ norm_mul_le _ _)
    _ = ∑ b, ‖A a b‖ * ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖B b c‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ by rw [mul_sum]
    _ = ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'),
          ‖A a b‖ * ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖B b c‖ :=
        (sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) _).symm
    _ ≤ ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ * blockMajorant q r B y' y'' :=
        sum_le_sum fun y' _ ↦ sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left
          (sum_norm_le_blockMajorant q r B (mem_filter.1 hb).2 y'') (norm_nonneg _)
    _ = ∑ y', (∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖) * blockMajorant q r B y' y'' :=
        sum_congr rfl fun y' _ ↦ by rw [sum_mul]
    _ ≤ ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_right
          (sum_norm_le_blockMajorant p q A ha y') (blockMajorant_nonneg _ _ _ _ _)

/-- The submultiplicativity `blockMajorant_mul_le` as a product of real matrices. -/
theorem blockMajorant_mul_le_mul_apply (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y]
    (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockMajorant p r (A * B) y y'' ≤
      (of (blockMajorant p q A) * of (blockMajorant q r B)) y y'' := by
  simpa only [mul_apply, of_apply] using blockMajorant_mul_le p q r A B y y''

/-- **The block majorant is homogeneous.** -/
theorem blockMajorant_smul_le [NormOneClass R] (p : m → Y) (q : n → Y) (c : R)
    (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (c • A) y y' ≤ ‖c‖ * blockMajorant p q A y y' :=
  blockMajorant_le (mul_nonneg (norm_nonneg _) (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦
    (sum_le_sum fun b _ ↦ (show ‖(c • A) a b‖ ≤ ‖c‖ * ‖A a b‖ from by
      rw [smul_apply, smul_eq_mul]; exact norm_mul_le _ _)).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p q A ha y') (norm_nonneg _))

end Ring

/-! ### Products of nonnegative real matrices -/

section Nonneg

omit [Fintype l] [Fintype n] [DecidableEq Y] in
/-- **Products of nonnegative real matrices are monotone** in each factor, entrywise. -/
theorem mul_apply_le_mul_apply {A A' : Matrix l m ℝ} {B B' : Matrix m n ℝ}
    (hA : ∀ i j, A i j ≤ A' i j) (hB : ∀ j k, B j k ≤ B' j k) (hB0 : ∀ j k, 0 ≤ B j k)
    (hA'0 : ∀ i j, 0 ≤ A' i j) (i : l) (k : n) : (A * B) i k ≤ (A' * B') i k :=
  sum_le_sum fun j _ ↦ mul_le_mul (hA i j) (hB j k) (hB0 j k) (hA'0 i j)

omit [Fintype l] [Fintype n] [DecidableEq Y] in
/-- Products of nonnegative real matrices are nonnegative. -/
theorem mul_apply_nonneg {A : Matrix l m ℝ} {B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ j k, 0 ≤ B j k) (i : l) (k : n) : 0 ≤ (A * B) i k :=
  sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j k)

/-- **Entrywise bounds on the block majorants of two factors bound the product**:
`|A| ≤ A'`, `|B| ≤ B'` and `A' ≥ 0` give `|A B| ≤ A' B'`. -/
theorem blockMajorant_mul_le_of_le [NormedRing R]
    (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y] {A : Matrix l m R} {B : Matrix m n R}
    {A' B' : Matrix Y Y ℝ} (hA : ∀ y y', blockMajorant p q A y y' ≤ A' y y')
    (hB : ∀ y y', blockMajorant q r B y y' ≤ B' y y') (hA'0 : ∀ y y', 0 ≤ A' y y')
    (y y'' : Y) : blockMajorant p r (A * B) y y'' ≤ (A' * B') y y'' :=
  (blockMajorant_mul_le_mul_apply p q r A B y y'').trans (mul_apply_le_mul_apply
    (fun i j ↦ by simpa only [of_apply] using hA i j)
    (fun i j ↦ by simpa only [of_apply] using hB i j)
    (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) hA'0 y y'')

end Nonneg

/-! ### Chain kernels -/

section Chain

variable [Fintype Y] {d : Y → Y → ℝ} {γ κ K : ℝ} {P : Finset Y} {O : Y → Y → ℝ}

omit [DecidableEq Y] in
/-- The exponentially weighted row sums of a chain kernel: if
`0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}` for a `d` with the triangle
inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ` for all `y`, then
`∑_{y'} O(y, y') e^{(γ/2) d(y, y')} ≤ K κ²`. -/
theorem sum_mul_exp_le_of_le_chain (htri : ∀ x y z, d x z ≤ d x y + d y z) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')))
    (y : Y) : ∑ y', O y y' * Real.exp (γ / 2 * d y y') ≤ K * κ ^ 2 := by
  have hκ0 : 0 ≤ κ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ y)
  have hstep : ∀ z y', Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) *
      Real.exp (γ / 2 * d y y') ≤
        Real.exp (-(γ / 2 * d y z)) * Real.exp (-(γ / 2 * d z y')) := fun z y' ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [htri y z y']
  calc ∑ y', O y y' * Real.exp (γ / 2 * d y y')
      ≤ ∑ y', K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) *
          Real.exp (γ / 2 * d y y') :=
        sum_le_sum fun y' _ ↦ (mul_le_mul_of_nonneg_right (hO y y')
          (Real.exp_pos _).le).trans (le_of_eq (by rw [mul_assoc, sum_mul]))
    _ ≤ ∑ y', K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * Real.exp (-(γ / 2 * d z y')) :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hstep z y') hK
    _ = K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * ∑ y', Real.exp (-(γ / 2 * d z y')) := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * κ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hκ z) (Real.exp_pos _).le) hK
    _ ≤ K * (κ * κ) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hκ0) hK
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ P) fun _ _ _ ↦
          (Real.exp_pos _).le).trans (hκ y)
    _ = K * κ ^ 2 := by ring

omit [DecidableEq Y] in
/-- The unweighted total sum of a chain kernel: under the hypotheses of
`sum_mul_exp_le_of_le_chain` with `d ≥ 0` and the column sums
`∑_y e^{-(γ/2) d(y, y')} ≤ κ`, `∑_{y, y'} O(y, y') ≤ K κ² |P|`. -/
theorem sum_sum_le_of_le_chain (hd0 : ∀ y y', 0 ≤ d y y') (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hκ' : ∀ y', ∑ y, Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :
    ∑ y, ∑ y', O y y' ≤ K * κ ^ 2 * #P := by
  have hhalf : ∀ y y', Real.exp (-(γ * d y y')) ≤ Real.exp (-(γ / 2 * d y y')) := fun y y' ↦
    Real.exp_le_exp.2 (by nlinarith [hd0 y y'])
  calc ∑ y, ∑ y', O y y'
      ≤ ∑ y, ∑ y', K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun y' _ ↦ hO y y'
    _ = K * ∑ z ∈ P, (∑ y, Real.exp (-(γ * d y z))) * ∑ y', Real.exp (-(γ * d z y')) := by
        simp only [mul_sum, sum_mul]
        calc ∑ y, ∑ y', ∑ z ∈ P, K * (Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')))
            = ∑ y, ∑ z ∈ P, ∑ y', K * (Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :=
              sum_congr rfl fun y _ ↦ sum_comm
          _ = ∑ z ∈ P, ∑ y, ∑ y', K * (Real.exp (-(γ * d y z)) *
                Real.exp (-(γ * d z y'))) := sum_comm
          _ = _ := sum_congr rfl fun z _ ↦ sum_comm
    _ ≤ K * ∑ _z ∈ P, κ * κ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ mul_le_mul
          ((sum_le_sum fun y _ ↦ hhalf y z).trans (hκ' z))
          ((sum_le_sum fun y' _ ↦ hhalf z y').trans (hκ z))
          (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) ?_) hK
        exact (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ' z)
    _ = K * κ ^ 2 * #P := by rw [sum_const, nsmul_eq_mul]; ring

omit [DecidableEq Y] in
/-- **The weighted Schur norm of a chain kernel** ([TP1] (interacting-coarse-first), second line):
if `0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}` for a symmetric `d` with the
triangle inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, then `‖O‖_{γ/2} ≤ K κ²`, the norm
weighted by `e^{(γ/2) d}` (`Matrix.weightedSchurNorm`, `Matrix.expWeight`). -/
theorem weightedSchurNorm_expWeight_le_of_le_chain {O : Matrix Y Y ℝ}
    (hsymm : ∀ y y', d y y' = d y' y) (htri : ∀ x y z, d x z ≤ d x y + d y z) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ) (hO0 : ∀ y y', 0 ≤ O y y')
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :
    (weightedSchurNorm (expWeight (γ / 2) d) O : ℝ) ≤ K * κ ^ 2 := by
  have hκ0 : 0 ≤ K * κ ^ 2 := mul_nonneg hK (sq_nonneg κ)
  rw [← Real.coe_toNNReal _ hκ0, NNReal.coe_le_coe, weightedSchurNorm_le_iff]
  have hnorm : ∀ y y', ‖O y y'‖ = O y y' := fun y y' ↦ Real.norm_of_nonneg (hO0 y y')
  refine ⟨weightedRowNorm_le_iff.2 fun y ↦ ?_, weightedColNorm_le_iff.2 fun y' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hκ0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, coe_expWeight, coe_nnnorm, hnorm]
    simpa only [mul_comm] using sum_mul_exp_le_of_le_chain (O := O) htri hγ hK hκ hO y
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hκ0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, coe_expWeight, coe_nnnorm, hnorm]
    have hO' : ∀ y y', O y' y ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) *
        Real.exp (-(γ * d z y')) := fun y y' ↦ (hO y' y).trans (le_of_eq (by
      congr 1
      exact sum_congr rfl fun z _ ↦ by rw [hsymm y' z, hsymm z y, mul_comm]))
    have h := sum_mul_exp_le_of_le_chain (O := fun y y' ↦ O y' y) htri hγ hK hκ hO' y'
    simpa only [mul_comm, hsymm y'] using h

end Chain

end Matrix
