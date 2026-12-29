/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog

/-!
# The anchored expansion of `log det (1 + K)`

Let the indices of `K : Matrix m m ℂ` be grouped into blocks by `p : m → Y`, and let the
block row sums of its block majorant (`Matrix.blockMajorant`, the `ℓ^∞ → ℓ^∞` norms of the blocks)
weighted by `w ≥ 1` be at most `q < 1`:

  `∑_{y'} w(y, y') |K|(y, y') ≤ q`  for every block `y`  (rs19 (R4-22)).

Column bounds are not needed. The logarithmic series of `det (1 + K)` splits into closed walks
rooted in each block: the **anchored logarithm** (`Matrix.anchoredTraceLog`)

  `𝓛_y = ∑_{k ≥ 1} (-1)^{k+1} k⁻¹ ∑_{p a = y} (K^k)_{aa}`

converges absolutely, and

* `Matrix.exp_sum_anchoredTraceLog` (rs19 (R4-23)): `exp (∑_y 𝓛_y) = det (1 + K)`;
* `Matrix.tsum_norm_anchoredTraceLogTerm_le` (rs19 (R4-24)): the absolute anchored sum is at most
  `r (-log (1 - q))`, `r = #{a | p a = y}` the size of the block; it is independent of the
  number of blocks;
* `Matrix.norm_anchoredTraceLogTerm_succ_le`, `Matrix.tsum_pow_apply_div_le`: **walk weights**:
  the `k`-th term is at most `r (aᵏ)(y, y) / k`, `a = w |K|`, whose diagonal entry is the sum over
  closed block walks `y → y₁ → ⋯ → y` of `∏ w(yᵢ, yᵢ₊₁) |K|(yᵢ, yᵢ₊₁)`; with
  `w = e^{δ d}` every walk is multiplied by `e^{δ (its length)}`, and still
  `∑_k (aᵏ)(y, y) / k ≤ -log (1 - q)`;
* `Matrix.tsum_norm_anchoredTraceLogTerm_add_le`: the walks with at least `m₀ ≥ 1` steps
  contribute at most `r q^{m₀} / (m₀ (1 - q))`.
* `Matrix.tsum_norm_anchoredTraceLogTailTerm_le`: the closed walks rooted in `y` whose block
  length `∑ᵢ d(yᵢ, yᵢ₊₁)` (`Matrix.walkBlockLength`) is at least `D`
  (`Matrix.anchoredTraceLogTailTerm`) contribute at most `r e^{-δ D} (-log (1 - q))` for the
  weights `w = e^{δ d}`, `δ, d ≥ 0`; through `Matrix.pow_apply_eq_sum_walk` (matrix powers as walk
  sums). `Matrix.anchoredTraceLogTailTerm_of_nonpos`: for `D ≤ 0` it is the whole term.

`Matrix.sum_mul_blockMajorant_smul_one_le` is a witness of (R4-22) (`K = c • 1`).

The identity is `Matrix.exp_tsum_trace_log` for the spectral radius, which is `< 1` because the
row-sum norm `Matrix.linftyOpNormedRing` of `K` is at most `q`
(`Matrix.spectralRadius_lt_one_of_sum_mul_blockMajorant_le`).

Searched (pin d13f23b7): Mathlib has no block or walk expansion of `log det`; the carrier's
`Matrix.blockMajorant_mul_le` gives the walk bound `|Kᵏ| ≤ |K|ᵏ` (`Matrix.blockMajorant_pow_le`).

## References

* rs19 §27.1, (R4-22)–(R4-24) (research reconstruction of the determinant atoms after CMP 109
  (2.12) and CMP 99b (3.127)).
-/

@[expose] public section

open Finset Complex

namespace Matrix

variable {m Y : Type*} [Fintype m] [Fintype Y] [DecidableEq Y]

section Walks

/-- Powers of entrywise ordered nonnegative real matrices are entrywise ordered. -/
theorem pow_apply_le_pow_apply_of_le {A A' : Matrix Y Y ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hAA' : ∀ i j, A i j ≤ A' i j) (k : ℕ) (i j : Y) : (A ^ k) i j ≤ (A' ^ k) i j := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_apply_le_mul_apply ih hAA' hA0
      (pow_apply_nonneg (fun i j ↦ (hA0 i j).trans (hAA' i j)) k) i j

/-- **Row sums of powers**: if a nonnegative real matrix has row sums at most `q`, its `k`-th
power has row sums at most `qᵏ`. -/
theorem sum_pow_apply_le_pow {A : Matrix Y Y ℝ} (hA0 : ∀ i j, 0 ≤ A i j) {q : ℝ}
    (hq : ∀ i, ∑ j, A i j ≤ q) (k : ℕ) (i : Y) : ∑ j, (A ^ k) i j ≤ q ^ k := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hq0 : 0 ≤ q := (sum_nonneg fun j _ ↦ hA0 i j).trans (hq i)
    calc ∑ j, (A ^ (k + 1)) i j = ∑ l, (A ^ k) i l * ∑ j, A l j := by
          simp only [pow_succ, Matrix.mul_apply, mul_sum]
          rw [sum_comm]
      _ ≤ ∑ l, (A ^ k) i l * q := sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hq l) (pow_apply_nonneg hA0 k i l)
      _ = (∑ l, (A ^ k) i l) * q := by rw [sum_mul]
      _ ≤ q ^ k * q := mul_le_mul_of_nonneg_right (ih i) hq0
      _ = q ^ (k + 1) := (pow_succ q k).symm

variable [DecidableEq m]

/-- **Walks of block majorants**: `|Kᵏ|(y, y') ≤ (|K|ᵏ)(y, y')`. -/
theorem blockMajorant_pow_le {R : Type*} [NormedRing R] [NormOneClass R] (p : m → Y)
    (K : Matrix m m R) (k : ℕ) (y y' : Y) :
    blockMajorant p p (K ^ k) y y' ≤ (of (blockMajorant p p K) ^ k) y y' := by
  induction k generalizing y y' with
  | zero =>
    refine (blockMajorant_one_le p y y').trans ?_
    by_cases h : y = y' <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact blockMajorant_mul_le_of_le p p p (fun a b ↦ ih a b) (fun _ _ ↦ le_rfl)
      (pow_apply_nonneg (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) k) y y'

omit [Fintype Y] [DecidableEq m] in
/-- **The anchored trace is bounded by the diagonal block majorant**:
`‖∑_{p a = y} A_{aa}‖ ≤ #{a | p a = y} · |A|(y, y)`. -/
theorem norm_sum_diag_le_card_mul_blockMajorant (p : m → Y) (A : Matrix m m ℂ) (y : Y) :
    ‖∑ a ∈ univ.filter (fun a ↦ p a = y), A a a‖ ≤
      (univ.filter fun a ↦ p a = y).card * blockMajorant p p A y y := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun a ha ↦ ?_).trans_eq
    (nsmul_eq_mul _ _))
  calc ‖A a a‖ ≤ ∑ b ∈ univ.filter (fun b ↦ p b = y), ‖A a b‖ :=
        single_le_sum (f := fun b ↦ ‖A a b‖) (fun _ _ ↦ norm_nonneg _) ha
    _ ≤ blockMajorant p p A y y := sum_norm_le_blockMajorant p p A (mem_filter.1 ha).2 y

end Walks

variable [DecidableEq m]

/-- The `k`-th term of the anchored logarithmic series, `(-1)^{k+1} k⁻¹ ∑_{p a = y} (Kᵏ)_{aa}`:
the closed walks of `k` steps rooted in the block `y`. -/
noncomputable def anchoredTraceLogTerm (p : m → Y) (K : Matrix m m ℂ) (y : Y) (k : ℕ) : ℂ :=
  (-1) ^ (k + 1) * (∑ a ∈ univ.filter (fun a ↦ p a = y), (K ^ k) a a) / k

/-- **The anchored logarithm** `𝓛_y = ∑_{k ≥ 1} (-1)^{k+1} k⁻¹ ∑_{p a = y} (Kᵏ)_{aa}` (rs19
(R4-23)): the part of the logarithmic series of `det (1 + K)` rooted in the block `y`. -/
noncomputable def anchoredTraceLog (p : m → Y) (K : Matrix m m ℂ) (y : Y) : ℂ :=
  ∑' k : ℕ, anchoredTraceLogTerm p K y k

section Bounds

variable {p : m → Y} {K : Matrix m m ℂ} {w : Y → Y → ℝ} {q : ℝ}

omit [Fintype Y] in
theorem norm_anchoredTraceLogTerm (p : m → Y) (K : Matrix m m ℂ) (y : Y) (k : ℕ) :
    ‖anchoredTraceLogTerm p K y k‖ = ‖∑ a ∈ univ.filter (fun a ↦ p a = y), (K ^ k) a a‖ / k := by
  rw [anchoredTraceLogTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_natCast]

/-- **Walk weights** (rs19 (R4-24)): for weights `w ≥ 1`, the `(k+1)`-th anchored term is at most
`#{a | p a = y} · (a^{k+1})(y, y) / (k + 1)`, `a = w |K|`: the closed block walks from `y`,
each weighted by the product of its step weights. -/
theorem norm_anchoredTraceLogTerm_succ_le (hw : ∀ y y', 1 ≤ w y y') (y : Y) (k : ℕ) :
    ‖anchoredTraceLogTerm p K y (k + 1)‖ ≤ (univ.filter fun a ↦ p a = y).card *
      (of (fun y y' ↦ w y y' * blockMajorant p p K y y') ^ (k + 1)) y y / (k + 1) := by
  rw [norm_anchoredTraceLogTerm]
  push_cast
  refine div_le_div_of_nonneg_right ((norm_sum_diag_le_card_mul_blockMajorant p _ y).trans ?_)
    (by positivity)
  refine mul_le_mul_of_nonneg_left ((blockMajorant_pow_le p K _ y y).trans ?_) (by positivity)
  exact pow_apply_le_pow_apply_of_le (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _)
    (fun _ _ ↦ le_mul_of_one_le_left (blockMajorant_nonneg _ _ _ _ _) (hw _ _)) _ y y

omit [DecidableEq m] in
/-- **A witness of the block row bound** (rs19 (R4-22)): `K = c • 1`, with weights `w ≥ 0` equal
to `1` on the diagonal, has weighted block row sums at most `‖c‖`. -/
theorem sum_mul_blockMajorant_smul_one_le [DecidableEq m] (hw0 : ∀ y y', 0 ≤ w y y')
    (hwd : ∀ y, w y y = 1) (p : m → Y) (c : ℂ) (y : Y) :
    ∑ y', w y y' * blockMajorant p p (c • (1 : Matrix m m ℂ)) y y' ≤ ‖c‖ := by
  calc ∑ y', w y y' * blockMajorant p p (c • (1 : Matrix m m ℂ)) y y'
      ≤ ∑ y', w y y' * (‖c‖ * if y = y' then 1 else 0) := sum_le_sum fun y' _ ↦
        mul_le_mul_of_nonneg_left ((blockMajorant_smul_le p p c 1 y y').trans
          (mul_le_mul_of_nonneg_left (blockMajorant_one_le p y y') (norm_nonneg c))) (hw0 y y')
    _ = ‖c‖ := by simp [hwd]

variable (hw : ∀ y y', 1 ≤ w y y') (hq : ∀ y, ∑ y', w y y' * blockMajorant p p K y y' ≤ q)
include hw hq

omit [DecidableEq m] in
theorem nonneg_of_sum_mul_blockMajorant_le (y : Y) : 0 ≤ q :=
  (sum_nonneg fun y' _ ↦ mul_nonneg (zero_le_one.trans (hw y y'))
    (blockMajorant_nonneg _ _ _ _ _)).trans (hq y)

omit [DecidableEq m] in
/-- The weighted walks from `y` of `k` steps have total weight at most `qᵏ`. -/
theorem pow_apply_le_pow (k : ℕ) (y : Y) :
    (of (fun y y' ↦ w y y' * blockMajorant p p K y y') ^ k) y y ≤ q ^ k := by
  have h0 : ∀ i j, 0 ≤ of (fun y y' ↦ w y y' * blockMajorant p p K y y') i j := fun i j ↦
    mul_nonneg (zero_le_one.trans (hw i j)) (blockMajorant_nonneg _ _ _ _ _)
  exact (single_le_sum (f := fun j ↦ (of (fun y y' ↦ w y y' * blockMajorant p p K y y') ^ k) y j)
    (fun j _ ↦ pow_apply_nonneg h0 k y j) (mem_univ y)).trans
    (sum_pow_apply_le_pow h0 (fun i ↦ by simpa using hq i) k y)

/-- `‖𝓛_y^{(k)}‖ ≤ #{a | p a = y} qᵏ / k`. -/
theorem norm_anchoredTraceLogTerm_le (y : Y) (k : ℕ) :
    ‖anchoredTraceLogTerm p K y k‖ ≤ (univ.filter fun a ↦ p a = y).card * q ^ k / k := by
  rcases k with _ | k
  · simp [norm_anchoredTraceLogTerm]
  · refine (norm_anchoredTraceLogTerm_succ_le hw y k).trans ?_
    push_cast
    gcongr
    exact pow_apply_le_pow hw hq _ y

theorem summable_norm_anchoredTraceLogTerm (hq1 : q < 1) (y : Y) :
    Summable fun k ↦ ‖anchoredTraceLogTerm p K y k‖ := by
  have hq0 := nonneg_of_sum_mul_blockMajorant_le hw hq y
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left
    ((univ.filter fun a ↦ p a = y).card : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ (norm_anchoredTraceLogTerm_le hw hq y k).trans ?_
  rcases k with _ | k
  · simp
  · exact div_le_self (by positivity) (by simp)

omit [DecidableEq m] in
/-- **The weighted walk series** (rs19 (R4-24)): `∑_k (aᵏ)(y, y) / k ≤ -log (1 - q)`,
`a = w |K|`. -/
theorem tsum_pow_apply_div_le (hq1 : q < 1) (y : Y) :
    ∑' k : ℕ, (of (fun y y' ↦ w y y' * blockMajorant p p K y y') ^ (k + 1)) y y / (k + 1) ≤
      -Real.log (1 - q) := by
  have hq0 := nonneg_of_sum_mul_blockMajorant_le hw hq y
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hq1⟩)
  have h0 : ∀ i j, 0 ≤ of (fun y y' ↦ w y y' * blockMajorant p p K y y') i j := fun i j ↦
    mul_nonneg (zero_le_one.trans (hw i j)) (blockMajorant_nonneg _ _ _ _ _)
  have hle : ∀ k : ℕ, (of (fun y y' ↦ w y y' * blockMajorant p p K y y') ^ (k + 1)) y y /
      (k + 1) ≤ q ^ (k + 1) / (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (pow_apply_le_pow hw hq _ y) (by positivity)
  rw [← hlog.tsum_eq]
  exact (hlog.summable.of_nonneg_of_le (fun k ↦ div_nonneg (pow_apply_nonneg h0 _ y y)
    (by positivity)) hle).tsum_le_tsum hle hlog.summable

/-- **The anchor bound** (rs19 (R4-24)): `∑_k ‖𝓛_y^{(k)}‖ ≤ #{a | p a = y} (-log (1 - q))`,
independently of the number of blocks. -/
theorem tsum_norm_anchoredTraceLogTerm_le (hq1 : q < 1) (y : Y) :
    ∑' k, ‖anchoredTraceLogTerm p K y k‖ ≤
      (univ.filter fun a ↦ p a = y).card * -Real.log (1 - q) := by
  have hs := summable_norm_anchoredTraceLogTerm hw hq hq1 y
  have hq0 := nonneg_of_sum_mul_blockMajorant_le hw hq y
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hq1⟩)).mul_left
    ((univ.filter fun a ↦ p a = y).card : ℝ)
  have hle : ∀ k : ℕ, ‖anchoredTraceLogTerm p K y (k + 1)‖ ≤
      (univ.filter fun a ↦ p a = y).card * (q ^ (k + 1) / (k + 1)) := fun k ↦ by
    rw [← mul_div_assoc]
    exact_mod_cast norm_anchoredTraceLogTerm_le hw hq y (k + 1)
  have h0 : ‖anchoredTraceLogTerm p K y 0‖ = 0 := by simp [anchoredTraceLogTerm]
  rw [hs.tsum_eq_zero_add, h0, zero_add, ← hlog.tsum_eq]
  exact ((summable_nat_add_iff 1).2 hs).tsum_le_tsum hle hlog.summable

/-- **The tail of long walks** (rs19 (R4-24)): the closed walks with at least `m₀ ≥ 1` steps
contribute at most `#{a | p a = y} q^{m₀} / (m₀ (1 - q))`. -/
theorem tsum_norm_anchoredTraceLogTerm_add_le (hq1 : q < 1) (y : Y) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    ∑' k, ‖anchoredTraceLogTerm p K y (k + m₀)‖ ≤
      (univ.filter fun a ↦ p a = y).card * q ^ m₀ / (m₀ * (1 - q)) := by
  have hs := (summable_nat_add_iff m₀).2 (summable_norm_anchoredTraceLogTerm hw hq hq1 y)
  have hq0 := nonneg_of_sum_mul_blockMajorant_le hw hq y
  have hm : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hg := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left
    ((univ.filter fun a ↦ p a = y).card * q ^ m₀ / m₀))
  have hle : ∀ k : ℕ, ‖anchoredTraceLogTerm p K y (k + m₀)‖ ≤
      (univ.filter fun a ↦ p a = y).card * q ^ m₀ / m₀ * q ^ k := fun k ↦ by
    refine (norm_anchoredTraceLogTerm_le hw hq y (k + m₀)).trans ?_
    have hnum : 0 ≤ ((univ.filter fun a ↦ p a = y).card : ℝ) * q ^ (k + m₀) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)
    calc ((univ.filter fun a ↦ p a = y).card : ℝ) * q ^ (k + m₀) / ((k + m₀ : ℕ) : ℝ)
        ≤ ((univ.filter fun a ↦ p a = y).card : ℝ) * q ^ (k + m₀) / m₀ :=
          div_le_div_of_nonneg_left hnum hm (by
            push_cast
            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      _ = _ := by rw [pow_add]; ring
  calc ∑' k, ‖anchoredTraceLogTerm p K y (k + m₀)‖
      ≤ (univ.filter fun a ↦ p a = y).card * q ^ m₀ / m₀ * (1 - q)⁻¹ :=
        hs.tsum_le_tsum hle hg.summable |>.trans_eq hg.tsum_eq
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv]
      ring

theorem summable_anchoredTraceLogTerm (hq1 : q < 1) (y : Y) :
    Summable (anchoredTraceLogTerm p K y) :=
  (summable_norm_anchoredTraceLogTerm hw hq hq1 y).of_norm

/-- `‖𝓛_y‖ ≤ #{a | p a = y} (-log (1 - q))`. -/
theorem norm_anchoredTraceLog_le (hq1 : q < 1) (y : Y) :
    ‖anchoredTraceLog p K y‖ ≤ (univ.filter fun a ↦ p a = y).card * -Real.log (1 - q) :=
  (norm_tsum_le_tsum_norm (summable_norm_anchoredTraceLogTerm hw hq hq1 y)).trans
    (tsum_norm_anchoredTraceLogTerm_le hw hq hq1 y)

omit [DecidableEq m] in
open scoped Matrix.Norms.Operator in
/-- The weighted block row bound (rs19 (R4-22)) bounds the row-sum norm by `q`, hence the
spectral radius of `K` is `< 1`. -/
theorem spectralRadius_lt_one_of_sum_mul_blockMajorant_le (hq1 : q < 1) :
    spectralRadius ℂ K < 1 := by
  classical
  refine spectralRadius_lt_one_of_norm_lt_one ?_
  have hrow : ∀ a, ∑ b, ‖K a b‖ ≤ q := fun a ↦ by
    calc ∑ b, ‖K a b‖ = ∑ y', ∑ b ∈ univ.filter (fun b ↦ p b = y'), ‖K a b‖ :=
          (sum_fiberwise _ _ _).symm
      _ ≤ ∑ y', blockMajorant p p K (p a) y' :=
          sum_le_sum fun y' _ ↦ sum_norm_le_blockMajorant p p K rfl y'
      _ ≤ ∑ y', w (p a) y' * blockMajorant p p K (p a) y' := sum_le_sum fun y' _ ↦
          le_mul_of_one_le_left (blockMajorant_nonneg _ _ _ _ _) (hw _ _)
      _ ≤ q := hq (p a)
  rw [linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
  intro a _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
  simp only [coe_nnnorm]
  exact (hrow a).trans_lt hq1

/-- **The anchored expansion of the determinant** (rs19 (R4-23)): under the weighted block row
bound (R4-22) with `q < 1`, `exp (∑_y 𝓛_y) = det (1 + K)`. -/
theorem exp_sum_anchoredTraceLog (hq1 : q < 1) :
    exp (∑ y, anchoredTraceLog p K y) = (1 + K).det := by
  simp only [anchoredTraceLog]
  rw [← exp_tsum_trace_log (spectralRadius_lt_one_of_sum_mul_blockMajorant_le hw hq hq1),
    ← Summable.tsum_finsetSum fun y _ ↦
      summable_anchoredTraceLogTerm hw hq hq1 y]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [anchoredTraceLogTerm]
  rw [← sum_div, ← mul_sum, sum_fiberwise]
  rfl

end Bounds

/-! ### Long walks -/

section LongWalks

/-- **Matrix powers as walk sums**: `(Aᵏ)(i, j)` is the sum, over the index walks
`i → w₀ → ⋯ → w_{k-1} = j`, of the products of their step entries. -/
theorem pow_apply_eq_sum_walk {R : Type*} [CommSemiring R] (A : Matrix m m R) (k : ℕ)
    (i j : m) : (A ^ k) i j = ∑ w : Fin k → m,
      if (Fin.cons i w : Fin (k + 1) → m) (Fin.last k) = j then
        ∏ t : Fin k, A ((Fin.cons i w : Fin (k + 1) → m) t.castSucc) (w t) else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, mul_sum]
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) ↦ m).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun w _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ,
      Fin.cons_succ, ← Fin.succ_last, mul_ite, mul_zero]

/-- The block length `∑_t d (p wₜ) (p wₜ₊₁)` of the index walk `a → w₀ → ⋯ → w_{k-1}`. -/
noncomputable def walkBlockLength (p : m → Y) (d : Y → Y → ℝ) (a : m) {k : ℕ}
    (w : Fin k → m) : ℝ :=
  ∑ t : Fin k, d (p ((Fin.cons a w : Fin (k + 1) → m) t.castSucc)) (p (w t))

/-- **The anchored terms of the long walks**: the closed walks of `k` steps rooted in the block
`y` whose block length is at least `D`. -/
noncomputable def anchoredTraceLogTailTerm (p : m → Y) (K : Matrix m m ℂ) (d : Y → Y → ℝ)
    (D : ℝ) (y : Y) (k : ℕ) : ℂ :=
  (-1) ^ (k + 1) * (∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ w : Fin k → m,
    if (Fin.cons a w : Fin (k + 1) → m) (Fin.last k) = a ∧ D ≤ walkBlockLength p d a w then
      ∏ t : Fin k, K ((Fin.cons a w : Fin (k + 1) → m) t.castSucc) (w t) else 0) / k

variable {p : m → Y} {K : Matrix m m ℂ} {d : Y → Y → ℝ} {D δ q : ℝ}

omit [Fintype Y] in
/-- For `D ≤ 0` and `d ≥ 0` every walk is long: the tail is the whole anchored term. -/
theorem anchoredTraceLogTailTerm_of_nonpos (hd : ∀ y y', 0 ≤ d y y') (hD : D ≤ 0) (y : Y)
    (k : ℕ) : anchoredTraceLogTailTerm p K d D y k = anchoredTraceLogTerm p K y k := by
  have h (a : m) : (∑ w : Fin k → m,
      if (Fin.cons a w : Fin (k + 1) → m) (Fin.last k) = a ∧ D ≤ walkBlockLength p d a w then
        ∏ t : Fin k, K ((Fin.cons a w : Fin (k + 1) → m) t.castSucc) (w t) else 0) =
      (K ^ k) a a := by
    rw [pow_apply_eq_sum_walk]
    refine sum_congr rfl fun w _ ↦ ?_
    have h : D ≤ walkBlockLength p d a w := hD.trans (sum_nonneg fun t _ ↦ hd _ _)
    simp only [h, and_true]
  simp only [anchoredTraceLogTailTerm, anchoredTraceLogTerm, h]

omit [Fintype Y] [DecidableEq m] in
/-- The block row sums of the weighted index matrix `e^{δ d(p a, p b)} ‖K a b‖`. -/
theorem blockMajorant_expWeight_le (y y' : Y) :
    blockMajorant p p (of fun a b ↦ Real.exp (δ * d (p a) (p b)) * ‖K a b‖) y y' ≤
      Real.exp (δ * d y y') * blockMajorant p p K y y' := by
  refine blockMajorant_le (mul_nonneg (Real.exp_pos _).le (blockMajorant_nonneg _ _ _ _ _))
    fun a ha ↦ ?_
  calc ∑ b ∈ univ.filter (fun b ↦ p b = y'), ‖Real.exp (δ * d (p a) (p b)) * ‖K a b‖‖
      = Real.exp (δ * d y y') * ∑ b ∈ univ.filter (fun b ↦ p b = y'), ‖K a b‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun b hb ↦ ?_
        rw [(mem_filter.1 hb).2, ha, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_norm]
    _ ≤ Real.exp (δ * d y y') * blockMajorant p p K y y' :=
        mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p p K ha y') (Real.exp_pos _).le
/-- **The long walks are exponentially small** (rs19 (R4-24), the tail in the step-length sum):
for `δ ≥ 0`, the closed walks of `k + 1` steps rooted in `y` of block length at least `D` are at
most `#{a | p a = y} e^{-δ D} (aᵏ⁺¹)(y, y) / (k + 1)`, `a = e^{δ d} |K|`. -/
theorem norm_anchoredTraceLogTailTerm_succ_le (hδ : 0 ≤ δ) (y : Y) (k : ℕ) :
    ‖anchoredTraceLogTailTerm p K d D y (k + 1)‖ ≤ (univ.filter fun a ↦ p a = y).card *
      (Real.exp (-(δ * D)) * (of (fun y y' ↦ Real.exp (δ * d y y') * blockMajorant p p K y y') ^
        (k + 1)) y y) / (k + 1) := by
  set Kw : Matrix m m ℝ := of fun a b ↦ Real.exp (δ * d (p a) (p b)) * ‖K a b‖ with hKw
  have hKw0 : ∀ a b, 0 ≤ Kw a b := fun a b ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hanchor (a : m) (ha : p a = y) : ‖∑ w : Fin (k + 1) → m,
      (if (Fin.cons a w : Fin (k + 2) → m) (Fin.last (k + 1)) = a ∧
          D ≤ walkBlockLength p d a w then
        ∏ t : Fin (k + 1), K ((Fin.cons a w : Fin (k + 2) → m) t.castSucc) (w t) else 0)‖ ≤
      Real.exp (-(δ * D)) * (of (fun y y' ↦ Real.exp (δ * d y y') * blockMajorant p p K y y') ^
        (k + 1)) y y := by
    calc _ ≤ ∑ w : Fin (k + 1) → m, Real.exp (-(δ * D)) *
          (if (Fin.cons a w : Fin (k + 2) → m) (Fin.last (k + 1)) = a then
            ∏ t : Fin (k + 1), Kw ((Fin.cons a w : Fin (k + 2) → m) t.castSucc) (w t) else 0) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun w _ ↦ ?_)
          split_ifs with h1 h2 h2
          · rw [norm_prod]
            have hprod : ∏ t : Fin (k + 1), Kw ((Fin.cons a w : Fin (k + 2) → m) t.castSucc) (w t) =
                Real.exp (δ * walkBlockLength p d a w) *
                  ∏ t : Fin (k + 1), ‖K ((Fin.cons a w : Fin (k + 2) → m) t.castSucc) (w t)‖ := by
              simp only [hKw, of_apply, prod_mul_distrib, walkBlockLength, mul_sum, Real.exp_sum]
            rw [hprod, ← mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_left (prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.one_le_exp ?_)
            nlinarith [mul_le_mul_of_nonneg_left h1.2 hδ]
          · exact absurd h1.1 h2
          · rw [norm_zero]
            exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ ↦ hKw0 _ _)
          · simp
      _ = Real.exp (-(δ * D)) * (Kw ^ (k + 1)) a a := by
          rw [pow_apply_eq_sum_walk, mul_sum]
      _ ≤ _ := by
          gcongr
          calc (Kw ^ (k + 1)) a a ≤ ∑ b ∈ univ.filter (fun b ↦ p b = y), ‖(Kw ^ (k + 1)) a b‖ :=
                (Real.le_norm_self _).trans (single_le_sum (f := fun b ↦ ‖(Kw ^ (k + 1)) a b‖)
                  (fun _ _ ↦ norm_nonneg _) (mem_filter.2 ⟨mem_univ a, ha⟩))
            _ ≤ blockMajorant p p (Kw ^ (k + 1)) y y := sum_norm_le_blockMajorant p p _ ha y
            _ ≤ (of (blockMajorant p p Kw) ^ (k + 1)) y y := blockMajorant_pow_le p Kw (k + 1) y y
            _ ≤ _ := pow_apply_le_pow_apply_of_le (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _)
                (fun i j ↦ blockMajorant_expWeight_le i j) (k + 1) y y
  rw [anchoredTraceLogTailTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  push_cast
  rw [show ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (k + 1)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    fun a ha ↦ hanchor a (mem_filter.1 ha).2).trans_eq (nsmul_eq_mul _ _))) (by positivity)

/-- **The anchored long-walk tail** (rs19 (R4-24)): for `δ, d ≥ 0` and weighted block row sums
`∑_{y'} e^{δ d(y, y')} |K|(y, y') ≤ q < 1`, the closed walks rooted in `y` of block length at least
`D` contribute at most `#{a | p a = y} e^{-δ D} (-log (1 - q))` in absolute value. -/
theorem tsum_norm_anchoredTraceLogTailTerm_le (hδ : 0 ≤ δ) (hd : ∀ y y', 0 ≤ d y y')
    (hq : ∀ y, ∑ y', Real.exp (δ * d y y') * blockMajorant p p K y y' ≤ q) (hq1 : q < 1)
    (y : Y) : ∑' k, ‖anchoredTraceLogTailTerm p K d D y k‖ ≤
      (univ.filter fun a ↦ p a = y).card * (Real.exp (-(δ * D)) * -Real.log (1 - q)) := by
  have hw : ∀ y y', 1 ≤ Real.exp (δ * d y y') := fun y y' ↦
    Real.one_le_exp (mul_nonneg hδ (hd y y'))
  set M : Matrix Y Y ℝ := of (fun y y' ↦ Real.exp (δ * d y y') * blockMajorant p p K y y')
  have ha0 : ∀ i j, 0 ≤ M i j := fun i j ↦
    mul_nonneg (Real.exp_pos _).le (blockMajorant_nonneg _ _ _ _ _)
  have hq0 := nonneg_of_sum_mul_blockMajorant_le hw hq y
  have hsum : Summable fun k : ℕ ↦ (M ^ (k + 1)) y y / (k + 1) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hq1⟩)).summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (pow_apply_nonneg ha0 _ y y) (by positivity))
      fun k ↦ div_le_div_of_nonneg_right (pow_apply_le_pow hw hq _ y) (by positivity)
  set r : ℝ := Nat.cast (univ.filter fun a ↦ p a = y).card with hr_def
  have hle : ∀ k : ℕ, ‖anchoredTraceLogTailTerm p K d D y (k + 1)‖ ≤
      r * Real.exp (-(δ * D)) * ((M ^ (k + 1)) y y / (k + 1)) := fun k ↦ by
    have h := norm_anchoredTraceLogTailTerm_succ_le (p := p) (K := K) (d := d) (D := D) hδ y k
    rw [mul_assoc, mul_div_assoc', mul_div_assoc']
    exact_mod_cast h
  have h0 : ‖anchoredTraceLogTailTerm p K d D y 0‖ = 0 := by simp [anchoredTraceLogTailTerm]
  have hs : Summable fun k ↦ ‖anchoredTraceLogTailTerm p K d D y k‖ :=
    (summable_nat_add_iff 1).1 ((hsum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle)
  rw [hs.tsum_eq_zero_add, h0, zero_add]
  calc ∑' k, ‖anchoredTraceLogTailTerm p K d D y (k + 1)‖
      ≤ ∑' k : ℕ, r * Real.exp (-(δ * D)) * ((M ^ (k + 1)) y y / (k + 1)) :=
        ((summable_nat_add_iff 1).2 hs).tsum_le_tsum hle (hsum.mul_left _)
    _ = r * Real.exp (-(δ * D)) * ∑' k : ℕ, (M ^ (k + 1)) y y / (k + 1) := tsum_mul_left
    _ ≤ r * (Real.exp (-(δ * D)) * -Real.log (1 - q)) := by
        rw [mul_assoc]
        have hr : 0 ≤ r := by positivity
        gcongr
        exact tsum_pow_apply_div_le hw hq hq1 y

end LongWalks

end Matrix
