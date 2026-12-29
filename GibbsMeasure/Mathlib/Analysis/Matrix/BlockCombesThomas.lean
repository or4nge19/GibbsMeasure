/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas

/-!
# Exponential conjugation in block norms

Let the rows and columns of `A : Matrix m n 𝕜` be grouped into blocks by `p : m → Y` and
`q : n → Y`, let `D ≥ 0` be a distance of the blocks, and let `𝒩_ν(A)` be the `ℓ²` block Schur
norm of `A` for the weight `e^{ν D}` (`Matrix.blockSchurNorm`, `Matrix.expWeight`, scope
`Matrix.Norms.L2Operator`). Conjugate `A` by the exponentials of `a : m → ℝ` and `b : n → ℝ`,
which differ by at most `t κ` from corner values `Φ : Y → ℝ` of their blocks, with `Φ`
`t`-Lipschitz for `D`. For `0 ≤ t ≤ ν / 2` and `ν > 0`,

  `‖e^a A e^{-b} - A‖ ≤ t c_ν 𝒩_ν(A)`,  `c_ν = e^{2κν} (2κ + 2/ν)`

(`Matrix.l2_opNorm_exp_conj_sub_le_blockSchurNorm`). With `κ = d` this is the estimate (25.11) of
rs17 for a weight that is `t`-Lipschitz for `D` and oscillates by at most `t d` in each cell; the
cell geometry giving these two hypotheses is not part of this file.

The proof is blockwise: the block `(y, y')` of `e^a A e^{-b} - A` is
`e^{Φ y - Φ y'} u (1_y A 1_{y'}) v - 1_y A 1_{y'}` with diagonal factors `u`, `v` within
`e^{t κ} - 1` of the identity, so its `ℓ²` norm is at most `(e^{t (D + 2κ)} - 1) |A|(y, y')`
(`Matrix.l2_opNorm_smul_diagonal_mul_mul_diagonal_sub_le`, by telescoping); then
`e^{t (D + 2κ)} - 1 ≤ t c_ν e^{ν D}` (`Real.exp_mul_add_sub_one_le`, from `e^u - 1 ≤ u e^u` and
`(r + 2κ) e^{-ν r / 2} ≤ 2κ + 2/ν`), and the block Schur test
(`Matrix.l2_opNorm_le_sqrt_mul_of_blockNorm_row_col_sum_le`). The block norms are operator norms
throughout; they are not replaced by sums of entries.

For a form in the scaled norm `∑ ‖v‖² / σ²`, the conjugation cost of `A` is the operator norm of
the conjugation error of `σ A σ`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_l2_opNorm`), hence at most
`t c_ν 𝒩_ν(σ A σ) ∑ ‖v‖² / σ²`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm`): the nonlocal projection term
of rs17 (25.14), with `σ` the scale.

**The block form of the second-order cost** (rs17 (25.12)),
`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_blockNorm`: for a Hermitian `A`
and a weight `φ ∘ p` constant on blocks,
`|Re ⟨v, e^{φ p} A e^{-φ p} v⟩ - Re ⟨v, A v⟩| ≤ s ∑ Γ(p i) ‖v i‖²` from the block row sums
`∑_{y'} (cosh (φ y - φ y') - 1) |A|(y, y') ≤ s Γ y`; the entrywise form is
`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_weighted`.

For weights constant on each block the cost improves to
`t / (exp 1 * (ν - t)) * 𝒩_ν(A)` for every `0 ≤ t < ν`
(`Matrix.l2_opNorm_exp_conj_sub_le_blockSchurNorm_of_lt`). This gives the inverse
rate `min (ν/2) (exp(1) ν/(4 C N))` with constant `2 C` when the lower bound
is `C⁻¹` and `𝒩_ν(B) ≤ N`, independently of the block dimensions
(`Matrix.l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_expWeight_le`).

The entrywise conjugation of `Mathlib/Analysis/Matrix/CombesThomas.lean`
(`Matrix.mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec`) bounds the conjugation error by the
entrywise Schur norm with the constant `ε / (δ - ε)`; it is not the same statement.

## References

* rs17 `solution-r7.md`, §25.4, (25.11), (25.12).
-/

@[expose] public section

open Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace Real

/-- Exponential conjugation with block oscillation at every rate `0 ≤ t < ν`.
The tangent estimate at `1` retains the factor `exp 1` in the denominator. -/
theorem exp_mul_add_sub_one_le_of_lt {D κ t ν : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) (htν : t < ν) :
    exp (t * (D + 2 * κ)) - 1 ≤
      t * (exp (2 * κ * ν) * (2 * κ + 1 / (exp 1 * (ν - t)))) * exp (ν * D) := by
  have hd : 0 < ν - t := sub_pos.2 htν
  have h1 : exp (t * (D + 2 * κ)) - 1 ≤
      t * (D + 2 * κ) * exp (t * (D + 2 * κ)) := by
    have he : exp (-(t * (D + 2 * κ))) * exp (t * (D + 2 * κ)) = 1 := by
      rw [← exp_add]; simp
    nlinarith [add_one_le_exp (-(t * (D + 2 * κ))), exp_pos (t * (D + 2 * κ))]
  have h2 : D ≤ 1 / (exp 1 * (ν - t)) * exp ((ν - t) * D) := by
    have he : D ≤ exp ((ν - t) * D - 1) / (ν - t) := by
      rw [le_div_iff₀ hd]
      linarith [add_one_le_exp ((ν - t) * D - 1)]
    refine he.trans_eq ?_
    rw [exp_sub]
    field_simp
  have h3 : D + 2 * κ ≤ (2 * κ + 1 / (exp 1 * (ν - t))) * exp ((ν - t) * D) := by
    have he : 1 ≤ exp ((ν - t) * D) := one_le_exp (mul_nonneg hd.le hD)
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * κ)]
  have h4 : exp (2 * κ * t) ≤ exp (2 * κ * ν) := by gcongr
  calc
    _ ≤ t * (D + 2 * κ) * exp (t * (D + 2 * κ)) := h1
    _ = t * (D + 2 * κ) * (exp (t * D) * exp (2 * κ * t)) := by
      rw [← exp_add]; congr 2; ring
    _ ≤ t * ((2 * κ + 1 / (exp 1 * (ν - t))) * exp ((ν - t) * D)) *
        (exp (t * D) * exp (2 * κ * ν)) := by gcongr
    _ = _ := by
      rw [show ν * D = (ν - t) * D + t * D by ring, exp_add]
      ring

/-- **The scalar inequality of the block conjugation**: for `D, κ ≥ 0`, `ν > 0` and
`0 ≤ t ≤ ν / 2`, `e^{t (D + 2κ)} - 1 ≤ t e^{2κν} (2κ + 2/ν) e^{ν D}`. -/
theorem exp_mul_add_sub_one_le {D κ t ν : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (htν : t ≤ ν / 2) (hν : 0 < ν) :
    exp (t * (D + 2 * κ)) - 1 ≤ t * (exp (2 * κ * ν) * (2 * κ + 2 / ν)) * exp (ν * D) := by
  have hden : 0 < ν - t := by linarith
  have hcost : 1 / (exp 1 * (ν - t)) ≤ 2 / ν := by
    calc
      _ ≤ 1 / (ν - t) := by
        gcongr
        exact le_mul_of_one_le_left hden.le (one_le_exp (by norm_num))
      _ ≤ 1 / (ν / 2) := by gcongr; linarith
      _ = 2 / ν := by ring
  refine (exp_mul_add_sub_one_le_of_lt (ν := ν) hD hκ ht (by linarith)).trans ?_
  gcongr

end Real

namespace Matrix

variable {Y m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [DecidableEq Y] [RCLike 𝕜]

/-- **A diagonal near the identity**: `‖diag u - 1‖ ≤ C` if every `‖u i - 1‖ ≤ C`. -/
theorem l2_opNorm_diagonal_sub_one_le {u : m → 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i, ‖u i - 1‖ ≤ C) : ‖diagonal u - 1‖ ≤ C := by
  rw [← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ hu i

/-- **The block conjugation, one block**: if the diagonal factors are within `e^o - 1` of the
identity, then `‖e^c (diag u) X (diag v) - X‖ ≤ (e^{|c| + 2 o} - 1) ‖X‖`. -/
theorem l2_opNorm_smul_diagonal_mul_mul_diagonal_sub_le (X : Matrix m n 𝕜) {u : m → 𝕜}
    {v : n → 𝕜} {c o : ℝ} (ho : 0 ≤ o) (hu : ∀ i, ‖u i - 1‖ ≤ Real.exp o - 1)
    (hv : ∀ j, ‖v j - 1‖ ≤ Real.exp o - 1) :
    ‖(Real.exp c : 𝕜) • (diagonal u * X * diagonal v) - X‖ ≤
      (Real.exp (|c| + 2 * o) - 1) * ‖X‖ := by
  have hF : 0 ≤ Real.exp o - 1 := by linarith [Real.add_one_le_exp o]
  have hu' := l2_opNorm_diagonal_sub_one_le hF hu
  have hv' := l2_opNorm_diagonal_sub_one_le hF hv
  have hv1 : ‖(diagonal v : Matrix n n 𝕜)‖ ≤ Real.exp o := by
    have h := norm_add_le (diagonal v - 1) (1 : Matrix n n 𝕜)
    rw [sub_add_cancel] at h
    linarith [l2_opNorm_one_le (𝕜 := 𝕜) (n := n)]
  have he : ‖(Real.exp c : 𝕜)‖ = Real.exp c := by
    rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos c)]
  have he1 : ‖(Real.exp c : 𝕜) - 1‖ ≤ Real.exp |c| - 1 := by
    rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
    exact Real.abs_exp_sub_one_le_exp_abs_sub_one c
  have hc : Real.exp c ≤ Real.exp |c| := Real.exp_le_exp.2 (le_abs_self c)
  have hid : (Real.exp c : 𝕜) • (diagonal u * X * diagonal v) - X =
      (Real.exp c : 𝕜) • ((diagonal u - 1) * X * diagonal v) +
        (Real.exp c : 𝕜) • (X * (diagonal v - 1)) + ((Real.exp c : 𝕜) - 1) • X := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      smul_sub, smul_sub, sub_smul, one_smul]
    abel
  have hX := norm_nonneg X
  have hE := Real.exp_pos |c|
  rw [hid]
  calc ‖(Real.exp c : 𝕜) • ((diagonal u - 1) * X * diagonal v) +
        (Real.exp c : 𝕜) • (X * (diagonal v - 1)) + ((Real.exp c : 𝕜) - 1) • X‖
      ≤ Real.exp c * (‖diagonal u - 1‖ * ‖X‖ * ‖(diagonal v : Matrix n n 𝕜)‖) +
          Real.exp c * (‖X‖ * ‖diagonal v - 1‖) + ‖(Real.exp c : 𝕜) - 1‖ * ‖X‖ := by
        refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
        · rw [norm_smul, he]
          exact mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))) (Real.exp_pos c).le
        · rw [norm_smul, he]
          exact mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (Real.exp_pos c).le
        · rw [norm_smul]
    _ ≤ Real.exp |c| * ((Real.exp o - 1) * ‖X‖ * Real.exp o) +
          Real.exp |c| * (‖X‖ * (Real.exp o - 1)) + (Real.exp |c| - 1) * ‖X‖ := by
        gcongr
    _ = (Real.exp (|c| + 2 * o) - 1) * ‖X‖ := by
        rw [show |c| + 2 * o = |c| + o + o by ring, Real.exp_add, Real.exp_add]
        ring

/-- Exponential conjugation with block oscillation for `0 ≤ t < ν`, retaining the
factor `exp 1` in the distance cost. With zero block oscillation the error is
`t / (exp 1 * (ν - t)) * 𝒩_ν(A)`, without a loss from the block dimensions. -/
theorem l2_opNorm_exp_conj_sub_le_blockSchurNorm_of_lt [Fintype Y] {p : m → Y} {q : n → Y}
    {D : Y → Y → ℝ} (hD : ∀ y y', 0 ≤ D y y') {Φ : Y → ℝ} {a : m → ℝ} {b : n → ℝ}
    {t κ ν : ℝ} (ht : 0 ≤ t) (htν : t < ν) (hκ : 0 ≤ κ)
    (hΦ : ∀ y y', |Φ y - Φ y'| ≤ t * D y y') (ha : ∀ i, |a i - Φ (p i)| ≤ t * κ)
    (hb : ∀ j, |b j - Φ (q j)| ≤ t * κ) (A : Matrix m n 𝕜) :
    ‖diagonal (fun i ↦ (Real.exp (a i) : 𝕜)) * A * diagonal (fun j ↦ (Real.exp (-b j) : 𝕜)) -
        A‖ ≤ t * (Real.exp (2 * κ * ν) * (2 * κ + 1 / (Real.exp 1 * (ν - t)))) *
      blockSchurNorm (expWeight ν D) p q A := by
  set c₀ := t * (Real.exp (2 * κ * ν) * (2 * κ + 1 / (Real.exp 1 * (ν - t)))) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set E := diagonal (fun i ↦ (Real.exp (a i) : 𝕜)) * A *
    diagonal (fun j ↦ (Real.exp (-b j) : 𝕜)) - A with hE
  have htκ : 0 ≤ t * κ := mul_nonneg ht hκ
  have hblock (y y' : Y) :
      blockNorm p q E y y' ≤ c₀ * (Real.exp (ν * D y y') * blockNorm p q A y y') := by
    set u : m → 𝕜 := fun i ↦ if p i = y then (Real.exp (a i - Φ y) : 𝕜) else 1 with hu
    set v : n → 𝕜 := fun j ↦ if q j = y' then (Real.exp (Φ y' - b j) : 𝕜) else 1 with hv
    have hEq : blockIndicator p q E y y' = (Real.exp (Φ y - Φ y') : 𝕜) •
        (diagonal u * blockIndicator p q A y y' * diagonal v) - blockIndicator p q A y y' := by
      ext i j
      simp only [hE, hu, hv, blockIndicator_apply, Matrix.sub_apply, Matrix.smul_apply,
        mul_diagonal, diagonal_mul, smul_eq_mul]
      by_cases hi : p i = y <;> by_cases hj : q j = y' <;> simp only [hi, hj, and_true,
        and_false, ↓reduceIte, mul_zero, zero_mul, sub_zero]
      have key : Real.exp (Φ y - Φ y') * Real.exp (a i - Φ y) * Real.exp (Φ y' - b j) =
          Real.exp (a i) * Real.exp (-b j) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
      have key' : (Real.exp (Φ y - Φ y') : 𝕜) * (Real.exp (a i - Φ y) : 𝕜) *
          (Real.exp (Φ y' - b j) : 𝕜) = (Real.exp (a i) : 𝕜) * (Real.exp (-b j) : 𝕜) := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : 𝕜)) key
      linear_combination (-A i j) * key'
    have hu1 (i : m) : ‖u i - 1‖ ≤ Real.exp (t * κ) - 1 := by
      by_cases hi : p i = y
      · simp only [hu]
        rw [ite_eq_left hi, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
        refine (Real.abs_exp_sub_one_le_exp_abs_sub_one _).trans ?_
        have := ha i
        rw [hi] at this
        linarith [Real.exp_le_exp.2 this]
      · simp only [hu]
        rw [ite_eq_right hi, sub_self, norm_zero]
        linarith [Real.add_one_le_exp (t * κ)]
    have hv1 (j : n) : ‖v j - 1‖ ≤ Real.exp (t * κ) - 1 := by
      by_cases hj : q j = y'
      · simp only [hv]
        rw [ite_eq_left hj, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
        refine (Real.abs_exp_sub_one_le_exp_abs_sub_one _).trans ?_
        have := hb j
        rw [hj, abs_sub_comm] at this
        linarith [Real.exp_le_exp.2 this]
      · simp only [hv]
        rw [ite_eq_right hj, sub_self, norm_zero]
        linarith [Real.add_one_le_exp (t * κ)]
    have h1 := l2_opNorm_smul_diagonal_mul_mul_diagonal_sub_le (c := Φ y - Φ y')
      (blockIndicator p q A y y') htκ hu1 hv1
    rw [← hEq] at h1
    have h2 : Real.exp (|Φ y - Φ y'| + 2 * (t * κ)) - 1 ≤ c₀ * Real.exp (ν * D y y') := by
      refine le_trans ?_ (Real.exp_mul_add_sub_one_le_of_lt (hD y y') hκ ht htν)
      have := hΦ y y'
      linarith [Real.exp_le_exp.2 (show |Φ y - Φ y'| + 2 * (t * κ) ≤ t * (D y y' + 2 * κ) by
        nlinarith)]
    calc blockNorm p q E y y' ≤ (Real.exp (|Φ y - Φ y'| + 2 * (t * κ)) - 1) *
          blockNorm p q A y y' := h1
      _ ≤ c₀ * Real.exp (ν * D y y') * blockNorm p q A y y' :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = c₀ * (Real.exp (ν * D y y') * blockNorm p q A y y') := by ring
  have h0 (X : Matrix m n 𝕜) : 0 ≤ ‖X‖ := norm_nonneg X
  set N := (blockSchurNorm (expWeight ν D) p q A : ℝ) with hN
  have hrow (y : Y) : ∑ y', blockNorm p q E y y' ≤ c₀ * N := by
    refine (sum_le_sum fun y' _ ↦ hblock y y').trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc₀0
    simpa only [coe_expWeight] using
      sum_mul_blockNorm_le_blockSchurNorm (w := expWeight ν D) h0 p q A y
  have hcol (y' : Y) : ∑ y, blockNorm p q E y y' ≤ c₀ * N := by
    refine (sum_le_sum fun y _ ↦ hblock y y').trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc₀0
    simpa only [coe_expWeight] using
      sum_mul_blockNorm_le_blockSchurNorm' (w := expWeight ν D) h0 p q A y'
  have hN0 : 0 ≤ c₀ * N := mul_nonneg hc₀0 (NNReal.coe_nonneg _)
  refine (l2_opNorm_le_sqrt_mul_of_blockNorm_row_col_sum_le hN0 hN0 hrow hcol).trans ?_
  rw [Real.sqrt_mul_self hN0]

/-- **Exponential conjugation in block norms** (rs17 (25.11)). If `|a i - Φ (p i)| ≤ t κ`,
`|b j - Φ (q j)| ≤ t κ`, `|Φ y - Φ y'| ≤ t D(y, y')`, `D ≥ 0`, `ν > 0` and `0 ≤ t ≤ ν / 2`, then
`‖e^a A e^{-b} - A‖ ≤ t e^{2κν} (2κ + 2/ν) 𝒩_ν(A)` for the `ℓ²` block Schur norm of weight
`e^{ν D}`. -/
theorem l2_opNorm_exp_conj_sub_le_blockSchurNorm [Fintype Y] {p : m → Y} {q : n → Y}
    {D : Y → Y → ℝ} (hD : ∀ y y', 0 ≤ D y y') {Φ : Y → ℝ} {a : m → ℝ} {b : n → ℝ}
    {t κ ν : ℝ} (ht : 0 ≤ t) (htν : t ≤ ν / 2) (hν : 0 < ν) (hκ : 0 ≤ κ)
    (hΦ : ∀ y y', |Φ y - Φ y'| ≤ t * D y y') (ha : ∀ i, |a i - Φ (p i)| ≤ t * κ)
    (hb : ∀ j, |b j - Φ (q j)| ≤ t * κ) (A : Matrix m n 𝕜) :
    ‖diagonal (fun i ↦ (Real.exp (a i) : 𝕜)) * A * diagonal (fun j ↦ (Real.exp (-b j) : 𝕜)) -
        A‖ ≤ t * (Real.exp (2 * κ * ν) * (2 * κ + 2 / ν)) *
      blockSchurNorm (expWeight ν D) p q A := by
  have hden : 0 < ν - t := by linarith
  have hcost : 1 / (Real.exp 1 * (ν - t)) ≤ 2 / ν := by
    calc
      _ ≤ 1 / (ν - t) := by
        gcongr
        exact le_mul_of_one_le_left hden.le (Real.one_le_exp (by norm_num))
      _ ≤ 1 / (ν / 2) := by gcongr; linarith
      _ = 2 / ν := by ring
  refine (l2_opNorm_exp_conj_sub_le_blockSchurNorm_of_lt (ν := ν) hD ht (by linarith)
    hκ hΦ ha hb A).trans ?_
  gcongr


section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A real diagonal scaling moves into the form**: `⟨σ w, X (σ w)⟩ = ⟨w, (σ X σ) w⟩`. -/
theorem star_dotProduct_mulVec_ofReal_mul (X : Matrix ι ι 𝕜) (σ : ι → ℝ) (w : ι → 𝕜) :
    star (fun x ↦ (σ x : 𝕜) * w x) ⬝ᵥ (X *ᵥ fun x ↦ (σ x : 𝕜) * w x) =
      star w ⬝ᵥ ((diagonal (fun x ↦ (σ x : 𝕜)) * X * diagonal (fun x ↦ (σ x : 𝕜))) *ᵥ w) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal,
    mul_diagonal, diagonal_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- **The form of a matrix is bounded by its `ℓ²` operator norm**: `‖⟨w, Y w⟩‖ ≤ ‖Y‖ ∑ ‖w‖²`. -/
theorem norm_star_dotProduct_mulVec_le_l2_opNorm (Y : Matrix ι ι 𝕜) (w : ι → 𝕜) :
    ‖star w ⬝ᵥ (Y *ᵥ w)‖ ≤ ‖Y‖ * ∑ x, ‖w x‖ ^ 2 := by
  have hW : 0 ≤ ∑ x, ‖w x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖star w ⬝ᵥ (Y *ᵥ w)‖ ≤ ∑ x, ‖w x‖ * ‖(Y *ᵥ w) x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ √(∑ x, ‖w x‖ ^ 2) * √(∑ x, ‖(Y *ᵥ w) x‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ x, ‖w x‖ ^ 2) * (‖Y‖ * √(∑ x, ‖w x‖ ^ 2)) := by
        gcongr
        rw [← Real.sqrt_sq (norm_nonneg Y), ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (sum_norm_mulVec_sq_le Y w)
    _ = ‖Y‖ * ∑ x, ‖w x‖ ^ 2 := by
        rw [mul_left_comm, Real.mul_self_sqrt hW]

/-- **The conjugation cost of a form in a scaled norm**: for a positive scaling `σ`,
`|Re ⟨v, e^a A e^{-a} v⟩ - Re ⟨v, A v⟩| ≤ ‖e^a (σ A σ) e^{-a} - σ A σ‖ ∑ ‖v‖² / σ²`. -/
theorem abs_re_dotProduct_exp_conj_mulVec_sub_le_l2_opNorm (A : Matrix ι ι 𝕜) {σ : ι → ℝ}
    (hσ : ∀ x, 0 < σ x) (a : ι → ℝ) (v : ι → 𝕜) :
    |RCLike.re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v))| ≤
      ‖diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) *
          (diagonal (fun x ↦ (σ x : 𝕜)) * A * diagonal (fun x ↦ (σ x : 𝕜))) *
          diagonal (fun x ↦ (Real.exp (-a x) : 𝕜)) -
        diagonal (fun x ↦ (σ x : 𝕜)) * A * diagonal (fun x ↦ (σ x : 𝕜))‖ *
        ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 := by
  set Ea := diagonal (fun x ↦ (Real.exp (a x) : 𝕜))
  set Eb := diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))
  set Dσ := diagonal (fun x ↦ (σ x : 𝕜))
  set w : ι → 𝕜 := fun x ↦ v x / (σ x : 𝕜) with hw
  have hσ0 (x : ι) : (σ x : 𝕜) ≠ 0 := by exact_mod_cast (hσ x).ne'
  have hv : v = fun x ↦ (σ x : 𝕜) * w x := funext fun x ↦ by
    rw [hw, mul_div_cancel₀ _ (hσ0 x)]
  have hcomm : Dσ * (Ea * A * Eb - A) * Dσ = Ea * (Dσ * A * Dσ) * Eb - Dσ * A * Dσ := by
    have h1 : Dσ * Ea = Ea * Dσ := by
      simp only [Dσ, Ea, diagonal_mul_diagonal, mul_comm]
    have h2 : Eb * Dσ = Dσ * Eb := by
      simp only [Dσ, Eb, diagonal_mul_diagonal, mul_comm]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc Dσ * (Ea * A * Eb) * Dσ = (Dσ * Ea) * A * (Eb * Dσ) := by simp only [Matrix.mul_assoc]
      _ = (Ea * Dσ) * A * (Dσ * Eb) := by rw [h1, h2]
      _ = Ea * (Dσ * A * Dσ) * Eb := by simp only [Matrix.mul_assoc]
  have hform : RCLike.re (star v ⬝ᵥ ((Ea * A * Eb) *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v)) =
      RCLike.re (star w ⬝ᵥ ((Ea * (Dσ * A * Dσ) * Eb - Dσ * A * Dσ) *ᵥ w)) := by
    rw [← map_sub, ← dotProduct_sub, ← sub_mulVec, hv, star_dotProduct_mulVec_ofReal_mul, hcomm]
  have hW : ∑ x, ‖w x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 := sum_congr rfl fun x _ ↦ by
    rw [hw, norm_div, RCLike.norm_ofReal, abs_of_pos (hσ x), div_pow]
  rw [hform, ← hW]
  exact (RCLike.abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le_l2_opNorm _ w)

/-- **The conjugation cost of a form in block norms** (the nonlocal term of rs17 (25.14)): under
the hypotheses of `Matrix.l2_opNorm_exp_conj_sub_le_blockSchurNorm` for one block map `p`, and a
positive scaling `σ`, `|Re ⟨v, e^a A e^{-a} v⟩ - Re ⟨v, A v⟩| ≤ t c_ν 𝒩_ν(σ A σ) ∑ ‖v‖² / σ²`. -/
theorem abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm [Fintype Y] {p : ι → Y}
    {D : Y → Y → ℝ} (hD : ∀ y y', 0 ≤ D y y') {Φ : Y → ℝ} {a : ι → ℝ} {t κ ν : ℝ} (ht : 0 ≤ t)
    (htν : t ≤ ν / 2) (hν : 0 < ν) (hκ : 0 ≤ κ) (hΦ : ∀ y y', |Φ y - Φ y'| ≤ t * D y y')
    (ha : ∀ i, |a i - Φ (p i)| ≤ t * κ) (A : Matrix ι ι 𝕜) {σ : ι → ℝ} (hσ : ∀ x, 0 < σ x)
    (v : ι → 𝕜) :
    |RCLike.re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v))| ≤
      t * (Real.exp (2 * κ * ν) * (2 * κ + 2 / ν)) *
        blockSchurNorm (expWeight ν D) p p
          (diagonal (fun x ↦ (σ x : 𝕜)) * A * diagonal (fun x ↦ (σ x : 𝕜))) *
        ∑ x, ‖v x‖ ^ 2 / σ x ^ 2 :=
  (abs_re_dotProduct_exp_conj_mulVec_sub_le_l2_opNorm A hσ a v).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_exp_conj_sub_le_blockSchurNorm hD ht htν hν hκ hΦ ha ha
      _) (sum_nonneg fun x _ ↦ by have := hσ x; positivity))

/-- **Conjugating a Hermitian matrix costs at second order in block norms** (rs17 (25.12), block
form). For a weight `φ ∘ p` constant on the blocks of `p`, if
`∑_{y'} (cosh (φ y - φ y') - 1) |A|(y, y') ≤ s Γ y` for every block `y`, then
`|Re ⟨v, e^{φ p} A e^{-φ p} v⟩ - Re ⟨v, A v⟩| ≤ s ∑ Γ(p i) ‖v i‖²`: pairing the blocks `(y, y')`
and `(y', y)` of the Hermitian `A` leaves `cosh (φ y - φ y') - 1`, and the blocks are estimated
by their `ℓ²` operator norms, never by sums of entries. -/
theorem abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_blockNorm [Fintype Y]
    {p : ι → Y} {A : Matrix ι ι 𝕜} (hH : A.IsHermitian) {φ Γ : Y → ℝ} {s : ℝ}
    (hs : ∀ y, ∑ y', (Real.cosh (φ y - φ y') - 1) * blockNorm p p A y y' ≤ s * Γ y)
    (v : ι → 𝕜) :
    |RCLike.re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ (p x)) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-φ (p x)) : 𝕜))) *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v))| ≤
      s * ∑ x, Γ (p x) * ‖v x‖ ^ 2 := by
  set c : Y → Y → ℝ := fun y y' ↦ Real.cosh (φ y - φ y') - 1 with hc
  set E : Y → Y → ℝ := fun y y' ↦ Real.exp (φ y - φ y') - 1 with hE
  set g : Y → ι → 𝕜 := fun y i ↦ if p i = y then v i else 0 with hg
  set N : Y → ℝ := fun y ↦ √(∑ i, ‖g y i‖ ^ 2) with hN
  set T : Y → Y → ℝ := fun y y' ↦ RCLike.re (star (g y) ⬝ᵥ (A *ᵥ g y')) with hT
  have hc0 (y y' : Y) : 0 ≤ c y y' := by
    simp only [hc]
    linarith [Real.one_le_cosh (φ y - φ y')]
  have hgs (y : Y) : ∀ i, g y i ≠ 0 → p i = y := fun i hi ↦ by
    by_contra h
    exact hi (by simp [hg, h])
  have hgy (y y' : Y) : star (g y) ⬝ᵥ (A *ᵥ g y') =
      ∑ x ∈ univ.filter (fun x ↦ p x = y), ∑ z ∈ univ.filter (fun z ↦ p z = y'),
        star (v x) * (A x z * v z) := by
    simp only [dotProduct, mulVec, Pi.star_apply, hg, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · exact sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    · simp
  -- the conjugation error, block by block
  have hexp : star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ (p x)) : 𝕜)) * A *
      diagonal (fun x ↦ (Real.exp (-φ (p x)) : 𝕜))) *ᵥ v) - star v ⬝ᵥ (A *ᵥ v) =
      ∑ y, ∑ y', (E y y' : 𝕜) * (star (g y) ⬝ᵥ (A *ᵥ g y')) := by
    calc star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ (p x)) : 𝕜)) * A *
          diagonal (fun x ↦ (Real.exp (-φ (p x)) : 𝕜))) *ᵥ v) - star v ⬝ᵥ (A *ᵥ v)
        = ∑ x, ∑ z, (E (p x) (p z) : 𝕜) * (star (v x) * (A x z * v z)) := by
          rw [← dotProduct_sub, ← sub_mulVec]
          simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ ?_
          simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hE]
          rw [show Real.exp (φ (p x) - φ (p z)) = Real.exp (φ (p x)) * Real.exp (-φ (p z)) by
            rw [← Real.exp_add, sub_eq_add_neg]]
          push_cast
          ring
      _ = ∑ y, ∑ x ∈ univ.filter (fun x ↦ p x = y), ∑ y',
            ∑ z ∈ univ.filter (fun z ↦ p z = y'), (E y y' : 𝕜) * (star (v x) * (A x z * v z)) := by
          rw [← Finset.sum_fiberwise univ p]
          refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_fiberwise univ p]
          refine sum_congr rfl fun y' _ ↦ sum_congr rfl fun z hz ↦ ?_
          rw [(mem_filter.1 hx).2, (mem_filter.1 hz).2]
      _ = ∑ y, ∑ y', (E y y' : 𝕜) * (star (g y) ⬝ᵥ (A *ᵥ g y')) := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun y' _ ↦ ?_
          rw [hgy, mul_sum]
          exact sum_congr rfl fun x _ ↦ by rw [mul_sum]
  -- the Hermitian pairing
  have hTs (y y' : Y) : T y y' = T y' y := by
    simp only [hT]
    rw [star_dotProduct (v := g y') (w := A *ᵥ g y), star_mulVec, ← dotProduct_mulVec, hH.eq,
      RCLike.star_def, RCLike.conj_re]
  have hEc (y y' : Y) : E y y' + E y' y = 2 * c y y' := by
    simp only [hE, hc, Real.cosh_eq, neg_sub]
    ring
  have hre : RCLike.re (∑ y, ∑ y', (E y y' : 𝕜) * (star (g y) ⬝ᵥ (A *ᵥ g y'))) =
      ∑ y, ∑ y', c y y' * T y y' := by
    simp only [map_sum, RCLike.re_ofReal_mul]
    have h2 : ∑ y, ∑ y', E y y' * T y y' = ∑ y, ∑ y', E y' y * T y y' := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by rw [hTs y' y]
    have h3 : ∑ y, ∑ y', (E y y' + E y' y) * T y y' = 2 * ∑ y, ∑ y', c y y' * T y y' := by
      simp only [hEc, mul_sum, mul_assoc]
    have h4 : ∑ y, ∑ y', (E y y' + E y' y) * T y y' =
        ∑ y, ∑ y', E y y' * T y y' + ∑ y, ∑ y', E y' y * T y y' := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [← sum_add_distrib]; simp only [add_mul]
    linarith
  have hTle (y y' : Y) : |T y y'| ≤ blockNorm p p A y y' * (N y * N y') :=
    (RCLike.abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le_l2_blockNorm A (hgs y) (hgs y'))
  have hsymm (y y' : Y) : c y y' * blockNorm p p A y y' = c y' y * blockNorm p p A y' y := by
    have hcs : c y y' = c y' y := by
      simp only [hc]
      rw [← Real.cosh_neg, neg_sub]
    rw [hcs, ← l2_blockNorm_conjTranspose p p A y y', hH.eq]
  have hN2 (y : Y) : N y ^ 2 = ∑ i, ‖g y i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc |RCLike.re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (φ (p x)) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-φ (p x)) : 𝕜))) *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v))|
      = |∑ y, ∑ y', c y y' * T y y'| := by rw [← map_sub, hexp, hre]
    _ ≤ ∑ y, ∑ y', c y y' * (blockNorm p p A y y' * (N y * N y')) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y' _ ↦ ?_))
        rw [abs_mul, abs_of_nonneg (hc0 y y')]
        exact mul_le_mul_of_nonneg_left (hTle y y') (hc0 y y')
    _ ≤ ∑ y, ∑ y', (c y y' * blockNorm p p A y y' * N y ^ 2 +
          c y y' * blockNorm p p A y y' * N y' ^ 2) / 2 := by
        refine sum_le_sum fun y _ ↦ sum_le_sum fun y' _ ↦ ?_
        have h0 : 0 ≤ c y y' * blockNorm p p A y y' := mul_nonneg (hc0 y y') (norm_nonneg _)
        nlinarith [mul_nonneg h0 (sq_nonneg (N y - N y'))]
    _ = ∑ y, (∑ y', c y y' * blockNorm p p A y y') * N y ^ 2 := by
        have h1 : ∑ y, ∑ y', c y y' * blockNorm p p A y y' * N y' ^ 2 =
            ∑ y, ∑ y', c y y' * blockNorm p p A y y' * N y ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by rw [hsymm y' y]
        simp only [← sum_div, sum_add_distrib, h1, sum_mul]
        ring
    _ ≤ ∑ y, s * Γ y * N y ^ 2 :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hs y) (sq_nonneg _)
    _ = s * ∑ x, Γ (p x) * ‖v x‖ ^ 2 := by
        simp only [hN2, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_eq_single (p i) (fun y _ hy ↦ by simp [hg, Ne.symm hy]) fun h ↦
          absurd (mem_univ _) h]
        simp only [hg, ↓reduceIte]
        ring

end Form

/-- Block inverse decay at any rate below the weighted Schur rate. The error
`t N / (exp 1 * (ν - t))` uses operator norms of blocks throughout. -/
theorem l2_blockNorm_inv_le_of_blockSchurNorm_expWeight_le [Fintype Y]
    {B : Matrix m m 𝕜} {p : m → Y} {D : Y → Y → ℝ}
    (hD : ∀ y y', 0 ≤ D y y') (hself : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hsymm : ∀ y y', D y y' = D y' y)
    {c t ν N : ℝ}
    (hB : ∀ v, c * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (B *ᵥ v)))
    (ht : 0 ≤ t) (htν : t < ν)
    (hN : (blockSchurNorm (expWeight ν D) p p B : ℝ) ≤ N)
    (hsmall : t / (Real.exp 1 * (ν - t)) * N < c) (y y' : Y) :
    blockNorm p p B⁻¹ y y' ≤
      (c - t / (Real.exp 1 * (ν - t)) * N)⁻¹ * Real.exp (-(t * D y y')) := by
  have hN0 : 0 ≤ N := (NNReal.coe_nonneg _).trans hN
  have hq : 0 ≤ t / (Real.exp 1 * (ν - t)) := by positivity
  have hc : 0 < c := lt_of_le_of_lt (mul_nonneg hq hN0) hsmall
  let Φ : Y → ℝ := fun z ↦ t * D z y'
  have hΦ : ∀ z z', |Φ z - Φ z'| ≤ t * D z z' := by
    intro z z'
    dsimp only [Φ]
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) ht
    · linarith [htri z z' y']
    · linarith [htri z' z y', hsymm z z']
  let E := diagonal (fun i ↦ (Real.exp (Φ (p i)) : 𝕜)) * B *
    diagonal (fun i ↦ (Real.exp (-Φ (p i)) : 𝕜))
  have hE : ‖E - B‖ ≤ t / (Real.exp 1 * (ν - t)) * N := by
    have he := l2_opNorm_exp_conj_sub_le_blockSchurNorm_of_lt (ν := ν) (p := p) (q := p)
      (a := fun i ↦ Φ (p i)) (b := fun i ↦ Φ (p i)) hD ht htν
      (κ := 0) le_rfl hΦ (fun i ↦ by simp) (fun i ↦ by simp) B
    simp only [mul_zero, zero_mul, Real.exp_zero, zero_add, one_div,
      ← div_eq_mul_inv] at he
    exact he.trans (mul_le_mul_of_nonneg_left hN hq)
  have hconj (v : m → 𝕜) :
      (c - t / (Real.exp 1 * (ν - t)) * N) * RCLike.re (star v ⬝ᵥ v) ≤
        RCLike.re (star v ⬝ᵥ (E *ᵥ v)) := by
    have h1 := hB v
    have h2 := (RCLike.abs_re_le_norm _).trans
      (norm_star_dotProduct_mulVec_le_l2_opNorm (E - B) v)
    have h3 := mul_le_mul_of_nonneg_right hE
      (sum_nonneg (s := univ) fun i _ ↦ sq_nonneg ‖v i‖)
    rw [sub_mulVec, dotProduct_sub, map_sub] at h2
    rw [re_star_dotProduct_self] at h1 ⊢
    have h4 := (abs_le.1 (h2.trans h3)).1
    nlinarith only [h1, h4]
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity) fun g f hg hf ↦ ?_
  have h := norm_star_dotProduct_inv_mulVec_le_of_exp_conj
    (isUnit_of_mul_re_dotProduct_le hc hB) (sub_pos.2 hsmall) hconj (D := t * D y y')
    (f := f) (g := g) (fun z hz ↦ by simp only [Φ, hf z hz, hself, mul_zero])
    (fun z hz ↦ by simp only [Φ, hg z hz, le_refl])
  rwa [re_star_dotProduct_self, re_star_dotProduct_self] at h

/-- For a lower bound `C⁻¹`, the rate `min (ν/2) (exp(1) ν/(4 C N))`
gives inverse blocks bounded by `2 C exp(-t D)`. This also covers `N = 0`
and empty index spaces, without a block-dimension factor. -/
theorem l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_expWeight_le [Fintype Y]
    {B : Matrix m m 𝕜} {p : m → Y} {D : Y → Y → ℝ}
    (hD : ∀ y y', 0 ≤ D y y') (hself : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hsymm : ∀ y y', D y y' = D y' y)
    {C ν N : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hB : ∀ v, C⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (B *ᵥ v)))
    (hN : (blockSchurNorm (expWeight ν D) p p B : ℝ) ≤ N) (y y' : Y) :
    blockNorm p p B⁻¹ y y' ≤ 2 * C *
      Real.exp (-(min (ν / 2) (Real.exp 1 * ν / (4 * C * N)) * D y y')) := by
  have hN0 : 0 ≤ N := (NNReal.coe_nonneg _).trans hN
  let t := min (ν / 2) (Real.exp 1 * ν / (4 * C * N))
  have ht : 0 ≤ t := le_min (by positivity) (by positivity)
  have htν : t < ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hden : 0 < ν - t := sub_pos.2 htν
  have hsmall : t / (Real.exp 1 * (ν - t)) * N ≤ C⁻¹ / 2 := by
    by_cases hzero : N = 0
    · rw [hzero, mul_zero]; positivity
    have hNp : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hzero)
    have htbound : t ≤ ν / 2 := min_le_left _ _
    calc
      _ ≤ t / (Real.exp 1 * (ν / 2)) * N := by gcongr; linarith
      _ ≤ (Real.exp 1 * ν / (4 * C * N)) / (Real.exp 1 * (ν / 2)) * N := by
        gcongr
        exact min_le_right _ _
      _ = C⁻¹ / 2 := by field_simp; ring
  have h := l2_blockNorm_inv_le_of_blockSchurNorm_expWeight_le hD hself htri hsymm
    hB ht htν hN (lt_of_le_of_lt hsmall (by linarith [inv_pos.2 hC])) y y'
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  calc
    _ ≤ (C⁻¹ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * C := by field_simp

end Matrix
