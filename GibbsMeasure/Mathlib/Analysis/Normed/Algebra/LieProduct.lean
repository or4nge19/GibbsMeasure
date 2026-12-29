/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The Lie product formula and the commutator formula

In every complete normed algebra `𝔸` over `𝕂 = ℝ` or `ℂ`,

  `(exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n → exp (x + y)` as `n → ∞`

(`NormedSpace.tendsto_exp_inv_smul_mul_exp_inv_smul_pow`), the Lie product (Trotter) formula.
With `‖1‖ = 1` (`NormedSpace.tendsto_exp_inv_smul_mul_exp_inv_smul_pow_of_normOneClass`): the
curve `s ↦ exp (s • x) * exp (s • y) - exp (s • (x + y))` vanishes to first order at `0`, so
`exp (n⁻¹ • x) * exp (n⁻¹ • y)` differs from the `n`-th root `exp (n⁻¹ • (x + y))` of
`exp (x + y)` by `o(1/n)`, and `‖a ^ n - b ^ n‖ ≤ n M ^ (n - 1) ‖a - b‖` for `‖a‖, ‖b‖ ≤ M`
(`norm_pow_sub_pow_le`) with `M ^ n ≤ exp (‖x‖ + ‖y‖)` (`NormedSpace.norm_exp_le_exp_norm`).
In general, through the left regular representation `a ↦ (b ↦ a * b)` into `𝔸 →L[𝕂] 𝔸`, a
continuous ring homomorphism into an algebra with `‖1‖ = 1` (for `𝔸 ≠ 0`), and evaluation at `1`.

**The commutator formula** (real Banach algebra): the group commutator of `exp (t • x)` and
`exp (t • y)` is `exp (t² [x, y]) + O(t³)` as `t → 0`
(`NormedSpace.isBigO_exp_smul_mul_exp_smul_mul_exp_neg_smul_mul_exp_neg_smul_sub`), from the
second-order bound `exp (t • z) - 1 - t • z = O(t²)` (`NormedSpace.isBigO_exp_smul_sub_one_sub`).
The Lie algebra of a closed subgroup is closed under `[x, y]`
(`Subgroup.lie_mem_expSubmodule`, by differentiating `Ad (exp (s • x)) y`).
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology Nat

/-- `ν (a ^ n - b ^ n) ≤ n M ^ (n - 1) ν (a - b)` for `‖a‖, ‖b‖ ≤ M` and an additive group
seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h` and `ν (h b) ≤ ν h ‖b‖` (`ν = ‖·‖`, or a Schatten norm),
without commutativity: telescope `a ^ (n + 1) - b ^ (n + 1) = a (a ^ n - b ^ n) + (a - b) b ^ n`. -/
theorem AddGroupSeminorm.pow_sub_pow_le {R : Type*} [SeminormedRing R] (ν : AddGroupSeminorm R)
    (hl : ∀ a h : R, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : R, ν (h * b) ≤ ν h * ‖b‖) {a b : R}
    {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ν (a ^ n - b ^ n) ≤ n * M ^ (n - 1) * ν (a - b) := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [h]
    refine (map_add_le_add ν _ _).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hbn : ‖b ^ n‖ ≤ M ^ n := (norm_pow_le' b hn).trans (pow_le_pow_left₀ (norm_nonneg b) hb n)
    calc ν (a * (a ^ n - b ^ n)) + ν ((a - b) * b ^ n)
        ≤ M * (n * M ^ (n - 1) * ν (a - b)) + ν (a - b) * M ^ n := by
          gcongr
          · exact (hl _ _).trans (mul_le_mul ha ih (apply_nonneg _ _) hM)
          · exact (hr _ _).trans (mul_le_mul_of_nonneg_left hbn (apply_nonneg _ _))
      _ = (n + 1 : ℕ) * M ^ (n + 1 - 1) * ν (a - b) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
          ring

/-- `‖a ^ n - b ^ n‖ ≤ n M ^ (n - 1) ‖a - b‖` for `‖a‖, ‖b‖ ≤ M`, without commutativity
(`AddGroupSeminorm.pow_sub_pow_le` at `ν = ‖·‖`). -/
theorem norm_pow_sub_pow_le {R : Type*} [SeminormedRing R] {a b : R} {M : ℝ} (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * M ^ (n - 1) * ‖a - b‖ :=
  (normAddGroupSeminorm R).pow_sub_pow_le norm_mul_le norm_mul_le ha hb n

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- The Lie product formula `(exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n → exp (x + y)` with `‖1‖ = 1`;
`tendsto_exp_inv_smul_mul_exp_inv_smul_pow` drops `‖1‖ = 1`. -/
theorem tendsto_exp_inv_smul_mul_exp_inv_smul_pow_of_normOneClass [NormOneClass 𝔸] (x y : 𝔸) :
    Tendsto (fun n : ℕ ↦ (exp ((n : 𝕂)⁻¹ • x) * exp ((n : 𝕂)⁻¹ • y)) ^ n) atTop
      (𝓝 (exp (x + y))) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕂 𝔸
  set f : 𝕂 → 𝔸 := fun s ↦ exp (s • x) * exp (s • y) - exp (s • (x + y)) with hf
  -- `f` vanishes to first order at `0`
  have hderiv : HasDerivAt f 0 0 := by
    refine (((hasDerivAt_exp_smul_const (𝕂 := 𝕂) x 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := 𝕂) y 0)).sub
        (hasDerivAt_exp_smul_const (𝕂 := 𝕂) (x + y) 0)).congr_deriv ?_
    simp
  have hf0 : f 0 = 0 := by simp [hf]
  have hlo : f =o[𝓝 0] fun s ↦ s := by
    have := hasDerivAt_iff_isLittleO.1 hderiv
    simpa [hf0] using this
  have hs : Tendsto (fun n : ℕ ↦ (n : 𝕂)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  -- `n ‖f (1 / n)‖ → 0`
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖f (n : 𝕂)⁻¹‖) atTop (𝓝 0) := by
    have h := ((hlo.comp_tendsto hs).norm_norm).tendsto_div_nhds_zero
    refine h.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    simp only [Function.comp_apply, norm_inv, RCLike.norm_natCast]
    field_simp
  set C := Real.exp (‖x‖ + ‖y‖)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ (by simpa using hlim.const_mul C))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : 𝕂) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  set s : 𝕂 := (n : 𝕂)⁻¹
  have hns : (n : ℝ) * ‖s‖ = 1 := by
    rw [norm_inv, RCLike.norm_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast hn0)
  set M := Real.exp (‖s‖ * (‖x‖ + ‖y‖))
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hexp (z : 𝔸) : ‖exp (s • z)‖ ≤ Real.exp (‖s‖ * ‖z‖) :=
    (norm_exp_le_exp_norm' _).trans (by rw [norm_smul])
  have ha : ‖exp (s • x) * exp (s • y)‖ ≤ M := by
    refine (norm_mul_le _ _).trans ((mul_le_mul (hexp x) (hexp y) (norm_nonneg _)
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, ← mul_add]
  have hb : ‖exp (s • (x + y))‖ ≤ M :=
    (hexp _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (norm_add_le x y)
      (norm_nonneg s)))
  have hpow : exp (s • (x + y)) ^ n = exp (x + y) := by
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul 𝕂, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hMn : M ^ (n - 1) ≤ C := by
    calc M ^ (n - 1) ≤ M ^ n := pow_le_pow_right₀ hM1 (Nat.sub_le n 1)
      _ = C := by
          rw [← Real.exp_nat_mul, ← mul_assoc, hns, one_mul]
  calc ‖(exp (s • x) * exp (s • y)) ^ n - exp (x + y)‖
      ≤ n * M ^ (n - 1) * ‖f s‖ := by
        rw [← hpow]
        exact norm_pow_sub_pow_le ha hb n
    _ ≤ C * (n * ‖f s‖) := by
        rw [mul_comm C, mul_assoc, mul_comm (M ^ (n - 1)), mul_assoc]
        gcongr

/-- **The Lie product formula** (Trotter): `(exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n → exp (x + y)`,
in every complete normed algebra: the left regular representation `a ↦ (b ↦ a * b)` is a
continuous ring homomorphism into `𝔸 →L[𝕂] 𝔸`, which has `‖1‖ = 1`, and evaluation at `1`
inverts it. -/
theorem tendsto_exp_inv_smul_mul_exp_inv_smul_pow (x y : 𝔸) :
    Tendsto (fun n : ℕ ↦ (exp ((n : 𝕂)⁻¹ • x) * exp ((n : 𝕂)⁻¹ • y)) ^ n) atTop
      (𝓝 (exp (x + y))) := by
  rcases subsingleton_or_nontrivial 𝔸 with _ | _
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕂 𝔸
  let +nondep : NormedAlgebra ℚ (𝔸 →L[𝕂] 𝔸) := .restrictScalars ℚ 𝕂 (𝔸 →L[𝕂] 𝔸)
  let f : 𝔸 →+* 𝔸 →L[𝕂] 𝔸 :=
    { toFun := ContinuousLinearMap.mul 𝕂 𝔸
      map_one' := ContinuousLinearMap.ext fun _ ↦ one_mul _
      map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ mul_assoc _ _ _
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hf : Continuous f := (ContinuousLinearMap.mul 𝕂 𝔸).continuous
  have hsmul (c : 𝕂) (z : 𝔸) : c • f z = f (c • z) :=
    ((ContinuousLinearMap.mul 𝕂 𝔸).map_smul c z).symm
  have h := ((ContinuousLinearMap.apply 𝕂 𝔸 (1 : 𝔸)).continuous.tendsto _).comp
    (tendsto_exp_inv_smul_mul_exp_inv_smul_pow_of_normOneClass (𝕂 := 𝕂) (f x) (f y))
  simp only [Function.comp_def, hsmul, ← map_add, ← map_exp f hf, ← map_mul, ← map_pow,
    ContinuousLinearMap.apply_apply] at h
  convert h using 2 <;> exact (mul_one _).symm

end NormedSpace

/-! ### The commutator formula -/

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential to second order**: `exp (t • z) - 1 - t • z = O(t²)` as `t → 0`
(`‖exp a - 1 - a‖ ≤ e^{‖a‖} - 1 - ‖a‖ ≤ ‖a‖²` for `‖a‖ ≤ 1`). -/
theorem isBigO_exp_smul_sub_one_sub (z : 𝔸) :
    (fun t : ℝ ↦ exp (t • z) - 1 - t • z) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine IsBigO.of_bound (‖z‖ ^ 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.2 (by positivity : (0 : ℝ) < ‖z‖ + 1))]
    with t ht
  have h1 : |‖t • z‖| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at ht
    rw [abs_of_nonneg (norm_nonneg _), norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg z]
  calc ‖exp (t • z) - 1 - t • z‖ ≤ Real.exp ‖t • z‖ - 1 - ‖t • z‖ := norm_exp_sub_one_sub_le _
    _ ≤ ‖t • z‖ ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h1)
    _ = ‖z‖ ^ 2 * ‖t ^ 2‖ := by rw [norm_smul, norm_pow]; ring

/-- **The commutator formula**: the group commutator of `exp (t • x)` and `exp (t • y)` is
`exp (t² [x, y])` up to `O(t³)` as `t → 0`, `[x, y] = x y - y x`. With `a = exp (t • x)`,
`b = exp (t • y)`: `a b a⁻¹ b⁻¹ - 1 = (a b - b a) a⁻¹ b⁻¹` and
`a b - b a = (a - 1) (b - 1) - (b - 1) (a - 1) = t² [x, y] + O(t³)`. -/
theorem isBigO_exp_smul_mul_exp_smul_mul_exp_neg_smul_mul_exp_neg_smul_sub (x y : 𝔸) :
    (fun t : ℝ ↦ exp (t • x) * exp (t • y) * exp (-(t • x)) * exp (-(t • y)) -
      exp ((t ^ 2) • (x * y - y * x))) =O[𝓝 0] fun t ↦ t ^ 3 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hinv (z : 𝔸) (t : ℝ) : exp (t • z) * exp (-(t • z)) = 1 := by
    rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have hc (t : ℝ) : (t ^ 2) • (x * y - y * x) = (t • x) * (t • y) - (t • y) * (t • x) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, sq]
  -- the algebraic identity: for `a p = 1`, `b q = 1`, `a b p q - e` is a sum of remainders
  have hid (a b p q e X Y : 𝔸) (h1 : a * p = 1) (h2 : b * q = 1) :
      a * b * p * q - e = ((a - 1 - X) * (b - 1) + X * (b - 1 - Y) - (b - 1 - Y) * (a - 1) -
        Y * (a - 1 - X)) * (p * q) + (X * Y - Y * X) * (p * q - 1) -
          (e - 1 - (X * Y - Y * X)) := by
    have h : ((a - 1 - X) * (b - 1) + X * (b - 1 - Y) - (b - 1 - Y) * (a - 1) -
        Y * (a - 1 - X)) * (p * q) + (X * Y - Y * X) * (p * q - 1) - (e - 1 - (X * Y - Y * X)) =
        a * b * p * q - b * (a * p) * q + 1 - e := by noncomm_ring
    rw [h, h1, mul_one, h2]
    abel
  have heq : (fun t : ℝ ↦ exp (t • x) * exp (t • y) * exp (-(t • x)) * exp (-(t • y)) -
      exp ((t ^ 2) • (x * y - y * x))) = fun t ↦
        ((exp (t • x) - 1 - t • x) * (exp (t • y) - 1) + (t • x) * (exp (t • y) - 1 - t • y) -
          (exp (t • y) - 1 - t • y) * (exp (t • x) - 1) - (t • y) * (exp (t • x) - 1 - t • x)) *
          (exp (t • -x) * exp (t • -y)) +
        (t ^ 2) • (x * y - y * x) * (exp (t • -x) * exp (t • -y) - 1) -
        (exp ((t ^ 2) • (x * y - y * x)) - 1 - (t ^ 2) • (x * y - y * x)) := by
    funext t
    rw [smul_neg, smul_neg, hc]
    exact hid _ _ _ _ _ _ _ (hinv x t) (hinv y t)
  rw [heq]
  have hE (z : 𝔸) : (fun t : ℝ ↦ exp (t • z) - 1) =O[𝓝 0] fun t ↦ t := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℝ) z 0).isBigO_sub
  have hD := isBigO_exp_smul_sub_one_sub (𝔸 := 𝔸)
  have hS (n : ℕ) (z : 𝔸) : (fun t : ℝ ↦ (t ^ n) • z) =O[𝓝 0] fun t ↦ t ^ n :=
    IsBigO.of_bound ‖z‖ (Eventually.of_forall fun t ↦ by rw [norm_smul, mul_comm])
  have hS1 (z : 𝔸) : (fun t : ℝ ↦ t • z) =O[𝓝 0] fun t ↦ t := by simpa using hS 1 z
  have hW : (fun t : ℝ ↦ exp (t • -x) * exp (t • -y) - 1) =O[𝓝 0] fun t ↦ t := by
    simpa using ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-x) 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-y) 0)).isBigO_sub
  have hW1 : (fun t : ℝ ↦ exp (t • -x) * exp (t • -y)) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := exp ((0 : ℝ) • -x) * exp ((0 : ℝ) • -y)) ?_
    exact ((exp_continuous.comp (continuous_id.smul continuous_const)).mul
      (exp_continuous.comp (continuous_id.smul continuous_const))).tendsto 0
  have h3 : ∀ {f g : ℝ → 𝔸}, f =O[𝓝 0] (fun t ↦ t ^ 2) → g =O[𝓝 0] (fun t ↦ t) →
      (fun t ↦ f t * g t) =O[𝓝 0] fun t ↦ t ^ 3 := fun hf hg ↦
    (hf.mul hg).congr_right fun t ↦ by ring
  have h3' : ∀ {f g : ℝ → 𝔸}, f =O[𝓝 0] (fun t ↦ t) → g =O[𝓝 0] (fun t ↦ t ^ 2) →
      (fun t ↦ f t * g t) =O[𝓝 0] fun t ↦ t ^ 3 := fun hf hg ↦
    (hf.mul hg).congr_right fun t ↦ by ring
  have hK := (((h3 (hD x) (hE y)).add (h3' (hS1 x) (hD y))).sub (h3 (hD y) (hE x))).sub
    (h3' (hS1 y) (hD x))
  have hKW := (hK.mul hW1).congr_right (g₂ := fun t : ℝ ↦ t ^ 3) fun t ↦ by ring
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hDc := ((hD (x * y - y * x)).comp_tendsto hsq).trans
    (((isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 3 < 4)).isBigO).congr_left fun t ↦ by
      simp only [Function.comp_apply]; ring)
  exact (hKW.add (h3 (hS 2 _) hW)).sub hDc

end NormedSpace
