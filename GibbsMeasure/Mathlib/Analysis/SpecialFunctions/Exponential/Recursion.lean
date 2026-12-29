/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential of a power series, through its logarithmic-derivative recursion

For power series `Z = ∑ z n Xⁿ` and `A = ∑ a n Xⁿ`, the recursion
`(n + 1) z (n + 1) = -∑_{m ≤ n} (m + 1) a (m + 1) z (n - m)` is `Z' = -A' Z` coefficientwise, the
logarithmic-derivative form of `Z = exp (-A)`. This file proves `∑ z = exp (-∑ a)` (`X = 1`) for
coefficients with summable norms, `z 0 = 1` and `a 0 = 0`, and its inequality half:

* `tsum_eq_exp_neg_tsum_of_recursion`: if `a 0 = 0`, `z 0 = 1`, the recursion holds and `‖a‖`, `‖z‖`
  are summable, then `∑ z = exp (-∑ a)` (in `ℂ`). Proof: `Z(x) exp (A(x))` has derivative `0` on
  `(-1, 1)`, equals `1` at `0`, and both sides are continuous on `[0, 1]`.
  `tsum_eq_exp_neg_tsum_of_recursion_algebra` is the same identity in a commutative complex Banach
  algebra, with the power series `∑ xⁿ • c n` of a real variable
  (`hasDerivAt_tsum_pow_smul`, `continuousOn_tsum_pow_smul`).
* `sum_range_le_exp_of_recursion`: if `s ≥ 0` and `(n + 1) z (n + 1) = ∑_{m ≤ n} (m + 1) s (m + 1)
  z (n - m)`, `z 0 = 1`, then `∑_{n ≤ M} z n ≤ exp (∑_{m < M} s (m + 1))`. Proof: for the truncated
  polynomials `Q`, `S`, coefficientwise `Q' ≤ S' Q`, so `Q exp (-S)` is antitone on `[0, ∞)`.

These are the analytic inputs of the Kotecký–Preiss theorem
(`Mathlib/Combinatorics/SimpleGraph/ClusterExpansion/Series.lean`): the rooted cluster sums obey
the recursion, so their generating function is an exponential.

## Provenance

Ported from scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong),
`Balaban/Polymer/SeriesEq.lean` (`exp_eq` ↦ `tsum_eq_exp_neg_tsum_of_recursion`; the Banach-algebra
form is new) and
`Balaban/Polymer/SeriesIneq.lean` (`exp_ineq` ↦ `sum_range_le_exp_of_recursion`) at `7721834`;
helper lemmas renamed.
-/

@[expose] public section

noncomputable section

open Finset

/-- Coefficientwise domination of real polynomials gives domination on `[0, ∞)`. -/
theorem Polynomial.eval_le_eval_of_coeff_le {p q : Polynomial ℝ}
    (h : ∀ n, p.coeff n ≤ q.coeff n) {x : ℝ} (hx : 0 ≤ x) : p.eval x ≤ q.eval x := by
  have hN : ∃ N, p.natDegree < N ∧ q.natDegree < N :=
    ⟨max p.natDegree q.natDegree + 1, by omega, by omega⟩
  obtain ⟨N, hp, hq⟩ := hN
  rw [Polynomial.eval_eq_sum_range' hp, Polynomial.eval_eq_sum_range' hq]
  exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (h n) (pow_nonneg hx n))

open Polynomial in
/-- **The exponential inequality for a convolution recursion.** If `s ≥ 0`, `z 0 = 1` and
`(n + 1) z (n + 1) = ∑_{m ≤ n} (m + 1) s (m + 1) z (n - m)`, then
`∑_{n ≤ M} z n ≤ exp (∑_{m < M} s (m + 1))`. -/
theorem sum_range_le_exp_of_recursion (s z : ℕ → ℝ) (hs : ∀ m, 0 ≤ s m) (hz0 : z 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * z (n + 1) =
      ∑ m ∈ range (n + 1), ((m : ℝ) + 1) * s (m + 1) * z (n - m)) (M : ℕ) :
    ∑ n ∈ range (M + 1), z n ≤ Real.exp (∑ m ∈ range M, s (m + 1)) := by
  have hz : ∀ n, 0 ≤ z n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [hz0]; exact zero_le_one
      · have h1 : 0 ≤ ((n : ℝ) + 1) * z (n + 1) := by
          rw [hrec n]
          refine sum_nonneg (fun m hm => ?_)
          have := ih (n - m) (by omega)
          have := hs (m + 1)
          positivity
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact nonneg_of_mul_nonneg_right h1 hn
  set Q : ℝ[X] := ∑ n ∈ range (M + 1), C (z n) * X ^ n with hQ
  set S : ℝ[X] := ∑ m ∈ range M, C (s (m + 1)) * X ^ (m + 1) with hS
  have hQc : ∀ k, Q.coeff k = if k ≤ M then z k else 0 := by
    intro k
    rw [hQ, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : k ≤ M
    · rw [sum_eq_single k]
      · simp [hk]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · simp only [hk, ↓reduceIte]
      exact sum_eq_zero (fun b hb => by
        have : b ≠ k := by have := mem_range.mp hb; omega
        simp [Ne.symm this])
  have hSc : ∀ k, S.coeff k = if 1 ≤ k ∧ k ≤ M then s k else 0 := by
    intro k
    rw [hS, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hk : 1 ≤ k ∧ k ≤ M
    · rw [sum_eq_single (k - 1)]
      · simp [hk, Nat.sub_add_cancel hk.1]
      · intro b _ hb
        have : k ≠ b + 1 := by omega
        simp [this]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · simp only [hk, ↓reduceIte]
      refine sum_eq_zero (fun b hb => ?_)
      have : k ≠ b + 1 := by have := mem_range.mp hb; omega
      simp [this]
  have hQnn : ∀ k, 0 ≤ Q.coeff k := by
    intro k; rw [hQc]; split_ifs
    · exact hz k
    · exact le_refl _
  have hSnn : ∀ k, 0 ≤ S.coeff k := by
    intro k; rw [hSc]; split_ifs
    · exact hs k
    · exact le_refl _
  have hcoef : ∀ n, (derivative Q).coeff n ≤ (derivative S * Q).coeff n := by
    intro n
    rw [coeff_derivative, coeff_mul]
    have hprod : ∀ p ∈ antidiagonal n, 0 ≤ (derivative S).coeff p.1 * Q.coeff p.2 := by
      intro p _
      rw [coeff_derivative]
      exact mul_nonneg (mul_nonneg (hSnn _) (by positivity)) (hQnn _)
    by_cases hn : n + 1 ≤ M
    · have : Q.coeff (n + 1) * ((n : ℝ) + 1) =
          ∑ p ∈ antidiagonal n, (derivative S).coeff p.1 * Q.coeff p.2 := by
        rw [hQc, ite_eq_left_of_eq_true _ _ (eq_true hn), mul_comm, hrec n,
          Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine sum_congr rfl (fun m hm => ?_)
        have hm' := mem_range.mp hm
        rw [coeff_derivative, hSc, hQc, ite_eq_left_of_eq_true _ _
            (eq_true (⟨by omega, by omega⟩ : 1 ≤ m + 1 ∧ m + 1 ≤ M)),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega : n - m ≤ M))]
        push_cast; ring
      rw [this]
    · have : Q.coeff (n + 1) = 0 := by rw [hQc]; simp only [hn, ↓reduceIte]
      rw [this, zero_mul]
      exact sum_nonneg hprod
  have hder : ∀ x, 0 ≤ x → (derivative Q).eval x ≤ (derivative S).eval x * Q.eval x := by
    intro x hx
    rw [mul_comm, ← eval_mul]
    exact Polynomial.eval_le_eval_of_coeff_le (by simpa [mul_comm] using hcoef) hx
  set g : ℝ → ℝ := fun x => Q.eval x * Real.exp (-S.eval x) with hg
  have hgd : ∀ x, HasDerivAt g ((derivative Q).eval x * Real.exp (-S.eval x) +
      Q.eval x * (Real.exp (-S.eval x) * (-(derivative S).eval x))) x := by
    intro x
    exact (Q.hasDerivAt x).mul ((S.hasDerivAt x).neg.exp)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hgd x).continuousAt.continuousWithinAt)
      (fun x _ => (hgd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hgd x).deriv]
    have h1 := hder x (le_of_lt hx)
    have h2 := Real.exp_pos (-S.eval x)
    nlinarith
  have h10 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have hQ0 : Q.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, hQc]; simp [hz0]
  have hS0 : S.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hSc]; simp
  have hQ1 : Q.eval 1 = ∑ n ∈ range (M + 1), z n := by simp [hQ, eval_finsetSum]
  have hS1 : S.eval 1 = ∑ m ∈ range M, s (m + 1) := by simp [hS, eval_finsetSum]
  simp only [hg, hQ0, hS0, hQ1, hS1, neg_zero, Real.exp_zero, mul_one] at h10
  have h3 := Real.exp_pos (∑ m ∈ range M, s (m + 1))
  have h4 : (∑ n ∈ range (M + 1), z n) * Real.exp (-∑ m ∈ range M, s (m + 1)) ≤ 1 := h10
  rw [Real.exp_neg] at h4
  rwa [← div_eq_mul_inv, div_le_one h3] at h4

/-! ### Power series on `[0, 1]` with summable coefficients -/

open Set

theorem summable_natCast_mul_pow_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rwa [Real.norm_of_nonneg hr0.le])
  have h2 := h.div_const r
  refine h2.congr (fun n => ?_)
  rcases n with _ | n
  · simp
  · simp only [pow_one, Nat.add_sub_cancel]
    field_simp
    ring

theorem summable_norm_natCast_mul_mul_ofReal_pow_sub_one (c : ℕ → ℂ)
    (hc : Summable (fun n => ‖c n‖)) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ‖(n : ℂ) * c n * (x : ℂ) ^ (n - 1)‖) := by
  set B := ∑' n, ‖c n‖
  have hB : ∀ n, ‖c n‖ ≤ B := fun n => hc.le_tsum n (fun _ _ => norm_nonneg _)
  have hr0 : 0 < (|x| + 1) / 2 := by positivity
  have hr1 : (|x| + 1) / 2 < 1 := by linarith
  have hxr : |x| ≤ (|x| + 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_natCast_mul_pow_sub_one hr0 hr1).mul_left B)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  calc (n : ℝ) * ‖c n‖ * |x| ^ (n - 1) ≤ (n : ℝ) * B * ((|x| + 1) / 2) ^ (n - 1) := by
        gcongr
        exact hB n
    _ = B * ((n : ℝ) * ((|x| + 1) / 2) ^ (n - 1)) := by ring

/-- Termwise differentiation of `y ↦ ∑ c n yⁿ` on `(-1, 1)`, for summable `‖c‖`. -/
theorem hasDerivAt_tsum_mul_ofReal_pow (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => ∑' n, c n * (y : ℂ) ^ n)
      (∑' n : ℕ, (n : ℂ) * c n * (x : ℂ) ^ (n - 1)) x := by
  set B := ∑' n, ‖c n‖
  have hB : ∀ n, ‖c n‖ ≤ B := fun n => hc.le_tsum n (fun _ _ => norm_nonneg _)
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hxr : |x| < r := by rw [hr]; linarith
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (y : ℝ) => c n * (y : ℂ) ^ n)
    (g' := fun (n : ℕ) (y : ℝ) => (n : ℂ) * c n * (y : ℂ) ^ (n - 1))
    (u := fun n : ℕ => B * ((n : ℝ) * r ^ (n - 1)))
    ((summable_natCast_mul_pow_sub_one hr0 hr1).mul_left B) (isOpen_Ioo (a := -r) (b := r))
    isPreconnected_Ioo (t := Ioo (-r) r) ?_ ?_ (y₀ := 0) (by simp [hr0]) ?_ (y := x)
    (by rw [Set.mem_Ioo]; constructor <;> linarith [abs_lt.mp hxr])
  · exact key
  · intro n y _
    have := ((hasDerivAt_pow n (y : ℂ)).comp_ofReal).const_mul (c n)
    convert this using 1
    ring
  · intro n y hy
    rw [Set.mem_Ioo] at hy
    have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    calc (n : ℝ) * ‖c n‖ * |y| ^ (n - 1) ≤ (n : ℝ) * B * r ^ (n - 1) := by
          gcongr
          exact hB n
      _ = B * ((n : ℝ) * r ^ (n - 1)) := by ring
  · refine hc.of_norm_bounded (fun n => ?_)
    rw [norm_mul, norm_pow]
    simp only [Complex.ofReal_zero, norm_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (le_refl _) zero_le_one)

theorem continuousOn_tsum_mul_ofReal_pow (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    ContinuousOn (fun y : ℝ => ∑' n, c n * (y : ℂ) ^ n) (Set.Icc 0 1) := by
  refine continuousOn_tsum (u := fun n => ‖c n‖) (fun n => ?_) hc (fun n y hy => ?_)
  · fun_prop
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]

theorem tsum_natCast_mul_mul_ofReal_pow_sub_one (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (n : ℂ) * c n * (x : ℂ) ^ (n - 1) =
      ∑' n : ℕ, ((n : ℂ) + 1) * c (n + 1) * (x : ℂ) ^ n := by
  have hs := (summable_norm_natCast_mul_mul_ofReal_pow_sub_one c hc hx).of_norm
  rw [hs.tsum_eq_zero_add]
  simp

/-- **The exponential identity for a convolution recursion.** If `a 0 = 0`, `z 0 = 1`,
`(n + 1) z (n + 1) = -∑_{m ≤ n} (m + 1) a (m + 1) z (n - m)` and `‖a‖`, `‖z‖` are summable, then
`∑ z = exp (-∑ a)`. -/
theorem tsum_eq_exp_neg_tsum_of_recursion (a z : ℕ → ℂ) (ha0 : a 0 = 0) (hz0 : z 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * z (n + 1) =
      -∑ m ∈ range (n + 1), ((m : ℂ) + 1) * a (m + 1) * z (n - m))
    (ha : Summable (fun n => ‖a n‖)) (hz : Summable (fun n => ‖z n‖)) :
    ∑' n, z n = Complex.exp (-∑' n, a n) := by
  set Zf : ℝ → ℂ := fun y => ∑' n, z n * (y : ℂ) ^ n with hZf
  set Af : ℝ → ℂ := fun y => ∑' n, a n * (y : ℂ) ^ n with hAf
  have hder : ∀ x : ℝ, |x| < 1 → HasDerivAt (fun y => Zf y * Complex.exp (Af y)) 0 x := by
    intro x hx
    have hZ := hasDerivAt_tsum_mul_ofReal_pow z hz hx
    have hA := hasDerivAt_tsum_mul_ofReal_pow a ha hx
    have hP := hZ.mul (hA.cexp)
    convert hP using 1
    have hfs : Summable (fun m : ℕ => ‖((m : ℂ) + 1) * a (m + 1) * (x : ℂ) ^ m‖) := by
      have := (summable_nat_add_iff 1).mpr
        (summable_norm_natCast_mul_mul_ofReal_pow_sub_one a ha hx)
      refine this.congr (fun m => ?_)
      simp
    have hgs : Summable (fun k : ℕ => ‖z k * (x : ℂ) ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hz
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx.le)
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfs hgs
    have h1 : ∑' n : ℕ, (n : ℂ) * z n * (x : ℂ) ^ (n - 1) =
        -((∑' n : ℕ, (n : ℂ) * a n * (x : ℂ) ^ (n - 1)) * Zf x) := by
      rw [tsum_natCast_mul_mul_ofReal_pow_sub_one z hz hx,
        tsum_natCast_mul_mul_ofReal_pow_sub_one a ha hx, hZf]
      simp only
      rw [hcauchy, ← tsum_neg]
      refine tsum_congr (fun n => ?_)
      have e : ∑ k ∈ range (n + 1),
          ((k : ℂ) + 1) * a (k + 1) * (x : ℂ) ^ k * (z (n - k) * (x : ℂ) ^ (n - k))
          = (∑ k ∈ range (n + 1), ((k : ℂ) + 1) * a (k + 1) * z (n - k)) * (x : ℂ) ^ n := by
        rw [Finset.sum_mul]
        refine sum_congr rfl (fun k hk => ?_)
        have hkn : k ≤ n := by have := mem_range.mp hk; omega
        have : (x : ℂ) ^ n = (x : ℂ) ^ k * (x : ℂ) ^ (n - k) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e]
      linear_combination (x : ℂ) ^ n * hrec n
    rw [h1]
    ring
  have hF1 : ∀ x : ℝ, 0 ≤ x → x < 1 → Zf x * Complex.exp (Af x) = 1 := by
    intro x hx0 hx1
    set r : ℝ := (x + 1) / 2 with hr
    have hxr : x < r := by rw [hr]; linarith
    have hr1 : r < 1 := by rw [hr]; linarith
    have hr0 : 0 < r := by rw [hr]; linarith
    have hmem : ∀ y ∈ Set.Ioo (-r) r, |y| < 1 := fun y hy => by
      rw [abs_lt]; constructor <;> linarith [(Set.mem_Ioo.mp hy).1, (Set.mem_Ioo.mp hy).2]
    have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun y => Zf y * Complex.exp (Af y))
      isOpen_Ioo isPreconnected_Ioo
      (fun y hy => (hder y (hmem y hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (hder y (hmem y hy)).deriv)
      (Set.mem_Ioo.mpr ⟨by linarith, hxr⟩) (Set.mem_Ioo.mpr ⟨by linarith, hr0⟩)
    rw [hconst]
    have hZ0 : Zf 0 = 1 := by
      rw [hZf]; simp only
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp [hz0]
    have hA0 : Af 0 = 0 := by
      rw [hAf]; simp only
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp [ha0]
    rw [hZ0, hA0]; simp
  have hcontZ : ContinuousOn Zf (Set.Icc 0 1) := continuousOn_tsum_mul_ofReal_pow z hz
  have hcontA : ContinuousOn Af (Set.Icc 0 1) := continuousOn_tsum_mul_ofReal_pow a ha
  have hEq : Set.EqOn Zf (fun y => Complex.exp (-Af y)) (Set.Icc 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ico 0 1) (fun y hy => ?_) hcontZ
      (Complex.continuous_exp.comp_continuousOn hcontA.neg) Set.Ico_subset_Icc_self ?_
    · have := hF1 y hy.1 hy.2
      rw [Complex.exp_neg]
      exact (mul_eq_one_iff_eq_inv₀ (Complex.exp_ne_zero _)).mp this
    · rw [closure_Ico (by norm_num)]
  have h1 := hEq (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
  simp only [hZf, hAf, Complex.ofReal_one, one_pow, mul_one] at h1
  exact h1

/-! ### Coefficients in a commutative Banach algebra -/

section Algebra

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
theorem summable_norm_natCast_mul_pow_sub_one_smul (c : ℕ → 𝔸)
    (hc : Summable (fun n => ‖c n‖)) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ‖((n : ℝ) * x ^ (n - 1)) • c n‖) := by
  set B := ∑' n, ‖c n‖
  have hB : ∀ n, ‖c n‖ ≤ B := fun n => hc.le_tsum n (fun _ _ => norm_nonneg _)
  have hr0 : 0 < (|x| + 1) / 2 := by positivity
  have hr1 : (|x| + 1) / 2 < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_natCast_mul_pow_sub_one hr0 hr1).mul_left B)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  calc (n : ℝ) * |x| ^ (n - 1) * ‖c n‖ ≤ (n : ℝ) * ((|x| + 1) / 2) ^ (n - 1) * B := by
        gcongr
        · linarith
        · exact hB n
    _ = B * ((n : ℝ) * ((|x| + 1) / 2) ^ (n - 1)) := by ring

/-- Termwise differentiation of `y ↦ ∑ yⁿ c n` on `(-1, 1)`, for coefficients in a Banach algebra
with summable norms. -/
theorem hasDerivAt_tsum_pow_smul (c : ℕ → 𝔸) (hc : Summable (fun n => ‖c n‖)) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => ∑' n, y ^ n • c n) (∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • c n) x := by
  set B := ∑' n, ‖c n‖
  have hB : ∀ n, ‖c n‖ ≤ B := fun n => hc.le_tsum n (fun _ _ => norm_nonneg _)
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hxr : |x| < r := by rw [hr]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (y : ℝ) => y ^ n • c n)
    (g' := fun (n : ℕ) (y : ℝ) => ((n : ℝ) * y ^ (n - 1)) • c n)
    (u := fun n : ℕ => B * ((n : ℝ) * r ^ (n - 1)))
    ((summable_natCast_mul_pow_sub_one hr0 hr1).mul_left B) (isOpen_Ioo (a := -r) (b := r))
    isPreconnected_Ioo (t := Ioo (-r) r) (fun n y _ => (hasDerivAt_pow n y).smul_const (c n))
    (fun n y hy => ?_) (y₀ := 0) (by simp [hr0]) ?_ (y := x)
    (by rw [Set.mem_Ioo]; constructor <;> linarith [abs_lt.mp hxr])
  · rw [Set.mem_Ioo] at hy
    have hyr : |y| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    calc (n : ℝ) * |y| ^ (n - 1) * ‖c n‖ ≤ (n : ℝ) * r ^ (n - 1) * B := by
          gcongr
          exact hB n
      _ = B * ((n : ℝ) * r ^ (n - 1)) := by ring
  · refine hc.of_norm_bounded (fun n => ?_)
    rw [norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simp))

theorem continuousOn_tsum_pow_smul (c : ℕ → 𝔸) (hc : Summable (fun n => ‖c n‖)) :
    ContinuousOn (fun y : ℝ => ∑' n, y ^ n • c n) (Set.Icc 0 1) := by
  refine continuousOn_tsum (u := fun n => ‖c n‖) (fun n => ?_) hc (fun n y hy => ?_)
  · fun_prop
  · rw [norm_smul, norm_pow, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ?_)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]

theorem tsum_natCast_mul_pow_sub_one_smul (c : ℕ → 𝔸) (hc : Summable (fun n => ‖c n‖))
    {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • c n = ∑' n : ℕ, (((n : ℝ) + 1) * x ^ n) • c (n + 1) := by
  have hs := (summable_norm_natCast_mul_pow_sub_one_smul c hc hx).of_norm
  rw [hs.tsum_eq_zero_add]
  simp

/-- **The exponential identity for a convolution recursion, in a commutative Banach algebra.**
If `a 0 = 0`, `z 0 = 1`, `(n + 1) z (n + 1) = -∑_{m ≤ n} (m + 1) a (m + 1) z (n - m)` and `‖a‖`,
`‖z‖` are summable, then `∑ z = exp (-∑ a)`. -/
theorem tsum_eq_exp_neg_tsum_of_recursion_algebra (a z : ℕ → 𝔸) (ha0 : a 0 = 0) (hz0 : z 0 = 1)
    (hrec : ∀ n : ℕ, (n + 1) • z (n + 1) =
      -∑ m ∈ range (n + 1), (m + 1) • (a (m + 1) * z (n - m)))
    (ha : Summable (fun n => ‖a n‖)) (hz : Summable (fun n => ‖z n‖)) :
    ∑' n, z n = NormedSpace.exp (-∑' n, a n) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  set Zf : ℝ → 𝔸 := fun y => ∑' n, y ^ n • z n with hZf
  set Af : ℝ → 𝔸 := fun y => ∑' n, y ^ n • a n with hAf
  have hder : ∀ x : ℝ, |x| < 1 →
      HasDerivAt (fun y => Zf y * NormedSpace.exp (Af y)) 0 x := by
    intro x hx
    have hZ := hasDerivAt_tsum_pow_smul z hz hx
    have hA := hasDerivAt_tsum_pow_smul a ha hx
    have hE : HasDerivAt (fun y => NormedSpace.exp (Af y))
        (NormedSpace.exp (Af x) * ∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • a n) x := by
      have := (hasFDerivAt_exp (𝕂 := ℝ) (x := Af x)).comp_hasDerivAt x hA
      convert this using 1
      · rfl
      · simp only [_root_.smul_apply, one_apply_eq_self, smul_eq_mul]
    have hP := hZ.mul hE
    convert hP using 1
    have hfs : Summable (fun m : ℕ => ‖(((m : ℝ) + 1) * x ^ m) • a (m + 1)‖) := by
      have := (summable_nat_add_iff 1).mpr
        (summable_norm_natCast_mul_pow_sub_one_smul a ha hx)
      refine this.congr (fun m => ?_)
      simp
    have hgs : Summable (fun k : ℕ => ‖x ^ k • z k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hz
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx.le)
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfs hgs
    have h1 : ∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • z n =
        -((∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • a n) * Zf x) := by
      rw [tsum_natCast_mul_pow_sub_one_smul z hz hx, tsum_natCast_mul_pow_sub_one_smul a ha hx,
        hZf]
      simp only
      rw [hcauchy, ← tsum_neg]
      refine tsum_congr (fun n => ?_)
      have e : ∑ k ∈ range (n + 1),
          (((k : ℝ) + 1) * x ^ k) • a (k + 1) * (x ^ (n - k) • z (n - k)) =
          x ^ n • ∑ k ∈ range (n + 1), (k + 1) • (a (k + 1) * z (n - k)) := by
        rw [Finset.smul_sum]
        refine sum_congr rfl (fun k hk => ?_)
        have hkn : k ≤ n := by have := mem_range.mp hk; omega
        have : x ^ n = x ^ k * x ^ (n - k) := by
          rw [← pow_add]; congr 1; omega
        rw [this, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        congr 1
        push_cast
        ring
      rw [e, ← smul_neg, ← hrec n, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      ring
    rw [h1]
    rw [show NormedSpace.exp (Af x) * ∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • a n =
        (∑' n : ℕ, ((n : ℝ) * x ^ (n - 1)) • a n) * NormedSpace.exp (Af x) from mul_comm _ _]
    ring
  have hF1 : ∀ x : ℝ, 0 ≤ x → x < 1 → Zf x * NormedSpace.exp (Af x) = 1 := by
    intro x hx0 hx1
    set r : ℝ := (x + 1) / 2 with hr
    have hxr : x < r := by rw [hr]; linarith
    have hr1 : r < 1 := by rw [hr]; linarith
    have hr0 : 0 < r := by rw [hr]; linarith
    have hmem : ∀ y ∈ Set.Ioo (-r) r, |y| < 1 := fun y hy => by
      rw [abs_lt]; constructor <;> linarith [(Set.mem_Ioo.mp hy).1, (Set.mem_Ioo.mp hy).2]
    have hconst := IsOpen.is_const_of_deriv_eq_zero
      (f := fun y => Zf y * NormedSpace.exp (Af y)) isOpen_Ioo isPreconnected_Ioo
      (fun y hy => (hder y (hmem y hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (hder y (hmem y hy)).deriv)
      (Set.mem_Ioo.mpr ⟨by linarith, hxr⟩) (Set.mem_Ioo.mpr ⟨by linarith, hr0⟩)
    rw [hconst]
    have hZ0 : Zf 0 = 1 := by
      rw [hZf]; simp only
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp [hz0]
    have hA0 : Af 0 = 0 := by
      rw [hAf]; simp only
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp [ha0]
    rw [hZ0, hA0, NormedSpace.exp_zero, one_mul]
  have hcontZ : ContinuousOn Zf (Set.Icc 0 1) := continuousOn_tsum_pow_smul z hz
  have hcontA : ContinuousOn Af (Set.Icc 0 1) := continuousOn_tsum_pow_smul a ha
  have hEq : Set.EqOn (fun y => Zf y * NormedSpace.exp (Af y)) (fun _ => 1) (Set.Icc 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ico 0 1) (fun y hy => hF1 y hy.1 hy.2)
      (hcontZ.mul (NormedSpace.exp_continuous.comp_continuousOn hcontA)) continuousOn_const
      Set.Ico_subset_Icc_self ?_
    rw [closure_Ico (by norm_num)]
  have h1 := hEq (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
  simp only [hZf, hAf, one_pow, one_smul] at h1
  have hinv : NormedSpace.exp (∑' n, a n) * NormedSpace.exp (-∑' n, a n) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), add_neg_cancel,
      NormedSpace.exp_zero]
  calc ∑' n, z n = (∑' n, z n) * (NormedSpace.exp (∑' n, a n) *
        NormedSpace.exp (-∑' n, a n)) := by rw [hinv, mul_one]
    _ = NormedSpace.exp (-∑' n, a n) := by rw [← mul_assoc, h1, one_mul]

end Algebra
