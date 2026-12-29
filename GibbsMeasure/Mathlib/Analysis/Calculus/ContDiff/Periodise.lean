/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Periodise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Smoothness of a periodisation

For a compactly supported `F` on `ℝ^ι` and `P > 0`, the periodisation
`periodise P F x = ∑' n, F (x + P n)` is a finite sum, with one finite set of translates, on every
bounded set (`exists_finset_apply_add_eq_zero`, `periodise_eq_sum`). Hence:

* `contDiff_periodise`: it is `C^k` if `F` is;
* `fderiv_periodise_apply`: its derivative is the periodisation of the derivative,
  `D(periodise P F) x v = periodise P (D F · v) x`;
* `exists_abs_periodise_le`: it is bounded if `F` is continuous.
-/

@[expose] public section

noncomputable section

open Filter Topology Set

variable {ι : Type*}

/-- **One finite set of translates on a bounded set**: for compactly supported `F` and `P > 0`,
there is a finite `S ⊆ ℤ^ι` with `F (x + P n) = 0` for all `‖x‖ ≤ r` and `n ∉ S`. -/
theorem exists_finset_apply_add_eq_zero [Fintype ι] {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    (hF : HasCompactSupport F) (r : ℝ) :
    ∃ S : Finset (ι → ℤ), ∀ x : ι → ℝ, ‖x‖ ≤ r → ∀ n ∉ S,
      F (fun μ ↦ x μ + P * n μ) = 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hF.isCompact.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (r₀ + r) / P ≤ N := ⟨_, Int.le_ceil _⟩
  refine ⟨Finset.Icc (fun _ ↦ -N) (fun _ ↦ N), fun x hx n hn ↦ ?_⟩
  by_contra h
  have hb : ∀ μ, |(n μ : ℝ)| ≤ N := fun μ ↦ by
    have hmem := hr₀ (subset_tsupport _ h)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : |x μ + P * n μ| ≤ r₀ :=
      (norm_le_pi_norm (fun μ ↦ x μ + P * n μ) μ).trans hmem
    have h2 : |x μ| ≤ r := (norm_le_pi_norm x μ).trans hx
    have h3 : P * |(n μ : ℝ)| ≤ r₀ + r := by
      have := abs_sub_abs_le_abs_sub (P * n μ) (-x μ)
      rw [abs_mul, abs_of_pos hP, abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    refine le_trans ?_ hN
    rw [le_div_iff₀ hP]
    linarith
  refine hn (Finset.mem_Icc.2 ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩)
  · change -N ≤ n μ
    have := (abs_le.1 (hb μ)).1
    exact_mod_cast this
  · change n μ ≤ N
    have := (abs_le.1 (hb μ)).2
    exact_mod_cast this

/-- On a bounded set the periodisation is the finite sum over the translates of
`exists_finset_apply_add_eq_zero`. -/
theorem periodise_eq_sum [Fintype ι] {P r : ℝ} {F : (ι → ℝ) → ℝ} {S : Finset (ι → ℤ)}
    (hS : ∀ x : ι → ℝ, ‖x‖ ≤ r → ∀ n ∉ S, F (fun μ ↦ x μ + P * n μ) = 0) {x : ι → ℝ}
    (hx : ‖x‖ ≤ r) : periodise P F x = ∑ n ∈ S, F (fun μ ↦ x μ + P * n μ) :=
  tsum_eq_sum fun n hn ↦ hS x hx n hn

theorem periodise_eventuallyEq_sum [Fintype ι] {P r : ℝ} {F : (ι → ℝ) → ℝ}
    {S : Finset (ι → ℤ)}
    (hS : ∀ x : ι → ℝ, ‖x‖ ≤ r → ∀ n ∉ S, F (fun μ ↦ x μ + P * n μ) = 0) {x₀ : ι → ℝ}
    (hx₀ : ‖x₀‖ < r) :
    periodise P F =ᶠ[𝓝 x₀] fun x ↦ ∑ n ∈ S, F (fun μ ↦ x μ + P * n μ) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx₀] with x hx
  exact periodise_eq_sum hS (le_of_lt hx)

/-- **The periodisation of a compactly supported `C^k` function is `C^k`.** -/
theorem contDiff_periodise [Fintype ι] {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    {k : WithTop ℕ∞} (hFd : ContDiff ℝ k F) (hF : HasCompactSupport F) :
    ContDiff ℝ k (periodise P F) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_
  obtain ⟨S, hS⟩ := exists_finset_apply_add_eq_zero hP hF (‖x₀‖ + 1)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (periodise_eventuallyEq_sum hS (by linarith))
  refine (ContDiff.sum fun n _ ↦ ?_).contDiffAt
  exact hFd.comp (contDiff_id.add (contDiff_const (c := fun μ ↦ P * (n μ : ℝ))))

/-- **The derivative of a periodisation is the periodisation of the derivative**:
`D(periodise P F) x₀ v = periodise P (D F · v) x₀` for compactly supported differentiable `F`. -/
theorem fderiv_periodise_apply [Finite ι] {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    (hFd : Differentiable ℝ F) (hF : HasCompactSupport F) (x₀ v : ι → ℝ) :
    fderiv ℝ (periodise P F) x₀ v = periodise P (fun y ↦ fderiv ℝ F y v) x₀ := by
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := exists_finset_apply_add_eq_zero hP hF (‖x₀‖ + 1)
  have hzero : ∀ n ∉ S, fderiv ℝ F (fun μ ↦ x₀ μ + P * n μ) = 0 := by
    intro n hn
    have hc : Tendsto (fun y : ι → ℝ ↦ fun μ ↦ y μ - P * n μ)
        (𝓝 (fun μ ↦ x₀ μ + P * n μ)) (𝓝 x₀) := by
      have h := (continuous_id.sub (continuous_const (y := fun μ ↦ P * (n μ : ℝ)))).tendsto
        (fun μ ↦ x₀ μ + P * (n μ : ℝ))
      simpa [Pi.sub_def] using h
    have hev : F =ᶠ[𝓝 (fun μ ↦ x₀ μ + P * n μ)] fun _ ↦ 0 := by
      filter_upwards [hc ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (by linarith : ‖x₀‖ < ‖x₀‖ + 1))] with y hy
      have hy' : ‖fun μ ↦ y μ - P * n μ‖ < ‖x₀‖ + 1 := hy
      simpa using hS _ hy'.le n hn
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hd : ∀ n ∈ S, DifferentiableAt ℝ (fun x : ι → ℝ ↦ F fun μ ↦ x μ + P * n μ) x₀ :=
    fun n _ ↦ (hFd.comp (differentiable_id.add_const fun μ ↦ P * (n μ : ℝ))).differentiableAt
  have hsum : periodise P (fun y ↦ fderiv ℝ F y v) x₀ =
      ∑ n ∈ S, fderiv ℝ F (fun μ ↦ x₀ μ + P * n μ) v :=
    tsum_eq_sum fun n hn ↦ by
      change fderiv ℝ F (fun μ ↦ x₀ μ + P * n μ) v = 0
      rw [hzero n hn]
      rfl
  rw [hsum, (periodise_eventuallyEq_sum hS (by linarith)).fderiv_eq, fderiv_fun_sum hd,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have e := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := x₀) (fun μ ↦ P * (n μ : ℝ))
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L v) e

/-- **The periodisation of a continuous compactly supported function is bounded.** -/
theorem exists_abs_periodise_le [Finite ι] {P : ℝ} (hP : 0 < P) {F : (ι → ℝ) → ℝ}
    (hFc : Continuous F) (hF : HasCompactSupport F) : ∃ C, ∀ x, |periodise P F x| ≤ C := by
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := exists_finset_apply_add_eq_zero hP hF P
  obtain ⟨C₀, hC₀⟩ := hFc.bounded_above_of_compact_support hF
  refine ⟨S.card * C₀, fun x ↦ ?_⟩
  have hx' : ∀ μ, 0 ≤ x μ + P * ((-⌊x μ / P⌋ : ℤ) : ℝ) ∧
      x μ + P * ((-⌊x μ / P⌋ : ℤ) : ℝ) < P := fun μ ↦ by
    have h1 := Int.floor_le (x μ / P)
    have h2 := Int.lt_floor_add_one (x μ / P)
    have h3 : P * (x μ / P) = x μ := by field_simp
    push_cast
    constructor <;> nlinarith
  have hn : ‖fun μ ↦ x μ + P * ((-⌊x μ / P⌋ : ℤ) : ℝ)‖ ≤ P :=
    (pi_norm_le_iff_of_nonneg hP.le).2 fun μ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx' μ).1]
      exact (hx' μ).2.le
  rw [← periodise_add P F x fun μ ↦ -⌊x μ / P⌋, periodise_eq_sum hS hn]
  calc |∑ n ∈ S, F (fun μ ↦ (x μ + P * ((-⌊x μ / P⌋ : ℤ) : ℝ)) + P * n μ)|
      ≤ ∑ n ∈ S, |F (fun μ ↦ (x μ + P * ((-⌊x μ / P⌋ : ℤ) : ℝ)) + P * n μ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, C₀ := Finset.sum_le_sum fun n _ ↦ by
        rw [← Real.norm_eq_abs]
        exact hC₀ _
    _ = S.card * C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
