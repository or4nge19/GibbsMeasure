/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Taylor remainders of bounded holomorphic maps

Let `f` be complex analytic on the ball of radius `R` about `0`, with `‖f‖ ≤ M` there. For
`‖x‖ < ρ < R`, the Taylor polynomial of order `N` at `0` approximates `f x` with error at most
`M q^N / (1 - q)`, `q = ‖x‖ / ρ`:

* `norm_sub_sum_taylor_le_of_ball`, one complex variable, from the Taylor series
  (`Complex.hasSum_taylorSeries_on_ball`) and Cauchy's estimate
  (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`);
* `norm_sub_sum_iteratedFDeriv_le_of_ball`, on a complex normed space, along the complex line of
  `x`: `‖f x - ∑_{n < N} (n!)⁻¹ D^n f(0)(x, …, x)‖ ≤ M q^N / (1 - q)`
  (`iteratedDeriv_comp_smul_eq_iteratedFDeriv`: the derivatives of `t ↦ f (t x)` at `0` are
  `D^n f(0)(x, …, x)`).

The bound does not depend on the dimension. It is the remainder estimate of the expansions of
T. Bałaban, CMP 109 (1987): the expansion (3.34) of a local term in the background field up to the
fifth order, with remainder (3.35), and the bound (3.54) of Lemma 4, `E₀ α₃⁻⁵ |B|⁵ e^{-κ d_j(X)}`
up to the factor `1 / (1 - q)`, given analyticity and the bound (1.18) on a ball of radius `α₃`.
-/

@[expose] public section

open Metric Nat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The Taylor remainder of a bounded holomorphic function of one variable**: for `g`
differentiable on the disc of radius `R` and bounded by `M` there, and `‖z‖ < ρ < R`,
`‖g z - ∑_{n < N} z^n g^{(n)}(0) / n!‖ ≤ M q^N / (1 - q)`, `q = ‖z‖ / ρ`. -/
theorem norm_sub_sum_taylor_le_of_ball {g : ℂ → F} {R M ρ : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ M)
    (hρR : ρ < R) {z : ℂ} (hz : ‖z‖ < ρ) (N : ℕ) :
    ‖g z - ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ • z ^ n • iteratedDeriv n g 0‖ ≤
      M * (‖z‖ / ρ) ^ N / (1 - ‖z‖ / ρ) := by
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt hz
  have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.trans hρR)
  have hsum := Complex.hasSum_taylorSeries_on_ball hg hzR
  simp only [sub_zero] at hsum
  set q := ‖z‖ / ρ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hρ]; exact hz
  have hcl : DiffContOnCl ℂ g (ball 0 ρ) :=
    (hg.mono (closedBall_subset_ball hρR)).diffContOnCl_ball le_rfl
  have hsph : ∀ w ∈ sphere (0 : ℂ) ρ, ‖g w‖ ≤ M := fun w hw ↦
    hM w (sphere_subset_closedBall.trans (closedBall_subset_ball hρR) hw)
  have hcoef : ∀ n, ‖(n ! : ℂ)⁻¹ • z ^ n • iteratedDeriv n g 0‖ ≤ M * q ^ n := fun n ↦ by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hcl hsph
    rw [norm_smul, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc (n ! : ℝ)⁻¹ * (‖z‖ ^ n * ‖iteratedDeriv n g 0‖)
        ≤ (n ! : ℝ)⁻¹ * (‖z‖ ^ n * (n ! * M / ρ ^ n)) := by gcongr
      _ = M * q ^ n := by
        rw [hq, div_pow]
        field_simp
  have htail := (hasSum_nat_add_iff' N).2 hsum
  have hgeom : HasSum (fun n ↦ M * q ^ N * q ^ n) (M * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hle := htail.norm_le_of_bounded hgeom fun n ↦
    (hcoef (n + N)).trans_eq (by rw [pow_add]; ring)
  rw [div_eq_mul_inv]
  exact hle

omit [CompleteSpace F] in
/-- **The derivatives along a complex line**: the `n`-th derivative of `t ↦ f (t x)` at `0` is
`D^n f(0)(x, …, x)`, for `f` analytic on an open set containing `0`. -/
theorem iteratedDeriv_comp_smul_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → F} {s : Set E} (hs : IsOpen s) (h0 : (0 : E) ∈ s)
    (hf : AnalyticOnNhd ℂ f s) (x : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦ f (t • x)) 0 = iteratedFDeriv ℂ n f 0 (fun _ ↦ x) := by
  set g : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ x
  have hg : ∀ t, g t = t • x := fun t ↦ rfl
  have hcd : ContDiffOn ℂ n f s := hf.contDiffOn hs.uniqueDiffOn
  have hpre : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have h0' : (0 : ℂ) ∈ g ⁻¹' s := by simpa [hg] using h0
  have hcomp := g.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn hpre.uniqueDiffOn
    (x := 0) (by simpa [hg] using h0) (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre h0', iteratedFDerivWithin_of_isOpen n hs
    (by simpa [hg] using h0)] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have e : (fun t : ℂ ↦ f (t • x)) = f ∘ g := funext fun t ↦ by simp [hg]
  rw [e, hcomp]
  simp [hg]

/-- **The Taylor remainder of a bounded holomorphic map**, dimension-free: for `f` analytic on the
ball of radius `R` about `0` of a complex normed space and bounded by `M` there, and
`‖x‖ < ρ < R`, `‖f x - ∑_{n < N} (n!)⁻¹ D^n f(0)(x, …, x)‖ ≤ M q^N / (1 - q)`, `q = ‖x‖ / ρ`. -/
theorem norm_sub_sum_iteratedFDeriv_le_of_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → F} {R M ρ : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) (hρR : ρ < R) {x : E} (hx : ‖x‖ < ρ) (N : ℕ) :
    ‖f x - ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ ↦ x)‖ ≤
      M * (‖x‖ / ρ) ^ N / (1 - ‖x‖ / ρ) := by
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx
  have hR : 0 < R := hρ.trans hρR
  have h0 : (0 : E) ∈ ball (0 : E) R := mem_ball_self hR
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases N with _ | N
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, norm_zero, zero_div, pow_zero,
        mul_one, sub_zero, div_one]
      exact hM 0 h0
    · rw [Finset.sum_range_succ', norm_zero, zero_div, zero_pow (Nat.succ_ne_zero N), mul_zero,
        zero_div]
      have : ∀ n ∈ Finset.range N, (((n + 1) ! : ℂ)⁻¹ •
          iteratedFDeriv ℂ (n + 1) f 0 (fun _ ↦ (0 : E))) = 0 := fun n _ ↦ by
        rw [ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (n + 1)) rfl, smul_zero]
      rw [Finset.sum_eq_zero this, zero_add]
      simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set g : ℂ → F := fun t ↦ f (t • x)
  have hgd : DifferentiableOn ℂ g (ball 0 (R / ‖x‖)) := by
    refine hf.differentiableOn.comp (differentiableOn_id.smul_const x) fun t ht ↦ ?_
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_smul, ← lt_div_iff₀ hxn]
    exact ht
  have hgM : ∀ t ∈ ball (0 : ℂ) (R / ‖x‖), ‖g t‖ ≤ M := fun t ht ↦ by
    refine hM _ ?_
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_smul, ← lt_div_iff₀ hxn]
    exact ht
  have h1 : ‖(1 : ℂ)‖ < ρ / ‖x‖ := by rw [norm_one, one_lt_div hxn]; exact hx
  have h := norm_sub_sum_taylor_le_of_ball hgd hgM
    ((div_lt_div_iff_of_pos_right hxn).2 hρR) h1 N
  have e1 : g 1 = f x := by simp [g]
  have e2 : ∀ n, ((n ! : ℂ)⁻¹ • (1 : ℂ) ^ n • iteratedDeriv n g 0) =
      (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ ↦ x) := fun n ↦ by
    rw [one_pow, one_smul, iteratedDeriv_comp_smul_eq_iteratedFDeriv isOpen_ball h0 hf x n]
  have e3 : ‖(1 : ℂ)‖ / (ρ / ‖x‖) = ‖x‖ / ρ := by
    rw [norm_one]
    field_simp
  rw [e1, e3] at h
  simpa only [e2] using h
