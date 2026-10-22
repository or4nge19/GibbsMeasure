/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Laplacian of a radial function

For `f(x) = g(‖x‖²)` on a real inner product space, with `g` twice differentiable at `‖x‖²`:

* `iteratedFDeriv_two_comp_norm_sq`: `D²f(x)(u, v) = 4 g''(‖x‖²) ⟪x, u⟫ ⟪x, v⟫ + 2 g'(‖x‖²) ⟪u, v⟫`;
* `laplacian_comp_norm_sq`: `Δf(x) = 4 ‖x‖² g''(‖x‖²) + 2 n g'(‖x‖²)`, `n` the dimension;
* `laplacian_norm_sq_zpow`: `Δ (‖x‖²)^k = 2k (2k + n - 2) (‖x‖²)^(k-1)` for `x ≠ 0`;
* `laplacian_inv_norm_sq_mul_log_norm`:
  `Δ (‖x‖⁻² log ‖x‖) = (2 (4 - n) log ‖x‖ + n - 6) ‖x‖⁻⁴` for `x ≠ 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace Laplacian
open InnerProductSpace Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Hessian of a radial function**: for `g` of class `C²` at `‖x‖²`,
`D²(g ∘ ‖·‖²)(x)(u, v) = 4 g''(‖x‖²) ⟪x, u⟫ ⟪x, v⟫ + 2 g'(‖x‖²) ⟪u, v⟫`. -/
theorem iteratedFDeriv_two_comp_norm_sq {g : ℝ → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2))
    (u v : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ g (‖y‖ ^ 2)) x ![u, v] =
      4 * deriv (deriv g) (‖x‖ ^ 2) * ⟪x, u⟫ * ⟪x, v⟫ + 2 * deriv g (‖x‖ ^ 2) * ⟪u, v⟫ := by
  set f : E → ℝ := fun y ↦ g (‖y‖ ^ 2)
  have hf : ContDiffAt ℝ 2 f x := hg.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hclm := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : E ↦ v) hdiff
    (differentiableAt_const v)
  have h1 : fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u := by
    rw [hclm]
    simp
  rw [h1]
  -- near `x`, `D f(y) v = g'(‖y‖²) · 2 ⟪y, v⟫`
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (‖y‖ ^ 2) :=
    ((continuous_norm.pow 2).continuousAt (x := x)).eventually (hg.eventually (by simp))
  have hev : (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x] fun y ↦ deriv g (‖y‖ ^ 2) * (2 * ⟪y, v⟫) :=
    hnear.mono fun y hy ↦ by
      have hd := (hy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      change fderiv ℝ (g ∘ fun y : E ↦ ‖y‖ ^ 2) y v = _
      rw [hd.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
      ring
  rw [hev.fderiv_eq]
  -- the derivative of `y ↦ g'(‖y‖²) · 2 ⟪y, v⟫`
  have hg' : DifferentiableAt ℝ (deriv g) (‖x‖ ^ 2) := by
    have h := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
    have he : (fun s ↦ fderiv ℝ g s 1) = deriv g := funext fun s ↦ fderiv_apply_one_eq_deriv
    rwa [he] at h
  have hdg := hg'.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h0 : HasFDerivAt (fun y : E ↦ ⟪y, v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt (x := x) using 1
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  have hd' : HasFDerivAt (fun y ↦ deriv g (‖y‖ ^ 2) * (2 * ⟪y, v⟫)) _ x :=
    hdg.mul (h0.const_mul 2)
  rw [hd'.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply,
    Function.comp_apply]
  rw [real_inner_comm u v]
  ring

/-- **The Laplacian of a radial function**: `Δ (g ∘ ‖·‖²)(x) = 4 ‖x‖² g''(‖x‖²) + 2 n g'(‖x‖²)`,
`n = dim E`. -/
theorem laplacian_comp_norm_sq [FiniteDimensional ℝ E] {g : ℝ → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    Δ (fun y : E ↦ g (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + 2 * Module.finrank ℝ E * deriv g (‖x‖ ^ 2) := by
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_comp_norm_sq hg, Finset.sum_add_distrib]
  have h1 : ∑ i, ⟪x, b i⟫ * ⟪x, b i⟫ = ‖x‖ ^ 2 := by
    have := b.sum_sq_norm_inner_left x
    simpa [Real.norm_eq_abs, sq_abs, sq] using this
  have h2 : ∀ i, ⟪b i, b i⟫ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simp only [h2, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ i, 4 * deriv (deriv g) (‖x‖ ^ 2) * ⟪x, b i⟫ * ⟪x, b i⟫ =
      4 * deriv (deriv g) (‖x‖ ^ 2) * ∑ i, ⟪x, b i⟫ * ⟪x, b i⟫ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring, h1, Fintype.card_fin]
  ring

theorem contDiffAt_zpow_of_ne_zero {n : WithTop ℕ∞} (k : ℤ) {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ n (fun t : ℝ ↦ t ^ k) s := by
  rcases k with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow m).contDiffAt
  · simp only [zpow_negSucc]
    exact (contDiff_id.pow (m + 1)).contDiffAt.inv (pow_ne_zero _ hs)

/-- **The Laplacian of a power of the norm**: `Δ (‖x‖²)^k = 2k (2k + n - 2) (‖x‖²)^(k-1)` for
`x ≠ 0`, `n = dim E`. -/
theorem laplacian_norm_sq_zpow [FiniteDimensional ℝ E] (k : ℤ) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ (‖y‖ ^ 2) ^ k) x =
      2 * k * (2 * k + Module.finrank ℝ E - 2) * (‖x‖ ^ 2) ^ (k - 1) := by
  have hs : ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [laplacian_comp_norm_sq (contDiffAt_zpow_of_ne_zero k hs), deriv_zpow',
    ((hasDerivAt_zpow (k - 1) (‖x‖ ^ 2) (Or.inl hs)).const_mul (k : ℝ)).deriv]
  have hk : (‖x‖ ^ 2) ^ (k - 1 - 1) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (k - 1) := by
    rw [← zpow_add_one₀ hs]
    ring_nf
  push_cast
  linear_combination (4 * (k : ℝ) * (k - 1)) * hk

/-- **The Laplacian of `‖x‖⁻² log ‖x‖`**: `(2 (4 - n) log ‖x‖ + n - 6) ‖x‖⁻⁴` for `x ≠ 0`,
`n = dim E`; in dimension `4` it is `-2 ‖x‖⁻⁴`. -/
theorem laplacian_inv_norm_sq_mul_log_norm [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    Δ (fun y : E ↦ (‖y‖ ^ 2)⁻¹ * Real.log ‖y‖) x =
      (2 * (4 - Module.finrank ℝ E) * Real.log ‖x‖ + Module.finrank ℝ E - 6) * (‖x‖ ^ 4)⁻¹ := by
  set g : ℝ → ℝ := fun s ↦ s⁻¹ * (Real.log s / 2)
  have hfun : (fun y : E ↦ (‖y‖ ^ 2)⁻¹ * Real.log ‖y‖) = fun y ↦ g (‖y‖ ^ 2) := by
    funext y
    simp only [g, Real.log_pow]
    push_cast
    ring
  have hs : 0 < ‖x‖ ^ 2 := by positivity
  have hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2) :=
    (contDiffAt_inv ℝ hs.ne').mul ((Real.contDiffAt_log.2 hs.ne').div_const 2)
  rw [hfun, laplacian_comp_norm_sq hg]
  -- `g' = (1 - log s) / (2 s²)` and `g'' = (2 log s - 3) / (2 s³)` for `s > 0`
  have hd : ∀ s : ℝ, 0 < s → deriv g s = (1 - Real.log s) / (2 * s ^ 2) := fun s hs ↦ by
    have h : HasDerivAt g _ s := (hasDerivAt_inv hs.ne').mul
      ((Real.hasDerivAt_log hs.ne').div_const 2)
    rw [h.deriv]
    field_simp
    ring
  have hdev : deriv g =ᶠ[𝓝 (‖x‖ ^ 2)] fun s ↦ (1 - Real.log s) / (2 * s ^ 2) :=
    (lt_mem_nhds hs).mono fun s hs ↦ hd s hs
  have hdd : deriv (deriv g) (‖x‖ ^ 2) =
      (2 * Real.log (‖x‖ ^ 2) - 3) / (2 * (‖x‖ ^ 2) ^ 3) := by
    rw [hdev.deriv_eq]
    have h : HasDerivAt (fun s : ℝ ↦ (1 - Real.log s) / (2 * s ^ 2)) _ (‖x‖ ^ 2) :=
      ((hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).sub (Real.hasDerivAt_log hs.ne')).div
        ((hasDerivAt_pow 2 (‖x‖ ^ 2)).const_mul 2) (by positivity)
    rw [h.deriv]
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [hdd, hd _ hs, Real.log_pow]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  push_cast
  field_simp
  ring
