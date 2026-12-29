/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.CubeInversion
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoveringKernel
public import Mathlib.Algebra.Order.Field.Pointwise

/-!
# The torus kernel as the periodization of `H^∞`

For the straight-line reconstruction of odd block side `n` in `d = #ι ≤ 3` dimensions, the
kernel symbol `K_{μν}(·; x)` (`lineLandauKernelSymbol`) at `x ∈ η ℤ^ι` is, on the closed Brillouin
zone `[-π, π]^ι`, the Fourier series of the translates of the covering kernel
`H^∞` (`lineCoveringKernel`):

  `K_{μν}(p; x) = ∑_{j ∈ ℤ^ι} H^∞_{μν}(x - j) e^{i p·j}`   (`lineLandauKernelSymbol_hasSum`),

QED3 `31a47c5`, L5191–5200, absolutely convergent by the decay of `H^∞`
(`covering_reconstruction_locality`). The coefficients are the translates because
`K(p; x - j) = e^{-i p·j} K(p; x)` (`lineLandauKernelSymbol_add_intCast`); the series is summed at
every point of the closed zone by `UnitAddTorus.tsum_mul_mFourier_coe_eq_of_continuousOn`, so no
face cancellation is used.

Averaging on the coarse grid `p̃ ∈ (2π / N) ℤ^ι` keeps the translates by `N ℤ^ι`
(`ZMod.sum_torusChar` through `torusChar_intCast_eq_cexp_coarseAngle`), and the torus kernel sum
of `lineLandauMinimizer_one_single_apply` is real (`im_sum_torusChar_mul_lineLandauKernelSymbol`),
so (eq:kernel-periodization, L5204–5209, `hasSum_lineCoveringKernel_add_mul`)

  `H_k^{ph}(b, b') = n H(δ_{b'})(b) = ∑_{m ∈ ℤ^ι} H^∞_{μν}(x + N m)`,  `x = r / n + j`.
-/

@[expose] public section

open Finset Function Complex MeasureTheory
open scoped Real Pointwise

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- **Integer translations of the kernel symbol** (QED3 `31a47c5`, L5191): for `j ∈ ℤ^ι`,
`K_{μν}(p; r + j) = e^{i p·j} K_{μν}(p; r)`, since `e^{2πi m·j} = 1`. -/
theorem lineLandauKernelSymbol_add_intCast [DecidableEq ι] (n : ℕ) (p : ι → ℂ) (r : ι → ℝ)
    (j : ι → ℤ) (μ ν : ι) :
    lineLandauKernelSymbol n p (r + fun σ ↦ (j σ : ℝ)) μ ν =
      cexp (I * ∑ σ, p σ * j σ) * lineLandauKernelSymbol n p r μ ν := by
  rw [lineLandauKernelSymbol, lineLandauKernelSymbol, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have h : I * ∑ σ, aliasPoint p m σ * (((r + fun σ ↦ (j σ : ℝ)) σ : ℝ) : ℂ) =
      I * ∑ σ, p σ * j σ + I * ∑ σ, aliasPoint p m σ * r σ +
        ((∑ σ, m σ * j σ : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Pi.add_apply]
    push_cast
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [aliasPoint]
    ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_assoc]

/-- **The Fourier coefficients of the kernel symbol are the translates of `H^∞`** (QED3
`31a47c5`, L5191–5193): `H^∞_{μν}(x - j) = (2π)^{-d} ∫_{[-π, π]^d} e^{-i p·j} K_{μν}(p; x) dp`. -/
theorem lineCoveringKernel_sub_intCast (n : ℕ) (x : ι → ℝ) (j : ι → ℤ) (μ ν : ι) :
    lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν =
      ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ p in Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π,
        cexp (-(I * ∑ σ, (p σ : ℂ) * j σ)) *
          lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν := by
  have hx : (x - fun σ ↦ (j σ : ℝ)) = x + fun σ ↦ ((-j) σ : ℝ) := by
    funext σ
    simp [sub_eq_add_neg]
  rw [lineCoveringKernel, hx]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [lineLandauKernelSymbol_add_intCast]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib]

/-- **The cube coefficients of `u ↦ K(2π u; x)`**: on `(-1/2, 1/2]^ι`,
`∫ e^{-2πi j·u} K_{μν}(2π u; x) du = H^∞_{μν}(x - j)` (the substitution `p = 2π u`). -/
theorem integral_cube_fourierChar_mul_lineLandauKernelSymbol (n : ℕ) (x : ι → ℝ) (j : ι → ℤ)
    (μ ν : ι) :
    ∫ u in {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        ((Real.fourierChar (-∑ i, (j i : ℝ) * u i) : Circle) : ℂ) *
          lineLandauKernelSymbol n (fun σ ↦ ((2 * π * u σ : ℝ) : ℂ)) x μ ν =
      lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν := by
  rw [lineCoveringKernel_sub_intCast]
  set G : (ι → ℝ) → ℂ := fun p ↦ cexp (-(I * ∑ σ, (p σ : ℂ) * j σ)) *
    lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν with hG_def
  have hG : ∀ u : ι → ℝ, ((Real.fourierChar (-∑ i, (j i : ℝ) * u i) : Circle) : ℂ) *
      lineLandauKernelSymbol n (fun σ ↦ ((2 * π * u σ : ℝ) : ℂ)) x μ ν =
        G ((2 * π) • u) := fun u ↦ by
    simp only [hG_def, Pi.smul_apply, smul_eq_mul, Real.fourierChar_apply]
    congr 2
    have hs : ∑ σ, ((2 * π * u σ : ℝ) : ℂ) * (j σ : ℂ) =
        2 * π * ∑ σ, (j σ : ℂ) * (u σ : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_
      push_cast
      ring
    rw [hs]
    push_cast
    ring
  have hset : (2 * π) • {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      Set.univ.pi fun _ : ι ↦ Set.Ioc (-π) π := by
    have h1 : {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
        Set.univ.pi fun _ : ι ↦ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      ext
      simp
    rw [h1, Set.smul_set_univ_pi]
    congr 1
    funext i
    rw [Pi.smul_apply, LinearOrderedField.smul_Ioc Real.two_pi_pos]
    congr 1 <;> ring
  have hae : (Set.univ.pi fun _ : ι ↦ Set.Ioc (-π) π) =ᵐ[volume]
      Set.univ.pi fun _ : ι ↦ Set.Icc (-π) π := by
    rw [Set.pi_univ_Icc, volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  refine (integral_congr_ae (ae_of_all _ hG)).trans ?_
  rw [Measure.setIntegral_comp_smul_of_pos volume G _ Real.two_pi_pos,
    Module.finrank_fintype_fun_eq_card, hset, setIntegral_congr_set hae, Complex.real_smul]
  push_cast
  rfl

/-- **The translates of `H^∞` are absolutely summable** (odd `n`, `d ≤ 3`, `x ∈ η ℤ^ι`): by the
decay `|H^∞(y)| ≤ C e^{-γ_H |y|_1}` of `covering_reconstruction_locality`. -/
theorem summable_norm_lineCoveringKernel_sub_intCast (hd : Fintype.card ι ≤ 3) {n : ℕ}
    (hn : Odd n) {x : ι → ℝ} (hx : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) (μ ν : ι) :
    Summable fun j : ι → ℤ ↦ ‖lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν‖ := by
  obtain ⟨B, hB0, -, hdec⟩ := covering_reconstruction_locality (ι := ι) hd
  obtain ⟨C, hC⟩ := hdec (1 / 2) (by norm_num) (by norm_num)
  generalize hγ : (Real.sin (5 * π / 8) / (5 * π / 8)) ^ ((2 * Fintype.card ι + 2) *
    Fintype.card ι) / (16 * B) / 2 = γ at hC
  have hs : 0 < Real.sin (5 * π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hγ0 : 0 < γ := by
    rw [← hγ]
    exact div_pos (div_pos (pow_pos (div_pos hs (by positivity)) _) (by positivity)) two_pos
  set A : ℝ := ∑ τ, |x τ| with hA
  refine ((summable_exp_neg_mul_norm_int hγ0).mul_left
    (max C 0 * Real.exp (γ * A))).of_nonneg_of_le (fun j ↦ norm_nonneg _) fun j ↦ ?_
  have hxj : ∀ τ, ∃ k : ℤ, (n : ℝ) * (x - fun σ ↦ (j σ : ℝ)) τ = k := fun τ ↦ by
    obtain ⟨k, hk⟩ := hx τ
    exact ⟨k - n * j τ, by simp only [Pi.sub_apply]; push_cast; rw [mul_sub, hk]⟩
  have h1 := (hC n hn _ hxj μ ν μ).1
  have hj : ‖j‖ ≤ ∑ τ, |(x - fun σ ↦ (j σ : ℝ)) τ| + A := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun τ ↦ ?_
    rw [Int.norm_eq_abs]
    have h2 : |x τ - j τ| ≤ ∑ τ, |(x - fun σ ↦ (j σ : ℝ)) τ| :=
      single_le_sum (f := fun τ ↦ |(x - fun σ ↦ (j σ : ℝ)) τ|) (fun τ _ ↦ abs_nonneg _)
        (mem_univ τ)
    have h3 : |x τ| ≤ A :=
      single_le_sum (f := fun τ ↦ |x τ|) (fun τ _ ↦ abs_nonneg _) (mem_univ τ)
    have h4 : |(j τ : ℝ)| ≤ |x τ - j τ| + |x τ| := by
      calc |(j τ : ℝ)| = |-(x τ - j τ) + x τ| := by ring_nf
        _ ≤ |-(x τ - j τ)| + |x τ| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    linarith
  calc ‖lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν‖
      ≤ C * Real.exp (-(γ * ∑ τ, |(x - fun σ ↦ (j σ : ℝ)) τ|)) :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans h1
    _ ≤ max C 0 * Real.exp (-(γ * ∑ τ, |(x - fun σ ↦ (j σ : ℝ)) τ|)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (γ * A) * Real.exp (-(γ * ‖j‖)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)
        have := mul_le_mul_of_nonneg_left hj hγ0.le
        linarith

/-- **The kernel symbol is the Fourier series of the translates of `H^∞`** (QED3 `31a47c5`,
L5191–5200; odd `n`, `d ≤ 3`, as in the source): for `x ∈ η ℤ^ι` and `p ∈ [-π, π]^ι`,
`K_{μν}(p; x) = ∑_{j ∈ ℤ^ι} H^∞_{μν}(x - j) e^{i p·j}`, absolutely convergent
(`summable_norm_lineCoveringKernel_sub_intCast`). -/
theorem lineLandauKernelSymbol_hasSum (hd : Fintype.card ι ≤ 3) {n : ℕ} (hn : Odd n)
    {x : ι → ℝ} (hx : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k) (μ ν : ι) {p : ι → ℝ}
    (hp : ∀ τ, p τ ∈ Set.Icc (-π) π) :
    HasSum (fun j : ι → ℤ ↦ lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν *
      cexp (I * ∑ σ, (p σ : ℂ) * j σ)) (lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν) := by
  have hsum := summable_norm_lineCoveringKernel_sub_intCast hd hn hx μ ν
  obtain ⟨B, hB1, hB⟩ := exists_common_bound_of_odd ι hd
  have hs : 0 < Real.sin (5 * π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hg : 0 < (Real.sin (5 * π / 8) / (5 * π / 8)) ^
      ((2 * Fintype.card ι + 2) * Fintype.card ι) / (16 * B) :=
    div_pos (pow_pos (div_pos hs (by positivity)) _) (by positivity)
  have hdiff : ∀ q : ι → ℝ, (∀ τ, |q τ| ≤ π) →
      DifferentiableAt ℂ (fun w ↦ lineLandauKernelSymbol n w x μ ν) (fun σ ↦ (q σ : ℂ)) :=
    fun q hq ↦ differentiableAt_lineLandauKernelSymbol_of_analyticAt (fun m hm ↦
      (lineLandau_strip_regular_of_bound hd hB1 hB hn (w := fun σ ↦ (q σ : ℂ))
        (fun τ ↦ by simpa using hq τ) (fun τ ↦ by simpa using hg)).2.2.2.1 m hm μ ν) x
  set F : (ι → ℝ) → ℂ :=
    fun u ↦ lineLandauKernelSymbol n (fun σ ↦ ((2 * π * u σ : ℝ) : ℂ)) x μ ν with hF_def
  have hF : ContinuousOn F (Set.univ.pi fun _ : ι ↦ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 1)) := by
    intro u hu
    have hq : ∀ τ, |2 * π * u τ| ≤ π := fun τ ↦ by
      have h := Set.mem_univ_pi.1 hu τ
      rw [Set.mem_Icc] at h
      rw [abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    have hc : Continuous fun u : ι → ℝ ↦ fun σ ↦ ((2 * π * u σ : ℝ) : ℂ) := by fun_prop
    exact ((hdiff (fun τ ↦ 2 * π * u τ) hq).continuousAt.comp hc.continuousAt).continuousWithinAt
  have hu : ∀ τ, p τ / (2 * π) ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + 1) := fun τ ↦ by
    have hpi := Real.two_pi_pos
    rw [Set.mem_Icc, le_div_iff₀ hpi, div_le_iff₀ hpi]
    constructor <;> linarith [(hp τ).1, (hp τ).2]
  have key := UnitAddTorus.tsum_mul_mFourier_coe_eq_of_continuousOn (fun _ ↦ (-1 / 2 : ℝ)) hF
    hsum.of_norm (fun j ↦ integral_cube_fourierChar_mul_lineLandauKernelSymbol n x j μ ν)
    (u := fun σ ↦ p σ / (2 * π)) hu
  have he : ∀ j : ι → ℤ, UnitAddTorus.mFourier j (fun i ↦ ((p i / (2 * π) : ℝ) : UnitAddCircle)) =
      cexp (I * ∑ σ, (p σ : ℂ) * j σ) := fun j ↦ by
    rw [UnitAddTorus.mFourier_coe, mul_sum]
    congr 1
    refine sum_congr rfl fun σ _ ↦ ?_
    push_cast
    field_simp
  have hFp : F (fun σ ↦ p σ / (2 * π)) = lineLandauKernelSymbol n (fun σ ↦ (p σ : ℂ)) x μ ν := by
    simp only [hF_def]
    congr 2
    funext σ
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hn1 : ∀ j : ι → ℤ, ‖cexp (I * ∑ σ, (p σ : ℂ) * j σ)‖ = 1 := fun j ↦ by
    rw [show I * ∑ σ, (p σ : ℂ) * j σ = ((∑ σ, p σ * j σ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsum' : Summable fun j : ι → ℤ ↦ lineCoveringKernel n (x - fun σ ↦ (j σ : ℝ)) μ ν *
      cexp (I * ∑ σ, (p σ : ℂ) * j σ) :=
    Summable.of_norm_bounded hsum fun j ↦ by rw [norm_mul, hn1, mul_one]
  rw [hsum'.hasSum_iff, ← hFp, ← key]
  exact tsum_congr fun j ↦ by rw [he]

omit [LinearOrder ι] in
/-- **The coarse character at an integer vector**: `e_p(k) = e^{i p̃·k}`, `p̃ = coarseAngle N p`
(`p` read in `(-N/2, N/2]`). -/
theorem torusChar_intCast_eq_cexp_coarseAngle (N : ℕ) [NeZero N] (p : ι → ZMod N)
    (k : ι → ℤ) :
    ZMod.torusChar N p (fun σ ↦ (k σ : ZMod N)) = cexp (I * ∑ σ, coarseAngle N p σ * k σ) := by
  rw [mul_sum, Complex.exp_sum]
  simp only [ZMod.torusChar]
  refine prod_congr rfl fun σ _ ↦ ?_
  rw [← ZMod.coe_valMinAbs (p σ), coe_zmod_intCast]
  simp only [coarseAngle]
  congr 1
  ring

/-- **The torus kernel sum is real**: `Im (N^{-d} ∑_p e_p(z - z') K_{μν}(p̃; r / n)) = 0`, since
the minimiser of `Re (i δ_{(z', ν)}) = 0` vanishes (`lineLandauMinimizer_one_planeWave_apply` at
the coefficients `i N^{-d} \bar e_p(z')`). -/
theorem im_sum_torusChar_mul_lineLandauKernelSymbol (n N : ℕ) [NeZero n] [NeZero N]
    (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (r : ι → ℤ) (μ : ι) :
    (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, ZMod.torusChar N p (z - z') *
      lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν).im = 0 := by
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hstar : ∀ p, star (ZMod.torusChar N p z') * ZMod.torusChar N p z =
      ZMod.torusChar N p (z - z') := fun p ↦ by
    rw [ZMod.torusChar_comm p z', ZMod.star_torusChar, ZMod.torusChar_comm, sub_eq_neg_add,
      ZMod.torusChar_add_right, mul_comm]
  have h0 : (∑ p, fun l : LatticeLink (ι → ZMod N) ι ↦ (I * (((N : ℂ) ^ Fintype.card ι)⁻¹ *
      star (ZMod.torusChar N p z')) * ZMod.torusChar N p l.site *
        if l.dir = ν then 1 else 0).re) = 0 := by
    funext l
    simp only [Finset.sum_apply, ← Complex.re_sum, Pi.zero_apply]
    have h := ZMod.sum_star_torusChar_mul_torusChar (M := N) z' l.site
    simp only [ZMod.torusChar_comm z', ZMod.torusChar_comm l.site] at h
    rw [show ∑ p, I * (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (ZMod.torusChar N p z')) *
        ZMod.torusChar N p l.site * (if l.dir = ν then 1 else 0) =
          I * ((N : ℂ) ^ Fintype.card ι)⁻¹ * (if l.dir = ν then 1 else 0) *
            ∑ p, star (ZMod.torusChar N p z') * ZMod.torusChar N p l.site by
      rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring, h]
    split_ifs
    · rw [mul_one, inv_mul_cancel_right₀ hN, Complex.I_re]
    all_goals simp
  have hH : (lineLandauMinimizer n N 1 (∑ p, fun l : LatticeLink (ι → ZMod N) ι ↦
      (I * (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (ZMod.torusChar N p z')) *
        ZMod.torusChar N p l.site * if l.dir = ν then 1 else 0).re) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ)
            ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))), μ⟩ = 0 := by
    simp only [h0, map_zero, Pi.zero_apply]
  rw [map_sum] at hH
  simp only [Finset.sum_apply, lineLandauMinimizer_one_planeWave_apply] at hH
  rw [← mul_sum, ← Complex.re_sum] at hH
  have h1 := (mul_eq_zero.1 hH).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)))
  rw [show ∑ p, I * (((N : ℂ) ^ Fintype.card ι)⁻¹ * star (ZMod.torusChar N p z')) *
      ZMod.torusChar N p z * lineLandauKernelSymbol n (coarseAngle N p)
        (fun σ ↦ (r σ : ℝ) / n) μ ν = I * (((N : ℂ) ^ Fintype.card ι)⁻¹ *
          ∑ p, ZMod.torusChar N p (z - z') * lineLandauKernelSymbol n (coarseAngle N p)
            (fun σ ↦ (r σ : ℝ) / n) μ ν) by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun p _ ↦ by rw [← hstar p]; ring,
    Complex.I_mul_re, neg_eq_zero] at h1
  exact h1

/-- **The torus kernel is the periodization of `H^∞`** (QED3 `31a47c5`,
(eq:kernel-periodization), L5180–5209; odd `n`, `d ≤ 3`): for the coarse link `b' = (z', ν)`, the
fine link `b = (n z + ⌊n/2⌋ + r, μ)` and a representative `j ∈ ℤ^ι` of `z - z'`,
`H_k^{ph}(b, b') = n H(δ_{b'})(b) = ∑_{m ∈ ℤ^ι} H^∞_{μν}(r / n + j + N m)`. The Fourier series
of `K(·; x)` (`lineLandauKernelSymbol_hasSum`), averaged on the grid `p̃ ∈ (2π / N) ℤ^ι`, keeps
the translates by `N ℤ^ι`. -/
theorem hasSum_lineCoveringKernel_add_mul (hd : Fintype.card ι ≤ 3) {n : ℕ} [NeZero n]
    (hn : Odd n) (N : ℕ) [NeZero N] (z' : ι → ZMod N) (ν : ι) (z : ι → ZMod N) (r : ι → ℤ)
    (μ : ι) {j : ι → ℤ} (hj : ∀ σ, (j σ : ZMod N) = z σ - z' σ) :
    HasSum (fun m : ι → ℤ ↦ lineCoveringKernel n (fun σ ↦ (r σ : ℝ) / n + j σ + N * m σ) μ ν)
      ((n : ℂ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ)
          ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))), μ⟩ : ℂ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  set x : ι → ℝ := fun σ ↦ (r σ : ℝ) / n + j σ with hx_def
  have hxη : ∀ τ, ∃ k : ℤ, (n : ℝ) * x τ = k := fun τ ↦ ⟨r τ + n * j τ, by
    simp only [hx_def]
    push_cast
    field_simp⟩
  -- the Fourier series at each grid point
  have hK : ∀ p : ι → ZMod N, HasSum (fun k : ι → ℤ ↦
      lineCoveringKernel n (x - fun σ ↦ (k σ : ℝ)) μ ν *
        ZMod.torusChar N p (fun σ ↦ (k σ : ZMod N)))
      (lineLandauKernelSymbol n (coarseAngle N p) x μ ν) := fun p ↦ by
    have h := lineLandauKernelSymbol_hasSum hd hn hxη μ ν
      (p := fun τ ↦ 2 * π * ((p τ).valMinAbs : ℝ) / N)
      (fun τ ↦ abs_le.1 (abs_two_pi_mul_valMinAbs_div_le (p τ)))
    rw [coarseAngle_eq_ofReal]
    convert h using 2 with k
    rw [torusChar_intCast_eq_cexp_coarseAngle N p k, coarseAngle_eq_ofReal]
  have hKx : ∀ p : ι → ZMod N, ZMod.torusChar N p (z - z') *
      lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν =
        lineLandauKernelSymbol n (coarseAngle N p) x μ ν := fun p ↦ by
    have hzz : z - z' = fun σ ↦ (j σ : ZMod N) := funext fun σ ↦ (hj σ).symm
    rw [hzz, torusChar_intCast_eq_cexp_coarseAngle N p j]
    exact (lineLandauKernelSymbol_add_intCast n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) j μ
      ν).symm
  -- the grid average keeps `k ∈ N ℤ^ι`
  have hc : ∀ k : ι → ℤ, ∑ p, ZMod.torusChar N p (fun σ ↦ (k σ : ZMod N)) =
      if (fun σ ↦ (k σ : ZMod N)) = 0 then (N : ℂ) ^ Fintype.card ι else 0 := fun k ↦ by
    rw [← ZMod.sum_torusChar]
    exact sum_congr rfl fun p _ ↦ ZMod.torusChar_comm p _
  set f : (ι → ℤ) → ℂ := fun k ↦ if (fun σ ↦ (k σ : ZMod N)) = 0 then
    lineCoveringKernel n (x - fun σ ↦ (k σ : ℝ)) μ ν else 0 with hf_def
  have havg : ∀ k : ι → ℤ, ((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p,
      lineCoveringKernel n (x - fun σ ↦ (k σ : ℝ)) μ ν *
        ZMod.torusChar N p (fun σ ↦ (k σ : ZMod N)) = f k := fun k ↦ by
    rw [← mul_sum, hc k]
    simp only [hf_def]
    split_ifs
    · rw [mul_left_comm, inv_mul_cancel₀ hN, mul_one]
    · rw [mul_zero, mul_zero]
  have h2 : HasSum f (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, ZMod.torusChar N p (z - z') *
      lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν) := by
    simp only [hKx]
    simpa only [havg] using
      (hasSum_sum (s := univ) fun p _ ↦ hK p).mul_left ((N : ℂ) ^ Fintype.card ι)⁻¹
  -- reindex `k = -N m`
  set g : (ι → ℤ) → ι → ℤ := fun m σ ↦ -((N : ℤ) * m σ) with hg_def
  have hg : Function.Injective g := fun m m' h ↦ funext fun σ ↦ by
    have h1 := congrFun h σ
    simp only [hg_def, neg_inj] at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)) h1
  have hf : ∀ k ∉ Set.range g, f k = 0 := fun k hk ↦ by
    simp only [hf_def]
    refine ite_eq_right fun h0 ↦ hk ⟨fun σ ↦ -(k σ / N), funext fun σ ↦ ?_⟩
    have h1 : ((k σ : ℤ) : ZMod N) = 0 := congrFun h0 σ
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    simp only [hg_def, mul_neg, neg_neg]
    exact Int.mul_ediv_cancel' h1
  have hfg : f ∘ g = fun m ↦ lineCoveringKernel n
      (fun σ ↦ (r σ : ℝ) / n + j σ + N * m σ) μ ν := funext fun m ↦ by
    have hz : (fun σ ↦ ((g m σ : ℤ) : ZMod N)) = 0 := funext fun σ ↦ by simp [hg_def]
    simp only [Function.comp_apply, hf_def]
    rw [ite_eq_left hz]
    congr 1
    funext σ
    simp only [hx_def, hg_def, Pi.sub_apply]
    push_cast
    ring
  have key := (hg.hasSum_iff hf).2 h2
  rw [hfg] at key
  convert key using 1
  rw [lineLandauMinimizer_one_single_apply]
  have aux : ∀ w : ℂ, w.im = 0 → (n : ℂ) * (((n : ℝ)⁻¹ * w.re : ℝ) : ℂ) = w :=
    fun w hw ↦ Complex.ext (by simp [hn0]) (by simp [hw])
  exact aux _ (im_sum_torusChar_mul_lineLandauKernelSymbol n N z' ν z r μ)

end LatticeGauge.Abelian
