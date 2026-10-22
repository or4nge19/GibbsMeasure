/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusLogDet
public import GibbsMeasure.Model.LatticeGauge.ReferenceKernel

/-!
# The torus determinant and the periodised proper-time kernel

For a local family `F` whose operator at `B = 0` is the lattice Laplacian, the scalar shift
`G = F - 2d` and `c = m + 2d`, `m > 0`:

* `LinkFamily.properTimeKernel_eq_re_tsum`: **the proper-time kernel on `ℤ^ι` is the logarithmic
  series** `K_m = Re ∑_N (-1)^{N+1}/(N c^N) hessN G N` (the proper-time integral
  `∫₀^∞ σ⁻¹ e^{-cσ} (-σ)^N/N! dσ = (-1)^N/(N c^N)` term by term).
-/

@[expose] public section

open Complex Finset MagneticKernel MeasureTheory Set Filter
open scoped Nat Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Series -/

/-- `∑_N N ν^{N-2} / c^N < ∞` for `0 ≤ ν < c`. -/
theorem summable_mul_pow_sub_two_div_pow {ν c : ℝ} (hν : 0 ≤ ν) (hνc : ν < c) :
    Summable fun N : ℕ ↦ (N : ℝ) * ν ^ (N - 2) / c ^ N := by
  have hc : 0 < c := hν.trans_lt hνc
  have hr : ‖ν / c‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hν, abs_of_pos hc, div_lt_one hc]
    exact hνc
  rw [← summable_nat_add_iff 2]
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (1 / c ^ 2)
  have h2 := (summable_geometric_of_lt_one (div_nonneg hν hc.le) ((div_lt_one hc).2 hνc)).mul_left
    (2 / c ^ 2)
  refine (h1.add h2).congr fun N ↦ ?_
  simp only [Nat.add_sub_cancel, pow_one, Nat.cast_add, Nat.cast_ofNat, div_pow, pow_add]
  field_simp

/-- `∫₀^∞ σ⁻¹ e^{-cσ} σ^N/N! dσ = 1/(N c^N)` for `N ≥ 1`, `c > 0`. -/
theorem integral_Ioi_inv_mul_exp_mul_pow_div_factorial {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(c * σ)) * (σ ^ N / N !) = 1 / (N * c ^ N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have e : ∀ σ ∈ Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(c * σ)) * (σ ^ (1 + k) / (1 + k) !) =
      ((1 + k) ! : ℝ)⁻¹ * (σ ^ ((1 + k : ℕ) - 1 : ℝ) * Real.exp (-(c * σ))) := by
    intro σ hσ
    have hσ' : σ ≠ 0 := ne_of_gt hσ
    rw [show ((1 + k : ℕ) - 1 : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hc]
  have hk : ((1 + k : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hk, Real.Gamma_nat_eq_factorial, Real.rpow_add_one (by positivity : (1 / c) ≠ 0),
    Real.rpow_natCast, show 1 + k = k + 1 by ring, Nat.factorial_succ, one_div_pow]
  push_cast
  field_simp
  ring

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

omit [DecidableEq ι] in
theorem hessN_zero (b b' : LatticeLink (ι → ℤ) ι) : F.hessN 0 b b' = 0 := by
  simp [hessN, wordChain]

omit [DecidableEq ι] in
/-- **The sharp bound with one constant for all displacement sets**:
`‖hessNWith S N b b'‖ ≤ D N² μ^{N-2}`, `μ = zeroNorm F`. -/
theorem exists_norm_hessNWith_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Set (ι → ℤ)) (N : ℕ) b b',
    ‖F.hessNWith S N b b'‖ ≤ D * ((N : ℝ) ^ 2 * F.zeroNorm ^ (N - 2)) := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  set A := (Γ + Γ ^ 2) * ∑ m, ‖F.M m‖
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ : 0 ≤ F.zeroNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Fintype.card n * (A ^ 2 + A * F.zeroNorm + A), by positivity, fun S N b b' ↦
    (F.norm_hessNWith_le_zeroNorm S hΓ0 hΓ N b b').trans (le_of_eq ?_)⟩
  ring

omit [DecidableEq ι] in
/-- **The proper-time kernel is the logarithmic series of the pointed Hessian kernels**: under
diagonal dominance `zeroNorm (F - λ) ≤ λ` and for `m > 0`, with `c = m + λ`,
`K_m(b, b') = Re ∑_N (-1)^{N+1}/(N c^N) hessN (F - λ) N b b'`. -/
theorem properTimeKernel_eq_re_tsum {lam m : ℝ} (hm : 0 < m)
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) (b b' : LatticeLink (ι → ℤ) ι) :
    F.properTimeKernel m b b' = (∑' N : ℕ, (-1) ^ (N + 1) / (N * (((m + lam : ℝ) : ℂ)) ^ N) *
      (F.addScalar (-(lam : ℂ))).hessN N b b').re := by
  classical
  set G := F.addScalar (-(lam : ℂ))
  set c := m + lam
  have hμ0 : 0 ≤ G.zeroNorm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlam : 0 ≤ lam := hμ0.trans hμ
  have hc : 0 < c := by positivity
  have hμc : G.zeroNorm < c := by linarith
  obtain ⟨D, hD, hb⟩ := G.exists_norm_hessNWith_le
  have hbN (N : ℕ) : ‖G.hessN N b b'‖ ≤ D * ((N : ℝ) ^ 2 * G.zeroNorm ^ (N - 2)) := by
    rw [← hessNWith_singleton_zero]
    exact hb {0} N b b'
  set r : ℕ → ℝ := fun N ↦ (G.hessN N b b').re
  set g : ℕ → ℝ → ℝ := fun N σ ↦ σ⁻¹ * Real.exp (-(c * σ)) * ((-σ) ^ N / N !) * r N
  have hr0 : r 0 = 0 := by simp [r, hessN_zero]
  -- each term is integrable, with integral `(-1)^N r N/(N c^N)`
  have hint (N : ℕ) : IntegrableOn (g N) (Ioi 0) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [g, hr0, mul_zero]
      exact integrableOn_zero
    · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (N : ℝ) - 1) (p := 1) (b := c)
        (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
            linarith) one_pos hc
      refine IntegrableOn.congr_fun (h.mul_const ((-1) ^ N / N ! * r N)) (fun σ hσ ↦ ?_)
        measurableSet_Ioi
      have hσ' : σ ≠ 0 := ne_of_gt hσ
      simp only [g, Real.rpow_one, neg_mul]
      rw [show ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast, neg_pow σ]
      have : σ ^ N = σ * σ ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [this]
      field_simp
  have hval (N : ℕ) : ∫ σ in Ioi (0 : ℝ), g N σ = (-1) ^ N / (N * c ^ N) * r N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [g, hr0]
    · have e : ∀ σ, g N σ = ((-1) ^ N * r N) * (σ⁻¹ * Real.exp (-(c * σ)) * (σ ^ N / N !)) := by
        intro σ
        simp only [g, neg_pow σ]
        ring
      simp_rw [e]
      rw [integral_const_mul, integral_Ioi_inv_mul_exp_mul_pow_div_factorial hc hN]
      ring
  have hnorm (N : ℕ) : ∫ σ in Ioi (0 : ℝ), ‖g N σ‖ = |r N| / (N * c ^ N) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [g, hr0]
    · have e : ∀ σ ∈ Ioi (0 : ℝ), ‖g N σ‖ =
          |r N| * (σ⁻¹ * Real.exp (-(c * σ)) * (σ ^ N / N !)) := by
        intro σ hσ
        have hσ0 : 0 < σ := hσ
        simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_inv,
          abs_of_pos hσ0, Real.abs_exp, Nat.abs_cast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        integral_Ioi_inv_mul_exp_mul_pow_div_factorial hc hN]
      ring
  have hsum : Summable fun N ↦ ∫ σ in Ioi (0 : ℝ), ‖g N σ‖ := by
    simp_rw [hnorm]
    refine ((summable_mul_pow_sub_two_div_pow hμ0 hμc).mul_left D).of_nonneg_of_le
      (fun N ↦ by positivity) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hr0]
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hrN : |r N| ≤ D * ((N : ℝ) ^ 2 * G.zeroNorm ^ (N - 2)) :=
        (Complex.abs_re_le_norm _).trans (hbN N)
      calc |r N| / (N * c ^ N) ≤ D * ((N : ℝ) ^ 2 * G.zeroNorm ^ (N - 2)) / (N * c ^ N) :=
            div_le_div_of_nonneg_right hrN (by positivity)
        _ = D * ((N : ℝ) * G.zeroNorm ^ (N - 2) / c ^ N) := by
            field_simp
  -- the heat Hessian kernel of `F` is `e^{-λσ}` times that of `G`, as a series
  have hheat (σ : ℝ) (hσ : 0 < σ) :
      σ⁻¹ * Real.exp (-(m * σ)) * (hessHeat F σ b b').re = ∑' N, g N σ := by
    rw [hessHeat_eq_exp_mul_addScalar F lam σ b b', Complex.re_ofReal_mul]
    obtain ⟨D', L', -, hDL⟩ := G.exists_norm_hessN_le_geom
    have hs := (summable_norm_heat (t := fun N ↦ G.hessN N b b') (fun N ↦ hDL N b b') σ).of_norm
    rw [hessHeat, Complex.re_tsum hs, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun N ↦ ?_
    simp only [g, r, Complex.re_ofReal_mul]
    rw [show Real.exp (-(c * σ)) = Real.exp (-(m * σ)) * Real.exp (-(σ * lam)) by
      rw [← Real.exp_add]; congr 1; simp only [c]; ring]
    ring
  rw [properTimeKernel, setIntegral_congr_fun measurableSet_Ioi hheat,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]
  have hsC : Summable fun N : ℕ ↦ (-1) ^ (N + 1) / (N * (((m + lam : ℝ)) : ℂ) ^ N) *
      G.hessN N b b' := by
    refine Summable.of_norm_bounded ((summable_mul_pow_sub_two_div_pow hμ0 hμc).mul_left D)
      fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hessN_zero]
    · rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc 1 / (N * c ^ N) * ‖G.hessN N b b'‖ ≤
            1 / (N * c ^ N) * (D * ((N : ℝ) ^ 2 * G.zeroNorm ^ (N - 2))) :=
          mul_le_mul_of_nonneg_left (hbN N) (by positivity)
        _ = D * ((N : ℝ) * G.zeroNorm ^ (N - 2) / c ^ N) := by
          have : (0 : ℝ) < N := by exact_mod_cast hN
          field_simp
  rw [Complex.re_tsum hsC, ← tsum_neg]
  refine tsum_congr fun N ↦ ?_
  simp only [r]
  rw [show ((-1 : ℂ) ^ (N + 1) / (N * (c : ℂ) ^ N)) =
    (((-1) ^ (N + 1) / (N * c ^ N) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  rw [pow_succ]
  ring

end LinkFamily

end LatticeGauge
