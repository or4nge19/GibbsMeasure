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

/-! ### The weighted bounds of the shifted family, summed over the orders and the pairs -/

omit [DecidableEq ι] in
/-- **The pointed Hessian kernels of the shifted family, weighted by the logarithmic series, are
summable over the orders and the pairs of links**, uniformly in the displacement set: there are
`C ≥ 0` and a summable weight `w` on the pairs with
`‖(-1)^{N+1}/(N c^N)‖ ‖hessNWith S N l l'‖ ≤ C N ν^{N-2}/c^N w(l, l')`, `ν < c`. -/
theorem exists_norm_coeff_mul_hessNWith_le {lam m : ℝ} (hm : 0 < m)
    (hμ : (F.addScalar (-(lam : ℂ))).zeroNorm ≤ lam) :
    ∃ (C ν : ℝ) (w : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ), 0 ≤ C ∧ 0 ≤ ν ∧
      ν < m + lam ∧ (∀ p, 0 ≤ w p) ∧ Summable w ∧
      ∀ (S : Set (ι → ℤ)) (N : ℕ) (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι),
        ‖(-1 : ℂ) ^ (N + 1) / (N * (((m + lam : ℝ)) : ℂ) ^ N)‖ *
          ‖(F.addScalar (-(lam : ℂ))).hessNWith S N p.1 p.2‖ ≤
            C * ((N : ℝ) * ν ^ (N - 2) / (m + lam) ^ N) * w p := by
  set G := F.addScalar (-(lam : ℂ))
  set c := m + lam
  set μ := G.zeroNorm
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlam : 0 ≤ lam := hμ0.trans hμ
  have hc : 0 < c := by positivity
  have hμc : μ < c := by linarith
  obtain ⟨D, hD, hb⟩ := G.exists_norm_hessNWith_le
  obtain ⟨R, Γ, hR, -, hv, hγ, -⟩ := G.exists_bounds
  set q₀ := 1 + (c - μ) / (2 * c)
  have hq₀ : 1 ≤ q₀ := by
    have : 0 ≤ (c - μ) / (2 * c) := div_nonneg (by linarith) (by positivity)
    linarith
  have hνc : μ * q₀ < c := by
    have h1 : μ * ((c - μ) / (2 * c)) ≤ (c - μ) / 2 := by
      rw [show μ * ((c - μ) / (2 * c)) = (μ / c) * ((c - μ) / 2) by field_simp]
      have : μ / c ≤ 1 := (div_le_one hc).2 hμc.le
      nlinarith [show 0 ≤ (c - μ) / 2 by linarith]
    have : μ * q₀ = μ + μ * ((c - μ) / (2 * c)) := by simp only [q₀]; ring
    linarith
  set δ := Real.log q₀ / (2 * (R + 1))
  have hδ : 0 ≤ δ := div_nonneg (Real.log_nonneg hq₀) (by positivity)
  have hq : Real.exp (2 * δ * (R + 1)) = q₀ := by
    rw [show 2 * δ * (R + 1) = Real.log q₀ by simp only [δ]; field_simp, Real.exp_log
      (by linarith)]
  have hv' : ∀ m, oneNorm (G.v m) ≤ R + 1 := fun m ↦ (hv m).trans (by linarith)
  have hγ' : ∀ m, ∀ l ∈ (G.γ m).support, oneNorm l.site ≤ R + 1 :=
    fun m l hl ↦ (hγ m l hl).trans (by linarith)
  refine ⟨D * q₀ ^ 3, μ * q₀, fun p ↦ Real.exp (-(δ * (oneNorm p.1.site + oneNorm p.2.site))),
    by positivity, by positivity, hνc, fun p ↦ (Real.exp_pos _).le, ?_, fun S N p ↦ ?_⟩
  · rcases hδ.lt_or_eq with hδ0 | hδ0
    · have h1 := summable_exp_neg_mul_oneNorm_site (ι := ι) hδ0
      refine (h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le)
        (fun _ ↦ (Real.exp_pos _).le)).congr fun p ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    · exfalso
      -- `δ = 0` forces `q₀ = 1`, i.e. `c = μ`
      have : Real.log q₀ = 0 := by
        have h2 : (2 * (R + 1)) ≠ 0 := by positivity
        have := hδ0.symm
        simp only [δ, div_eq_zero_iff, h2, or_false] at this
        exact this
      have hq1 : q₀ = 1 := by
        rcases Real.log_eq_zero.1 this with h | h | h
        · linarith
        · exact h
        · linarith
      have : (c - μ) / (2 * c) = 0 := by simp only [q₀] at hq1; linarith
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · linarith
  · have hw := G.norm_hessNWith_le_weighted S (by linarith : (0 : ℝ) ≤ R + 1) hv' hγ' hμ0 hD hδ
      (hb S) N p.1 p.2
    rw [hq] at hw
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hcoef : ‖(-1 : ℂ) ^ (N + 1) / (N * (((m + lam : ℝ)) : ℂ) ^ N)‖ = 1 / (N * c ^ N) := by
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
      rw [hcoef]
      calc 1 / (N * c ^ N) * ‖G.hessNWith S N p.1 p.2‖
          ≤ 1 / (N * c ^ N) * (D * q₀ ^ 3 *
              Real.exp (-(δ * (oneNorm p.1.site + oneNorm p.2.site))) *
                ((N : ℝ) ^ 2 * (μ * q₀) ^ (N - 2))) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ = D * q₀ ^ 3 * ((N : ℝ) * (μ * q₀) ^ (N - 2) / c ^ N) *
              Real.exp (-(δ * (oneNorm p.1.site + oneNorm p.2.site))) := by
            field_simp

omit [DecidableEq ι] in
/-- **No word of length `N` winds around the torus if `N R < M`**: the winding kernel vanishes. -/
theorem hessNWith_wind_eq_zero {M : ℕ} {R : ℝ} (hv : ∀ m, oneNorm (F.v m) ≤ R) {N : ℕ}
    (hN : N * R < M) (l l' : LatticeLink (ι → ℤ) ι) :
    F.hessNWith {u | torusProj M u = 0 ∧ u ≠ 0} N l l' = 0 := by
  refine Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
    absurd (eq_zero_of_torusProj_eq_zero h1 ((F.oneNorm_wordSum_le hv w).trans_lt hN)) h2

end LinkFamily

/-! ### Torus kernels of summable kernels -/

/-- **Summing torus kernels over the orders**: for kernels `k N` with
`∑_{N, l, l'} ‖a_N‖ ‖k N l l'‖ < ∞`, the torus kernel of `∑_N a_N k N` is
`∑_N a_N` times the torus kernels. -/
theorem tsum_mul_pointedTorusKernel {M : ℕ}
    {k : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ} {a : ℕ → ℂ}
    (h : Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      ‖a x.1‖ * ‖k x.1 x.2.1 x.2.2‖) (b b' : LatticeLink (ι → ZMod M) ι) :
    ∑' N, a N * pointedTorusKernel M (k N) b b' =
      pointedTorusKernel M (fun l l' ↦ ∑' N, a N * k N l l') b b' := by
  set f : ℕ → LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℂ :=
    fun N p ↦ if TorusPair M b b' p then a N * k N p.1 p.2 else 0
  have hf : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded h fun x ↦ ?_
    simp only [Function.uncurry, f]
    split_ifs
    · rw [norm_mul]
    · rw [norm_zero]
      positivity
  have h₁ (N : ℕ) : Summable (f N) := hf.prod_factor N
  have h₂ (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) : Summable fun N ↦ f N p := by
    have := hf.comp_injective (i := fun N : ℕ ↦ (N, p)) fun _ _ h ↦ (Prod.ext_iff.1 h).1
    exact this
  calc ∑' N, a N * pointedTorusKernel M (k N) b b' = ∑' N, ∑' p, f N p := by
        refine tsum_congr fun N ↦ ?_
        rw [pointedTorusKernel, ← tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        simp only [f, mul_ite, mul_zero]
    _ = ∑' p, ∑' N, f N p := (hf.tsum_comm' h₁ h₂).symm
    _ = _ := by
        rw [pointedTorusKernel]
        refine tsum_congr fun p ↦ ?_
        simp only [f]
        split_ifs <;> simp

/-- The norm of a torus kernel is at most the `ℓ¹` norm of the pointed kernel. -/
theorem norm_pointedTorusKernel_le {M : ℕ}
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ}
    (hK : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ ‖K p.1 p.2‖)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    ‖pointedTorusKernel M K b b'‖ ≤ ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      ‖K p.1 p.2‖ := by
  have hle (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
      ‖if TorusPair M b b' p then K p.1 p.2 else 0‖ ≤ ‖K p.1 p.2‖ := by
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hs : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      ‖if TorusPair M b b' p then K p.1 p.2 else 0‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hK
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hK)

/-- **The total kernel on the torus is the torus kernel**: for a summable real kernel `K`,
`K^T(b, b') = ∑_{(l, l') ↦ (b, b')} K(l, l')`. -/
theorem torusTotalKernel_eq_tsum {M : ℕ} [NeZero M]
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hK : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K p.1 p.2)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    torusTotalKernel M K b b' = ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      if TorusPair M b b' p then K p.1 p.2 else 0 := by
  classical
  set e : {u : ι → ℤ // torusProj M u = b'.site - b.site} × (ι → ℤ) →
      LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι :=
    fun q ↦ (⟨q.2, b.dir⟩, ⟨q.2 + q.1.1, b'.dir⟩)
  have he : Function.Injective e := by
    rintro ⟨⟨u, hu⟩, x⟩ ⟨⟨u', hu'⟩, x'⟩ h
    simp only [e, Prod.mk.injEq, LatticeLink.mk.injEq, and_true] at h
    obtain ⟨rfl, h2⟩ := h
    have : u = u' := add_left_cancel h2
    subst this
    rfl
  have hrange : Set.range e = {p | TorusPair M b b' p} := by
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq, TorusPair]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, x⟩, rfl⟩
      simpa [e] using hu
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨⟨p.2.site - p.1.site, h3⟩, p.1.site⟩, ?_⟩
      obtain ⟨⟨x, μ⟩, ⟨x', ν⟩⟩ := p
      simp only at h1 h2
      subst h1 h2
      simp [e]
  have hs := hK.comp_injective he
  rw [torusTotalKernel, latticePeriodise]
  simp only [transKernelD]
  calc ∑' u : {u : ι → ℤ // torusProj M u = b'.site - b.site},
        ∑' x : ι → ℤ, K ⟨x, b.dir⟩ ⟨x + (u : ι → ℤ), b'.dir⟩
      = ∑' q, K (e q).1 (e q).2 := (hs.tsum_prod' fun u ↦ hs.prod_factor u).symm
    _ = ∑' p : Set.range e, K p.1.1 p.1.2 :=
        (tsum_range (fun p ↦ K p.1 p.2) he).symm
    _ = _ := by
        rw [tsum_subtype (Set.range e) (fun p ↦ K p.1 p.2)]
        refine tsum_congr fun p ↦ ?_
        rw [Set.indicator_apply, hrange]
        by_cases h : TorusPair M b b' p
        · simp [h]
        · simp [h]



omit [Fintype ι] [DecidableEq ι] in
/-- **Summability over the orders and the pairs under a product majorant**
`‖a_N‖ ‖k N l l'‖ ≤ C N ν^{N-2}/c^N w(l, l')`, `0 ≤ ν < c`, `w` summable. -/
theorem summable_norm_mul_of_le {a : ℕ → ℂ}
    {k : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ} {C ν c : ℝ}
    {w : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ} (hν : 0 ≤ ν)
    (hνc : ν < c) (hw0 : ∀ p, 0 ≤ w p) (hws : Summable w)
    (hbd : ∀ N p, ‖a N‖ * ‖k N p.1 p.2‖ ≤ C * ((N : ℝ) * ν ^ (N - 2) / c ^ N) * w p) :
    Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      ‖a x.1‖ * ‖k x.1 x.2.1 x.2.2‖ := by
  have hc : 0 < c := hν.trans_lt hνc
  have ht := summable_mul_pow_sub_two_div_pow hν hνc
  have hmaj : Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      C * (((x.1 : ℝ) * ν ^ (x.1 - 2) / c ^ x.1) * w x.2) :=
    (ht.mul_of_nonneg hws (fun N ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hν _)) (pow_nonneg hc.le _)) hw0).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) hmaj
  calc ‖a x.1‖ * ‖k x.1 x.2.1 x.2.2‖
      ≤ C * ((x.1 : ℝ) * ν ^ (x.1 - 2) / c ^ x.1) * w x.2 := hbd x.1 x.2
    _ = C * (((x.1 : ℝ) * ν ^ (x.1 - 2) / c ^ x.1) * w x.2) := by ring

/-- The norm of a multiple of a torus kernel. -/
theorem norm_mul_pointedTorusKernel_le {M : ℕ} (a : ℂ)
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ}
    (hK : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ ‖a‖ * ‖K p.1 p.2‖)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    ‖a * pointedTorusKernel M K b b'‖ ≤
      ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι, ‖a‖ * ‖K p.1 p.2‖ := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, norm_zero]
    exact tsum_nonneg fun _ ↦ by positivity
  · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hK' : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ ‖K p.1 p.2‖ :=
      (hK.mul_left ‖a‖⁻¹).congr fun p ↦ by field_simp
    rw [norm_mul, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_pointedTorusKernel_le hK' b b') ha'.le

/-- Multiples of torus kernels of a kernel family summable over the orders and the pairs are
summable over the orders. -/
theorem summable_mul_pointedTorusKernel {M : ℕ} {a : ℕ → ℂ}
    {k : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ}
    (h : Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      ‖a x.1‖ * ‖k x.1 x.2.1 x.2.2‖) (b b' : LatticeLink (ι → ZMod M) ι) :
    Summable fun N ↦ a N * pointedTorusKernel M (k N) b b' :=
  Summable.of_norm_bounded h.prod fun N ↦
    norm_mul_pointedTorusKernel_le (K := k N) (a N) (h.prod_factor N) b b'

/-- **The real part of a summed torus kernel is the total kernel of the real part**: if
`Re ∑_N a_N k N = K` pointwise, then `Re ∑_N a_N T(k N) = K^T`. -/
theorem re_tsum_mul_pointedTorusKernel {M : ℕ} [NeZero M] {a : ℕ → ℂ}
    {k : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ}
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hsum : Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      ‖a x.1‖ * ‖k x.1 x.2.1 x.2.2‖)
    (hK : ∀ l l', (∑' N, a N * k N l l').re = K l l') (b b' : LatticeLink (ι → ZMod M) ι) :
    (∑' N, a N * pointedTorusKernel M (k N) b b').re = torusTotalKernel M K b b' := by
  have hK'N (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
      Summable fun N ↦ ‖a N‖ * ‖k N p.1 p.2‖ := by
    have := hsum.comp_injective (i := fun N : ℕ ↦ (N, p)) fun _ _ h ↦ (Prod.ext_iff.1 h).1
    exact this
  have hK'le (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
      ‖∑' N, a N * k N p.1 p.2‖ ≤ ∑' N, ‖a N‖ * ‖k N p.1 p.2‖ := by
    have hs : Summable fun N ↦ ‖a N * k N p.1 p.2‖ :=
      (hK'N p).congr fun N ↦ (norm_mul _ _).symm
    calc ‖∑' N, a N * k N p.1 p.2‖ ≤ ∑' N, ‖a N * k N p.1 p.2‖ := norm_tsum_le_tsum_norm hs
      _ = ∑' N, ‖a N‖ * ‖k N p.1 p.2‖ := tsum_congr fun N ↦ norm_mul _ _
  have hVs : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      ∑' N, ‖a N‖ * ‖k N p.1 p.2‖ := hsum.prod_symm.prod
  have hPs : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ K p.1 p.2 := by
    refine Summable.of_norm_bounded hVs fun p ↦ ?_
    rw [← hK, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hK'le p)
  have hs : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      if TorusPair M b b' p then ∑' N, a N * k N p.1 p.2 else 0 := by
    refine Summable.of_norm_bounded hVs fun p ↦ ?_
    split_ifs
    · exact hK'le p
    · rw [norm_zero]
      exact tsum_nonneg fun _ ↦ by positivity
  rw [tsum_mul_pointedTorusKernel hsum b b', torusTotalKernel_eq_tsum hPs b b',
    pointedTorusKernel, Complex.re_tsum hs]
  refine tsum_congr fun p ↦ ?_
  split_ifs
  · exact hK p.1 p.2
  · rfl

/-- **Kernels vanishing for short orders give exponentially small torus kernels**: if `k N = 0`
whenever `N R < M`, and `‖a_N‖ ‖k N l l'‖ ≤ C N ν^{N-2}/c^N w(l, l')` with `ν < c ρ`,
`0 < ρ < 1`, `w` summable, then
`‖∑_N a_N T(k N)‖ ≤ C (∑_N N ν^{N-2}/(cρ)^N) (∑ w) ρ^{M/(R+1)}`. -/
theorem norm_tsum_mul_pointedTorusKernel_le_of_vanish {M : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {a : ℕ → ℂ} {k : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ}
    (hk0 : ∀ N : ℕ, (N : ℝ) * R < M → ∀ l l', k N l l' = 0) {C ν c ρ : ℝ}
    {w : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ} (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hνρ : ν < c * ρ) (hw0 : ∀ p, 0 ≤ w p)
    (hws : Summable w)
    (hbd : ∀ N p, ‖a N‖ * ‖k N p.1 p.2‖ ≤ C * ((N : ℝ) * ν ^ (N - 2) / c ^ N) * w p)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    ‖∑' N, a N * pointedTorusKernel M (k N) b b'‖ ≤
      C * (∑' N : ℕ, (N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N) * (∑' p, w p) *
        ρ ^ ((M : ℝ) / (R + 1)) := by
  have hSw : 0 ≤ ∑' p, w p := tsum_nonneg hw0
  have hνc : ν < c := hνρ.trans_le (mul_le_of_le_one_right hc.le hρ1.le)
  have ht' := summable_mul_pow_sub_two_div_pow hν hνρ
  have hsum := summable_norm_mul_of_le hν hνc hw0 hws hbd
  have hU (N : ℕ) : ‖a N * pointedTorusKernel M (k N) b b'‖ ≤
      ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι, ‖a N‖ * ‖k N p.1 p.2‖ :=
    norm_mul_pointedTorusKernel_le (K := k N) (a N) (hsum.prod_factor N) b b'
  have hUs : Summable fun N ↦ ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      ‖a N‖ * ‖k N p.1 p.2‖ := hsum.prod
  have hterm (N : ℕ) : ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      ‖a N‖ * ‖k N p.1 p.2‖ ≤
        C * (∑' p, w p) * ((N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N) * ρ ^ ((M : ℝ) / (R + 1)) := by
    have hpos : 0 ≤ C * (∑' p, w p) * ((N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N) *
        ρ ^ ((M : ℝ) / (R + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC hSw) (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hν _)) (pow_nonneg (mul_pos hc hρ0).le _))) (Real.rpow_nonneg hρ0.le _)
    rcases lt_or_ge ((N : ℝ) * R) M with hN | hN
    · have h0 : ∀ p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
          ‖a N‖ * ‖k N p.1 p.2‖ = 0 := fun p ↦ by
        rw [hk0 N hN p.1 p.2, norm_zero, mul_zero]
      rw [tsum_congr h0, tsum_zero]
      exact hpos
    · have hle : ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι, ‖a N‖ * ‖k N p.1 p.2‖ ≤
          C * ((N : ℝ) * ν ^ (N - 2) / c ^ N) * ∑' p, w p := by
        rw [← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun p ↦ hbd N p) (hsum.prod_factor N)
          (hws.mul_left (C * ((N : ℝ) * ν ^ (N - 2) / c ^ N)))
      have hNM : (M : ℝ) / (R + 1) ≤ N := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow : ρ ^ N ≤ ρ ^ ((M : ℝ) / (R + 1)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hNM
      have htN : (N : ℝ) * ν ^ (N - 2) / c ^ N ≤
          (N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N * ρ ^ ((M : ℝ) / (R + 1)) := by
        rw [mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 0 ≤ (N : ℝ) * ν ^ (N - 2) := by positivity
        calc (N : ℝ) * ν ^ (N - 2) * (c ^ N * ρ ^ N) ≤
            (N : ℝ) * ν ^ (N - 2) * (c ^ N * ρ ^ ((M : ℝ) / (R + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) h1
          _ = _ := by ring
      calc ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι, ‖a N‖ * ‖k N p.1 p.2‖
          ≤ C * ((N : ℝ) * ν ^ (N - 2) / c ^ N) * ∑' p, w p := hle
        _ ≤ C * ((N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N * ρ ^ ((M : ℝ) / (R + 1))) *
            ∑' p, w p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htN hC) hSw
        _ = _ := by ring
  have hTs : Summable fun N ↦ ‖a N * pointedTorusKernel M (k N) b b'‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hU hUs
  calc ‖∑' N, a N * pointedTorusKernel M (k N) b b'‖
      ≤ ∑' N, ‖a N * pointedTorusKernel M (k N) b b'‖ := norm_tsum_le_tsum_norm hTs
    _ ≤ ∑' N, ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
          ‖a N‖ * ‖k N p.1 p.2‖ := Summable.tsum_le_tsum hU hTs hUs
    _ ≤ ∑' N : ℕ, C * (∑' p, w p) * ((N : ℝ) * ν ^ (N - 2) / (c * ρ) ^ N) *
          ρ ^ ((M : ℝ) / (R + 1)) :=
        Summable.tsum_le_tsum hterm hUs ((ht'.mul_left (C * ∑' p, w p)).mul_right _)
    _ = _ := by
        rw [tsum_mul_right, tsum_mul_left]
        ring

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **The Hessian of the torus determinant is the periodised proper-time kernel, up to an
exponentially small winding term.** For a family whose operator at `B = 0` is the lattice
Laplacian and `m > 0`, there are `C` and `θ > 0` such that on every torus `(ℤ/M)^ι`
`|Re R_T(b, b') - K^T(b, b')| ≤ C e^{-θ M}`, where `Re R_T` is the Hessian at `B = 0` of
`log |det (m + T_B)|` (`hasDerivAt_deriv_log_det_torusOp_of_laplace`) and `K^T` the periodised
proper-time kernel `torusTotalKernel M (properTimeKernel F m)`: the words closed on `ℤ^ι` give
`K^T` exactly (`properTimeKernel_eq_re_tsum`, `re_tsum_mul_pointedTorusKernel`), and the words
winding around the torus have length at least `M / R`
(`norm_tsum_mul_pointedTorusKernel_le_of_vanish`). -/
theorem exists_abs_re_torusResolventKernel_sub_torusTotalKernel_le
    (hF : F.zeroKernel = laplaceKernel ι n) {m : ℝ} (hm : 0 < m) :
    ∃ C θ : ℝ, 0 < θ ∧ ∀ (M : ℕ) [NeZero M] (b b' : LatticeLink (ι → ZMod M) ι),
      |(F.torusResolventKernel (m : ℂ) b b').re -
        torusTotalKernel M (F.properTimeKernel m) b b'| ≤ C * Real.exp (-(θ * M)) := by
  have hμ : (F.addScalar (-(latticeShift ι : ℂ))).zeroNorm ≤ latticeShift ι :=
    F.zeroNorm_addScalar_le hF
  have hlam : 0 ≤ latticeShift ι := by positivity
  have hc : 0 < m + latticeShift ι := by positivity
  obtain ⟨Cw, ν, w, hCw, hν, hνc, hw0, hws, hbd⟩ := F.exists_norm_coeff_mul_hessNWith_le hm hμ
  obtain ⟨R, -, hR, -, hv, -, -⟩ := (F.addScalar (-(latticeShift ι : ℂ))).exists_bounds
  obtain ⟨ρ, hρ0, hρ1, hνρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ν < (m + latticeShift ι) * ρ := by
    refine ⟨(1 + ν / (m + latticeShift ι)) / 2, ?_, ?_, ?_⟩
    · have := div_nonneg hν hc.le
      linarith
    · have := (div_lt_one hc).2 hνc
      linarith
    · have : (m + latticeShift ι) * ((1 + ν / (m + latticeShift ι)) / 2) =
          (m + latticeShift ι + ν) / 2 := by field_simp
      rw [this]
      linarith
  have hθ : 0 < -Real.log ρ / (R + 1) :=
    div_pos (neg_pos.2 (Real.log_neg hρ0 hρ1)) (by linarith)
  refine ⟨Cw * (∑' N : ℕ, (N : ℝ) * ν ^ (N - 2) / ((m + latticeShift ι) * ρ) ^ N) *
    (∑' p, w p), -Real.log ρ / (R + 1), hθ, fun M _ b b' ↦ ?_⟩
  have hρM : ρ ^ ((M : ℝ) / (R + 1)) = Real.exp (-(-Real.log ρ / (R + 1) * M)) := by
    rw [Real.rpow_def_of_pos hρ0]
    congr 1
    field_simp
  have hsum0 := summable_norm_mul_of_le hν hνc hw0 hws (hbd {0})
  have hsumW := summable_norm_mul_of_le hν hνc hw0 hws
    (hbd {u : ι → ℤ | torusProj M u = 0 ∧ u ≠ 0})
  have hsplit := (F.hasDerivAt_deriv_log_det_torusOp_of_laplace hF hm b b').2.tsum_eq
  set k₀ : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ :=
    fun N ↦ (F.addScalar (-(latticeShift ι : ℂ))).hessNWith {0} N
  set kW : ℕ → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ :=
    fun N ↦ (F.addScalar (-(latticeShift ι : ℂ))).hessNWith
      {u : ι → ℤ | torusProj M u = 0 ∧ u ≠ 0} N
  set a : ℕ → ℂ := fun N ↦ (-1 : ℂ) ^ (N + 1) / (N * (((m + latticeShift ι : ℝ)) : ℂ) ^ N)
  have hdec : (fun N ↦ a N * (F.addScalar (-(latticeShift ι : ℂ))).torusHessN N b b') =
      fun N ↦ a N * pointedTorusKernel M (k₀ N) b b' + a N * pointedTorusKernel M (kW N) b b' := by
    funext N
    rw [← mul_add]
    simp only [k₀, kW]
    rw [hessNWith_singleton_zero,
      (F.addScalar _).torusHessN_eq_pointedTorusKernel_add_torusWindN,
      (F.addScalar _).torusWindN_eq_pointedTorusKernel]
  have hadd := (summable_mul_pointedTorusKernel (M := M) (a := a) (k := k₀) hsum0 b b').tsum_add
    (summable_mul_pointedTorusKernel (M := M) (a := a) (k := kW) hsumW b b')
  have hre := re_tsum_mul_pointedTorusKernel (M := M) (a := a) (k := k₀)
    (K := F.properTimeKernel m) hsum0 (fun l l' ↦ by
      rw [F.properTimeKernel_eq_re_tsum hm hμ l l']
      simp only [a, k₀, hessNWith_singleton_zero]) b b'
  have hwind := norm_tsum_mul_pointedTorusKernel_le_of_vanish (M := M) (a := a) (k := kW) hR
    (fun N hN l l' ↦ (F.addScalar _).hessNWith_wind_eq_zero hv hN l l') hCw hν hc hρ0 hρ1 hνρ
    hw0 hws (hbd _) b b'
  have hT : F.torusResolventKernel (m : ℂ) b b' = (∑' N, a N * pointedTorusKernel M (k₀ N) b b') +
      ∑' N, a N * pointedTorusKernel M (kW N) b b' := by
    rw [← hadd, ← hdec, ← hsplit]
  rw [hT, Complex.add_re, hre, add_sub_cancel_left, ← hρM]
  exact (Complex.abs_re_le_norm _).trans hwind

end LinkFamily

end LatticeGauge
