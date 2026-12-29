/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.LatticeGreen

/-!
# The fixed-torus mesh limit of the lattice multiplier kernels

On the torus of side `ℓ` with `N` sites per side (spacing `a = ℓ / N`), the kernels of the
symbols `∏_{μ ∈ D} (e^{iθ_μ} - 1) / λ` (zero mode dropped), in physical units, are

  `a^{-e} K_N(x) = a^{-e} N^{-d} ∑_{p ≠ 0} e_p(x) ∏_{μ ∈ D} (e^{iθ_{p,μ}} - 1) / λ(p)`,
  `e = |D| + d - 2`,

and the continuum Fourier sums with the same symbol at small spacing, cut off smoothly at the
momentum scale `s`, are the trigonometric polynomials

  `F_{ℓ,s}(u) = ℓ^{-d} ∑_{n ∈ ℤ^d} e^{i k_n · u} ∏_{μ ∈ D} (i k_{n,μ}) / |k_n|² χ(|k_n|² / s²)`,
  `k_n = 2π n / ℓ`.

This file proves that the lattice kernels converge to these up to the spectral tail, uniformly in
the separation: for every `ε > 0`, for `N` large, at every site at physical distance `≥ r₀` from
`0`, `|a^{-e} K_N(x) - F_{ℓ,s}(u_x)| ≤ C / (s r₀^{e+1}) + ε` with `C` independent of `ℓ`, `s`,
`r₀` and `N` (`ZMod.exists_norm_scaled_kernel_sub_cutoffKernel_le`). The low modes converge one by
one (`tendsto_inv_mul_cexp_mul_I_sub_one`, `tendsto_inv_sq_mul_latticeLaplaceSymbol_smul`), and the
remaining momenta are the spectral tail of
`ZMod.exists_norm_sum_torusChar_mul_div_mul_one_sub_cutoff_le`. The behaviour of `F_{ℓ,s}` as
`s → ∞` and its identification with the continuum torus kernel are not proved here.
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology
open scoped ContDiff

/-! ### The symbols at small spacing -/

/-- `t⁻¹ (e^{i t κ} - 1) → i κ` as `t → 0`. -/
theorem tendsto_inv_mul_cexp_mul_I_sub_one (κ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (Complex.exp (((t * κ : ℝ) : ℂ) * Complex.I) - 1))
      (𝓝[≠] 0) (𝓝 ((κ : ℂ) * Complex.I)) := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * ((κ : ℂ) * Complex.I)))
      (Complex.exp (((0 : ℝ) : ℂ) * ((κ : ℂ) * Complex.I)) * (1 * ((κ : ℂ) * Complex.I)))
      ((0 : ℝ) : ℂ) := ((hasDerivAt_id _).mul_const _).cexp
  have h' := (h.comp_ofReal (z := 0))
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, one_mul] at h'
  have hs := hasDerivAt_iff_tendsto_slope.1 h'
  refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
  rw [slope_def_module, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv]
  push_cast
  ring_nf

/-- `t⁻² ε(t κ) → |κ|²` as `t → 0`. -/
theorem tendsto_inv_sq_mul_latticeLaplaceSymbol_smul {ι : Type*} [Fintype ι] (κ : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * latticeLaplaceSymbol (t • κ)) (𝓝[≠] 0)
      (𝓝 (∑ μ, κ μ ^ 2)) := by
  have hμ : ∀ μ, Tendsto (fun t : ℝ ↦ t⁻¹ * (2 * sin (t * κ μ / 2))) (𝓝[≠] 0) (𝓝 (κ μ)) := by
    intro μ
    have h : HasDerivAt (fun t : ℝ ↦ 2 * sin (t * κ μ / 2))
        (2 * (cos (0 * κ μ / 2) * (1 * κ μ / 2))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const (κ μ)).div_const 2).sin).const_mul 2
    rw [zero_mul, zero_div, cos_zero, one_mul, one_mul,
      show 2 * (κ μ / 2) = κ μ by ring] at h
    refine (hasDerivAt_iff_tendsto_slope.1 h).congr' (Eventually.of_forall fun t ↦ ?_)
    rw [slope_def_module, sub_zero, zero_mul, zero_div, sin_zero, mul_zero, sub_zero,
      smul_eq_mul]
  have hsum := tendsto_finsetSum (univ : Finset ι) fun μ _ ↦ (hμ μ).pow 2
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [latticeLaplaceSymbol, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  ring


/-- `t^{-|D|} ∏_{μ ∈ D} (e^{i t κ_μ} - 1) → ∏_{μ ∈ D} i κ_μ` as `t → 0`. -/
theorem tendsto_inv_pow_mul_list_prod {ι : Type*} (D : List ι) (κ : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ D.length)⁻¹ *
        (D.map fun μ ↦ Complex.exp ((((t • κ) μ : ℝ) : ℂ) * Complex.I) - 1).prod) (𝓝[≠] 0)
      (𝓝 (D.map fun μ ↦ ((κ μ : ℝ) : ℂ) * Complex.I).prod) := by
  induction D with
  | nil => simp
  | cons μ D ih =>
    have h := (tendsto_inv_mul_cexp_mul_I_sub_one (κ μ)).mul ih
    refine h.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Pi.smul_apply, smul_eq_mul,
      pow_succ, mul_inv]
    ring

/-- **The rescaled lattice symbol converges to the continuum one**: for `κ ∈ ℝ^ι`,
`t^{-|D|} P_D(tκ) / (t^{-2} ε(tκ)) · χ(t^{-2} ε(tκ) / s²) → ∏_{μ ∈ D} (iκ_μ) / |κ|² · χ(|κ|²/s²)`
as `t → 0`, for continuous `χ` (both sides vanish at `κ = 0`). -/
theorem tendsto_scaled_list_prod_div_latticeLaplaceSymbol {ι : Type*} [Fintype ι] (D : List ι)
    (κ : ι → ℝ) {χ : ℝ → ℝ} (hχ : Continuous χ) (s : ℝ) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ) ^ D.length)⁻¹ *
        (D.map fun μ ↦ Complex.exp ((((t • κ) μ : ℝ) : ℂ) * Complex.I) - 1).prod /
          (((t ^ 2)⁻¹ * latticeLaplaceSymbol (t • κ) : ℝ) : ℂ) *
            ((χ ((t ^ 2)⁻¹ * latticeLaplaceSymbol (t • κ) / s ^ 2) : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 ((D.map fun μ ↦ ((κ μ : ℝ) : ℂ) * Complex.I).prod / ((∑ μ, κ μ ^ 2 : ℝ) : ℂ) *
        ((χ ((∑ μ, κ μ ^ 2) / s ^ 2) : ℝ) : ℂ))) := by
  have hε := tendsto_inv_sq_mul_latticeLaplaceSymbol_smul κ
  have hχt : Tendsto (fun t : ℝ ↦ ((χ ((t ^ 2)⁻¹ * latticeLaplaceSymbol (t • κ) / s ^ 2) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 ((χ ((∑ μ, κ μ ^ 2) / s ^ 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((hχ.tendsto _).comp (hε.div_const _))
  by_cases hκ : κ = 0
  · subst hκ
    simp only [smul_zero, latticeLaplaceSymbol_zero, mul_zero, Complex.ofReal_zero, div_zero,
      zero_mul, Pi.zero_apply]
    simp
  have hpos : (∑ μ, κ μ ^ 2 : ℝ) ≠ 0 := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hκ
    have hμ' : κ μ ≠ 0 := hμ
    exact (Finset.sum_pos' (fun ν _ ↦ sq_nonneg _) ⟨μ, mem_univ _, by positivity⟩).ne'
  have hden : Tendsto (fun t : ℝ ↦ (((t ^ 2)⁻¹ * latticeLaplaceSymbol (t • κ) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 ((∑ μ, κ μ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hε
  exact ((tendsto_inv_pow_mul_list_prod D κ).div hden (Complex.ofReal_ne_zero.2 hpos)).mul hχt

/-- `ℓ / N → 0` through nonzero values. -/
theorem tendsto_div_natCast_nhdsNE_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun N : ℕ ↦ ℓ / N) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat ℓ,
    (eventually_ge_atTop 1).mono fun N hN ↦ by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      exact (div_pos hℓ this).ne'⟩

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **Low modes are integer vectors**: if `h` vanishes at distance `> n₁` from `0` and
`2 n₁ < N`, then `∑_p h(p) = ∑_{n ∈ [-n₁, n₁]^ι} h(n mod N)`. -/
theorem sum_eq_sum_piFinset_Icc_intCast {h : (ι → ZMod N) → ℂ} {n₁ : ℕ} (hN : 2 * n₁ < N)
    (hh : ∀ p, n₁ < torusSupDist p 0 → h p = 0) :
    ∑ p, h p = ∑ n ∈ Fintype.piFinset fun _ : ι ↦ Icc (-(n₁ : ℤ)) n₁,
      h (fun μ ↦ (n μ : ZMod N)) := by
  set B := Fintype.piFinset fun _ : ι ↦ Icc (-(n₁ : ℤ)) n₁ with hB
  set φ : (ι → ℤ) → (ι → ZMod N) := fun n μ ↦ (n μ : ZMod N) with hφ
  have hinj : Set.InjOn φ B := by
    intro n hn n' hn' h
    funext μ
    have hn1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn μ)
    have hn2 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hn' μ)
    have hdvd : (N : ℤ) ∣ n' μ - n μ :=
      (intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h μ)
    have habs : |n' μ - n μ| < N := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  rw [← sum_image (s := B) (g := φ) (f := h) hinj]
  refine (sum_subset (subset_univ _) fun p _ hp ↦ hh p ?_).symm
  by_contra hlt
  have hle : torusSupDist p 0 ≤ n₁ := not_lt.1 hlt
  refine hp (mem_image.2 ⟨fun μ ↦ (p μ).valMinAbs, Fintype.mem_piFinset.2 fun μ ↦ ?_,
    funext fun μ ↦ coe_valMinAbs _⟩)
  have := natAbs_valMinAbs_le_torusSupDist p 0 μ
  simp only [Pi.zero_apply, sub_zero] at this
  rw [Finset.mem_Icc]
  omega

omit [DecidableEq ι] in
/-- The character of an integer momentum in physical coordinates:
`e_{n mod N}(x) = e^{i k_n · u_x}`, `k_n = 2πn/ℓ`, `u_x = (ℓ/N) x`. -/
theorem torusChar_intCast_eq_cexp {ℓ : ℝ} (hℓ : ℓ ≠ 0) (n : ι → ℤ) (x : ι → ZMod N) :
    torusChar N (fun μ ↦ (n μ : ZMod N)) x =
      Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) := by
  rw [torusChar_intCast]
  congr 1
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hℓ' : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℓ
  push_cast
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  field_simp

/-- The rescaling identity of one low mode: with `ℓ = a M` and `e + 2 = k + d`,
`a^{-e} M^{-d} (z / r) c = ℓ^{-d} (a^{-k} z) / (a^{-2} r) c`. -/
theorem inv_pow_mul_inv_pow_mul_div_mul_eq {a M ℓ : ℝ} (ha : a ≠ 0) (haM : a * M = ℓ)
    {k d e : ℕ} (he : e + 2 = k + d) (z c : ℂ) (r : ℝ) :
    (((a ^ e)⁻¹ : ℝ) : ℂ) * (((M : ℂ) ^ d)⁻¹ * (z / r * c)) =
      (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * (((a : ℂ) ^ k)⁻¹ * z / ((((a ^ 2)⁻¹ * r : ℝ)) : ℂ) * c) := by
  subst haM
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hpow : (a : ℂ) ^ k * (a : ℂ) ^ d = (a : ℂ) ^ e * (a : ℂ) ^ 2 := by
    rw [← pow_add, ← pow_add, he]
  have hinv : ((a : ℂ) ^ e)⁻¹ = ((a : ℂ) ^ d)⁻¹ * ((a : ℂ) ^ k)⁻¹ * (a : ℂ) ^ 2 := by
    rw [← mul_inv, mul_comm ((a : ℂ) ^ d), hpow, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 ha'), mul_one]
  push_cast
  rw [hinv, div_eq_mul_inv, div_eq_mul_inv, mul_inv ((a : ℂ) ^ 2)⁻¹, inv_inv]
  ring

end ZMod

namespace ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The fixed-torus mesh limit of the lattice multiplier kernels, up to the spectral tail**: for
`D : List ι` with `|D| + d ≥ 3` and a smooth `χ` with `χ = 1` on `[0, 1/4]`, `χ = 0` on `[1, ∞)`,
there is `C` such that for every side `ℓ > 0`, cutoff `s > 0`, separation `r₀ > 0` and `ε > 0`,
for all `N` large and every site `x` at physical distance `(ℓ/N) |x| ≥ r₀` from `0`,
`|a^{-e} N^{-d} ∑_{p ≠ 0} e_p(x) ∏_{μ ∈ D} (e^{iθ_{p,μ}} - 1)/λ(p) - F_{ℓ,s}(u_x)| ≤
C / (s r₀^{e+1}) + ε`, `a = ℓ/N`, `e = |D| + d - 2`, `u_x = a x`, where
`F_{ℓ,s}(u) = ℓ^{-d} ∑_{n ∈ ℤ^d} e^{i k_n·u} ∏_{μ ∈ D} (i k_{n,μ}) / |k_n|² χ(|k_n|²/s²)`,
`k_n = 2πn/ℓ`, is the smoothly cut-off continuum Fourier sum (finitely many nonzero terms). -/
theorem exists_norm_scaled_kernel_sub_cutoffKernel_le (D : List ι)
    (hD : 3 ≤ D.length + Fintype.card ι) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ t, 0 ≤ t → t ≤ 1 / 4 → χ t = 1) (hχ0 : ∀ t, 1 ≤ t → χ t = 0) :
    ∃ C, ∀ ℓ : ℝ, 0 < ℓ → ∀ s : ℝ, 0 < s → ∀ r₀ : ℝ, 0 < r₀ → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ [NeZero N] (x : ι → ZMod N),
        r₀ ≤ ℓ / N * torusSupDist x 0 →
        ‖((((ℓ / N) ^ (D.length + Fintype.card ι - 2))⁻¹ : ℝ) : ℂ) *
            (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
              ((D.map fun μ ↦ Complex.exp ((2 * π * (p μ).val / N : ℝ) * Complex.I) - 1).prod /
                latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N)) -
          (((ℓ ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∑' n : ι → ℤ,
            Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) *
              ((D.map fun μ ↦ ((2 * π * n μ / ℓ : ℝ) : ℂ) * Complex.I).prod /
                  ((∑ μ, (2 * π * n μ / ℓ) ^ 2 : ℝ) : ℂ) *
                ((χ ((∑ μ, (2 * π * n μ / ℓ) ^ 2) / s ^ 2) : ℝ) : ℂ))‖ ≤
          C / (s * r₀ ^ (D.length + Fintype.card ι - 1)) + ε := by
  set d := Fintype.card ι with hd
  set k := D.length with hk
  set e := k + d - 2 with he
  have he2 : e + 2 = k + d := by omega
  have hm : k + d - 1 = e + 1 := by omega
  have hπ := pi_pos
  have hεc : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
    unfold latticeLaplaceSymbol
    fun_prop
  obtain ⟨C, hC⟩ := exists_norm_sum_torusChar_mul_div_mul_one_sub_cutoff_le
    (contDiff_list_prod_cexp_sub_one D) (list_prod_cexp_sub_one_add_two_pi_mul_intCast D)
    (iteratedFDeriv_list_prod_cexp_sub_one_zero_eq_zero D) hD hχ hχ1 hχ0
  refine ⟨max C 0, fun ℓ hℓ s hs r₀ hr₀ ε hε ↦ ?_⟩
  set n₁ : ℕ := ⌈3 * ℓ * s / 4⌉₊ with hn₁
  have hn₁' : 3 * ℓ * s / 4 ≤ n₁ := Nat.le_ceil _
  set B := Fintype.piFinset fun _ : ι ↦ Icc (-(n₁ : ℤ)) n₁ with hB
  set Gl : ℕ → (ι → ℤ) → ℂ := fun N n ↦ (((ℓ / N : ℝ) : ℂ) ^ k)⁻¹ *
      (D.map fun μ ↦ Complex.exp (((((ℓ / N) • fun μ ↦ 2 * π * n μ / ℓ) μ : ℝ) : ℂ) *
        Complex.I) - 1).prod /
        ((((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol ((ℓ / N) • fun μ ↦ 2 * π * n μ / ℓ) : ℝ) : ℂ) *
          ((χ (((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol ((ℓ / N) • fun μ ↦ 2 * π * n μ / ℓ) /
            s ^ 2) : ℝ) : ℂ) with hGl
  set Gi : (ι → ℤ) → ℂ := fun n ↦ (D.map fun μ ↦ ((2 * π * n μ / ℓ : ℝ) : ℂ) * Complex.I).prod /
        ((∑ μ, (2 * π * n μ / ℓ) ^ 2 : ℝ) : ℂ) *
          ((χ ((∑ μ, (2 * π * n μ / ℓ) ^ 2) / s ^ 2) : ℝ) : ℂ) with hGi
  -- the low modes converge one by one
  have hconv : ∀ n ∈ B, Tendsto (fun N : ℕ ↦ ‖Gl N n - Gi n‖) atTop (𝓝 0) := fun n _ ↦ by
    have h := (tendsto_scaled_list_prod_div_latticeLaplaceSymbol D
      (fun μ ↦ 2 * π * n μ / ℓ) hχ.continuous s).comp (tendsto_div_natCast_nhdsNE_zero hℓ)
    exact (tendsto_iff_norm_sub_tendsto_zero.1 h)
  have hsum := tendsto_finsetSum B hconv
  rw [sum_const_zero] at hsum
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hsum.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < ε * ℓ ^ d)))
  refine ⟨max (max N₁ (2 * n₁ + 1)) (⌈ℓ * s⌉₊ + 1), fun N hN _ x hx ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left (le_of_max_le_left hN)
  have hN2 : 2 * n₁ < N := by have := le_of_max_le_right (le_of_max_le_left hN); omega
  have hN3 : ⌈ℓ * s⌉₊ + 1 ≤ N := le_of_max_le_right hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have ha0 : 0 < ℓ / N := div_pos hℓ hNpos
  have hsl0 : 0 < ℓ * s / N := by positivity
  have hsl1 : ℓ * s / N ≤ 1 := by
    rw [div_le_one hNpos]
    have h1 : ℓ * s ≤ ⌈ℓ * s⌉₊ := Nat.le_ceil _
    have h2 : ((⌈ℓ * s⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN3
    push_cast at h2; linarith
  have hx0 : x ≠ 0 := by
    intro h; rw [h, torusSupDist_self, Nat.cast_zero, mul_zero] at hx; linarith
  set R := torusSupDist x 0 with hR
  -- the lattice symbol, its cutoff and its periodicity
  set P : (ι → ℝ) → ℂ := fun θ ↦ (D.map fun μ ↦ Complex.exp ((θ μ : ℂ) * Complex.I) - 1).prod
    with hP
  set Φ : (ι → ℝ) → ℂ := fun θ ↦ P θ / latticeLaplaceSymbol θ *
    ((χ (latticeLaplaceSymbol θ / (ℓ * s / N) ^ 2) : ℝ) : ℂ) with hΦ
  have hΦper : ∀ θ (n : ι → ℤ), Φ (θ + fun μ ↦ 2 * π * n μ) = Φ θ := fun θ n ↦ by
    simp only [hΦ, hP, list_prod_cexp_sub_one_add_two_pi_mul_intCast,
      latticeLaplaceSymbol_add_two_pi_mul_intCast]
  -- the split into low modes and the spectral tail
  have hsplit : ∑ p ∈ univ.erase 0, torusChar N p x *
      ((D.map fun μ ↦ Complex.exp ((2 * π * (p μ).val / N : ℝ) * Complex.I) - 1).prod /
        latticeLaplaceSymbol fun μ ↦ 2 * π * (p μ).val / N) =
      ∑ p, torusChar N p x * Φ (fun μ ↦ 2 * π * (p μ).val / N) +
        ∑ p ∈ univ.erase 0, torusChar N p x *
          (P (fun μ ↦ 2 * π * (p μ).val / N) /
              latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) *
            ((1 - χ (latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) /
              (ℓ * s / N) ^ 2) : ℝ) : ℂ)) := by
    rw [← sum_erase univ (a := (0 : ι → ZMod N)) (by simp [hΦ, latticeLaplaceSymbol]),
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [hΦ, hP]
    push_cast
    ring
  have hT := hC N (ℓ * s / N) hsl0 hsl1 x hx0
  -- the low modes as integer momenta
  have hvan : ∀ p : ι → ZMod N, n₁ < torusSupDist p 0 →
      torusChar N p x * Φ (fun μ ↦ 2 * π * (p μ).val / N) = 0 := by
    intro p hp
    have hval : Φ (fun μ ↦ 2 * π * (p μ).val / N) =
        Φ (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) := by
      have := apply_two_pi_mul_div_eq_of_intCast_eq (N := N) hΦper
        (k := fun μ ↦ ((p μ).val : ℤ)) (k' := fun μ ↦ (p μ).valMinAbs)
        (fun μ ↦ by rw [coe_valMinAbs]; simp)
      simpa using this
    rw [hval]
    have hθn := norm_two_pi_mul_valMinAbs_div (N := N) p
    have hle : ‖(fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N)‖ ≤ 3 * π / 2 := by
      rw [hθn, div_le_iff₀ hNpos]
      have : (torusSupDist p 0 : ℝ) ≤ N / 2 :=
        (Nat.cast_le.2 (torusSupDist_le_div_two p 0)).trans Nat.cast_div_le
      nlinarith
    have hlow := mul_norm_sq_le_latticeLaplaceSymbol hle
    rw [hθn] at hlow
    have hp' : (n₁ : ℝ) + 1 ≤ torusSupDist p 0 := by exact_mod_cast hp
    have hge : 1 ≤ latticeLaplaceSymbol (fun μ ↦ 2 * π * ((p μ).valMinAbs : ℝ) / N) /
        (ℓ * s / N) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      refine le_trans ?_ hlow
      have h16 : (4 : ℝ) / (9 * π ^ 2) * ((2 * π * (torusSupDist p 0 : ℝ) / N) ^ 2) =
          16 * (torusSupDist p 0 : ℝ) ^ 2 / (9 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have h1 : 3 * ℓ * s / 4 ≤ (torusSupDist p 0 : ℝ) := by linarith
      have h2 : (3 * ℓ * s / 4) ^ 2 ≤ (torusSupDist p 0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : 9 * (ℓ ^ 2 * s ^ 2) ≤ 16 * (torusSupDist p 0 : ℝ) ^ 2 := by nlinarith
      rw [h16, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (N : ℝ))]
    simp only [hΦ]
    rw [hχ0 _ hge, Complex.ofReal_zero, mul_zero, mul_zero]
  have hlow := sum_eq_sum_piFinset_Icc_intCast hN2 hvan
  -- one low mode in physical units
  have hterm : ∀ n : ι → ℤ, ((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ *
      (torusChar N (fun μ ↦ (n μ : ZMod N)) x *
        Φ (fun μ ↦ 2 * π * ((n μ : ZMod N)).val / N))) =
      (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * (Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) :
        ℂ) * Complex.I) * Gl N n) := by
    intro n
    have hper := apply_two_pi_mul_div_eq_of_intCast_eq (N := N) hΦper
      (k := fun μ ↦ (((n μ : ZMod N)).val : ℤ)) (k' := n) (fun μ ↦ by simp)
    have hval : Φ (fun μ ↦ 2 * π * ((n μ : ZMod N)).val / N) =
        Φ (fun μ ↦ 2 * π * (n μ : ℝ) / N) := by simpa using hper
    rw [hval, torusChar_intCast_eq_cexp hℓ.ne' n x]
    have hsm : ((ℓ / N) • fun μ ↦ 2 * π * (n μ : ℝ) / ℓ) = fun μ ↦ 2 * π * (n μ : ℝ) / N := by
      funext μ; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have hχarg : latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) / (ℓ * s / N) ^ 2 =
        ((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) / s ^ 2 := by
      field_simp
    have hGl : Gl N n = (((ℓ / N : ℝ) : ℂ) ^ k)⁻¹ * P (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
        ((((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) : ℝ) : ℂ) *
          ((χ (((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
            s ^ 2) : ℝ) : ℂ) := by
      simp only [hGl, hP]
      rw [hsm]
    have hid := inv_pow_mul_inv_pow_mul_div_mul_eq (a := ℓ / N) (M := N) (ℓ := ℓ) ha0.ne'
      (by field_simp) he2 (P (fun μ ↦ 2 * π * (n μ : ℝ) / N))
      ((χ (((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) / s ^ 2) :
        ℝ) : ℂ) (latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N))
    rw [Complex.ofReal_natCast] at hid
    rw [hGl]
    simp only [hΦ]
    rw [hχarg]
    calc ((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ *
          (Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) *
            (P (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
              (latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) : ℂ) *
              ((χ (((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
                s ^ 2) : ℝ) : ℂ))))
        = Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) *
          (((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ *
            (P (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
              (latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) : ℂ) *
              ((χ (((ℓ / N) ^ 2)⁻¹ * latticeLaplaceSymbol (fun μ ↦ 2 * π * (n μ : ℝ) / N) /
                s ^ 2) : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hid]; ring
  -- the continuum sum is the finite sum over `B`
  have hGi0 : ∀ n ∉ B, Gi n = 0 := by
    intro n hn
    rw [hB, Fintype.mem_piFinset] at hn
    obtain ⟨μ, hμ⟩ := not_forall.1 hn
    rw [Finset.mem_Icc] at hμ
    have h1 : (n₁ : ℝ) + 1 ≤ |(n μ : ℝ)| := by
      have : (n₁ : ℤ) + 1 ≤ |n μ| := by
        rcases le_or_gt 0 (n μ) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      exact_mod_cast this
    have h2 : s ^ 2 ≤ (2 * π * n μ / ℓ) ^ 2 := by
      rw [← sq_abs (2 * π * n μ / ℓ), abs_div, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hℓ]
      refine pow_le_pow_left₀ hs.le ?_ 2
      rw [le_div_iff₀ hℓ]
      have h4 : 3 * ℓ * s / 4 + 1 ≤ |(n μ : ℝ)| := by linarith
      nlinarith [Real.two_le_pi]
    have h3 : s ^ 2 ≤ ∑ ν, (2 * π * n ν / ℓ) ^ 2 :=
      h2.trans (Finset.single_le_sum (f := fun ν ↦ (2 * π * n ν / ℓ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ μ))
    simp only [hGi]
    rw [hχ0 _ (by rw [le_div_iff₀ (by positivity), one_mul]; exact h3), Complex.ofReal_zero,
      mul_zero]
  have htsum : (∑' n : ι → ℤ,
      Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) *
        ((D.map fun μ ↦ ((2 * π * n μ / ℓ : ℝ) : ℂ) * Complex.I).prod /
            ((∑ μ, (2 * π * n μ / ℓ) ^ 2 : ℝ) : ℂ) *
          ((χ ((∑ μ, (2 * π * n μ / ℓ) ^ 2) / s ^ 2) : ℝ) : ℂ))) =
      ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) *
        Complex.I) * Gi n :=
    tsum_eq_sum (s := B) fun n hn ↦ by
      have := hGi0 n hn
      simp only [hGi] at this
      rw [this, mul_zero]
  have hlowphys : ((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ *
      ∑ p, torusChar N p x * Φ (fun μ ↦ 2 * π * (p μ).val / N)) =
      (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
        (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gl N n := by
    rw [hlow, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun n _ ↦ hterm n
  have hRpos : (0 : ℝ) < R := by
    have : 0 < ℓ / N * R := lt_of_lt_of_le hr₀ hx
    exact pos_of_mul_pos_right this ha0.le
  -- the low-mode error
  have hlowbd : ‖(((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
        (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gl N n -
      (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
        (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gi n‖ ≤ ε := by
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hb : ‖∑ n ∈ B, (Complex.exp (((∑ μ, 2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) :
        ℂ) * Complex.I) * Gl N n - Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
          (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gi n)‖ ≤ ∑ n ∈ B, ‖Gl N n - Gi n‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
      rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hlt := hN₁ N hN1
    calc ((ℓ ^ d)⁻¹ : ℝ) * ‖∑ n ∈ B, (Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
          (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gl N n - Complex.exp (((∑ μ,
            2 * π * n μ / ℓ * (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gi n)‖
        ≤ ((ℓ ^ d)⁻¹ : ℝ) * (ε * ℓ ^ d) :=
          mul_le_mul_of_nonneg_left (hb.trans hlt.le) (by positivity)
      _ = ε := by field_simp
  -- the tail in physical units
  have htailbd : (((ℓ / N) ^ e)⁻¹ : ℝ) * (C / (ℓ * s / N * (R : ℝ) ^ (k + d - 1))) ≤
      max C 0 / (s * r₀ ^ (k + d - 1)) := by
    rw [hm]
    have heq : (((ℓ / N) ^ e)⁻¹ : ℝ) * (C / (ℓ * s / N * (R : ℝ) ^ (e + 1))) =
        C / (s * (ℓ / N * R) ^ (e + 1)) := by
      rw [div_pow, mul_pow, div_pow, pow_succ (ℓ : ℝ), pow_succ (N : ℝ)]
      field_simp
    rw [heq]
    have hr : s * r₀ ^ (e + 1) ≤ s * (ℓ / N * R) ^ (e + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hx _) hs.le
    calc C / (s * (ℓ / N * R) ^ (e + 1)) ≤ max C 0 / (s * (ℓ / N * R) ^ (e + 1)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 / (s * r₀ ^ (e + 1)) :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hr
  rw [hsplit, htsum, mul_add, mul_add, hlowphys]
  calc ‖(((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
          (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gl N n +
        ((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          (P (fun μ ↦ 2 * π * (p μ).val / N) /
              latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) *
            ((1 - χ (latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) /
              (ℓ * s / N) ^ 2) : ℝ) : ℂ))) -
        (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
          (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gi n‖
      ≤ ‖(((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
          (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gl N n -
          (((ℓ ^ d)⁻¹ : ℝ) : ℂ) * ∑ n ∈ B, Complex.exp (((∑ μ, 2 * π * n μ / ℓ *
            (ℓ / N * (x μ).val) : ℝ) : ℂ) * Complex.I) * Gi n‖ +
        ‖((((ℓ / N) ^ e)⁻¹ : ℝ) : ℂ) * (((N : ℂ) ^ d)⁻¹ * ∑ p ∈ univ.erase 0, torusChar N p x *
          (P (fun μ ↦ 2 * π * (p μ).val / N) /
              latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) *
            ((1 - χ (latticeLaplaceSymbol (fun μ ↦ 2 * π * (p μ).val / N) /
              (ℓ * s / N) ^ 2) : ℝ) : ℂ)))‖ := by
        rw [add_sub_right_comm]; exact norm_add_le _ _
    _ ≤ ε + max C 0 / (s * r₀ ^ (k + d - 1)) := by
        refine add_le_add hlowbd ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans htailbd
    _ = max C 0 / (s * r₀ ^ (k + d - 1)) + ε := by ring

end ZMod
