/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Fourier symbols of the straight-line Landau minimiser

The straight-line average of block side `n` (every `n`) from a fine torus to the coarse torus is
diagonal in the alias classes `q_m = p + 2π m`, `m ∈ blockOffsets n`, of a coarse momentum `p`
(in coarse units). Its symbols, as entire functions of complex arguments:

* `lineMeanSymbol n s = u(s) = n⁻¹ ∑_k e^{i s (k - ⌊n/2⌋) / n}` (the mean over a centred segment);
* `fineSineSymbol n s = s_n(s) = 2 n sin (s / 2n)`, `fineDiffSymbol n s = d(s) = n (e^{is/n} - 1)`,
  `pathMeanSymbol n s = V(s) = e^{i ⌊n/2⌋ s / n} u(s)`, `coarseDiffSymbol s = ρ(s) = e^{is} - 1`;
* `boxMeanSymbol n q = U(q) = ∏_μ u(q_μ)`, `fineLapSymbol n q = D(q) = ∑_μ s_n(q_μ)²`.

The average carries `U(q_m) V(q_{m,μ})` and its adjoint `U^*(q_m) V^*(q_{m,μ})`, where
`f^*(s) = f(-s)` (the complex conjugate on the real axis).

The alias sums `aliasX` (`X_μ`), `aliasY` (`Y`) over the nonzero aliases, `aliasN` (`N_μ`),
`aliasNG` (`N_G`), `aliasPi` (`Π`), the coarse form symbol `lineFormSymbol` (`Λ_{μν}`), the gauge
multiplier `lineGaugeSymbol` (`ω_ν`), the minimiser symbol `lineLandauSymbol` (`h_{μν}(p, m)`,
with the zero-alias formula free of the apparent pole) and the kernel symbol
`lineLandauKernelSymbol` (`K_{μν}(p; r) = ∑_m e^{i q_m · r} h_{μν}(p, m)`).

## Main statements

* `pathMeanSymbol_mul_fineDiffSymbol`: `V d = ρ`; `fineDiffSymbol_mul_neg`: `d(s) d(-s) = s_n²`;
  `lineMeanSymbol_neg_eq`: `u(-s) = e^{i s (2⌊n/2⌋ + 1 - n) / n} u(s)`;
  `pathMeanSymbol_mul_neg` (`V V* = u u*`), `coarseDiffSymbol_mul_neg` (`ρ ρ* = u u* s_n²`);
  `coarseDiffSymbol_add_two_pi_mul`.
* `boxMeanSymbol_mul_neg_mul_sum_eq`: `U_0 U_0^* ∑_μ u_μ u_μ^* s_μ² ∏_{ν ≠ μ} N_ν = D_0 Π`.
* `sum_coarseDiffSymbol_mul_lineFormSymbol`: `∑_σ ρ*_σ Λ_{σν} = 0`.
* `lineFormSymbol_mul_aliasN_add`: `Λ_{μν} N_μ + ρ_μ ω_ν N_G / D_0 = δ_{μν} D_0`.
* `lineLandauSymbol_eq`: where `D_0 ≠ 0`, `h_{μν}(p, m) = U^* V*_μ Λ_{μν} / D + d_μ U^* ω_ν / D²`
  at every alias, including `m = 0`.
-/

@[expose] public section

open Finset Complex
open scoped Real

namespace LatticeGauge.Abelian

section OneDirection

variable (n : ℕ)

noncomputable def lineMeanSymbol (s : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ range n, cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n)

noncomputable def fineSineSymbol (s : ℂ) : ℂ := 2 * n * Complex.sin (s / (2 * n))

noncomputable def fineDiffSymbol (s : ℂ) : ℂ := n * (cexp (I * s / n) - 1)

noncomputable def pathMeanSymbol (s : ℂ) : ℂ :=
  cexp (I * (n / 2 : ℕ) * s / n) * lineMeanSymbol n s

end OneDirection

noncomputable def coarseDiffSymbol (s : ℂ) : ℂ := cexp (I * s) - 1

section Identities

variable {n : ℕ} [NeZero n]

theorem lineMeanSymbol_mul_sub (s : ℂ) :
    n * lineMeanSymbol n s * (cexp (I * s / n) - 1) =
      cexp (I * s * ((n : ℂ) - (n / 2 : ℕ)) / n) - cexp (I * s * (0 - (n / 2 : ℕ)) / n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [lineMeanSymbol, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sum_mul]
  have hstep : ∀ k : ℕ, cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n) * (cexp (I * s / n) - 1) =
      cexp (I * s * (((k + 1 : ℕ) : ℂ) - (n / 2 : ℕ)) / n) -
        cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n) := fun k ↦ by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hstep]
  rw [Finset.sum_range_sub (fun k : ℕ ↦ cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n))]
  simp

/-- **`V d = ρ`**: the path mean of `n` fine steps times the fine difference is the coarse
difference. -/
theorem pathMeanSymbol_mul_fineDiffSymbol (s : ℂ) :
    pathMeanSymbol n s * fineDiffSymbol n s = coarseDiffSymbol s := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h := lineMeanSymbol_mul_sub (n := n) s
  rw [pathMeanSymbol, fineDiffSymbol, coarseDiffSymbol]
  calc cexp (I * (n / 2 : ℕ) * s / n) * lineMeanSymbol n s * (n * (cexp (I * s / n) - 1))
      = cexp (I * (n / 2 : ℕ) * s / n) * (n * lineMeanSymbol n s * (cexp (I * s / n) - 1)) := by
        ring
    _ = cexp (I * s) - 1 := by
        rw [h, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        · congr 1; field_simp; ring
        · rw [show I * (n / 2 : ℕ) * s / n + I * s * (0 - (n / 2 : ℕ)) / n = 0 by ring,
            Complex.exp_zero]

/-- `d(s) d(-s) = s_n(s)²`. -/
theorem fineDiffSymbol_mul_neg (s : ℂ) :
    fineDiffSymbol n s * fineDiffSymbol n (-s) = fineSineSymbol n s ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set w := cexp (I * s / (2 * n))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (I * s / n) = w ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have h2 : cexp (I * -s / n) = (w ^ 2)⁻¹ := by
    rw [← h1, ← Complex.exp_neg]; congr 1; ring
  have h3 : Complex.sin (s / (2 * n)) = (w⁻¹ - w) * I / 2 := by
    have e1 : -(s / (2 * n)) * I = -(I * s / (2 * n)) := by ring
    have e2 : s / (2 * n) * I = I * s / (2 * n) := by ring
    rw [Complex.sin, e1, e2, Complex.exp_neg]
  rw [fineDiffSymbol, fineDiffSymbol, fineSineSymbol, h1, h2, h3]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

omit [NeZero n] in
/-- **The reflected segment mean**: `u(-s) = e^{i s (2⌊n/2⌋ + 1 - n) / n} u(s)`, the segment
`k - ⌊n/2⌋`, `0 ≤ k < n`, being symmetric about `(n - 1)/2 - ⌊n/2⌋`. -/
theorem lineMeanSymbol_neg_eq (s : ℂ) :
    lineMeanSymbol n (-s) =
      cexp (I * s * (2 * ((n / 2 : ℕ) : ℂ) + 1 - n) / n) * lineMeanSymbol n s := by
  have hsum : ∑ k ∈ range n, cexp (I * -s * ((k : ℂ) - (n / 2 : ℕ)) / n) =
      ∑ k ∈ range n, cexp (I * s * (2 * ((n / 2 : ℕ) : ℂ) + 1 - n) / n) *
        cexp (I * s * ((k : ℂ) - (n / 2 : ℕ)) / n) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := mem_range.1 hk
    rw [← Complex.exp_add, Nat.sub_sub, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  rw [lineMeanSymbol, lineMeanSymbol, hsum, ← mul_sum]
  ring

omit [NeZero n] in
/-- `V(s) V(-s) = u(s) u(-s)`, for every `n`. -/
theorem pathMeanSymbol_mul_neg (s : ℂ) :
    pathMeanSymbol n s * pathMeanSymbol n (-s) = lineMeanSymbol n s * lineMeanSymbol n (-s) := by
  rw [pathMeanSymbol, pathMeanSymbol]
  have : cexp (I * (n / 2 : ℕ) * s / n) * cexp (I * (n / 2 : ℕ) * -s / n) = 1 := by
    rw [← Complex.exp_add, show I * (n / 2 : ℕ) * s / n + I * (n / 2 : ℕ) * -s / n = 0 by ring,
      Complex.exp_zero]
  linear_combination lineMeanSymbol n s * lineMeanSymbol n (-s) * this

/-- `ρ(s) ρ(-s) = u(s) u(-s) s_n(s)²`, for every `n`. -/
theorem coarseDiffSymbol_mul_neg (s : ℂ) :
    coarseDiffSymbol s * coarseDiffSymbol (-s) =
      lineMeanSymbol n s * lineMeanSymbol n (-s) * fineSineSymbol n s ^ 2 := by
  rw [← pathMeanSymbol_mul_fineDiffSymbol (n := n), ← pathMeanSymbol_mul_fineDiffSymbol (n := n),
    ← pathMeanSymbol_mul_neg, ← fineDiffSymbol_mul_neg]
  ring

omit [NeZero n] in
/-- `ρ` is `2π`-periodic. -/
theorem coarseDiffSymbol_add_two_pi_mul (s : ℂ) (m : ℤ) :
    coarseDiffSymbol (s + 2 * π * m) = coarseDiffSymbol s := by
  rw [coarseDiffSymbol, coarseDiffSymbol, mul_add, Complex.exp_add,
    show I * (2 * π * m) = m * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Identities

/-! ### Several directions and the aliases -/

/-- The centre offset `0` lies in the box of a block of positive side. -/
theorem zero_mem_blockOffsets {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : n ≠ 0) :
    (0 : ι → ℤ) ∈ blockOffsets (ι := ι) n := by
  rw [mem_blockOffsets]
  intro σ
  simp only [Pi.zero_apply]
  constructor <;> omega

section Alias

variable (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The alias point `q_m = p + 2π m`. -/
noncomputable def aliasPoint (p : ι → ℂ) (m : ι → ℤ) : ι → ℂ := fun μ ↦ p μ + 2 * π * m μ

/-- The block-mean symbol `U(q) = ∏_μ u(q_μ)`. -/
noncomputable def boxMeanSymbol (q : ι → ℂ) : ℂ := ∏ μ, lineMeanSymbol n (q μ)

/-- The fine Laplacian symbol `D(q) = ∑_μ s_n(q_μ)²`. -/
noncomputable def fineLapSymbol (q : ι → ℂ) : ℂ := ∑ μ, fineSineSymbol n (q μ) ^ 2

/-- The nonzero aliases `m ∈ blockOffsets n`, `m ≠ 0`. -/
abbrev nonzeroAliases : Finset (ι → ℤ) := (blockOffsets n).erase 0

/-- `X_μ(p) = ∑_{m ≠ 0} U(q_m) U(-q_m) u(q_{m,μ}) u(-q_{m,μ}) / D(q_m)`. -/
noncomputable def aliasX (p : ι → ℂ) (μ : ι) : ℂ :=
  ∑ m ∈ nonzeroAliases (ι := ι) n,
    boxMeanSymbol n (aliasPoint p m) * boxMeanSymbol n (-aliasPoint p m) *
      (lineMeanSymbol n (aliasPoint p m μ) * lineMeanSymbol n (-aliasPoint p m μ)) /
        fineLapSymbol n (aliasPoint p m)

/-- `Y(p) = ∑_{m ≠ 0} U(q_m) U(-q_m) / D(q_m)²`. -/
noncomputable def aliasY (p : ι → ℂ) : ℂ :=
  ∑ m ∈ nonzeroAliases (ι := ι) n, boxMeanSymbol n (aliasPoint p m) *
    boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m) ^ 2

/-- `N_μ = U_0 U_0^* u_μ u_μ^* + D_0 X_μ` (`U^* = U(-·)`, `u^* = u(-·)`). -/
noncomputable def aliasN (p : ι → ℂ) (μ : ι) : ℂ :=
  boxMeanSymbol n p * boxMeanSymbol n (-p) * (lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ)) +
    fineLapSymbol n p * aliasX n p μ

/-- `N_G = U_0 U_0^* + D_0² Y`. -/
noncomputable def aliasNG (p : ι → ℂ) : ℂ :=
  boxMeanSymbol n p * boxMeanSymbol n (-p) + fineLapSymbol n p ^ 2 * aliasY n p

/-- `Π = ∏_μ N_μ - ∑_μ s_n(p_μ)² X_μ ∏_{ν ≠ μ} N_ν`. -/
noncomputable def aliasPi (p : ι → ℂ) : ℂ :=
  ∏ μ, aliasN n p μ - ∑ μ, fineSineSymbol n (p μ) ^ 2 * aliasX n p μ *
    ∏ ν ∈ univ.erase μ, aliasN n p ν

/-- **The coarse form symbol**
`Λ_{μν} = δ_{μν} D_0 / N_μ - ρ_μ ρ*_ν U_0 U_0^* ∏N / (N_μ N_ν Π)`. -/
noncomputable def lineFormSymbol (p : ι → ℂ) (μ ν : ι) : ℂ :=
  (if μ = ν then fineLapSymbol n p / aliasN n p μ else 0) -
    coarseDiffSymbol (p μ) * coarseDiffSymbol (-p ν) * (boxMeanSymbol n p * boxMeanSymbol n (-p)) *
      (∏ σ, aliasN n p σ) / (aliasN n p μ * aliasN n p ν * aliasPi n p)

/-- **The gauge multiplier** `ω_ν = ρ*_ν D_0 U_0 U_0^* ∏N / (N_ν N_G Π)`. -/
noncomputable def lineGaugeSymbol (p : ι → ℂ) (ν : ι) : ℂ :=
  coarseDiffSymbol (-p ν) * fineLapSymbol n p * (boxMeanSymbol n p * boxMeanSymbol n (-p)) *
    (∏ σ, aliasN n p σ) / (aliasN n p ν * aliasNG n p * aliasPi n p)

/-- **The Landau minimiser symbol** `h_{μν}(p, m)`: for `m ≠ 0`,
`U(-q_m) V*_μ(q_m) Λ_{μν} / D(q_m) + d_μ(q_m) U(-q_m) ω_ν / D(q_m)²` (`V*(s) = V(-s)`; the
adjoint of the straight-line average carries `U(-q_m) V(-q_{m,μ})`); at the zero alias the form
with the apparent pole cancelled. -/
noncomputable def lineLandauSymbol (p : ι → ℂ) (m : ι → ℤ) (μ ν : ι) : ℂ :=
  if m = 0 then
    (if μ = ν then boxMeanSymbol n (-p) * pathMeanSymbol n (-p μ) / aliasN n p μ else 0) +
      fineDiffSymbol n (p μ) * coarseDiffSymbol (-p ν) * boxMeanSymbol n (-p) *
        (boxMeanSymbol n p * boxMeanSymbol n (-p)) * (aliasX n p μ -
          lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ) * fineLapSymbol n p * aliasY n p) *
          (∏ σ, aliasN n p σ) / (aliasN n p μ * aliasN n p ν * aliasNG n p * aliasPi n p)
  else
    boxMeanSymbol n (-aliasPoint p m) * pathMeanSymbol n (-aliasPoint p m μ) *
        lineFormSymbol n p μ ν / fineLapSymbol n (aliasPoint p m) +
      fineDiffSymbol n (aliasPoint p m μ) * boxMeanSymbol n (-aliasPoint p m) *
        lineGaugeSymbol n p ν / fineLapSymbol n (aliasPoint p m) ^ 2

/-- **The kernel symbol** `K_{μν}(p; r) = ∑_m e^{i q_m · r} h_{μν}(p, m)`. -/
noncomputable def lineLandauKernelSymbol (p : ι → ℂ) (r : ι → ℝ) (μ ν : ι) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) * lineLandauSymbol n p m μ ν

end Alias

/-! ### The algebra of the minimiser symbol -/

section Algebra

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℂ)

omit [NeZero n] in
/-- **The `Π` identity**: `U_0 U_0^* ∑_μ u_μ u_μ^* s_μ² ∏_{ν ≠ μ} N_ν = D_0 Π`. -/
theorem boxMeanSymbol_mul_neg_mul_sum_eq :
    boxMeanSymbol n p * boxMeanSymbol n (-p) * ∑ μ, lineMeanSymbol n (p μ) *
      lineMeanSymbol n (-p μ) * fineSineSymbol n (p μ) ^ 2 *
        ∏ ν ∈ univ.erase μ, aliasN n p ν = fineLapSymbol n p * aliasPi n p := by
  have hN : ∀ μ, ∏ σ, aliasN n p σ = aliasN n p μ * ∏ ν ∈ univ.erase μ, aliasN n p ν :=
    fun μ ↦ (mul_prod_erase univ _ (mem_univ μ)).symm
  calc boxMeanSymbol n p * boxMeanSymbol n (-p) * ∑ μ, lineMeanSymbol n (p μ) *
        lineMeanSymbol n (-p μ) * fineSineSymbol n (p μ) ^ 2 * ∏ ν ∈ univ.erase μ, aliasN n p ν
      = ∑ μ, (fineSineSymbol n (p μ) ^ 2 * (aliasN n p μ * ∏ ν ∈ univ.erase μ, aliasN n p ν) -
          fineLapSymbol n p * (fineSineSymbol n (p μ) ^ 2 * aliasX n p μ *
            ∏ ν ∈ univ.erase μ, aliasN n p ν)) := by
        rw [mul_sum]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [aliasN]
        ring
    _ = fineLapSymbol n p * aliasPi n p := by
        rw [sum_sub_distrib, aliasPi, mul_sub, ← mul_sum]
        congr 1
        rw [fineLapSymbol, sum_mul]
        exact sum_congr rfl fun μ _ ↦ by rw [hN μ]

/-- **`∑_σ ρ*_σ Λ_{σν} = 0`**: the coarse form symbol is divergence free. -/
theorem sum_coarseDiffSymbol_mul_lineFormSymbol (hN : ∀ σ, aliasN n p σ ≠ 0)
    (hPi : aliasPi n p ≠ 0) (ν : ι) :
    ∑ σ, coarseDiffSymbol (-p σ) * lineFormSymbol n p σ ν = 0 := by
  have hprod : ∀ σ, (∏ τ, aliasN n p τ) / aliasN n p σ = ∏ τ ∈ univ.erase σ, aliasN n p τ :=
    fun σ ↦ by rw [← mul_prod_erase univ _ (mem_univ σ), mul_div_cancel_left₀ _ (hN σ)]
  have hkey := boxMeanSymbol_mul_neg_mul_sum_eq (n := n) p
  simp only [lineFormSymbol, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  have h2 : ∑ σ, coarseDiffSymbol (-p σ) * (coarseDiffSymbol (p σ) * coarseDiffSymbol (-p ν) *
      (boxMeanSymbol n p * boxMeanSymbol n (-p)) * (∏ τ, aliasN n p τ) /
        (aliasN n p σ * aliasN n p ν * aliasPi n p)) =
      coarseDiffSymbol (-p ν) / (aliasN n p ν * aliasPi n p) *
        (boxMeanSymbol n p * boxMeanSymbol n (-p) * ∑ σ, lineMeanSymbol n (p σ) *
          lineMeanSymbol n (-p σ) * fineSineSymbol n (p σ) ^ 2 *
            ∏ τ ∈ univ.erase σ, aliasN n p τ) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← hprod σ, ← coarseDiffSymbol_mul_neg]
    field_simp [hN σ, hN ν, hPi]
  rw [h2, hkey]
  field_simp [hN ν, hPi]
  ring

omit [NeZero n] in
/-- **The averaging equation** in the alias class: `Λ_{μν} N_μ + ρ_μ ω_ν N_G / D_0 = δ_{μν} D_0`,
i.e. `Λ E + ρ ω G = δ` with `E_μ = N_μ / D_0`, `G = N_G / D_0²`. -/
theorem lineFormSymbol_mul_aliasN_add (hD : fineLapSymbol n p ≠ 0) (hN : ∀ σ, aliasN n p σ ≠ 0)
    (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (μ ν : ι) :
    lineFormSymbol n p μ ν * aliasN n p μ +
        coarseDiffSymbol (p μ) * lineGaugeSymbol n p ν * aliasNG n p / fineLapSymbol n p =
      if μ = ν then fineLapSymbol n p else 0 := by
  rw [lineFormSymbol, lineGaugeSymbol]
  split_ifs with h
  · subst h
    field_simp [hN μ, hG, hPi, hD]
    ring
  · field_simp [hN μ, hN ν, hG, hPi, hD]
    ring

/-- **The zero-alias formula has no pole**: where `D_0 ≠ 0` it is the general alias formula
`U^* V*_μ Λ_{μν} / D + d_μ U^* ω_ν / D²` at `m = 0`, for every `n`. -/
theorem lineLandauSymbol_eq (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ σ, aliasN n p σ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (m : ι → ℤ)
    (μ ν : ι) :
    lineLandauSymbol n p m μ ν =
      boxMeanSymbol n (-aliasPoint p m) * pathMeanSymbol n (-aliasPoint p m μ) *
          lineFormSymbol n p μ ν / fineLapSymbol n (aliasPoint p m) +
        fineDiffSymbol n (aliasPoint p m μ) * boxMeanSymbol n (-aliasPoint p m) *
          lineGaugeSymbol n p ν / fineLapSymbol n (aliasPoint p m) ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    have hp : aliasPoint p 0 = p := funext fun μ ↦ by simp [aliasPoint]
    have key : pathMeanSymbol n (-p μ) * coarseDiffSymbol (p μ) =
        lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ) * fineDiffSymbol n (p μ) := by
      rw [← pathMeanSymbol_mul_fineDiffSymbol (n := n), ← pathMeanSymbol_mul_neg]
      ring
    have hNμ : aliasN n p μ - lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ) * aliasNG n p =
        fineLapSymbol n p * (aliasX n p μ -
          lineMeanSymbol n (p μ) * lineMeanSymbol n (-p μ) * fineLapSymbol n p * aliasY n p) := by
      rw [aliasN, aliasNG]; ring
    simp only [lineLandauSymbol, ite_true, hp, lineFormSymbol, lineGaugeSymbol]
    split_ifs with h
    · subst h
      field_simp [hN μ, hG, hPi, hD]
      linear_combination (boxMeanSymbol n (-p) * boxMeanSymbol n p * boxMeanSymbol n (-p) *
        coarseDiffSymbol (-p μ) * (∏ σ, aliasN n p σ) * aliasNG n p) * key -
          (boxMeanSymbol n (-p) * boxMeanSymbol n p * boxMeanSymbol n (-p) *
            coarseDiffSymbol (-p μ) * (∏ σ, aliasN n p σ) * fineDiffSymbol n (p μ)) * hNμ
    · field_simp [hN μ, hN ν, hG, hPi, hD]
      linear_combination (boxMeanSymbol n (-p) * boxMeanSymbol n p * boxMeanSymbol n (-p) *
        coarseDiffSymbol (-p ν) * (∏ σ, aliasN n p σ) * aliasNG n p) * key -
          (boxMeanSymbol n (-p) * boxMeanSymbol n p * boxMeanSymbol n (-p) *
            coarseDiffSymbol (-p ν) * (∏ σ, aliasN n p σ) * fineDiffSymbol n (p μ)) * hNμ
  · simp only [lineLandauSymbol, hm, ite_false]

end Algebra

end LatticeGauge.Abelian
