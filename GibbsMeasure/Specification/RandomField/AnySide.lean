/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ComparisonState
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Comparison for arbitrary cubic sides

The comparison states of `ComparisonState` are formed on adapted tori whose sides are divisible
by every cell width in use. An arbitrary cubic side `n` is compared with a divisible companion side
`m ≤ n` by folding the regular part of `C(n)` onto `D(m/2, m, m)` and absorbing the difference in
one empty slab per direction ([LP1, §10]). This file owns the arithmetic of that comparison and
the companion sides; the slab-operator Hölder inequality is `TraceHolder`, and the abstract
Jensen–chessboard–convexity step is `integral_le_integral_tilted_add_log_div` with unequal
numbers of copies.

## Main results

* `companionSide`, `RandomField.exists_companions` ([LP1, lem:companions-exist]): for `n ≥ 64`,
  `m = 8 k! ⌊n / (8 k!)⌋` with `k` the largest integer `≥ 1` such that `8 k! ≤ √n`. Then
  `m ≤ n`, `n < m + √n`, so `m / n → 1`, and every positive integer divides `m` once
  `n ≥ 64 (d!)²`.
* `le_prod_rpow_of_pow_le` (the root form of [LP1, eq:sides-holder]): from the trace Hölder
  inequality `|Z|^{2k} ≤ ∏ⱼ Zⱼ`
  (`MeasureTheory.GibbsMeasure.norm_unitary_mul_prod_ofFn_pow_le_of_cyclic`) follows
  `|Z| ≤ ∏ⱼ Zⱼ^{1/(2k)}`.
* `slab_volumes`, `one_step_volumes` ([LP1, eq:sides-volumes, eq:sides-step-volumes]): volumes of
  tori with a common cross-section are proportional to their height periods.
* `le_rpow_mul_rpow_of_one_step` ([LP1, lem:one-step]): eq:sides-step with a uniform bound on
  the `2k - 1` regular folds.
* `regular_volume`, `card_cells_volume` ([LP1, prop:fold-any-side]): with `k₁ = k₃ = m/(2h)`,
  `k₂ = m/h` and `|Q| = h³/2`, the regular count `R = ∏ (2kₐ - 1)` and the cell count
  `N = 8 k₁ k₂ k₃` satisfy `R |Q| = (m - h)²(2m - h)/2 = V^reg` and `N |Q| = m³`.
* `weighted_exceptional_volume` ([LP1, eq:sides-exceptional]): the three one-step volume
  identities give `∑ₐ ϑₐ |𝕋ₐ^exc| = |𝕋₀| - (R / N) |𝕋₃|`.
* `le_exp_mul_rpow_of_three_steps` ([LP1, eq:sides-partition-comparison]): three one-step bounds
  and the uniform ceilings `Z_{𝕋ₐ^exc}[1] ≤ e^{f̄ |𝕋ₐ^exc|}` give
  `|Z_𝕋₀| ≤ e^{f̄ ∑ₐ ϑₐ |𝕋ₐ^exc|} X₃^{R/N}`.
* `log_div_le_anySideDefect` ([LP1, eq:sides-partition-comparison] to
  eq:sides-expectation-comparison): the normalizing constant `ρ = e^{f̄ V^exc} Z_D^{R/N} / Z_C` of
  the comparison has `log ρ / (t R) ≤ |Q| Δ'(n, m, h) / t`,
  `Δ' = f_D - f_∞ + (V^exc / V^reg)(f̄ - f_∞)`.
* `integral_le_integral_tilted_add_anySideDefect` ([LP1, eq:sides-expectation-comparison]):
  the unnormalized chessboard comparison and the pressure bounds give
  `μ_C(O) ≤ μ_D^t(O) + |Q| Δ' / t`, with `R` and `N` copies (no divisibility of `n`).
* `tendsto_anySideDefect` ([LP1, thm:comparison-any-side], first part): `Δ'ᵢ → 0` when
  `f_Dᵢ → f_∞`, `mᵢ / nᵢ → 1` and `mᵢ → ∞`.
* `IsIteratedLimit.integral_le_of_anySide` ([LP1, thm:comparison-any-side], second part): the
  comparison passes to comparison states, `ν(O) ≤ ν₀(O)`;
  `exists_tendsto_le_add_div_of_anySide`: the same error is the `comparison` field of
  `RandomField.IsComparisonFamily`, `εᵢ = |Q| Δ'ᵢ`.

## Consumed, not proved here

The finite-volume inputs of [LP1, prop:fold-any-side] are the transfer representation of the
partition functions by slab operators (`thm:slab-operators`, `eq:slab-fold-holder`, giving
`eq:sides-slab-norm` and so eq:sides-step) and the reflected arrays of the three folds. The
pressure `f(m/2, 2m, m) → f_∞` (`prop:slab-pressure`) is
`AbelianGauge.tendsto_cubicPressure_of_tendsto` (`Model/AbelianGauge/SlabPressure`). The uniform
ceiling
`Z_𝕋[1] ≤ e^{f̄ |𝕋|}` of the exceptional tori ([LP1, lem:uniform-ceiling]) is
`AbelianGauge.integral_photonFermionWeight_le_exp` (`Model/AbelianGauge/UniformCeiling`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §10.
-/

@[expose] public section

open Filter Topology Real

open scoped BoundedContinuousFunction

/-! ### Companion sides -/

/-- `k(n)`: the largest `k ≤ n` with `(8 k!)² ≤ n`, that is `8 k! ≤ √n` ([LP1,
lem:companions-exist]). -/
def companionOrder (n : ℕ) : ℕ := Nat.findGreatest (fun k ↦ (8 * k.factorial) ^ 2 ≤ n) n

/-- **The companion side** of `n` ([LP1, lem:companions-exist]): `8 k(n)! ⌊n / (8 k(n)!)⌋` for
`n ≥ 64`, and `8` otherwise. -/
def companionSide (n : ℕ) : ℕ :=
  if 64 ≤ n then 8 * (companionOrder n).factorial * (n / (8 * (companionOrder n).factorial))
  else 8

theorem sq_le_of_companionOrder {n : ℕ} (hn : 64 ≤ n) :
    (8 * (companionOrder n).factorial) ^ 2 ≤ n := by
  refine Nat.findGreatest_spec (P := fun k ↦ (8 * k.factorial) ^ 2 ≤ n) (m := 1) ?_ ?_
  · omega
  · simpa using hn

theorem le_companionOrder {n d : ℕ} (hd : d ≤ n) (h : (8 * d.factorial) ^ 2 ≤ n) :
    d ≤ companionOrder n :=
  Nat.le_findGreatest hd h

theorem companionSide_le {n : ℕ} (hn : 64 ≤ n) : companionSide n ≤ n := by
  simp only [companionSide, hn, ↓reduceIte]
  exact Nat.mul_div_le n _

/-- The companion side misses `n` by less than `8 k! ≤ √n`. -/
theorem lt_companionSide_add {n : ℕ} (hn : 64 ≤ n) :
    n < companionSide n + 8 * (companionOrder n).factorial := by
  simp only [companionSide, hn, ↓reduceIte]
  set q := 8 * (companionOrder n).factorial
  have hpos : 0 < q := by positivity
  have := Nat.lt_div_mul_add (a := n) hpos
  linarith [Nat.mul_comm q (n / q)]

theorem dvd_companionSide {n d : ℕ} (hd : 0 < d) (hn : 64 * d.factorial ^ 2 ≤ n) :
    d ∣ companionSide n := by
  have h64 : 64 ≤ n := le_trans (by nlinarith [Nat.one_le_iff_ne_zero.2 d.factorial_ne_zero]) hn
  have hdn : d ≤ n := by
    have := Nat.self_le_factorial d
    nlinarith [Nat.one_le_iff_ne_zero.2 d.factorial_ne_zero]
  have hk : d ≤ companionOrder n := le_companionOrder hdn (by
    rw [mul_pow]
    norm_num
    exact hn)
  simp only [companionSide, h64, ↓reduceIte]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Nat.dvd_factorial hd hk) 8) _

/-- `n < m + √n` for the companion side `m` of `n ≥ 64`. -/
theorem lt_companionSide_add_sqrt {n : ℕ} (hn : 64 ≤ n) :
    (n : ℝ) < companionSide n + √(n : ℝ) := by
  have h1 := lt_companionSide_add hn
  have h2 : ((8 * (companionOrder n).factorial : ℕ) : ℝ) ≤ √(n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast sq_le_of_companionOrder hn
  have h1' : (n : ℝ) < (companionSide n : ℝ) + ((8 * (companionOrder n).factorial : ℕ) : ℝ) := by
    exact_mod_cast h1
  linarith

/-- **The companion side is close to `n`**: `m / n → 1`. -/
theorem tendsto_companionSide_div :
    Tendsto (fun n : ℕ ↦ (companionSide n : ℝ) / n) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (√(n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 64] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have h := lt_companionSide_add_sqrt hn
    rw [le_div_iff₀ hn0]
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
    have : (1 - (√(n : ℝ))⁻¹) * n = n - √(n : ℝ) := by
      field_simp
      nlinarith [hsq]
    linarith
  · filter_upwards [eventually_ge_atTop 64] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_one hn0]
    exact_mod_cast companionSide_le hn

namespace RandomField

/-- **Companion sides exist** ([LP1, lem:companions-exist]): for sides `nᵢ → ∞` the companion
sides `mᵢ = companionSide nᵢ` satisfy `mᵢ ≤ nᵢ` eventually, `mᵢ / nᵢ → 1`, `mᵢ → ∞`, and every
positive integer divides `mᵢ` eventually. -/
theorem exists_companions {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ m : ℕ → ℕ, (∀ᶠ i in atTop, m i ≤ n i) ∧
      Tendsto (fun i ↦ (m i : ℝ) / n i) atTop (𝓝 1) ∧ Tendsto m atTop atTop ∧
      ∀ d : ℕ, 0 < d → ∀ᶠ i in atTop, d ∣ m i := by
  refine ⟨fun i ↦ companionSide (n i), ?_, tendsto_companionSide_div.comp hn, ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop 64)] with i hi
    exact companionSide_le hi
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    have hratio := tendsto_companionSide_div.comp hn
    have hnR : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have h := hratio.pos_mul_atTop one_pos hnR
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 64)] with i hi
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (by omega : n i ≠ 0)
    simp only [Function.comp_apply]
    field_simp
  · intro d hd
    filter_upwards [hn.eventually (eventually_ge_atTop (64 * d.factorial ^ 2))] with i hi
    exact dvd_companionSide hd hi

/-! ### Slab Hölder and volumes -/

/-- **The root form of the trace Hölder inequality** ([LP1, eq:sides-holder]): from
`a^N ≤ ∏ⱼ bⱼ` with `a, bⱼ ≥ 0` follows `a ≤ ∏ⱼ bⱼ^{1/N}`. With `a = |Z_𝕋[∏ⱼ Gⱼ]|`,
`bⱼ = Z_{𝕋ⱼ}[fold Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k}` and `N = 2k` the power form is
`MeasureTheory.GibbsMeasure.norm_unitary_mul_prod_ofFn_pow_le_of_cyclic`. -/
theorem le_prod_rpow_of_pow_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N) {a : ℝ}
    (ha : 0 ≤ a) {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (h : a ^ N ≤ ∏ j, b j) :
    a ≤ ∏ j, b j ^ (1 / (N : ℝ)) := by
  rw [Real.finsetProd_rpow _ _ fun j _ ↦ hb j]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc a = (a ^ N) ^ (1 / (N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hN', Real.rpow_one]
    _ ≤ (∏ j, b j) ^ (1 / (N : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg ha N) h (by positivity)

/-- **Volumes of unequal slab tori** ([LP1, eq:sides-volumes]): a torus with cross-section of
index `X` and height period `p = ∑ⱼ hⱼ` has volume `p X = ∑ⱼ (2k hⱼ X) / (2k)`, the volumes of
the straightened tori `𝕋(Ξ; 2k hⱼ)` weighted by the Hölder exponents. -/
theorem slab_volumes {ι : Type*} [Fintype ι] (h : ι → ℝ) (k X : ℝ) (hk : k ≠ 0) :
    (∑ j, h j) * X = ∑ j, 2 * k * h j * X / (2 * k) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- **Volumes in one empty-slab step** ([LP1, eq:sides-step-volumes]): for `p = (2k - 1) h +
h^exc`, `p X = (2k - 1)/(2k) · |𝕋^reg| + 1/(2k) · |𝕋^exc|` with `|𝕋^reg| = 2k h X` and
`|𝕋^exc| = 2k h^exc X`. -/
theorem one_step_volumes (k h hexc X : ℝ) (hk : k ≠ 0) :
    ((2 * k - 1) * h + hexc) * X =
      (2 * k - 1) / (2 * k) * (2 * k * h * X) + 1 / (2 * k) * (2 * k * hexc * X) := by
  field_simp

/-- **The regular and total cell counts** ([LP1, prop:fold-any-side]): with `k₁ = k₃ = m/(2h)`,
`k₂ = m/h` and `|Q| = h³/2`, `R = ∏ₐ (2kₐ - 1)` regular cells have volume
`R |Q| = (m - h)²(2m - h)/2`. -/
theorem regular_volume {m h : ℝ} (hh : h ≠ 0) :
    (2 * (m / (2 * h)) - 1) * (2 * (m / h) - 1) * (2 * (m / (2 * h)) - 1) * (h ^ 3 / 2) =
      (m - h) ^ 2 * (2 * m - h) / 2 := by
  field_simp

/-- The `N = 8 k₁ k₂ k₃` cells of `D(m/2, m, m)` have volume `N |Q| = m³`. -/
theorem card_cells_volume {m h : ℝ} (hh : h ≠ 0) :
    8 * (m / (2 * h)) * (m / h) * (m / (2 * h)) * (h ^ 3 / 2) = m ^ 3 := by
  field_simp
  ring

/-- **The weighted exceptional volume** ([LP1, eq:sides-exceptional]): if the three one-step
identities `|𝕋ₐ₋₁| = |𝕋ₐ^exc| / (2kₐ) + (2kₐ - 1)/(2kₐ) |𝕋ₐ|` hold, then with the Hölder
exponents `ϑ₁ = 1/(2k₁)`, `ϑ₂ = (2k₁ - 1)/(4k₁k₂)`, `ϑ₃ = (2k₁ - 1)(2k₂ - 1)/(8k₁k₂k₃)`,
`∑ₐ ϑₐ |𝕋ₐ^exc| = |𝕋₀| - (R / N) |𝕋₃|`. -/
theorem weighted_exceptional_volume {k₁ k₂ k₃ T₀ T₁ T₂ T₃ E₁ E₂ E₃ : ℝ} (h₁ : k₁ ≠ 0)
    (h₂ : k₂ ≠ 0) (h₃ : k₃ ≠ 0)
    (s₁ : T₀ = E₁ / (2 * k₁) + (2 * k₁ - 1) / (2 * k₁) * T₁)
    (s₂ : T₁ = E₂ / (2 * k₂) + (2 * k₂ - 1) / (2 * k₂) * T₂)
    (s₃ : T₂ = E₃ / (2 * k₃) + (2 * k₃ - 1) / (2 * k₃) * T₃) :
    1 / (2 * k₁) * E₁ + (2 * k₁ - 1) / (4 * k₁ * k₂) * E₂ +
        (2 * k₁ - 1) * (2 * k₂ - 1) / (8 * k₁ * k₂ * k₃) * E₃ =
      T₀ - (2 * k₁ - 1) * (2 * k₂ - 1) * (2 * k₃ - 1) / (8 * k₁ * k₂ * k₃) * T₃ := by
  subst s₁ s₂ s₃
  field_simp
  ring

/-- **One empty-slab step with a uniform bound on the regular folds** ([LP1, lem:one-step]):
from eq:sides-step, `a ≤ e^{1/(2k)} ∏_{j < 2k-1} bⱼ^{1/(2k)}`, and `bⱼ ≤ X` follows
`a ≤ e^{1/(2k)} X^{(2k-1)/(2k)}`. -/
theorem le_rpow_mul_rpow_of_one_step {k : ℕ} (hk : 0 < k) {a e X : ℝ}
    {b : Fin (2 * k - 1) → ℝ} (he : 0 ≤ e) (hb : ∀ j, 0 ≤ b j) (hbX : ∀ j, b j ≤ X)
    (h : a ≤ e ^ (1 / (2 * k : ℝ)) * ∏ j, b j ^ (1 / (2 * k : ℝ))) :
    a ≤ e ^ (1 / (2 * k : ℝ)) * X ^ ((2 * k - 1) / (2 * k : ℝ)) := by
  have hX : 0 ≤ X := (hb ⟨0, by omega⟩).trans (hbX _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg he _))
  calc ∏ j, b j ^ (1 / (2 * k : ℝ)) ≤ ∏ _j : Fin (2 * k - 1), X ^ (1 / (2 * k : ℝ)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hb j) _)
          fun j _ ↦ Real.rpow_le_rpow (hb j) (hbX j) (by positivity)
    _ = X ^ ((2 * k - 1) / (2 * k : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hX, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring_nf

/-- One link of the folding chain: `X ≤ e^q Y^p`, the ceiling `e ≤ e^{f E}` and `Y ≤ B` give
`X ≤ e^{f E q} B^p`. -/
theorem le_exp_mul_rpow_of_le {X e Y B q p f E : ℝ} (he : 0 ≤ e) (hY : 0 ≤ Y) (hq : 0 ≤ q)
    (hp : 0 ≤ p) (h : X ≤ e ^ q * Y ^ p) (hc : e ≤ exp (f * E)) (hB : Y ≤ B) :
    X ≤ exp (f * E * q) * B ^ p := by
  refine h.trans (mul_le_mul ?_ (Real.rpow_le_rpow hY hB hp) (Real.rpow_nonneg hY _)
    (Real.exp_pos _).le)
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow he hc hq

/-- **The three folds** ([LP1, prop:fold-any-side], proof of eq:sides-partition-comparison):
three successive one-step bounds `Xₐ₋₁ ≤ eₐ^{1/(2kₐ)} Xₐ^{(2kₐ-1)/(2kₐ)}` (`X₀ = a`) and the
uniform ceilings `eₐ ≤ e^{f̄ Eₐ}` of the exceptional tori give
`a ≤ e^{f̄ ∑ₐ ϑₐ Eₐ} X₃^{R/N}` with the exponents of `weighted_exceptional_volume`. -/
theorem le_exp_mul_rpow_of_three_steps {k₁ k₂ k₃ a X₁ X₂ X₃ e₁ e₂ e₃ E₁ E₂ E₃ f : ℝ}
    (hk₁ : 1 ≤ 2 * k₁) (hk₂ : 1 ≤ 2 * k₂) (hk₃ : 1 ≤ 2 * k₃) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂)
    (hX₃ : 0 ≤ X₃) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (h₁ : a ≤ e₁ ^ (1 / (2 * k₁)) * X₁ ^ ((2 * k₁ - 1) / (2 * k₁)))
    (h₂ : X₁ ≤ e₂ ^ (1 / (2 * k₂)) * X₂ ^ ((2 * k₂ - 1) / (2 * k₂)))
    (h₃ : X₂ ≤ e₃ ^ (1 / (2 * k₃)) * X₃ ^ ((2 * k₃ - 1) / (2 * k₃)))
    (c₁ : e₁ ≤ exp (f * E₁)) (c₂ : e₂ ≤ exp (f * E₂)) (c₃ : e₃ ≤ exp (f * E₃)) :
    a ≤ exp (f * (1 / (2 * k₁) * E₁ + (2 * k₁ - 1) / (4 * k₁ * k₂) * E₂ +
        (2 * k₁ - 1) * (2 * k₂ - 1) / (8 * k₁ * k₂ * k₃) * E₃)) *
      X₃ ^ ((2 * k₁ - 1) * (2 * k₂ - 1) * (2 * k₃ - 1) / (8 * k₁ * k₂ * k₃)) := by
  have q : ∀ {k : ℝ}, 1 ≤ 2 * k → 0 ≤ 1 / (2 * k) := fun hk ↦ by positivity
  have p : ∀ {k : ℝ}, 1 ≤ 2 * k → 0 ≤ (2 * k - 1) / (2 * k) := fun hk ↦
    div_nonneg (by linarith) (by linarith)
  have s₃ := le_exp_mul_rpow_of_le he₃ hX₃ (q hk₃) (p hk₃) h₃ c₃ le_rfl
  have s₂ := le_exp_mul_rpow_of_le he₂ hX₂ (q hk₂) (p hk₂) h₂ c₂ s₃
  have s₁ := le_exp_mul_rpow_of_le he₁ hX₁ (q hk₁) (p hk₁) h₁ c₁ s₂
  refine s₁.trans (le_of_eq ?_)
  have e0 : ∀ x, 0 ≤ exp x := fun x ↦ (Real.exp_pos x).le
  rw [Real.mul_rpow (e0 _) (Real.rpow_nonneg hX₃ _), ← Real.exp_mul, ← Real.rpow_mul hX₃,
    Real.mul_rpow (e0 _) (mul_nonneg (e0 _) (Real.rpow_nonneg hX₃ _)),
    Real.mul_rpow (e0 _) (Real.rpow_nonneg hX₃ _), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.rpow_mul hX₃, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have h₁' : k₁ ≠ 0 := by rintro rfl; linarith
  have h₂' : k₂ ≠ 0 := by rintro rfl; linarith
  have h₃' : k₃ ≠ 0 := by rintro rfl; linarith
  congr 2
  · field_simp
    ring
  · field_simp
    ring

/-! ### The comparison error -/

/-- **The comparison error for arbitrary sides** ([LP1, prop:fold-any-side]):
`Δ'(n, m, h) = f_D - f_∞ + (V^exc / V^reg)(f̄ - f_∞)` with `V^reg = (m - h)²(2m - h)/2`,
`V^exc = n³ - V^reg`; `f_D = f(m/2, 2m, m)` is the pressure of the comparison torus, `f_∞` the
infinite-volume pressure and `f̄` the uniform ceiling. -/
noncomputable def anySideDefect (fD fInf fBar n m h : ℝ) : ℝ :=
  fD - fInf + (n ^ 3 - (m - h) ^ 2 * (2 * m - h) / 2) / ((m - h) ^ 2 * (2 * m - h) / 2) *
    (fBar - fInf)

/-- **The normalizing constant of the comparison** ([LP1, eq:sides-partition-comparison] to
eq:sides-expectation-comparison): with `R/N = V^reg/m³`, `R |Q| = V^reg`, the pressure bounds
`log Z_C ≥ n³ f_∞` and `log Z_D ≤ m³ f_D`, the constant `ρ = e^{f̄ V^exc} Z_D^{R/N} / Z_C` has
`log ρ / (t R) ≤ |Q| Δ' / t`. -/
theorem log_div_le_anySideDefect {ZC ZD R N Q t fD fInf fBar n m h : ℝ} (hZC : 0 < ZC)
    (hZD : 0 < ZD) (hR : 0 < R) (ht : 0 < t) (hm : 0 < m)
    (hVreg : 0 < (m - h) ^ 2 * (2 * m - h) / 2)
    (hRN : R / N = ((m - h) ^ 2 * (2 * m - h) / 2) / m ^ 3)
    (hRQ : R * Q = (m - h) ^ 2 * (2 * m - h) / 2)
    (hC : n ^ 3 * fInf ≤ Real.log ZC) (hD : Real.log ZD ≤ m ^ 3 * fD) :
    Real.log (Real.exp (fBar * (n ^ 3 - (m - h) ^ 2 * (2 * m - h) / 2)) * ZD ^ (R / N) / ZC) /
        (t * R) ≤ Q * anySideDefect fD fInf fBar n m h / t := by
  set V := (m - h) ^ 2 * (2 * m - h) / 2 with hV
  have hlog : Real.log (Real.exp (fBar * (n ^ 3 - V)) * ZD ^ (R / N) / ZC) =
      fBar * (n ^ 3 - V) + R / N * Real.log ZD - Real.log ZC := by
    rw [Real.log_div (by positivity) hZC.ne', Real.log_mul (Real.exp_pos _).ne'
      (Real.rpow_pos_of_pos hZD _).ne', Real.log_exp, Real.log_rpow hZD]
  have hm3 : 0 < m ^ 3 := by positivity
  have hbound : fBar * (n ^ 3 - V) + R / N * Real.log ZD - Real.log ZC ≤
      V * (fD - fInf) + (n ^ 3 - V) * (fBar - fInf) := by
    have h1 : R / N * Real.log ZD ≤ V / m ^ 3 * (m ^ 3 * fD) := by
      rw [hRN]
      exact mul_le_mul_of_nonneg_left hD (div_nonneg hVreg.le hm3.le)
    have h2 : V / m ^ 3 * (m ^ 3 * fD) = V * fD := by field_simp
    nlinarith [h1, h2, hC]
  rw [hlog, div_le_iff₀ (mul_pos ht hR)]
  have hQ : Q = V / R := by rw [← hRQ]; field_simp
  calc fBar * (n ^ 3 - V) + R / N * Real.log ZD - Real.log ZC
      ≤ V * (fD - fInf) + (n ^ 3 - V) * (fBar - fInf) := hbound
    _ = Q * anySideDefect fD fInf fBar n m h / t * (t * R) := by
        rw [anySideDefect, hQ, ← hV]
        field_simp

/-- **[LP1, prop:fold-any-side] (eq:sides-expectation-comparison)**: if the cubic law `μC` is
invariant under `R = card ι` translations of `O`, the comparison law `μD` under its `N = card κ`
wall elements, with folded source invariant, and the unnormalized chessboard comparison
`Z_C ∫ e^{t Õ_reg} dμC ≤ e^{f̄ V^exc} (Z_D ∫ e^{t O^fold} dμD)^{R/N}` holds together with the
pressure bounds, then `∫ O dμC ≤ ∫ O dμ_D^t + |Q| Δ'(n, m, h) / t`. -/
theorem integral_le_integral_tilted_add_anySideDefect {Ω : Type*} [MeasurableSpace Ω]
    {μC μD : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μC]
    [MeasureTheory.IsProbabilityMeasure μD] {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] {O : Ω → ℝ} (hO : Measurable O) {c : ℝ} (hc : ∀ x, |O x| ≤ c)
    {τ : ι → Ω → Ω} {g : κ → Ω → Ω} (hτ : ∀ j, MeasureTheory.MeasurePreserving (τ j) μC μC)
    (hg : ∀ l, MeasureTheory.MeasurePreserving (g l) μD μD)
    (hfold : ∀ j x, ∑ l, O (g l (g j x)) = ∑ l, O (g l x)) {t : ℝ} (ht : 0 < t)
    {ZC ZD Q fD fInf fBar n m h : ℝ} (hZC : 0 < ZC) (hZD : 0 < ZD) (hm : 0 < m)
    (hVreg : 0 < (m - h) ^ 2 * (2 * m - h) / 2)
    (hRN : (Fintype.card ι : ℝ) / Fintype.card κ = ((m - h) ^ 2 * (2 * m - h) / 2) / m ^ 3)
    (hRQ : (Fintype.card ι : ℝ) * Q = (m - h) ^ 2 * (2 * m - h) / 2)
    (hC : n ^ 3 * fInf ≤ Real.log ZC) (hD : Real.log ZD ≤ m ^ 3 * fD)
    (hchess : ZC * ∫ x, Real.exp (t * ∑ j, O (τ j x)) ∂μC ≤
      Real.exp (fBar * (n ^ 3 - (m - h) ^ 2 * (2 * m - h) / 2)) *
        (ZD * ∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD) ^
          ((Fintype.card ι : ℝ) / Fintype.card κ)) :
    ∫ x, O x ∂μC ≤
      ∫ x, O x ∂(μD.tilted fun x ↦ t * ∑ l, O (g l x)) +
        Q * anySideDefect fD fInf fBar n m h / t := by
  set ρ := Real.exp (fBar * (n ^ 3 - (m - h) ^ 2 * (2 * m - h) / 2)) *
    ZD ^ ((Fintype.card ι : ℝ) / Fintype.card κ) / ZC
  have hρ : 0 < ρ := by positivity
  have hR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hchess' : ∫ x, Real.exp (t * ∑ j, O (τ j x)) ∂μC ≤
      ρ * (∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD) ^
        ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) := by
    have hint : 0 ≤ ∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD :=
      MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [Real.mul_rpow hZD.le hint] at hchess
    have hρJ : ρ * (∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD) ^
        ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) =
        Real.exp (fBar * (n ^ 3 - (m - h) ^ 2 * (2 * m - h) / 2)) *
          (ZD ^ ((Fintype.card ι : ℝ) / Fintype.card κ) *
            (∫ x, Real.exp (t * ∑ l, O (g l x)) ∂μD) ^
              ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))) / ZC := by
      simp only [ρ]
      ring
    rw [hρJ, le_div_iff₀' hZC]
    exact hchess
  have hcmp := RandomField.integral_le_integral_tilted_add_log_div hO hc hτ hg hfold ht hρ hchess'
  have hlog := log_div_le_anySideDefect (Q := Q) (fD := fD) (fBar := fBar) hZC hZD hR ht hm hVreg
    hRN hRQ hC hD
  linarith

/-- **The comparison error vanishes** ([LP1, thm:comparison-any-side], first part): if the
pressures `f_Dᵢ` of the comparison tori tend to `f_∞`, the companion sides satisfy `mᵢ / nᵢ → 1`
and `mᵢ → ∞`, and `h > 0` is fixed, then `Δ'(nᵢ, mᵢ, h) → 0`. -/
theorem tendsto_anySideDefect {fD : ℕ → ℝ} {fInf fBar h : ℝ} {n m : ℕ → ℝ}
    (hfD : Tendsto fD atTop (𝓝 fInf)) (hmn : Tendsto (fun i ↦ m i / n i) atTop (𝓝 1))
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun i ↦ anySideDefect (fD i) fInf fBar (n i) (m i) h) atTop (𝓝 0) := by
  -- `V^reg / n³ = (m/n)³ (1 - h/m)² (1 - h/(2m)) → 1`
  have hhm : Tendsto (fun i ↦ h / m i) atTop (𝓝 0) := hm.const_div_atTop h
  have hratio : Tendsto (fun i ↦ (m i / n i) ^ 3 * (1 - h / m i) ^ 2 * (1 - h / m i / 2))
      atTop (𝓝 1) := by
    have := ((hmn.pow 3).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hhm).pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hhm.div_const 2))
    simpa using this
  have hVn : ∀ᶠ i in atTop, ((m i - h) ^ 2 * (2 * m i - h) / 2) / n i ^ 3 =
      (m i / n i) ^ 3 * (1 - h / m i) ^ 2 * (1 - h / m i / 2) := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    by_cases hn : n i = 0
    · simp [hn]
    · field_simp
  have hV : Tendsto (fun i ↦ ((m i - h) ^ 2 * (2 * m i - h) / 2) / n i ^ 3) atTop (𝓝 1) :=
    hratio.congr' (hVn.mono fun _ hi ↦ hi.symm)
  -- `V^exc / V^reg = (V^reg / n³)⁻¹ - 1 → 0`
  have hexc : Tendsto (fun i ↦ (n i ^ 3 - (m i - h) ^ 2 * (2 * m i - h) / 2) /
      ((m i - h) ^ 2 * (2 * m i - h) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ (((m i - h) ^ 2 * (2 * m i - h) / 2) / n i ^ 3)⁻¹ - 1) atTop
        (𝓝 0) := by
      simpa using (hV.inv₀ one_ne_zero).sub_const 1
    refine h1.congr' ?_
    filter_upwards [hV.eventually (eventually_gt_nhds one_pos)] with i hi
    have hVi : (m i - h) ^ 2 * (2 * m i - h) / 2 ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hi
      exact absurd hi (by norm_num)
    have hni : n i ^ 3 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hi
      exact absurd hi (by norm_num)
    rw [inv_div, div_sub_one hVi]
  have := ((hfD.sub_const fInf).add (hexc.mul_const (fBar - fInf)))
  simpa [anySideDefect, sub_self] using this

/-- **[LP1, thm:comparison-any-side]**: if the cubic laws `μC i` on sides `nᵢ` converge to `ν`
along `L`, `ν₀` is an iterated limit of the tilted laws `μ i k` on the companion sides `mᵢ`
with strengths `t k`, and for every fixed `k` the comparison
`μC i (O) ≤ μ i k (O) + |Q| Δ'(nᵢ, mᵢ, h) / t k` holds eventually
(eq:sides-expectation-comparison), then `ν(O) ≤ ν₀(O)`, provided the comparison pressures
`f_Dᵢ` tend to `f_∞`, `mᵢ / nᵢ → 1` and `mᵢ → ∞`. -/
theorem IsIteratedLimit.integral_le_of_anySide {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {L : Filter ℕ}
    {μ : ℕ → ℕ → MeasureTheory.ProbabilityMeasure Ω} {ν₀ : MeasureTheory.ProbabilityMeasure Ω}
    (hL : IsIteratedLimit L μ ν₀) {μC : ℕ → MeasureTheory.ProbabilityMeasure Ω}
    {ν : MeasureTheory.ProbabilityMeasure Ω} (hν : Tendsto μC L (𝓝 ν)) (O : Ω →ᵇ ℝ)
    {t fD : ℕ → ℝ} {Q fInf fBar h : ℝ} {n m : ℕ → ℝ} (hfD : Tendsto fD atTop (𝓝 fInf))
    (hmn : Tendsto (fun i ↦ m i / n i) atTop (𝓝 1)) (hm : Tendsto m atTop atTop)
    (hcomp : ∀ k, ∀ᶠ i in atTop, ∫ x, O x ∂μC i ≤
      ∫ x, O x ∂μ i k + Q * anySideDefect (fD i) fInf fBar (n i) (m i) h / t k) :
    ∫ x, O x ∂ν ≤ ∫ x, O x ∂ν₀ :=
  hL.integral_le hν O
    (by simpa using (tendsto_anySideDefect (fBar := fBar) (h := h) hfD hmn hm).const_mul Q) hcomp

/-- **The comparison field of a comparison family for arbitrary sides** ([LP1,
thm:comparison-any-side]): eq:sides-expectation-comparison with the error `|Q| Δ'(nᵢ, mᵢ, h)`
is the `comparison` field of `RandomField.IsComparisonFamily`, with `εᵢ = |Q| Δ'ᵢ → 0`. -/
theorem exists_tendsto_le_add_div_of_anySide {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {t fD : ℕ → ℝ}
    {Q fInf fBar h : ℝ} {n m : ℕ → ℝ} (hfD : Tendsto fD atTop (𝓝 fInf))
    (hmn : Tendsto (fun i ↦ m i / n i) atTop (𝓝 1)) (hm : Tendsto m atTop atTop)
    (hcomp : ∀ k, ∀ᶠ i in atTop,
      a i ≤ b i k + Q * anySideDefect (fD i) fInf fBar (n i) (m i) h / t k) :
    ∃ ε t : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k, ∀ᶠ i in atTop, a i ≤ b i k + ε i / t k :=
  ⟨fun i ↦ Q * anySideDefect (fD i) fInf fBar (n i) (m i) h, t,
    by simpa using (tendsto_anySideDefect (fBar := fBar) (h := h) hfD hmn hm).const_mul Q,
    hcomp⟩

end RandomField

end
