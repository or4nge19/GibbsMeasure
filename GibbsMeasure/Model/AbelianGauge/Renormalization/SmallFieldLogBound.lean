/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents
public import GibbsMeasure.Mathlib.Analysis.Complex.VariableSetComponent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The small-field logarithm is at most one half

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19190–19204: on the polydisc
`|t|_∞ ≤ t_2` the logarithm `𝒢` of the terminal ratio has `|𝒢| ≤ 1/2` and `|e^𝒢| ≤ 2`. Its
singleton components are `ℓ_0(t_c) + w_c(t_c)`, with `|ℓ_0(t)| ≤ B_0 |t|²/t_x²` and
`|w_c(t)| ≤ (3/8)|t|/t_x`; each of its components with at least two cells is at most `ϖ_sep^+`.

* `AbelianGauge.norm_le_half_and_norm_cexp_le_two_of_components`: the bound at every number of
  cells `N_* ≥ 1`. At `N_* = 1` the print's displayed total `1/256 + 3/64 + 1/2` exceeds `1/2`;
  the conclusion holds there because no component has two cells.
-/

@[expose] public section

open Finset

namespace AbelianGauge

/-- **`|𝒢| ≤ 1/2` and `|e^𝒢| ≤ 2` on `|t|_∞ ≤ t_2`** (QED3.tex 31a47c5, proof of
prop:interacting-complement, l.19190–19204), a REDUCTION. PREMISES, named first, each on the
closed polydisc of radius `t_2`: `hℓ`, the order-two Schwarz step `|ℓ_0(z)| ≤ B_0 |z|²/t_x²`
(l.19191–19192); `hw`, the order-one Schwarz step `|𝒢(z e_c) - ℓ_0(z)| ≤ (3/8)|z|/t_x` of the
one-cell error `w_c` (l.19193–19194); `hmix`, eq:interacting-mixed-logarithm (l.18974–18978)
for the components of at least two cells. The forms of these premises on `|z| ≤ t_x` and on
`|t|_∞ ≤ t_x/2` restrict to the radius `t_2 ≤ t_x/(8N_*)`; the free logarithm `ℓ_0` may depend
on the cell. Then `𝒢(0) = 0`, `B_0 ≤ 1/4` (eq:interacting-one-cell-conditions, l.18191),
`t_x > 0`, `t_2 ≥ 0`, `|σ| ≤ N_*`, `N_* ≥ 1`, `0 < s < 1` and the conditions
`2ϖ_sep^+ ≤ κ̄_1^{N_*}`, `N_* κ̄_1^{1-s} ≤ 1/2`, `8N_* t_2 ≤ t_x` of
eq:interacting-jet-conditions (l.19073–19076), with `κ̄_1 ≥ 0` a parameter (the print's
`κ̄_1 = 6e_*^{1/4-9ε}` of l.19070 is one value). FILLED, the step l.19196–19203 at `N_* = 1`,
where the displayed `1/256 + 3/64 + 1/2` exceeds `1/2`: the singleton components sum to at most
`13/256`; the components of at least two cells are `2^{|σ|} - |σ| - 1` in number, none when
`|σ| ≤ 1`, and otherwise sum to at most `2^{N_*}ϖ_sep^+ ≤ (2κ̄_1)^{N_*}/2 ≤ 1/8`. -/
theorem norm_le_half_and_norm_cexp_le_two_of_components {σ : Type*} [Fintype σ]
    [DecidableEq σ] {G : (σ → ℂ) → ℂ} {ℓ₀ : σ → ℂ → ℂ} {B₀ tx t₂ ϖp κ s : ℝ} {N : ℕ}
    (hℓ : ∀ c, ∀ z : ℂ, ‖z‖ ≤ t₂ → ‖ℓ₀ c z‖ ≤ B₀ * ‖z‖ ^ 2 / tx ^ 2)
    (hw : ∀ c, ∀ z : ℂ, ‖z‖ ≤ t₂ → ‖G (Pi.single c z) - ℓ₀ c z‖ ≤ 3 / 8 * ‖z‖ / tx)
    (hmix : ∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
      ‖Function.variableSetComponent G S t‖ ≤ ϖp)
    (hG0 : G 0 = 0) (hB₀ : B₀ ≤ 1 / 4) (htx : 0 < tx) (ht₂ : 0 ≤ t₂)
    (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N) (hs0 : 0 < s) (hs1 : s < 1) (hκ : 0 ≤ κ)
    (hsep : 2 * ϖp ≤ κ ^ N) (hNκ : (N : ℝ) * κ ^ (1 - s) ≤ 1 / 2)
    (h8 : 8 * (N : ℝ) * t₂ ≤ tx) (t : σ → ℂ) (ht : ∀ c, ‖t c‖ ≤ t₂) :
    ‖G t‖ ≤ 1 / 2 ∧ ‖Complex.exp (G t)‖ ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hu0 : 0 ≤ t₂ / tx := div_nonneg ht₂ htx.le
  have hnu : 8 * (N : ℝ) * (t₂ / tx) ≤ 1 := by
    have e : 8 * (N : ℝ) * (t₂ / tx) = 8 * N * t₂ / tx := by ring
    rw [e, div_le_one htx]
    exact h8
  have hsingle : ∀ c, Function.restrictCoordinates {c} t = Pi.single c (t c) := by
    intro c
    funext i
    by_cases hi : i = c
    · subst hi
      simp
    · simp [hi]
  have hb : ∀ c ∈ (univ : Finset σ), ‖G (Function.restrictCoordinates {c} t)‖ ≤
      1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx) := by
    intro c _
    rw [hsingle]
    have h1 := hℓ c (t c) (ht c)
    have h2 := hw c (t c) (ht c)
    have hx0 : 0 ≤ ‖t c‖ / tx := div_nonneg (norm_nonneg _) htx.le
    have hx : ‖t c‖ / tx ≤ t₂ / tx := div_le_div_of_nonneg_right (ht c) htx.le
    have e1 : B₀ * ‖t c‖ ^ 2 / tx ^ 2 = B₀ * (‖t c‖ / tx) ^ 2 := by ring
    have e2 : 3 / 8 * ‖t c‖ / tx = 3 / 8 * (‖t c‖ / tx) := by ring
    rw [e1] at h1
    rw [e2] at h2
    have hsq : (‖t c‖ / tx) ^ 2 ≤ (t₂ / tx) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have hB : B₀ * (‖t c‖ / tx) ^ 2 ≤ 1 / 4 * (t₂ / tx) ^ 2 :=
      (mul_le_mul_of_nonneg_right hB₀ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 3 / 8)
    calc ‖G (Pi.single c (t c))‖ ≤ ‖ℓ₀ c (t c)‖ + ‖G (Pi.single c (t c)) - ℓ₀ c (t c)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ 1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx) := by linarith
  have key := Finset.norm_le_sum_add_sum_norm_sum_powerset_neg_one_pow_card_sdiff_zsmul
    (fun C ↦ G (Function.restrictCoordinates C t)) univ
    (by simp only [Function.restrictCoordinates_empty, hG0])
    (fun _ ↦ 1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx)) hb
  beta_reduce at key
  rw [Function.restrictCoordinates_univ] at key
  have hcells : ∑ _c : σ, (1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx)) ≤ 13 / 256 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hc : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
    have hβ0 : 0 ≤ 1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx) :=
      add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) hu0)
    calc (Fintype.card σ : ℝ) * (1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx))
        ≤ N * (1 / 4 * (t₂ / tx) ^ 2 + 3 / 8 * (t₂ / tx)) :=
          mul_le_mul_of_nonneg_right hc hβ0
      _ ≤ 13 / 256 := by
        nlinarith [mul_nonneg hu0 (sub_nonneg.2 hnu), mul_nonneg (sub_nonneg.2 hn1) hu0]
  have hrem : ∑ S ∈ (univ : Finset σ).powerset with 2 ≤ #S,
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G (Function.restrictCoordinates C t)‖ ≤
        1 / 8 := by
    by_cases hσ1 : Fintype.card σ ≤ 1
    · have h0 : ∑ S ∈ (univ : Finset σ).powerset with 2 ≤ #S,
          ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G (Function.restrictCoordinates C t)‖ =
            0 := by
        refine sum_eq_zero fun S hS ↦ ?_
        have h2 := (mem_filter.1 hS).2
        have h3 := card_le_univ S
        omega
      rw [h0]
      norm_num
    · rw [not_le] at hσ1
      have hN2 : 2 ≤ N := by omega
      have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hϖ0 : 0 ≤ ϖp := (norm_nonneg _).trans
        (hmix univ (by rw [card_univ]; omega) 0 fun b ↦ by simpa using ht₂)
      have hκ1 : κ < 1 := by
        by_contra h
        have h1 := Real.one_le_rpow (not_lt.1 h) (by linarith : (0 : ℝ) ≤ 1 - s)
        have h2 := mul_le_mul hn1 h1 zero_le_one (by linarith)
        linarith
      have hκs : κ ≤ κ ^ (1 - s) := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge' hκ hκ1.le
          (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : 1 - s ≤ 1)
        rwa [Real.rpow_one] at h1
      have h2κ : 2 * κ * N ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hκs (by positivity : (0 : ℝ) ≤ N)
        linarith
      have hκ4 : 4 * κ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hn2 hκ
        linarith
      have hcard : ((((univ : Finset σ).powerset.filter fun S ↦ 2 ≤ #S).card : ℕ) : ℝ) ≤
          2 ^ N := by
        have h1 : ((univ : Finset σ).powerset.filter fun S ↦ 2 ≤ #S).card ≤ 2 ^ N :=
          (card_filter_le _ _).trans (by
            rw [card_powerset, card_univ]
            exact Nat.pow_le_pow_right (by norm_num) hN)
        exact_mod_cast h1
      calc ∑ S ∈ (univ : Finset σ).powerset with 2 ≤ #S,
            ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G (Function.restrictCoordinates C t)‖
          ≤ ∑ S ∈ (univ : Finset σ).powerset with 2 ≤ #S, ϖp :=
            sum_le_sum fun S hS ↦ hmix S (mem_filter.1 hS).2 t ht
        _ = (((univ : Finset σ).powerset.filter fun S ↦ 2 ≤ #S).card : ℝ) * ϖp := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ N * (κ ^ N / 2) := mul_le_mul hcard (by linarith) hϖ0 (by positivity)
        _ = (2 * κ) ^ N / 2 := by rw [mul_pow]; ring
        _ ≤ (2 * κ) ^ 2 / 2 := by
            gcongr ?_ / 2
            exact pow_le_pow_of_le_one (by positivity) (by linarith) hN2
        _ ≤ 1 / 8 := by nlinarith [mul_le_mul hκ4 hκ4 (by positivity) zero_le_one]
  have hG : ‖G t‖ ≤ 1 / 2 := by
    have h1 := key.trans (add_le_add hcells hrem)
    linarith
  refine ⟨hG, ?_⟩
  rw [Complex.norm_exp]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h2 := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc Real.exp (G t).re ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hG)
    _ ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]

end AbelianGauge
