/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# Amplification

The arithmetic of [M] Lemma 10.5. The folded chessboard comparison (Lemma 10.4) bounds the
`m`-th power of a perturbed expectation by a ratio of partition functions; the character expansion
of the source with the cross-frame chessboard estimate and the placement bound bounds the numerator,
the source bounds the denominator, and the pressure comparison bounds the ratio of the two tori.
Taking the `m`-th root gives the amplification bound `|μ(G)| ≤ C γ`.

## Main results

* `norm_le_mul_exp_of_pow_le`: from `‖z‖^m ≤ N / D`, `N ≤ e^B C^m Z_E`, `D ≥ e^{-B} Z_D` and
  `Z_E ≤ e^L Z_D` follows `‖z‖ ≤ C e^{(2B + L)/m}`.
* `norm_le_mul_amplification`: **[M] Lemma 10.5** in the variables of the paper:
  with `V = m |Q| k³` sites, source weight `B = t |O|₁ V / |Q|` and pressure defect `L = V Δ`, the
  bound is `C γ`, `γ = e^{2t |O|₁ k³ + |Q| k³ Δ}`.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Lemmas 10.4
  and 10.5.
-/

@[expose] public section

open Real

namespace RandomField

/-- **The `m`-th root of a folded chessboard bound.** -/
theorem norm_le_mul_exp_of_pow_le {z : ℂ} {m : ℕ} (hm : 0 < m) {N D ZD ZE B L C : ℝ}
    (hC : 0 ≤ C) (hZD : 0 < ZD) (hZE : 0 ≤ ZE) (hchess : ‖z‖ ^ m ≤ N / D)
    (hN : N ≤ exp B * C ^ m * ZE) (hD : exp (-B) * ZD ≤ D) (hL : ZE ≤ exp L * ZD) :
    ‖z‖ ≤ C * exp ((2 * B + L) / m) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hbound : ‖z‖ ^ m ≤ (C * exp ((2 * B + L) / m)) ^ m := by
    calc ‖z‖ ^ m ≤ N / D := hchess
      _ ≤ exp B * C ^ m * ZE / (exp (-B) * ZD) := by
          rw [div_le_div_iff₀ hD0 (by positivity)]
          calc N * (exp (-B) * ZD) ≤ exp B * C ^ m * ZE * (exp (-B) * ZD) :=
                mul_le_mul_of_nonneg_right hN (by positivity)
            _ ≤ exp B * C ^ m * ZE * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ exp B * C ^ m * (exp L * ZD) / (exp (-B) * ZD) := by
          gcongr
      _ = C ^ m * exp (2 * B + L) := by
          rw [show 2 * B + L = B + L - (-B) by ring, exp_sub, exp_add]
          field_simp
      _ = (C * exp ((2 * B + L) / m)) ^ m := by
          rw [mul_pow, ← exp_nat_mul]
          congr 2
          field_simp
  exact le_of_pow_le_pow_left₀ hm.ne' (by positivity) hbound

/-- **[M] Lemma 10.5 (amplification)**, arithmetic form: if the cell decomposition has `m` cells
of `|Q| k³` sites (`V = m |Q| k³`), the source weight is `B = t |O|₁ V / |Q|` and the pressure
defect is `L = V Δ`, then the folded chessboard bounds give `|μ(G)| ≤ C γ` with
`γ = e^{2t |O|₁ k³ + |Q| k³ Δ}`. -/
theorem norm_le_mul_amplification {z : ℂ} {m : ℕ} (hm : 0 < m) {N D ZD ZE C V Q k t O Δ : ℝ}
    (hQ : 0 < Q) (hV : V = m * (Q * k ^ 3)) (hC : 0 ≤ C) (hZD : 0 < ZD) (hZE : 0 ≤ ZE)
    (hchess : ‖z‖ ^ m ≤ N / D) (hN : N ≤ exp (t * O * V / Q) * C ^ m * ZE)
    (hD : exp (-(t * O * V / Q)) * ZD ≤ D) (hL : ZE ≤ exp (V * Δ) * ZD) :
    ‖z‖ ≤ C * exp (2 * t * O * k ^ 3 + Q * k ^ 3 * Δ) := by
  have h := norm_le_mul_exp_of_pow_le hm hC hZD hZE hchess hN hD hL
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h using 3
  rw [hV]
  field_simp

end RandomField
