/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Common pressure and two-volume cancellation

This file owns the arithmetic core of a reduction of [TP1, Theorem A] (`TPM1.tex`, lines 289--322
and 1954--1997) to TP1 Propositions 4.1, 5.1 and 5.2, which enter as free real hypotheses; their
instances at the carrier's `FreePressureError` / `TerminalDensityRemainder` are owed: AUDIT-2 (TP1
Thm A).  A terminal-vacuum bound removes the terminal correction from a one-volume pressure
estimate.  When two volumes use the same pressure, their bulk terms cancel exactly, giving the
two-torus estimate for `L³ log z_n - log z_{Ln}`.
-/

@[expose] public section

namespace AbelianGauge

/-- **Substitution of the free pressure estimate into the terminal small-field estimate.**
The interacting-to-free error `2q` from [TP1, Proposition 5.2] and the free determinant error
`ε₅` from [TP1, Proposition 4.1] give the pressure estimate before removal of the terminal
vacuum term (`TPM1.tex`, lines 1889--1944). -/
theorem terminalPressureWithVacuum_of_free {logz logzfree p₀ εin n terminal ε₅ q : ℝ}
    (hinteraction : |logz - logzfree - εin * n ^ 3 + terminal| ≤ 2 * q)
    (hfree : |logzfree - p₀ * n ^ 3| ≤ ε₅) :
    |logz - (p₀ + εin) * n ^ 3 + terminal| ≤ ε₅ + 2 * q := by
  have hid : logz - (p₀ + εin) * n ^ 3 + terminal =
      (logz - logzfree - εin * n ^ 3 + terminal) + (logzfree - p₀ * n ^ 3) := by
    ring
  rw [hid]
  calc
    |logz - logzfree - εin * n ^ 3 + terminal + (logzfree - p₀ * n ^ 3)| ≤
        |logz - logzfree - εin * n ^ 3 + terminal| + |logzfree - p₀ * n ^ 3| :=
      abs_add_le _ _
    _ ≤ 2 * q + ε₅ := add_le_add hinteraction hfree
    _ = ε₅ + 2 * q := add_comm _ _

/-- Remove a bounded terminal-vacuum correction from a pressure estimate. -/
theorem commonPressure_bound {logz p n terminal error δ : ℝ}
    (h : |logz - p * n ^ 3 + terminal| ≤ error) (hterminal : |terminal| ≤ δ) :
    |logz - p * n ^ 3| ≤ error + δ := by
  calc
    |logz - p * n ^ 3| = |(logz - p * n ^ 3 + terminal) - terminal| := by ring_nf
    _ ≤ |logz - p * n ^ 3 + terminal| + |terminal| := abs_sub _ _
    _ ≤ error + δ := add_le_add h hterminal

/-- **Reduction of the TP1 terminal pressure estimate, with its manuscript constant** (owed
instance: AUDIT-2 TP1 Thm A).  An error
`ε₅ + 2q` before removal of the terminal vacuum term, together with a terminal bound `q`, gives
the final error `ε₅ + 3q` ([TP1, equation `eq:term-partition-pressure-bound`], lines 1878--1887).
-/
theorem terminalPressure_bound {logz p n terminal ε₅ q : ℝ}
    (h : |logz - p * n ^ 3 + terminal| ≤ ε₅ + 2 * q) (hterminal : |terminal| ≤ q) :
    |logz - p * n ^ 3| ≤ ε₅ + 3 * q := by
  calc
    |logz - p * n ^ 3| ≤ (ε₅ + 2 * q) + q := commonPressure_bound h hterminal
    _ = ε₅ + 3 * q := by ring

/-- The complete T09/T10 substitution followed by removal of the terminal vacuum correction.
The three independent errors are the free pressure error `ε₅`, the terminal integration error
`2q`, and the terminal vacuum error `q`. -/
theorem terminalPressure_of_free {logz logzfree p₀ εin n terminal ε₅ q : ℝ}
    (hinteraction : |logz - logzfree - εin * n ^ 3 + terminal| ≤ 2 * q)
    (hfree : |logzfree - p₀ * n ^ 3| ≤ ε₅) (hterminal : |terminal| ≤ q) :
    |logz - (p₀ + εin) * n ^ 3| ≤ ε₅ + 3 * q := by
  exact terminalPressure_bound
    (terminalPressureWithVacuum_of_free hinteraction hfree) hterminal

/-- **Exact cancellation of the common bulk pressure.**  If `x` approximates `p n³` and `y`
approximates `p (Ln)³`, then `L³x-y` has only the two boundary errors. -/
theorem twoTorus_commonPressure_bound {L n p x y error₁ error₂ : ℝ} (hL : 0 ≤ L)
    (hx : |x - p * n ^ 3| ≤ error₁) (hy : |y - p * (L * n) ^ 3| ≤ error₂) :
    |L ^ 3 * x - y| ≤ L ^ 3 * error₁ + error₂ := by
  have hid : L ^ 3 * x - y =
      L ^ 3 * (x - p * n ^ 3) - (y - p * (L * n) ^ 3) := by
    ring
  rw [hid]
  calc
    |L ^ 3 * (x - p * n ^ 3) - (y - p * (L * n) ^ 3)| ≤
        |L ^ 3 * (x - p * n ^ 3)| + |y - p * (L * n) ^ 3| := abs_sub _ _
    _ = L ^ 3 * |x - p * n ^ 3| + |y - p * (L * n) ^ 3| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hL 3)]
    _ ≤ L ^ 3 * error₁ + error₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hx (pow_nonneg hL 3)) hy

/-- Uniform form of the two-torus comparison: if both pressure errors are at most `error`, then
the comparison is at most `(L³+1) error`. -/
theorem twoTorus_commonPressure_bound_uniform {L n p x y error₁ error₂ error : ℝ}
    (hL : 0 ≤ L) (hx : |x - p * n ^ 3| ≤ error₁)
    (hy : |y - p * (L * n) ^ 3| ≤ error₂) (he₁ : error₁ ≤ error)
    (he₂ : error₂ ≤ error) : |L ^ 3 * x - y| ≤ (L ^ 3 + 1) * error := by
  calc
    |L ^ 3 * x - y| ≤ L ^ 3 * error₁ + error₂ :=
      twoTorus_commonPressure_bound hL hx hy
    _ ≤ L ^ 3 * error + error :=
      add_le_add (mul_le_mul_of_nonneg_left he₁ (pow_nonneg hL 3)) he₂
    _ = (L ^ 3 + 1) * error := by ring

/-- **Reduction of the TP1 two-torus constant** (owed instance: AUDIT-2 TP1 Thm A).  If each
volume has pressure error at most `ε₅ + 3q` and
`3q ≤ 1`, their common bulk pressure cancels with error
`(L³ + 1)(ε₅ + 1)` ([TP1, Theorem A], lines 1954--1997). -/
theorem twoTorus_terminalPressure_bound {L n p x y ε₅ q : ℝ} (hL : 0 ≤ L)
    (hx : |x - p * n ^ 3| ≤ ε₅ + 3 * q)
    (hy : |y - p * (L * n) ^ 3| ≤ ε₅ + 3 * q) (hq : 3 * q ≤ 1) :
    |L ^ 3 * x - y| ≤ (L ^ 3 + 1) * (ε₅ + 1) := by
  exact twoTorus_commonPressure_bound_uniform hL hx hy (by linarith) (by linarith)

end AbelianGauge
