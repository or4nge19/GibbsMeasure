/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Translated Wick polynomials and fourth-cumulant transfer

This file owns the algebraic part of VTM1 Proposition 5.1
(`prop:transfer-Wick`, lines 970--1087). It defines the second and fourth Hermite polynomials and
their charge-rescaled translates, proves the exact Hermite identity for a centered fourth
cumulant, and propagates one-cell Wick bounds to the stated fourth-cumulant error.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- The second Hermite polynomial `H₂(x; v) = x² - v`. -/
def hermiteTwo (x v : ℝ) : ℝ := x ^ 2 - v

/-- The fourth Hermite polynomial `H₄(x; v) = x⁴ - 6vx² + 3v²`. -/
def hermiteFour (x v : ℝ) : ℝ := x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2

/-- The charge-rescaled translated second Wick polynomial. -/
def translatedWickTwo (e x v c : ℝ) : ℝ := e⁻¹ ^ 2 * hermiteTwo x v - c

/-- The charge-rescaled translated fourth Wick polynomial. -/
def translatedWickFour (e x v c : ℝ) : ℝ := e⁻¹ ^ 4 * hermiteFour x v - c

/-- The expectation of `H₂(X; v)` in terms of the second moment of `X`. -/
def hermiteTwoMoment (secondMoment v : ℝ) : ℝ := secondMoment - v

/-- The expectation of `H₄(X; v)` in terms of the second and fourth moments of `X`. -/
def hermiteFourMoment (secondMoment fourthMoment v : ℝ) : ℝ :=
  fourthMoment - 6 * v * secondMoment + 3 * v ^ 2

/-- The fourth cumulant of a centered scalar variable from its second and fourth moments. -/
def centeredFourthCumulant (secondMoment fourthMoment : ℝ) : ℝ :=
  fourthMoment - 3 * secondMoment ^ 2

/-- **Hermite representation of the centered fourth cumulant** (VTM1 lines 1080--1083):
`e⁻⁴ κ₄ = e⁻⁴ E H₄ - 3 (e⁻² E H₂)²`. -/
theorem invPow_centeredFourthCumulant_eq (e secondMoment fourthMoment v : ℝ) :
    e⁻¹ ^ 4 * centeredFourthCumulant secondMoment fourthMoment =
      e⁻¹ ^ 4 * hermiteFourMoment secondMoment fourthMoment v -
        3 * (e⁻¹ ^ 2 * hermiteTwoMoment secondMoment v) ^ 2 := by
  rw [centeredFourthCumulant, hermiteFourMoment, hermiteTwoMoment]
  ring

/-- **Fourth-cumulant error from the one-cell Wick errors** (VTM1
`eq:transfer-fourth-cumulant`, lines 993--995). -/
theorem abs_invPow_centeredFourthCumulant_sub_le
    {e secondMoment fourthMoment v c2 c4 u2 u4 : ℝ}
    (h2 : |e⁻¹ ^ 2 * hermiteTwoMoment secondMoment v - c2| ≤ u2)
    (h4 : |e⁻¹ ^ 4 * hermiteFourMoment secondMoment fourthMoment v - c4| ≤ u4) :
    |e⁻¹ ^ 4 * centeredFourthCumulant secondMoment fourthMoment -
        (c4 - 3 * c2 ^ 2)| ≤ u4 + 3 * u2 * (2 * |c2| + u2) := by
  let y := e⁻¹ ^ 2 * hermiteTwoMoment secondMoment v
  let a := e⁻¹ ^ 4 * hermiteFourMoment secondMoment fourthMoment v
  have hy : |y - c2| ≤ u2 := h2
  have ha : |a - c4| ≤ u4 := h4
  have hu2 : 0 ≤ u2 := (abs_nonneg (y - c2)).trans hy
  have hsum : |y + c2| ≤ 2 * |c2| + u2 := by
    calc
      |y + c2| = |(y - c2) + 2 * c2| := by ring_nf
      _ ≤ |y - c2| + |2 * c2| := abs_add_le _ _
      _ ≤ u2 + 2 * |c2| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      _ = 2 * |c2| + u2 := add_comm _ _
  have hsquares : |y ^ 2 - c2 ^ 2| ≤ u2 * (2 * |c2| + u2) := by
    rw [sq_sub_sq, abs_mul]
    calc
      |y + c2| * |y - c2| = |y - c2| * |y + c2| := mul_comm _ _
      _ ≤ u2 * (2 * |c2| + u2) := mul_le_mul hy hsum (abs_nonneg _) hu2
  rw [invPow_centeredFourthCumulant_eq, show
    e⁻¹ ^ 4 * hermiteFourMoment secondMoment fourthMoment v = a by rfl,
    show e⁻¹ ^ 2 * hermiteTwoMoment secondMoment v = y by rfl]
  calc
    |a - 3 * y ^ 2 - (c4 - 3 * c2 ^ 2)| =
        |(a - c4) - 3 * (y ^ 2 - c2 ^ 2)| := by ring_nf
    _ ≤ |a - c4| + |3 * (y ^ 2 - c2 ^ 2)| := abs_sub _ _
    _ = |a - c4| + 3 * |y ^ 2 - c2 ^ 2| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ u4 + 3 * (u2 * (2 * |c2| + u2)) :=
      add_le_add ha (mul_le_mul_of_nonneg_left hsquares (by norm_num))
    _ = u4 + 3 * u2 * (2 * |c2| + u2) := by ring

end AbelianGauge
