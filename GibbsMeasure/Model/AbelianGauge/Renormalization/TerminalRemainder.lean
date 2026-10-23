/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Normalized terminal remainders

The terminal density identity of [TP1, Proposition 5.1] (`TPM1.tex`, lines 1699--1839) is a
normalization around its nonzero Gaussian prefactor.  This file gives that normalization for an
arbitrary normed field: `terminalRemainder Y a = Y / a - 1`, so
`Y = a * (1 + terminalRemainder Y a)`.  A relative error estimate for `Y - a` becomes the same
bound on the normalized remainder.
-/

@[expose] public section

namespace AbelianGauge

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The terminal remainder after dividing by the nonzero reference prefactor. -/
def terminalRemainder (Y a : 𝕜) : 𝕜 :=
  Y / a - 1

/-- The exact terminal density identity `Y = a (1 + r)`. -/
theorem eq_mul_one_add_terminalRemainder (Y : 𝕜) {a : 𝕜} (ha : a ≠ 0) :
    Y = a * (1 + terminalRemainder Y a) := by
  rw [terminalRemainder]
  field_simp
  ring

/-- A relative estimate `‖Y-a‖ ≤ ε‖a‖` yields `‖r‖ ≤ ε`. -/
theorem norm_terminalRemainder_le (Y : 𝕜) {a : 𝕜} (ha : a ≠ 0) {ε : ℝ}
    (h : ‖Y - a‖ ≤ ε * ‖a‖) : ‖terminalRemainder Y a‖ ≤ ε := by
  rw [terminalRemainder, div_sub_one ha, norm_div, div_le_iff₀ (norm_pos_iff.2 ha)]
  exact h

end AbelianGauge
