/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac

/-!
# Invertibility of the chamber hopping blocks

For a Clifford family `γ` (`γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν}`) the spin matrix of a bond,
`γ_d = ∑ μ, d μ • γ μ` with the unit bond direction `d` (`bondDirection_dotProduct_self`), squares
to one. Hence the hopping block `w(x, x^{(i)}) = (w_i / 2)(ρ - γ_d)` (`bondHopping`) satisfies

  `w(x, x^{(i)}) (ρ + γ_d) = (w_i / 2)(ρ² - 1)`

(`bondHopping_mul_add`), and it is invertible when `w_i ≠ 0` and `ρ² ≠ 1`
(`isUnit_bondHopping`); in particular for positive weights and `0 < ρ < 1`, the fixed parameters
of [LP1, §8.2], where the matching hopping matrix has eigenvalues `(w_i / 2)(ρ ∓ 1)` and is
inverted in the field replacements [LP1, eq:diag-field-replacement] ([M] Prop 12.2).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2; [M] the earlier QED₃ manuscript, Proposition 12.2.
-/

@[expose] public section

open Matrix

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- The spin matrix of a bond squares to one for a Clifford family. -/
theorem bondSpin_mul_self {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (∑ μ, (bondDirection r i μ : ℂ) • γ μ) * (∑ μ, (bondDirection r i μ : ℂ) • γ μ) = 1 := by
  rw [sum_smul_mul_sum_smul_of_anticomm hγ]
  have h := bondDirection_dotProduct_self r i
  have h' : (∑ μ, (bondDirection r i μ : ℂ) * (bondDirection r i μ : ℂ)) = 1 := by
    simp only [dotProduct] at h
    exact_mod_cast h
  rw [h', one_smul]

/-- **The hopping block times `ρ + γ_d`** is `(w_i / 2)(ρ² - 1)`. -/
theorem bondHopping_mul_add {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ w ρ r i * ((ρ : ℂ) • 1 + ∑ μ, (bondDirection r i μ : ℂ) • γ μ) =
      ((w i / 2 * (ρ ^ 2 - 1) : ℝ) : ℂ) • 1 := by
  have key : ∀ (c ρ' : ℂ) (G : Matrix s s ℂ), G * G = 1 →
      (c • (ρ' • 1 - G)) * (ρ' • 1 + G) = (c * (ρ' ^ 2 - 1)) • 1 := by
    intro c ρ' G hG
    rw [smul_mul_assoc, sub_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one, hG,
      show (ρ' * ρ') • (1 : Matrix s s ℂ) + ρ' • G - (ρ' • G + 1) = (ρ' ^ 2 - 1) • 1 by
        rw [sub_smul, one_smul, sq]
        abel, smul_smul]
  rw [bondHopping, key _ _ _ (bondSpin_mul_self hγ r i)]
  push_cast
  ring_nf

/-- **The hopping blocks are invertible** for nonzero weights and `ρ² ≠ 1` ([LP1, §8.2]). -/
theorem isUnit_bondHopping {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) (hw : w i ≠ 0) (hρ : ρ ^ 2 ≠ 1) :
    IsUnit (bondHopping γ w ρ r i) := by
  set c : ℝ := w i / 2 * (ρ ^ 2 - 1)
  have hc : (c : ℂ) ≠ 0 := by
    have : c ≠ 0 := mul_ne_zero (div_ne_zero hw two_ne_zero) (sub_ne_zero.2 hρ)
    exact_mod_cast this
  have h := bondHopping_mul_add hγ w ρ r i
  have hinv : bondHopping γ w ρ r i *
      ((c : ℂ)⁻¹ • ((ρ : ℂ) • 1 + ∑ μ, (bondDirection r i μ : ℂ) • γ μ)) = 1 := by
    rw [mul_smul_comm, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse hinv)

end AffineSignedPerm
