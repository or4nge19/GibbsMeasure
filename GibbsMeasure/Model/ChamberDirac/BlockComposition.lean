/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.CoarseComposition

/-!
# Two block steps compose to one

The block maps of `Model/ChamberDirac/BlockOperator` (`terminalFineMaps R Q Q' b = R + b Q'Q`, the
field `terminalFieldMaps = b F⁻¹ Q'` and the coarse operator `terminalCoarseMaps = b - b Q H`) at
complex connections, for a first step `(Q₁, Q₁', a)` followed by a second step `(Q₂, Q₂', b)` with
`Q₂ Q₂' = 1`, compose to the single step `(Q₂ Q₁, Q₁' Q₂', ā)`, `ā = a b / (a + b)`
([NL1, §3.2], `Matrix.coarse_coarse_eq`, `Matrix.field_mul_field_eq`):

* `isUnit_det_terminalFineMaps_comp`: the composed fine operator `F⁺` is invertible when the two
  propagators exist;
* `terminalCoarseMaps_terminalCoarseMaps` ([NL1, eq:rg-step-compressed-identities]): the coarse
  operator of the second step is that of the composed step, `D⁰_{k+1} = b̄ - b̄² Q⁺ Σ⁺ Q⁺♯`;
* `terminalFieldMaps_mul_terminalFieldMaps` ([NL1, eq:rg-step-compressed-identities] and
  eq:rg-step-induced-fields): the field map of the first step applied to the mean field of the
  second is the composed field map, `H_k (b_L Γ_k 𝒜♯) = b̄ Σ⁺ Q⁺♯`;
* `blockPenalty_comp`: the penalties of the chamber flow, `b_k = (1 - L⁻¹)/(1 - L^{-k})`,
  `b_L = L⁻¹`, compose to `b_k b_L / (b_k + b_L) = b_{k+1} / L`.

No invertibility of the fine operator `R` is used.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.2.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ChamberDirac

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ν]

omit [DecidableEq ν] in
theorem terminalFineMaps_terminalCoarseMaps (R : Matrix ι ι ℂ) (Q₁ : Matrix κ ι ℂ)
    (Q₁' : Matrix ι κ ℂ) (Q₂ : Matrix ν κ ℂ) (Q₂' : Matrix κ ν ℂ) (a b : ℝ) :
    terminalFineMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b =
      (a : ℂ) • 1 - (a : ℂ) ^ 2 • (Q₁ * (R + (a : ℂ) • (Q₁' * Q₁))⁻¹ * Q₁') +
        (b : ℂ) • (Q₂' * Q₂) := by
  rw [terminalFineMaps, terminalCoarseMaps_eq, terminalFineMaps]

/-- **The composed fine operator is invertible** whenever the two propagators exist. -/
theorem isUnit_det_terminalFineMaps_comp {R : Matrix ι ι ℂ} {Q₁ : Matrix κ ι ℂ}
    {Q₁' : Matrix ι κ ℂ} {Q₂ : Matrix ν κ ℂ} {Q₂' : Matrix κ ν ℂ} {a b : ℝ} (ha : a ≠ 0)
    (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1) (hF : IsUnit (terminalFineMaps R Q₁ Q₁' a).det)
    (hK : IsUnit (terminalFineMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b).det) :
    IsUnit (terminalFineMaps R (Q₂ * Q₁) (Q₁' * Q₂') (a * b / (a + b))).det := by
  rw [terminalFineMaps_terminalCoarseMaps] at hK
  have h := Matrix.isUnit_det_coarseComposition (Complex.ofReal_ne_zero.2 ha)
    (by exact_mod_cast hab) hQ hF hK
  rw [terminalFineMaps]
  push_cast
  exact h

/-- **Two coarse steps compose** ([NL1, eq:rg-step-compressed-identities]). -/
theorem terminalCoarseMaps_terminalCoarseMaps {R : Matrix ι ι ℂ} {Q₁ : Matrix κ ι ℂ}
    {Q₁' : Matrix ι κ ℂ} {Q₂ : Matrix ν κ ℂ} {Q₂' : Matrix κ ν ℂ} {a b : ℝ} (ha : a ≠ 0)
    (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1) (hF : IsUnit (terminalFineMaps R Q₁ Q₁' a).det)
    (hK : IsUnit (terminalFineMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b).det) :
    terminalCoarseMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b =
      terminalCoarseMaps R (Q₂ * Q₁) (Q₁' * Q₂') (a * b / (a + b)) := by
  rw [terminalFineMaps_terminalCoarseMaps] at hK
  rw [terminalCoarseMaps_eq, terminalFineMaps_terminalCoarseMaps, terminalCoarseMaps_eq,
    terminalFineMaps]
  have h := Matrix.coarse_coarse_eq (Complex.ofReal_ne_zero.2 ha) (by exact_mod_cast hab) hQ hF hK
  push_cast
  exact h

/-- **The field maps compose** ([NL1, eq:rg-step-compressed-identities],
eq:rg-step-induced-fields): `H_k(B) (b_L Γ_k 𝒜♯) = b̄ Σ⁺ Q⁺♯`. -/
theorem terminalFieldMaps_mul_terminalFieldMaps {R : Matrix ι ι ℂ} {Q₁ : Matrix κ ι ℂ}
    {Q₁' : Matrix ι κ ℂ} {Q₂ : Matrix ν κ ℂ} {Q₂' : Matrix κ ν ℂ} {a b : ℝ} (ha : a ≠ 0)
    (hab : a + b ≠ 0) (hQ : Q₂ * Q₂' = 1) (hF : IsUnit (terminalFineMaps R Q₁ Q₁' a).det)
    (hK : IsUnit (terminalFineMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b).det) :
    terminalFieldMaps R Q₁ Q₁' a * terminalFieldMaps (terminalCoarseMaps R Q₁ Q₁' a) Q₂ Q₂' b =
      terminalFieldMaps R (Q₂ * Q₁) (Q₁' * Q₂') (a * b / (a + b)) := by
  rw [terminalFineMaps_terminalCoarseMaps] at hK
  simp only [terminalFieldMaps, terminalPropagatorMaps]
  rw [terminalFineMaps_terminalCoarseMaps, terminalFineMaps, terminalFineMaps]
  have h := Matrix.field_mul_field_eq (Complex.ofReal_ne_zero.2 ha) (by exact_mod_cast hab) hQ hF
    hK
  push_cast
  exact h

/-- **The penalties of the chamber flow compose**: for `L > 1` and `b_k = (1 - L⁻¹)/(1 - L^{-k})`,
`b_L = L⁻¹`, `b_k b_L / (b_k + b_L) = b_{k+1} / L`. -/
theorem blockPenalty_comp {L : ℝ} (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) :
    (1 - L⁻¹) / (1 - (L ^ k)⁻¹) * L⁻¹ / ((1 - L⁻¹) / (1 - (L ^ k)⁻¹) + L⁻¹) =
      (1 - L⁻¹) / (1 - (L ^ (k + 1))⁻¹) / L := by
  have hx : 1 < L ^ k := one_lt_pow₀ hL (by omega)
  rw [pow_succ']
  generalize L ^ k = x at hx ⊢
  have hL0 : L ≠ 0 := by positivity
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x - 1 ≠ 0 := by linarith
  have hLx : L * x - 1 ≠ 0 := by nlinarith
  have e1 : 1 - x⁻¹ = (x - 1) / x := by field_simp
  have e2 : 1 - L⁻¹ = (L - 1) / L := by field_simp
  have e3 : 1 - (L * x)⁻¹ = (L * x - 1) / (L * x) := by field_simp
  have e4 : (L - 1) / L / ((x - 1) / x) + L⁻¹ = (L * x - 1) / (L * (x - 1)) := by
    field_simp; ring
  rw [e1, e2, e3, e4]
  field_simp

end ChamberDirac
