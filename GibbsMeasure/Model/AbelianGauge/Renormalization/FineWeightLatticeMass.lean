/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling

/-!
# The fine weight in the lattice mass

* `AbelianGauge.fineWeight_eq_exp_mul_det_div`: for balanced weights the fine weight `fineWeight`
  at a reference lattice mass `m₀` and the lattice mass `m` is `e^{-ε_v |X|}` times the
  determinant of the massless chamber operator plus `m`, divided by the reference determinant
  (QED3_supplement.tex l.8300–8303).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

section FineWeight

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The fine weight in the lattice mass** (QED3_supplement.tex l.8300–8303): for balanced
weights, the fine weight at the reference lattice mass `m₀` and the lattice mass `m` is the
determinant of the massless chamber operator plus `m`, divided by the reference determinant. -/
theorem fineWeight_eq_exp_mul_det_div (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (εv q m₀ m : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) :
    fineWeight p γ w ρ εv q (ρ / 2 * ∑ i, w i + m₀) (m - m₀) B =
      (Real.exp (-(εv * Fintype.card X)) : ℂ) *
          det (∑ i, bondDifferenceC p γ w ρ (linkPhaseC q B) i + (m : ℂ) • 1) /
        det (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + m₀) 1) := by
  rw [fineWeight, show ρ / 2 * ∑ i, w i + m₀ + (m - m₀) = ρ / 2 * ∑ i, w i + m by ring,
    chamberDiracC_eq_sum_bondDifferenceC_add_mass (hw := hw)]

end FineWeight

end AbelianGauge
