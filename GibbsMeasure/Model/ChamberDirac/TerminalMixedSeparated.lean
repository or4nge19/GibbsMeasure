/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion

/-!
# The mixed derivative of the blocked field for separated directions

QED3.tex 31a47c5, proof of prop:interacting-local-insertions (l.17543-17551, l.17576-17581): for
separated directions the mixed derivatives of the fine operator and of the reverse average vanish,
and differentiating `∂_B H = -S F_B H + b S ∂_B Q'` once more leaves four terms,
`S F_B S F_{B'} H + S F_{B'} S F_B H - b S F_B S ∂_{B'} Q' - b S F_{B'} S ∂_B Q'`.

* `ChamberDirac.hasDerivAt_terminalFieldMapsDeriv_of_separated`: the four terms as the derivative
  of `∂_B H` along a curve, at a point where the first-direction fine-operator derivative and the
  first-direction reverse-average derivative have the derivative `0`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **The mixed derivative of the blocked field for separated directions** (QED3.tex 31a47c5,
proof of prop:interacting-local-insertions, l.17576-17581, under the separation of l.17543-17551).
Along a curve `w ↦ (R(w), Q(w), Q'(w))` with the derivatives `(R₂, Q₂, Q'₂)` at `z`, where the fine
operator `R + b Q' Q` is invertible, let `w ↦ (R₁(w), Q₁(w), Q'₁(w))` be first-direction
derivatives such that the fine-operator derivative `F_B(w) = R₁ + b (Q'₁ Q + Q' Q₁)` and `Q'₁(w)`
have the derivative `0` at `z`. Then `∂_B H(w) = -S F_B H + b S Q'₁` has at `z` the derivative
`S F_B S F_{B'} H + S F_{B'} S F_B H - b S F_B S Q'₂ - b S F_{B'} S Q'₁(z)`, with `S`, `F_B`, `H`
at `z` and `F_{B'} = R₂ + b (Q'₂ Q + Q' Q₂)`. -/
theorem hasDerivAt_terminalFieldMapsDeriv_of_separated {R R₁ : ℂ → Matrix ι ι ℂ}
    {Q Q₁ : ℂ → Matrix κ ι ℂ} {Q' Q'₁ : ℂ → Matrix ι κ ℂ} {R₂ : Matrix ι ι ℂ}
    {Q₂ : Matrix κ ι ℂ} {Q'₂ : Matrix ι κ ℂ} {z : ℂ} {b : ℝ} (hR : HasDerivAt R R₂ z)
    (hQ : HasDerivAt Q Q₂ z) (hQ' : HasDerivAt Q' Q'₂ z)
    (hF₁ : HasDerivAt (fun w ↦ terminalFineMapsDeriv b (Q w) (Q' w) (R₁ w) (Q₁ w) (Q'₁ w)) 0 z)
    (hQ'₁ : HasDerivAt Q'₁ 0 z) (hF : IsUnit (terminalFineMaps (R z) (Q z) (Q' z) b).det) :
    HasDerivAt (fun w ↦ terminalFieldMapsDeriv b (R w) (Q w) (Q' w) (R₁ w) (Q₁ w) (Q'₁ w))
      (terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) (R₁ z) (Q₁ z) (Q'₁ z) *
          terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) R₂ Q₂ Q'₂ *
          terminalFieldMaps (R z) (Q z) (Q' z) b +
        terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) R₂ Q₂ Q'₂ *
          terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) (R₁ z) (Q₁ z) (Q'₁ z) *
          terminalFieldMaps (R z) (Q z) (Q' z) b -
        (b : ℂ) • (terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) (R₁ z) (Q₁ z) (Q'₁ z) *
          terminalPropagatorMaps (R z) (Q z) (Q' z) b * Q'₂) -
        (b : ℂ) • (terminalPropagatorMaps (R z) (Q z) (Q' z) b *
          terminalFineMapsDeriv b (Q z) (Q' z) R₂ Q₂ Q'₂ *
          terminalPropagatorMaps (R z) (Q z) (Q' z) b * Q'₁ z)) z := by
  have hS := hasDerivAt_terminalPropagatorMaps (b := b) hR hQ hQ' hF
  have hH := hasDerivAt_terminalFieldMaps (b := b) hR hQ hQ' hF
  open scoped Matrix.Norms.Elementwise in
  refine ((((hS.matrix_mul hF₁).matrix_mul hH).neg).add
    ((hS.matrix_mul hQ'₁).const_smul (b : ℂ))).congr_deriv ?_
  simp only [terminalFieldMapsDeriv, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, neg_add, neg_neg, smul_neg, sub_eq_add_neg]
  abel

end ChamberDirac
