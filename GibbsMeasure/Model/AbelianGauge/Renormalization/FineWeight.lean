/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityGauge

/-!
# The fine weight of the terminal density

For a complex unit connection `B` on the links of the fine torus `X`, the **fine weight** of
[TP1, eq:term-fine-weight] is

  `w_N(B) = e^{-ε^v |X|} det(𝒟[qB] + m) / det 𝒟[0]`,

`𝒟[qB]` the chamber Dirac matrix (`AffineSignedPerm.chamberDiracC`) at the link phases
`e^{iqB}` (`AffineSignedPerm.linkPhaseC`) with the diagonal `M` of the free operator, and `m` the
added mass (`m_in` of [TP1], with `M = m̄η` the free diagonal). The bond argument of the chamber
operator is the phase `qB` of the unabsorbed unit connection.

* `det_chamberDiracC_mul_gaugeLinkField`: the determinant of the complex chamber Dirac matrix is
  invariant under a real gauge transformation, the matrix being conjugated by the site diagonal
  (`AffineSignedPerm.chamberDiracC_mul_gaugeLinkField`).
* `fineWeight_add_gradient` (**the gauge invariance of `w_N`**, [TP1, §3.2]: "This fine weight is
  entire in `B` and is invariant under real gauge shifts"): `w_N(B + ∇λ) = w_N(B)` for a real
  potential `λ`.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.2,
  eq:term-fine-weight.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCell LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The fine weight** `w_N(B) = e^{-ε^v |X|} det(𝒟[qB] + m) / det 𝒟[0]`
([TP1, eq:term-fine-weight]). -/
def fineWeight (εv q M m : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ) : ℂ :=
  (Real.exp (-(εv * Fintype.card X)) : ℂ) *
    det (chamberDiracC p γ w ρ (M + m) (linkPhaseC q B)) / det (chamberDiracC p γ w ρ M 1)

/-- **The chamber Dirac determinant is gauge invariant**: a real gauge transformation conjugates
the complex chamber Dirac matrix by the site diagonal. -/
theorem det_chamberDiracC_mul_gaugeLinkField (M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (h : X → Circle) :
    det (chamberDiracC p γ w ρ M (z * fun b ↦ (gaugeLinkField p h b : ℂ))) =
      det (chamberDiracC p γ w ρ M z) := by
  rw [chamberDiracC_mul_gaugeLinkField γ w ρ p M h z, det_mul, det_mul, mul_comm,
    ← mul_assoc, ← det_mul, gaugeDiag_mul_conjTranspose, det_one, one_mul]

/-- **The fine weight is invariant under real gauge shifts** ([TP1, §3.2]):
`w_N(B + ∇λ) = w_N(B)` for a real potential `λ`. -/
theorem fineWeight_add_gradient (εv q M m : ℝ) (B : LatticeLink X (Fin (n + 1)) → ℂ)
    (χ : X → ℝ) :
    fineWeight p γ w ρ εv q M m
        (B + fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) χ l : ℂ)) =
      fineWeight p γ w ρ εv q M m B := by
  have h : (B + fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) χ l : ℂ)) =
      B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) (-χ) l : ℂ) := by
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, map_neg, Pi.neg_apply, Complex.ofReal_neg,
      sub_neg_eq_add]
  rw [fineWeight, fineWeight, h, linkPhaseC_sub_gradient, det_chamberDiracC_mul_gaugeLinkField]

end AbelianGauge
