/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBlockTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace

/-!
# The vacuum normalisation at the stop is real

QED3.tex 31a47c5 l.14734 (`R_θ^tw = det D_k(c_θ) / det D_k(0)`) and l.14754–14756 ("For real
fields the two coarse spin blocks are adjoints [...] so their determinant is positive"): at real
twists both twisted coarse determinants are positive reals, so their ratio is the real number of
the ratio of their real parts. With a real normaliser, a real vacuum and a real external total,
the vacuum normalisation of the stop remainder (the premise `VAC` of
`exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits`) is the complex number of an
explicit real.

* `AffineSignedPerm.twistCoarseRatio_vacuumNormalisation_eq_ofReal`.

## References

* QED3.tex 31a47c5: l.14734, l.14754–14756, l.14961–14971.
-/

@[expose] public section

open Matrix Finset ChamberDirac

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge AbelianGauge.Extraction

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- HYPOTHESES NAMED FIRST: `0 < μ ≤ 1` for the mass `μ` of the coarse operators (the premises
`0 < μk`, `μk ≤ 1` of `exists_forall_density_eq_mul_one_add_of_tunedFlowStop_printedUnits`; along
the trajectory `μ` is the reference mass of the stop level, `depthMass` at depth `K - k_*`, positive
by `depthMass_pos` and at most `1` by `depthMass_le_one`), `L > 1`, `k ≥ 1` and the cast `p` of the
standard unit vectors. The normaliser `Λ`, the vacuum and the external total are asked to be REAL
(equal to the complex numbers of `λ θ`, `ε_r` and `s`); at the stop of the trajectory the vacuum
and the external total are `0`. The twisted operators are those of the premise `VAC` (the chamber
gammas, the weights `(6, 6√2, 6√2, 6)`, `ρ = 1/2`, mesh `L^{-k}`, the running penalty
`blockPenaltyCoeff L k`).

**The vacuum normalisation at real data is the complex number of an explicit positive-ratio real**
(QED3.tex 31a47c5 l.14734, l.14754–14756; the vacuum premise of prop:term-remainder, l.14961–14971):
for every real twist `θ`, `R(θ) = (det D_k(c_{θ+π𝟙})).re / (det D_k(c_{π𝟙})).re > 0`, and
`Λ(θ) e^{-ε^v n³ + Σ_X 𝔓(X, 0)} det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙}) = λ(θ) e^{-ε_r n³ + s} R(θ)`
read in `ℂ`. Both determinants are positive reals (`det_twistCoarseOperatorC_ofReal_pos`), so each
equals the complex number of its real part. -/
theorem twistCoarseRatio_vacuumNormalisation_eq_ofReal (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (n : ℕ) {Cb F : Type*} [Zero F] (Pol : Finset (Finset Cb)) (𝔓 : Finset Cb → F → ℂ)
    (Λ : (Fin 3 → ℝ) → ℂ) (lam : (Fin 3 → ℝ) → ℝ) (hΛ : ∀ θ, Λ θ = lam θ) (εv : ℂ) (εr : ℝ)
    (hεv : εv = εr) (s : ℝ) (hs : ∑ X ∈ Pol, 𝔓 X 0 = s) (θ : Fin 3 → ℝ) :
    0 < (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re ∧
    Λ θ * (Complex.exp (-(εv * (n : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
        ((twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
          (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) =
      ((lam θ * Real.exp (-(εr * (n : ℝ) ^ 3) + s) *
          ((twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
            (twistCoarseOperatorC p chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) := by
  have key : ∀ a b : ℂ, 0 < a.re → 0 = a.im → 0 < b.re → 0 = b.im →
      0 < a.re / b.re ∧
      Λ θ * (Complex.exp (-(εv * (n : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) * (a / b)) =
        ((lam θ * Real.exp (-(εr * (n : ℝ) ^ 3) + s) * (a.re / b.re) : ℝ) : ℂ) := by
    intro a b ha hai hb hbi
    have ea : ((a.re : ℝ) : ℂ) = a :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hai)
    have eb : ((b.re : ℝ) : ℂ) = b :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hbi)
    have hab : a / b = ((a.re / b.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ea, eb]
    refine ⟨div_pos ha hb, ?_⟩
    rw [hΛ θ, hεv, hs, hab]
    push_cast
    ring
  have h1 := Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos (ρ := 1 / 2) p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos
    (by norm_num) le_rfl hL hk hp hμ hμ1 (fun i ↦ θ i + Real.pi))
  have h2 := Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos (ρ := 1 / 2) p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos
    (by norm_num) le_rfl hL hk hp hμ hμ1 (fun _ ↦ Real.pi))
  exact key _ _ h1.1 h1.2 h2.1 h2.2

end Source

end AffineSignedPerm
