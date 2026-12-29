/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualStepDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseContraction
public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseConstants
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalResponseAnalytic

/-!
# The shift domain of the actual step from the unweighted I-88-110 estimates

YM3_main.tex @5d883a6: the shift (II-51-35, L39425–39433) reads the unique decoupled triple of
Proposition I-88-110 (L33154–33181) at the radii `r_X = c_W 𝖻̂⁻²`, `r_𝐀 = ε_D b_D e^{-24ϰ}`,
`𝖻̂ = b_D e^{8ϰ}`. `actualShiftDefined` (ActualStepDomain) is that unique-triple predicate at the
constructed maps `shiftResponseMaps`, propagators `shiftPropagators` and datum `shiftRowDatum`.

This file connects it to CXW118's committed contraction theorem
`ResponseMaps.decoupledResponse_of_unweighted_hypotheses` (ResponseContraction, I-87-35 at
`w = 1` and the I-88-110 bounds) at the constants of `ConstructionData`:

* `ConstructionData.cW_eq_responseRadius`, `ConstructionData.CW_eq_reducedFieldConstant`: the
  constructed `c_W`, `C_W` (I-86-46, L26303–26311) are the contraction's `responseRadius` and
  `reducedFieldConstant` at the I-87-84 constants;
* `ConstructionData.decoupled_radii`: the datum radius `ε_D e^{-32ϰ}` satisfies the contraction's
  smallness and its field / constraint radii are `r_𝐀`, `r_X` (L33154–33164);
* `actualShiftDefined_of_unweighted`: **reduction of the existence clause of I-88-110 at the
  actual source data** to the sixteen premises listed there: `actualShiftDefined` holds, with
  the bounds `‖𝐀₀‖ ≤ 8 C_W 𝖻̂⁵ ‖B‖² ≤ 𝖻̂ ‖B‖`, `‖𝐇‖ ≤ 4 𝖻̂ ‖B‖`, `‖X‖ ≤ 16 C₂ 𝖻̂² ‖B‖²`
  (L33173–33181) on the responseNorm.

Discharged here at the actual maps (not assumed): the positive spacings and pairing weights
(`localResponseMaps_topSpacing_pos`, `localResponseMaps_pairingWeights_pos`), `𝒱(0) = 0`
(`localResponseMaps_actionRemainder_zero`), the scalar constraints `C₂, C₃, c_♭, C_𝒱, 𝖾 ≥ 1`,
`c₄, ρ₁ > 0` (ResponseConstants) and the radius arithmetic. The remaining premises are the
uniform averaging, action, propagator and datum estimates of I-88-110 at the localized source
maps, `1 ≤ 𝖻̂`, and the datum smallness of II-51-33; they are owed (Divergences row
YM3-STEP-PROGRAMME), not consequences of this file. Holomorphy of the triple in the datum is a
separate conclusion of I-88-110.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*}

namespace ConstructionData

variable (D : ConstructionData ι n)

/-- The constructed `c_W` (I-86-46, L26305–26308) is the contraction's `responseRadius` at the
I-87-84 constants: the two `min` chains differ only by associativity. -/
theorem cW_eq_responseRadius [Fintype ι] :
    D.cW = responseRadius D.responseConstraintRadius D.responseQuadraticBound
      D.responseTransposeBound D.responseActionRadius D.responseWeight := by
  unfold cW responseRadius
  simp only [min_assoc]

/-- The constructed `C_W` (I-86-46, L26309–26311) is the contraction's printed four-term
`reducedFieldConstant` at the I-87-84 constants. -/
theorem CW_eq_reducedFieldConstant [Fintype ι] :
    D.CW = reducedFieldConstant D.responseAverageBound D.responseQuadraticBound
      D.responseTransposeBound D.responseActionBound D.cW D.responseWeight := by
  unfold CW reducedFieldConstant
  ring

/-- **The radii of I-88-110 at the construction data** (L33154–33164): with
`b_D = decoupledBound`, `𝖻̂ = b_D e^{8ϰ}` and `ε_B = ε_D e^{-32ϰ}`, the datum radius satisfies the
contraction's smallness `ε_B ≤ min {c_W/(4 𝖻̂²), 1/(8 C_W 𝖻̂⁴)}`, and the contraction's radii
`(c_W/𝖻̂)/𝖻̂` and `𝖻̂ ε_B` are `r_X` and `r_𝐀`. -/
theorem decoupled_radii [Fintype ι] [Nonempty ι] [NeZero D.L] :
    decoupledSmallness D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) *
        Real.exp (-(32 * D.κbar)) ≤
      min (D.cW / (4 * decoupledScale (decoupledBound D.L D.propagatorBound D.δreg)
          D.κbar ^ 2))
        (1 / (8 * D.CW * decoupledScale (decoupledBound D.L D.propagatorBound D.δreg)
          D.κbar ^ 4)) ∧
      D.cW / decoupledScale (decoupledBound D.L D.propagatorBound D.δreg) D.κbar /
          decoupledScale (decoupledBound D.L D.propagatorBound D.δreg) D.κbar =
        decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar ∧
      decoupledScale (decoupledBound D.L D.propagatorBound D.δreg) D.κbar *
          (decoupledSmallness D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) *
            Real.exp (-(32 * D.κbar))) =
        decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
          D.κbar := by
  have hκ : 0 ≤ D.κbar := zero_le_one.trans D.one_le_κbar
  obtain ⟨h₁, h₂, h₃⟩ := decoupled_responseRadii (b := decoupledBound D.L D.propagatorBound D.δreg)
    (CW := D.CW) (r := decoupledSmallness D.cW D.CW D.εcrit
      (decoupledBound D.L D.propagatorBound D.δreg)) D.cW_pos.le hκ (min_le_left _ _)
  exact ⟨h₁, h₃, h₂⟩

end ConstructionData

variable [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **Reduction of the existence clause of I-88-110 at the actual source data** (L33154–33181;
II-51-35, L39425–39433) to CXW118's unweighted estimates at the constructed maps `M`,
propagators `O` and scale `𝖻̂` (named by the equations `hM`, `hO`, `hb₀`): the shift domain
`actualShiftDefined` holds, and the canonical triple `(X, 𝐀₀, 𝐇)` read by `actualShift` obeys
`‖𝐀₀‖ ≤ 8 C_W 𝖻̂⁵ ‖B‖² ≤ 𝖻̂ ‖B‖`, `‖𝐇‖ ≤ 4 𝖻̂ ‖B‖` and `‖X‖ ≤ 16 C₂ 𝖻̂² ‖B‖²`, at the datum
`B = B′_Y(P, 𝒜)` (`shiftRowDatum`, II-51-33).

The constants are the constructed ones of `D` (`C₂ = 3 C_Q L²`, `C₃ = 72 C_Q L⁴`, `c₄`,
`c_♭ = 36 C_Q L³`, `C_𝒱 = C_a L⁴`, `ρ₁ = L⁻²/256`, `𝖾`, `c_W`, `C_W`). The spacing, weight and
`𝒱(0) = 0` premises and the scalar constraints are discharged; `hb` … `hB` are the owed
I-88-110 estimates at the localized source maps (YM3-STEP-PROGRAMME). -/
theorem actualShiftDefined_of_unweighted [Nonempty ι]
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ)
    {M : ResponseMaps n
      ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)))
      (TopIndex ι D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k))}
    (hM : shiftResponseMaps D N K k Y P = M)
    {O : PropagatorOperators n
      ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)))}
    (hO : shiftPropagators D N K k D.cutoffProfile D.𝔐dagger Y P s = O)
    {b : ℝ} (hb₀ : decoupledScale (decoupledBound D.L D.propagatorBound D.δreg) D.κbar = b)
    (hb : 1 ≤ b)
    (hCbd : ∀ A, M.supNorm A < D.responseConstraintRadius →
      ‖M.meanRemainder A‖ ≤ D.responseQuadraticBound * M.supNorm A ^ 2)
    (hClip : ∀ r ≤ D.responseConstraintRadius / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r →
      M.supNorm A₂ ≤ r → ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤
        4 * D.responseQuadraticBound * r * M.supNorm (A₁ - A₂))
    (hH : ∀ X, M.responseNorm (O.lift X) ≤ b * ‖X‖)
    (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < D.responseConstraintRadius})
    (hCT : ∀ A₁ A₂, M.supNorm A₁ ≤ D.responseConstraintRadius / 2 →
      M.supNorm A₂ ≤ D.responseConstraintRadius / 2 → ∀ X,
      M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
          (fderiv ℂ M.meanRemainder A₁).toLinearMap X -
        pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder A₂).toLinearMap X) ≤
        D.responseTransposeBound * M.supNorm (A₁ - A₂) * ‖X‖)
    (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight O.lift f‖ ≤ 8 * b * M.sharpNorm f)
    (hS : ∀ X, ‖(O.rowOperator - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤
      2 * b * ‖X‖)
    (hQ : ∀ A, ‖M.mean A‖ ≤ D.responseAverageBound * M.supNorm A)
    (hQT : ∀ X, M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight M.mean X) ≤
      D.responseAverageBound * ‖X‖)
    (hVbd : ∀ A, M.supNorm A ≤ D.responseActionRadius →
      M.sharpNorm (M.actionRemainder A) ≤
        D.responseActionBound * M.supNorm A * M.responseNorm A)
    (hVlip : ∀ r ≤ D.responseActionRadius / 4, ∀ A₁ A₂, M.responseNorm A₁ ≤ r →
      M.responseNorm A₂ ≤ r → M.sharpNorm (M.actionRemainder A₁ - M.actionRemainder A₂) ≤
        4 * D.responseActionBound * r * M.responseNorm (A₁ - A₂))
    (hK : ∀ X, M.responseNorm (O.datumLift X) ≤ b * ‖X‖)
    (hG : ∀ f, M.responseNorm (O.propagator f) ≤ b * M.sharpNorm f)
    (hJ : M.sharpNorm M.current ≤ 1)
    (hB : ‖shiftRowDatum D N K k Y P 𝒜‖ ≤
      decoupledSmallness D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) *
        Real.exp (-(32 * D.κbar))) :
    actualShiftDefined D N K k Y P 𝒜 s ∧
      M.responseNorm (M.decoupledTriple O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)).2.1 ≤
        8 * D.CW * b ^ 5 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 ∧
      8 * D.CW * b ^ 5 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 ≤
        b * ‖shiftRowDatum D N K k Y P 𝒜‖ ∧
      M.responseNorm (M.decoupledResponse O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)) ≤
        4 * b * ‖shiftRowDatum D N K k Y P 𝒜‖ ∧
      ‖(M.decoupledTriple O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)).1‖ ≤
        16 * D.responseQuadraticBound * b ^ 2 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 := by
  obtain ⟨hsmall, hX, hA⟩ := D.decoupled_radii
  rw [hb₀] at hsmall hX hA
  have hsp := localResponseMaps_topSpacing_pos D.𝔐 (constantFrame ι D.L
    (towerSize D.L N (K - k)) k) k D.M (stepCubes D N K k Y) (shiftPair D N K k Y P)
  have hw := localResponseMaps_pairingWeights_pos D.𝔐 (constantFrame ι D.L
    (towerSize D.L N (K - k)) k) k D.M (stepCubes D N K k Y) (shiftPair D N K k Y P)
  have hV0 := localResponseMaps_actionRemainder_zero D.𝔐 (constantFrame ι D.L
    (towerSize D.L N (K - k)) k) k D.M (stepCubes D N K k Y) (shiftPair D N K k Y P)
  change (shiftResponseMaps D N K k Y P).actionRemainder 0 = 0 at hV0
  rw [hM] at hV0
  have hξ : ∀ y, 0 ≤ M.topSpacing y := fun y ↦ by
    rw [← hM]
    exact (hsp y).le
  have hpos : ∀ z, 0 < M.topSpacing (M.bondTop z) := fun z ↦ by
    rw [← hM]
    exact hsp _
  have hβw : ∀ x, M.bondWeight x ≠ 0 := fun x ↦ by
    rw [← hM]
    exact (hw.1 x).ne'
  have hρw : ∀ c, M.rowWeight c ≠ 0 := fun c ↦ by
    rw [← hM]
    exact (hw.2 c).ne'
  have key := M.decoupledResponse_of_unweighted_hypotheses O hξ hβw hρw hb
    D.one_le_responseQuadraticBound D.one_le_responseTransposeBound
    D.responseConstraintRadius_pos hCbd hClip hH hCd hCT hHT D.one_le_responseAverageBound
    D.one_le_responseActionBound D.responseActionRadius_pos D.one_le_responseWeight hpos hS hQ
    hQT hV0 hVbd hVlip hK hG hJ D.cW_eq_responseRadius D.CW_eq_reducedFieldConstant rfl hsmall
    hB
  rw [hX, hA] at key
  refine ⟨?_, key.2.1, key.2.2.1, key.2.2.2.2.1, key.2.2.2.2.2⟩
  rw [actualShiftDefined_iff, hM, hO]
  exact key.1

end LatticeGauge.LargeField
