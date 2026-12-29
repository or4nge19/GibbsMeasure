/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualShiftAdmission
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTransposeVariation
public import GibbsMeasure.Model.LatticeGauge.LargeField.NaturalRegularPair

/-!
# The actual shift at the per-row gauge datum

`YM3/YM3_main.tex` @5d883a6, the existence clause of Proposition I-88-110 (L33154–33181) at the
actual shift (II-51-35, L39425–39433), with the averaging premises of Proposition I-87-84
(i)–(ii) (L26819–26908) discharged by W118's estimates at the shift maps (batch 166):

* `actualShiftDefined_of_gaugeDatum`: `actualShiftDefined_of_unweighted` at
  `M = shiftResponseMaps D N K k Y P` with `hQ`, `hCbd`, `hClip`, `hCd`
  (`shiftResponseMaps_averaging_estimates`), `hQT` (`shiftResponseMaps_mean_transpose_le`) and
  `hCT` (`shiftResponseMaps_meanRemainder_transpose_sub_le`) proved from the per-row gauge datum
  `hgauge` (eq:regular-piece-potential), at `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 3` (the source's
  `L ≥ 13` suffices), with the construction's `c_av`, `C_var` read as the constructed
  `flatAveragingRadius`, `flatDerivativeConstant` (`1 ≤ d` via `[Nonempty ι]`);
* `actualShiftDefined_of_naturalRegularPair`: the same with the gauge datum at the rows over
  `Y²(𝖸)` discharged by W118's `constantFrame_rowGaugeDatum` from the membership of the shift's
  pair in the local natural class `𝔓_k^♮↾W` of the constant frame on `W = ⋃ 𝖸`
  (def:natural-regular-pair, L20629–20666, local class L30737–30760).

Still owed at the actual objects (YM3-STEP-PROGRAMME): the membership of the shift's pair in
`𝔓_k^♮↾W` (II-51-52, proof, L39446–39470), the estimates I-86-50 (`hH`, `hK`, `hG`,
`hHT`, `hS`), the action remainder (`hVbd`, `hVlip`), the current (`hJ`), the scale (`hb`) and the
datum (`hB`).
-/

@[expose] public section

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **Reduction of the existence clause of I-88-110 at the actual shift to the per-row gauge
datum** (L33154–33181, II-51-35, with I-87-84 (i)–(ii) at the shift maps): the conclusions of
`actualShiftDefined_of_unweighted` at `M = shiftResponseMaps D N K k Y P`, its averaging premises
`hQ`, `hCbd`, `hClip`, `hCd`, `hQT`, `hCT` discharged by W118's estimates from the gauge datum
`hgauge` at every row of the constant frame (`#n ≤ 3`, `1 ≤ d ≤ 3`, `L ≥ 3`; at the constructed
`c_av = flatAveragingRadius`, `C_var = flatDerivativeConstant`). The
remaining premises are those of `actualShiftDefined_of_unweighted` (owed, YM3-STEP-PROGRAMME). -/
theorem actualShiftDefined_of_gaugeDatum (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 3 ≤ D.L) [Nonempty ι]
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
    (hgauge : ∀ c : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)),
      ∃ u : (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))) →
          unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) D.L ∧
        ∀ l ∈ determiningLinks D.L (towerSize D.L N (K - k)) c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ (shiftPair D N K k Y P).1
              (castLink _ (towerSize D.L (towerSize D.L N (K - k)) k) l)) l =
          expField (fun l ↦ ((((D.L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (hH : ∀ X, M.responseNorm (O.lift X) ≤ b * ‖X‖)
    (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight O.lift f‖ ≤ 8 * b * M.sharpNorm f)
    (hS : ∀ X, ‖(O.rowOperator - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤
      2 * b * ‖X‖)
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
  subst hM
  obtain ⟨hQ, hCbd, hClip, hCd⟩ :=
    shiftResponseMaps_averaging_estimates D N K k hn hd (by omega) Y P fun c _ ↦ hgauge c
  exact actualShiftDefined_of_unweighted D N K k Y P 𝒜 s rfl hO hb₀ hb hCbd hClip hH hCd
    (shiftResponseMaps_meanRemainder_transpose_sub_le D N K k hn hd (by omega) Y P
      fun c _ ↦ hgauge c) hHT hS hQ
    (shiftResponseMaps_mean_transpose_le D N K k hn hd hL Y P fun c _ ↦ hgauge c) hVbd hVlip hK
    hG hJ hB


/-- **Reduction of the existence clause of I-88-110 at the actual shift to the local natural
class** (L33154–33181, II-51-35): the conclusions of `actualShiftDefined_of_gaugeDatum`, with the
averaging premises proved from the per-row gauge datum at the rows over `Y²(𝖸)` (the rows the
localized maps read), discharged by W118's `constantFrame_rowGaugeDatum` (the reduction of I-87-84
at the shift's frame, L39373–39377) from the membership of the shift's pair in the local
natural class `𝔓_k^♮(constant frame; α₀, α₁, γ₀)↾W` on `W = ⋃ 𝖸` (`responseSites`; L30737–30760,
and prop:decoupled-local-propagators L32457–32462, "for a local natural pair on `W`") at
`0 < α₀, α₁`, `α₀ + α₁ ≤ 1/8`, `2L(α₀ + α₁) < c_av`; the rows over `Y²(𝖸)` have their natural cube
in `W` (`topLinkCube_sites_subset_responseSites`). The membership is II-51-52's proof
(L39446–39470: the radii `(L⁻¹c_𝔰, L⁻¹a_𝔥, L⁻³a_𝔥)` of the triple read in level-`k` units, from
the simple domain `𝒬_{k+1}(Y; a_𝔥, a_𝔥, a_𝔥)`); the remaining premises of
`actualShiftDefined_of_unweighted` are owed (lgt Divergences YM3-STEP-PROGRAMME). -/
theorem actualShiftDefined_of_naturalRegularPair (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 3 ≤ D.L) [Nonempty ι]
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.𝔐 D.L k)]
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
    {α₀ α₁ γ₀ : ℝ}
    (hP : shiftPair D N K k Y P ∈ naturalRegularPairs n D.𝔐
      (constantFrame ι D.L (towerSize D.L N (K - k)) k)
      (responseSites (constantFrame ι D.L (towerSize D.L N (K - k)) k) D.M (stepCubes D N K k Y))
      k α₀ α₁ γ₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα : α₀ + α₁ ≤ 1 / 8)
    (hρ : 2 * (D.L : ℝ) * (α₀ + α₁) < flatAveragingRadius (Fintype.card ι) D.L)
    (hH : ∀ X, M.responseNorm (O.lift X) ≤ b * ‖X‖)
    (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight O.lift f‖ ≤ 8 * b * M.sharpNorm f)
    (hS : ∀ X, ‖(O.rowOperator - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤
      2 * b * ‖X‖)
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
  subst hM
  obtain ⟨hQ, hCbd, hClip, hCd⟩ :=
    shiftResponseMaps_averaging_estimates D N K k hn hd (by omega) Y P
    fun c hc ↦ constantFrame_rowGaugeDatum hn hP hα₀ hα₁ hα hρ c
      (topLinkCube_sites_subset_responseSites c hc)
  exact actualShiftDefined_of_unweighted D N K k Y P 𝒜 s rfl hO hb₀ hb hCbd hClip hH hCd
    (shiftResponseMaps_meanRemainder_transpose_sub_le D N K k hn hd (by omega) Y P
      fun c hc ↦ constantFrame_rowGaugeDatum hn hP hα₀ hα₁ hα hρ c
        (topLinkCube_sites_subset_responseSites c hc)) hHT hS hQ
    (shiftResponseMaps_mean_transpose_le D N K k hn hd hL Y P
      fun c hc ↦ constantFrame_rowGaugeDatum hn hP hα₀ hα₁ hα hρ c
        (topLinkCube_sites_subset_responseSites c hc)) hVbd hVlip hK hG hJ hB

end LatticeGauge.LargeField
