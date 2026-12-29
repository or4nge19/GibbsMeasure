/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCalibrated
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedUnitsMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission

/-!
# prop:term-remainder at one stop in the print's units

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) through lem:terminal-common-perturbation
(l.14899–14958) IN THE PRINT'S UNITS: the field `A` of the terminal unit torus with `‖dA‖_∞ ≤ p_*`
(l.14130–14134), the charge `e_*` of the stop in every phase, the character `α_χ = π/e_*` and the
twist `c_θ = θ/(e_* ℓ_*)` (l.14732–14734, l.14871–14875), and the domain of the stop at the
thresholds `t_{i,*} = e_*^{-3/4+iε}` (l.6210–6224), where the third clause of
eq:photon-domain-small-charge, `8 C_B p_* ≤ t_{3,*}` (l.6245), is the admission clause.

* `AbelianGauge.exists_forall_density_eq_mul_one_add_printedUnits`: the reduction at the charge
  `e` of the stop, with the photon bound and the field rows discharged, and the conversion of its
  conclusion to lattice units (`exists_remainder_printedUnits_iff`).
* `AbelianGauge.exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits`: the same at the
  stop level of the flow, at the stop's own connection domain, with the photon-pair clause
  discharged (`exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow`).

## References

* QED3.tex 31a47c5: l.949–950, l.6210–6257, l.10244, l.13852–13858, l.14039–14042,
  l.14130–14134, l.14732–14734, l.14833–14838, l.14864–14971, l.17388–17390, l.17416–17431,
  l.21030–21041.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **prop:term-remainder at one stop, IN THE PRINT'S UNITS, with the photon bound and the field
rows discharged** (QED3.tex 31a47c5 l.14961–14971 through lem:terminal-common-perturbation
l.14899–14958; eq:terminal-common-gauge l.14871–14875). UNITS, first: the field `A` is the print's
terminal field, `‖dA‖_∞ ≤ P` with `P = p_*` (l.14130–14134); the charge in every phase of the
density, of the photon bound and of the rows is the stop charge `e = e_*`; `α_χ = π/e_*` and
`c_θ = θ/(e_* ℓ_*)` (l.14732–14734); the domain `dom` is the stop's (l.6210–6224). RESTRICTION:
`ρ = 1/2` (l.949–950; the RG sections have `0 < ρ < 1`, l.10244) and ONE stop with an abstract
density `Y`, normaliser `Λ` and `c`. REDUCTION, NOT the source statement. PREMISES, named first:
(the kernel clause `hP`, the decay of the line Landau minimiser; the print's kernel hypotheses,
l.14830); (M1, lanes C9 and C9-B; l.14140–14152) `Y(θ, A) = Λ(θ) y_*^x(A^g + c_θ; 0)` at the
charge `e_*`,
`A^g = A - ∇λ₀`; (VAC; l.14734, l.14988–14990) as in `exists_forall_density_eq_mul_one_add_of_stop`;
(M2; l.14901–14902) `‖𝓔‖ ≤ e^{1/4-7ε}`, `|m| ≤ e^{3/4-8ε}`; (the photon pair; l.14866–14870)
`(H_*^ph(A^g + c_θ), 0) ∈ dom` for `‖dA‖_∞ ≤ p_*`. READING, named first: `ε_B = 2 e_* C₀ ℓ_*² p_*
≤ c_δ` (the print: `B ∈ 𝒲 ⊂ G̃_*`, l.17416–17421, with `6 L e_*^ε ≤ 1` and `3 M e_*^ε ≤ 1`,
l.17386–17387; under the fourth stop condition this hypothesis holds whenever
`e_*^{1-ε} ≤ 2 c_δ`). WEAKER
than the print, besides: as `exists_forall_density_eq_mul_one_add_of_stop` (the Hölder exponent and
then `𝒮`, `M₀`, `c_δ` existential before `L`; the kernel clause `hP`; the fourth stop condition
`4 C₀ ℓ_*² p_* ≤ e^{-ε}` with `≤`, strict in l.14838; the first three at the operator's `b_k`,
`μ_k`; `226 𝒮² ≤ C₀²`; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}`; the cube count; the carrier's window).
GENERALISATION: every charge `0 < e ≤ 1` and every `P ≥ 0`. DISCHARGED: PHOTON
(`photonBound_terminalCalibConst` at `q = e`, `t = p = P`, where `|e| P ≤ e P`); ROWS
(`exists_sum_norm_evalMatrix_chamberPhotonField_le` at `q = e`); `C₀ ≥ 1`. SECOND CONJUNCT, the
conversion of the conclusion (`exists_remainder_printedUnits_iff`, l.14964–14969 with l.13852–13858
and l.14039–14042): for `c > 0`, `q` and a density `Y(θ, A) = Y_c(c (A + θ/(q c ℓ_*)))` of the
lattice field, the remainder holds for `Y_c(A + θ/(q ℓ_*))` on every mean-zero `A` with
`‖dA‖_∞ ≤ c p_*`; at `c = c_k` and `q c_k = e_*` that is the lattice-unit form. NOT STATED: the
controlled pair on the two tori (l.14961–14962); the continuity of the remainder (l.14971). -/
theorem exists_forall_density_eq_mul_one_add_printedUnits {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
        [NeZero T] (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (e : ℝ), 0 < e →
      ∀ (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (ε cκ cfl P κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube e α
          (fun _ ↦ Real.pi / e) εv m Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 →
        (chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * e * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ cδ →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ e ^ (-ε) →
      1 < L → Odd L → 1 ≤ k → 0 < μk → μk ≤ 1 →
      sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) → 3 * sc + L ^ k ≤ L ^ k * N →
      4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
          Y θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c * N)))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (c * P), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * N)) = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮₁, h𝒮₁, M₁, H₁⟩ := exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'
  obtain ⟨𝒮₂, h𝒮₂, M₂, cδ, hcδ, H₂⟩ := exists_sum_norm_evalMatrix_chamberPhotonField_le hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, cδ, hcδ, fun {CP γP} hCP hγP hP
    {CF γF} hCF hγF μk L _ k N _ T _ sc K' _ _ _ Cb _ _ hT cube e he0 εv m Pol
    𝔓 𝓔 h𝓔 Y Λ cR ε cκ cfl P κ h d dom wt _ hM1 hvac hE hζ hm hεδ hP0 hs₄ hL1 hLo hk1 hμ hμ1
    hNK hdvd hodd hN3 h4 hM he1 hε0 hε h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt ↦ ?_⟩
  have hqt : |e| * P ≤ e * P := by rw [abs_of_pos he0]
  obtain ⟨hph, hεB⟩ := photonBound_terminalCalibConst hCP hγP hP CF γF hLo k N hT e P e ε P hP0
    he0 hqt hs₄
  have hεδ' : 2 * |e| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ cδ := by
    rwa [abs_of_pos he0]
  have hC₀ : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF hγF
  have hq0 : e ≠ 0 := he0.ne'
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hm₁ : 𝒮₁ ^ 2 ≤ max 𝒮₁ 𝒮₂ ^ 2 :=
    pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) (le_max_left _ _) 2
  have hm₂ : 𝒮₂ ^ 2 ≤ max 𝒮₁ 𝒮₂ ^ 2 :=
    pow_le_pow_left₀ (zero_le_one.trans h𝒮₂) (le_max_right _ _) 2
  have h226₁ : 226 * 𝒮₁ ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 := by linarith
  have h4S : 4 * 𝒮₂ ≤ terminalCalibConst CP γP CF γF := by
    have hsq : (4 * 𝒮₂) ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 := by nlinarith
    nlinarith
  have hLk : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM₁ : M₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hLk).trans hM
  have hM₂ : M₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hLk).trans hM
  have hvac' : ∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
      ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
          (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC e fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (chamberSitePhase L k e fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
          (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC e (chamberSeamField T fun _ ↦ Real.pi / e))
          (chamberSitePhase L k e (chamberSeamField T fun _ ↦ Real.pi / e))).det)) =
        ((cR θ : ℝ) : ℂ) := fun θ ↦ by
    rw [det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC L k N hT (1 / 2)
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk hη hq0 θ
      (fun l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
        (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l)) (fun _ ↦ rfl)]
    exact hvac θ
  have hcP : towerCurlScale L (Fin 3) k * (P / towerCurlScale L (Fin 3) k) = P :=
    mul_div_cancel₀ P (towerCurlScale_pos (L := L) (ι := Fin 3) k).ne'
  have H := H₁ μk L k N sc K' hT cube e α (fun _ ↦ Real.pi / e) εv m Pol 𝔓 𝓔 h𝓔
    (fun A ↦ A - gradient (Pi.single · 1) (basePointPotential A 0))
    (fun θ l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
      (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l))
    (fun θ A ↦ chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) + 0 +
      chamberSeamField T fun _ ↦ Real.pi / e) Y Λ cR e ε (terminalCalibConst CP γP CF γF) cκ cfl
    (P / towerCurlScale L (Fin 3) k)
    (2 * |e| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P) κ h d dom wt
  rw [hcP] at H
  have hfin : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P, dirMean A = 0 →
      ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) :=
    H hM1 hvac' hE hζ hm (fun _ _ ↦ rfl)
      (fun θ A hA hmean ↦ fun j ↦ ((H₂ L hLo hL1 k hk1 N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3
        h4 hM₂ e θ (fun _ ↦ Real.pi / e) _ _ (hph A hA hmean) hεδ').1 j).trans h4S)
      (fun θ A hA hmean ↦ fun j ↦ ((H₂ L hLo hL1 k hk1 N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3
        h4 hM₂ e θ (fun _ ↦ Real.pi / e) _ _ (hph A hA hmean) hεδ').2 j).trans h4S)
      hph hεB (fun _ _ ↦ rfl) hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM₁ he0 he1 hε0 hε hC₀
      h226₁ hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt
  refine ⟨hfin, fun c q Yc hc0 hY θ ↦ ?_⟩
  refine (exists_remainder_printedUnits_iff N hc0 P q θ Yc ((cR θ : ℝ) : ℂ)
    (1 / 2 * e ^ (1 / 4 - 9 * ε))).2 fun A hA hmean ↦ ?_
  rw [← hY θ A]
  exact hfin θ A hA hmean

/-- **prop:term-remainder at the stop of the flow, IN THE PRINT'S UNITS, at the stop's own domain,
with the photon bound, the field rows and the photon-pair clause discharged** (QED3.tex 31a47c5
l.14961–14971; the photon pair l.14866–14870 by prop:photon-domain-preservation l.6255–6257 under
l.6245). UNITS, first: the print's field `A` with `‖dA‖_∞ ≤ P ≤ p_* = (-log e_*)^p` (l.6237–6238,
l.14130–14134), the stop charge `e_* = e^{-v̂_{K-k_*}}`, `α_χ = π/e_*`, `c_θ = θ/(e_* ℓ_*)`, and
the stop's connection domain at the thresholds `t_i(e_*)`, `e_*^{-1+2ε}`, `e_*^{-1+3ε}` (cube side
`L^m`, radius `L L^m`, l.6210–6224). RESTRICTION: `ρ = 1/2` and one stop. REDUCTION on M1, VAC and
M2 (owners C9, C9-B), on the kernel clause `hP`, and on the READING `ε_B = 2 e_* C₀ ℓ_*² p_* ≤ c_δ`
(the print: `B ∈ 𝒲 ⊂ G̃_*`, l.17416–17421, with `6 L e_*^ε ≤ 1` and `3 M e_*^ε ≤ 1`,
l.17386–17387; under the fourth stop condition this hypothesis holds whenever
`e_*^{1-ε} ≤ 2 c_δ`), NOT the source statement.
WEAKER than the print, besides: those of `exists_forall_density_eq_mul_one_add_printedUnits`; the
frame of `exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow` (the
carrier's photon constants in `C_B`, prop:rgfl-scales in the carrier's form, odd `L ≥ 13`, one
existential ceiling `ē` asked of `e_*`, `0 ≤ ε ≤ 1/200`). DISCHARGED: the photon pair at the stop's
own domain at every `θ` (that lemma at `λ A = λ₀(A)`, `q = e_*`); `e_* ≤ 1`; `1 < L`, `k_* ≥ 1`,
`ε ≤ 1/6`. BINDER ORDER: `α`, `L`, the basis, the cube exponent `m`, the exponent `p`, `ε`; `∃ ē`,
`∃ 𝒮 ≥ 1`, `∃ M₀`, `∃ c_δ > 0`; the photon constants, `C^F`, `γ^F`; the flow data `r, T, K, v_K`
with their hypotheses and `e_* ≤ ē`; `j` with `j + 1 = k_*`; `P`; `ℓ_* = L (L^m K'_{k_*})`; `e_*`;
the step data; the premises; the stop conditions. The conclusion is that of
`exists_forall_density_eq_mul_one_add_printedUnits` (print units, and its lattice-unit form). -/
theorem exists_forall_density_eq_mul_one_add_of_flowStop_printedUnits {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m : ℕ) (p : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ {N : ℕ} [NeZero N], N = L * (L ^ m * chamberFlowSide L m T K (j + 1)) →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      ∀ (μk : ℝ) (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*}
        [Fintype Cb] [DecidableEq Cb] (cube : ChamberSite (L ^ (j + 1) * N) → Cb) (εv ms : ℂ)
        (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * N)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (cκ cfl κ : ℝ)
        (h : ActivityLeg (L ^ (j + 1) * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L (j + 1) N sc rfl cube e α
          (fun _ ↦ Real.pi / e) εv ms Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d (connectionDomain (ι := Fin 3) (L ^ (j + 1)) N (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤
        ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖ms‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * e * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ e ^ (-ε) →
      0 < μk → μk ≤ 1 →
      sc * K' = L ^ (j + 1) * N → L ^ (j + 1) ∣ sc → Odd (sc / L ^ (j + 1)) →
      3 * sc + L ^ (j + 1) ≤ L ^ (j + 1) * N → 4 * L ^ (j + 1) < sc →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ sc →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P,
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε)) ∧
      ∀ (c q : ℝ) (Yc : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ), 0 < c →
        (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
          Y θ A = Yc (c • (A + fun l ↦ θ l.dir / (q * c * N)))) →
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (c * P), dirMean A = 0 →
          ∃ r : ℂ, Yc (A + fun l ↦ θ l.dir / (q * N)) = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
            ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨ē, hē, H206⟩ :=
    exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow hα0 hα1 L
      hL hL13 bE m p hε0 hε
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_forall_density_eq_mul_one_add_printedUnits hα0 hα1
  refine ⟨ē, hē, 𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP {CF γF} hCF hγF r T K vK hvK hscale
    h31 hTd hK hē' j hj P hP0 hPle {N} _ hN {e} he μk sc K' _ _ _ Cb _ _ cube εv ms Pol 𝔓 𝓔 h𝓔 Y
    Λ cR cκ cfl κ h d wt _ hM1 hvac hE hm hεδ hs₄ hμ hμ1 hNK hdvd hodd hN3 h4 hM h226 hcκ0 hcfl
    hs₁ hs₂ hs₃ hh hne hcκ hCb hwt ↦ ?_⟩
  subst hN he
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have he1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    unfold depthLogCharge
    have h2 : 0 ≤ ((K - (j + 1) : ℕ) : ℝ) / 2 * Real.log L := mul_nonneg (by positivity) hlog
    linarith
  exact H hCP hγP hP hCF hγF μk L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) sc K'
    rfl cube (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (Real.exp_pos _) εv ms Pol 𝔓 𝓔 h𝓔
    Y Λ cR ε cκ cfl P κ h d _ wt hM1 hvac hE
    (fun θ A hA hmean ↦ H206 r T K vK hvK hscale h31 hTd hK hē' j hj P hP0 hPle
      (fun A ↦ basePointPotential A 0) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA
      hmean)
    hm hεδ hP0 hs₄ (by omega) hL (by omega) hμ hμ1 hNK hdvd hodd hN3 h4 hM he1 hε0
    (by linarith) h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt

end AbelianGauge
