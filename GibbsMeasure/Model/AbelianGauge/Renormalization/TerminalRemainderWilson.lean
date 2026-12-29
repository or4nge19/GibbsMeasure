/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCalibrationWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants

/-!
# prop:term-remainder in the print's units at every Wilson parameter

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) through lem:terminal-common-perturbation
(l.14899–14958), in the print's units, with the Wilson parameter `ρ` a binder, `0 < ρ ≤ 1` (the RG
sections have `0 < ρ < 1`, l.10244; the continuum theorem fixes `ρ = 1/2`, l.949–950). The
statements at `ρ = 1/2` instantiate their inputs at `ρ = 1/2` and use no other property of that
value; these are the same proofs with the inputs of
`AbelianGauge.exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity_wilson` and
`AbelianGauge.exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson`. Both are REDUCTIONS, on the
premises of the statements at `ρ = 1/2`, unchanged.

* `AbelianGauge.exists_forall_density_eq_mul_one_add_printedUnits_wilson`.
* `AbelianGauge.exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14846–14852, l.14899–14971.
-/

@[expose] public section

noncomputable section

universe u

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_forall_density_eq_mul_one_add_printedUnits` but the restriction `ρ = 1/2` (one stop with an
abstract density `Y`, normaliser `Λ` and `c`; the Hölder exponent and then `𝒮`, `M₀`, `c_δ`
existential, here after `ρ` and `α` and before `L`; the kernel clause; the fourth stop condition
with `≤`; the first three at the operator's `b_k`, `μ_k`; `226 𝒮² ≤ C₀²`; `ε ≤ 1/6`;
`h ≥ e^{-1/4+ε}`; the cube count; the carrier's window).
**prop:term-remainder at one stop, in the print's units, at every Wilson parameter `0 < ρ ≤ 1`**
(QED3.tex 31a47c5 l.14961–14971 through lem:terminal-common-perturbation l.14899–14958; the RG
sections have `0 < ρ < 1`, l.10244): REDUCTION, NOT the source statement, on the premises of that
statement at `ρ` (M1, VAC, M2, the photon pair, the reading `ε_B ≤ c_δ`, the numerical premises),
named first. GENERALISATION: every `0 < ρ ≤ 1`; the proof is that of the statement at `ρ = 1/2`
with `exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity_wilson`,
`exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson` and
`det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC` at `ρ`. BINDER ORDER: `ρ`, `α`; then as
that statement. -/
theorem exists_forall_density_eq_mul_one_add_printedUnits_wilson {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
        Y θ A = Λ θ * chamberTerminalDensity ρ μk L k N sc hT cube e α
          (fun _ ↦ Real.pi / e) εv m Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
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
  obtain ⟨𝒮₁, h𝒮₁, M₁, H₁⟩ :=
    exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity_wilson hρ hρ1
  obtain ⟨𝒮₂, h𝒮₂, M₂, cδ, hcδ, H₂⟩ :=
    exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson hρ hα0 hα1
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
          ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC e fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (chamberSitePhase L k e fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (e * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / e) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
          ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC e (chamberSeamField T fun _ ↦ Real.pi / e))
          (chamberSitePhase L k e (chamberSeamField T fun _ ↦ Real.pi / e))).det)) =
        ((cR θ : ℝ) : ℂ) := fun θ ↦ by
    rw [det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC L k N hT ρ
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

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits` but the restriction
`ρ = 1/2` (the frame of the photon-pair admission: odd `L ≥ 13`, `0 ≤ ε ≤ 1/200`, one ceiling `ē`;
the premises M1, VAC, M2, the kernel clause, the reading `ε_B ≤ c_δ` and the numerical premises).
**prop:term-remainder at the stop of the flow, in the print's units, with `𝒮`, `M₀`, `c_δ` bound
after `ρ` and `α` and before `L`, at every Wilson parameter `0 < ρ ≤ 1`** (QED3.tex 31a47c5
l.14961–14971; "uniform in the cutoff", l.14846–14852): REDUCTION, NOT the source statement, on
the premises of that statement at `ρ`, named first. GENERALISATION: every `0 < ρ ≤ 1`; the proof is
that of the statement at `ρ = 1/2` with `exists_forall_density_eq_mul_one_add_printedUnits_wilson`.
BINDER ORDER: `ρ`, `α`; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`; `L`, the basis, `m`, `p`, `ε`; `∃ ē`; then as
that statement. -/
theorem exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 13 ≤ L → ∀ {κb : Type u} [Fintype κb],
      OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) → ∀ (m : ℕ) (p : ℝ) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧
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
        Y θ A = Λ θ * chamberTerminalDensity ρ μk L (j + 1) N sc rfl cube e α
          (fun _ ↦ Real.pi / e) εv ms Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (e * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j + 1)) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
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
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_forall_density_eq_mul_one_add_printedUnits_wilson hρ hρ1 hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL13 κb _ bE m p ε hε0 hε ↦ ?_⟩
  obtain ⟨ē, hē, H206⟩ :=
    exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow hα0 hα1 L
      hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, fun {CP γP} hCP hγP hP {CF γF} hCF hγF r T K vK hvK hscale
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
