/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsHolder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationCalibration

/-!
# The step-data reduction at `226` at the calibrated `C₀`, with the photon bound and the rows

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) through lem:terminal-common-perturbation
(l.14899–14958), at the connection `B(θ, A) = H_k^ph(A^g + c_θ) + A_χ` of eq:terminal-common-gauge
(l.14871–14875): the reduction `exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'`
with its premises PHOTON (`photonBound_terminalCalibConst_of_stop`, l.14864–14877) and ROWS
(`exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le`, l.17424–17431) discharged, and its
normaliser in the print's form `R_θ^tw` (l.14734) at the antiperiodic character
(`det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC`).

RESTRICTION, said first: the Wilson parameter `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244) and one stop. It stays a REDUCTION on M1, VAC (the vacuum and `Λ`) and M2.

* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPhotonField_le`: the field rows of both
  substitutions at `B(θ, A)` from the photon bound.
* `AbelianGauge.exists_forall_density_eq_mul_one_add_of_stop`: the reduction at `226` with PHOTON
  and ROWS discharged, at the calibrated `C₀ = terminalCalibConst C_P γ_P C^F γ^F`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14734, l.14833–14838, l.14864–14971, l.17388–17390,
  l.17416–17431, l.21030–21041.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The field rows of both substitutions at `B(θ, A) = H_k^ph(A^g + c_θ) + A_χ`** (QED3.tex
31a47c5 eq:interacting-global-field-rows l.17424–17431 at the connection of
eq:terminal-common-gauge l.14871–14875). WEAKER than the print, first: the Hölder exponent
`0 ≤ α < 1` is fixed before the constants; `𝒮`, `M₀`, `c_δ` existential (not the calibrated `C^F`,
l.17382–17386); the carrier's window for l.17306–17307; the smallness `ε_B ≤ c_δ` of the photon
field in lattice units (the print: `B` in the domain `𝒲 ⊂ G̃_*`, l.17416–17418, with the phase
bounds of l.17388–17390); the constant `4 𝒮` for `C^F`; `ρ = 1/2`. At the photon field of a real
`A^g` with `|q H_k^ph A^g| ≤ L^{-k} ε_B` on every link (the conclusion of
`photonBound_terminalCalibConst_of_stop`) the column sums of both substitution matrices at `B` are
at most `4 𝒮`: the premises `hH`, `hHb` of
`exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'` at `C₀ ≥ 4 𝒮`
(`exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le` at `C = H_k^ph A^g`, `g_j = 0`,
`δ = L^{-k} ε_B`, `chamberPhotonField_add_dirConst`). The constants are chosen before `L`. -/
theorem exists_sum_norm_evalMatrix_chamberPhotonField_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (θ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (Ag : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (εB : ℝ),
      (∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k Ag) l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) → εB ≤ cδ →
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) +
          0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT
          (Ag + fun l ↦ θ l.dir / (q * N)) + 0 + chamberSeamField T αχ)) i j‖ ≤ 4 * 𝒮) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) +
          0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT
          (Ag + fun l ↦ θ l.dir / (q * N)) + 0 + chamberSeamField T αχ))) i j‖ ≤ 4 * 𝒮) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le (ρ := 1 / 2) (by norm_num) hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3
    h4 hM q θ αχ Ag εB hph hεδ ↦ ?_⟩
  have hB : chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
      chamberSeamField T αχ = fun l ↦ ((linkTransport ((towerSize_eq k).trans hT.symm)
        (lineLandauMinimizer L N k Ag) l + (((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) +
          CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) : ℝ) : ℂ) := by
    rw [chamberPhotonField_add_dirConst L k N hT Ag (fun ν ↦ θ ν / (q * N))]
    funext l
    simp only [Pi.add_apply, add_zero, chamberPhotonField, chamberSeamField]
    push_cast
    ring
  have hδ : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := (abs_nonneg _).trans (hph ⟨0, 0⟩)
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hδℓ : ((L ^ k : ℕ) : ℝ)⁻¹ * εB * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]
    exact hεδ
  rw [hB]
  exact H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * (θ ν / (q * N))) αχ
    (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k Ag)) _
    (fun l ↦ by ring) (fun _ _ ↦ 0) (((L ^ k : ℕ) : ℝ)⁻¹ * εB) hδ hδℓ
    (fun j x ν _ ↦ by simpa using hph ⟨x, ν⟩)

/-- **prop:term-remainder at one stop through the step data, at `226` and the calibrated `C₀`, with
the photon bound and the field rows discharged** (QED3.tex 31a47c5 l.14961–14971 through
lem:terminal-common-perturbation l.14899–14958; eq:terminal-common-gauge l.14871–14875).
RESTRICTION, said first: the Wilson parameter is `ρ = 1/2` (l.949–950; the RG sections have `0 < ρ <
1`, l.10244) and the statement is at ONE stop with an abstract density `Y`, normaliser `Λ` and `c`.
REDUCTION, NOT the source statement. PREMISES, named first, with their print lines and owners: (M1,
lanes C9 and C9-B; l.14140–14152) `Y(θ, A) = Λ(θ) y_k^x(A^g + c_θ; 0)` at the gauge representative
`A^g = A - ∇λ₀` (`basePointPotential A 0`) on the terminal set; (VAC, lane C9: the vacuum and `Λ`;
l.14988–14990) `Λ(θ) e^{-ε^v N³ + ∑ 𝔓(0)} R(θ) = c(θ)` with the printed ratio in its carrier form
`R(θ) = det D_k^tw(θ + π𝟙) / det D_k^tw(π𝟙)` (l.14734;
`det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC`); (M2, lane C9; l.14901–14902) `‖𝓔‖ ≤
e^{1/4-7ε}` with `(H_k^ph(A^g + c_θ), 0)` in its domain, and `|m| ≤ e^{3/4-8ε}`. READING, named
first: `ε_B = 2|q| C₀ N² c_k p ≤ c_δ`, the smallness of the photon field in lattice units that puts
`B` in step-data form; the print takes it from the domain `𝒲 ⊂ G̃_*` (l.17416–17418, l.8722–8725)
with `6 L e_*^ε ≤ 1` (l.17388–17390), and `c_δ` is the carrier's existential radius, not derived
from the printed stop conditions (l.14833–14838). WEAKER than the print, besides: the Hölder
exponent `0 ≤ α < 1` and then `𝒮`, `M₀`, `c_δ` existential, chosen before `L` (binder order: `α`; `∃
𝒮 ≥ 1`, `∃ M₀`, `∃ c_δ > 0`; then the photon constants, `L`, the stop and every datum); the kernel
clause `hP` of the photon constants; the fourth stop condition `≤` (strict in the print, l.14838);
the first three stop conditions (l.14833–14837) at the operator's `b_k`, `μ_k` (the compiled route
uses the third, l.14837); `226 𝒮² ≤ C₀²` with the carrier's `𝒮` (the print's `C₀² ≥ C_K`, l.14900,
l.17442); `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg; the cube count; the carrier's window with `sc ≥
M₀ L^k`; the antiperiodic character `α_χ = π/q` in every direction. DISCHARGED: PHOTON at `C₀ =
terminalCalibConst C_P γ_P C^F γ^F` (`photonBound_terminalCalibConst_of_stop`, the charge `q =
e^{-v̂_K}` and `e = e^{-v̂_s}` of the stop, `k = K - s`); ROWS (`4 𝒮 ≤ C₀` from `226 𝒮² ≤ C₀²`;
`exists_sum_norm_evalMatrix_chamberPhotonField_le`); `C₀ ≥ 1`, `e > 0`. NOT STATED: the controlled
pair on the two tori (l.14961–14962); the continuity of the remainder (l.14971). -/
theorem exists_forall_density_eq_mul_one_add_of_stop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (μk : ℝ) (L : ℕ) [NeZero L] {K s k : ℕ}, s ≤ K → k = K - s → ∀ (N : ℕ) [NeZero N] {T : ℕ}
        [NeZero T] (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {vK q e : ℝ},
      q = Real.exp (-depthLogCharge L vK K) → e = Real.exp (-depthLogCharge L vK s) →
      ∀ (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (ε cκ cfl p κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        (chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k * p) ≤
        cδ →
      0 ≤ p → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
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
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮₁, h𝒮₁, M₁, H₁⟩ := exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'
  obtain ⟨𝒮₂, h𝒮₂, M₂, cδ, hcδ, H₂⟩ := exists_sum_norm_evalMatrix_chamberPhotonField_le hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, cδ, hcδ, fun {CP γP} hCP hγP hP
    {CF γF} hCF hγF μk L _ {K s k} hs hk N _ T _ sc K' _ _ _ Cb _ _ hT cube {vK q e} hq he εv m Pol
    𝔓 𝓔 h𝓔 Y Λ cR ε cκ cfl p κ h d dom wt _ hM1 hvac hE hζ hm hεδ hp hs₄ hL1 hLo hk1 hμ hμ1
    hNK hdvd hodd hN3 h4 hM he1 hε0 hε h226 hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt θ A hA
    hmean ↦ ?_⟩
  obtain ⟨hph, hεB⟩ := photonBound_terminalCalibConst_of_stop hCP hγP hP CF γF hLo hs hk N hT hq
    he ε p hp hs₄
  have hC₀ : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF hγF
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact (Real.exp_pos _).ne'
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
          (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (chamberSitePhase L k q fun l ↦
            ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) + CubicalCochain.seam (n := fun _ ↦ T)
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))).det /
        (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
          (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (chamberSeamField T fun _ ↦ Real.pi / q))).det)) =
        ((cR θ : ℝ) : ℂ) := fun θ ↦ by
    rw [det_coarseOperatorC_seam_div_eq_twistCoarseOperatorC L k N hT (1 / 2)
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk hη hq0 θ
      (fun l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) + CubicalCochain.seam (n := fun _ ↦ T)
        (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l)) (fun _ ↦ rfl)]
    exact hvac θ
  exact H₁ μk L k N sc K' hT cube q α (fun _ ↦ Real.pi / q) εv m Pol 𝔓 𝓔 h𝓔
    (fun A ↦ A - gradient (Pi.single · 1) (basePointPotential A 0))
    (fun θ l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) + CubicalCochain.seam (n := fun _ ↦ T)
      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l))
    (fun θ A ↦ chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) + 0 +
      chamberSeamField T fun _ ↦ Real.pi / q) Y Λ cR e ε (terminalCalibConst CP γP CF γF) cκ cfl p
    (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k * p)) κ
    h d dom wt hM1 hvac' hE hζ hm (fun _ _ ↦ rfl)
    (fun θ A hA hmean ↦ fun j ↦ ((H₂ L hLo hL1 k hk1 N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4
      hM₂ q θ (fun _ ↦ Real.pi / q) _ _ (hph A hA hmean) hεδ).1 j).trans h4S)
    (fun θ A hA hmean ↦ fun j ↦ ((H₂ L hLo hL1 k hk1 N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4
      hM₂ q θ (fun _ ↦ Real.pi / q) _ _ (hph A hA hmean) hεδ).2 j).trans h4S)
    hph hεB (fun _ _ ↦ rfl) hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM₁ he0 he1 hε0 hε hC₀ h226₁
    hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt θ A hA hmean

end AbelianGauge
