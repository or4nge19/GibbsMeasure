/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFluctuationFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepNormalization
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain

/-!
# The step at level zero with its fluctuation factor evaluated: the frame `FL3₀`

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0` (l.12730–12741 with l.12807–12817
and l.10863–10875): the frame theorem `FL1₀` of `ChamberLevelZeroStepNormalization` (the output
normalisation, the determinant quotient, the normalised box integral of the block integration's
fluctuation integral) with that box integral evaluated by route item B3 at `ev` itself
(`ChamberLevelZeroStepFluctuationFactor`): `T_0^x` of the level-zero densities is
`(det D_1)⁻¹ exp(…) · exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩) · exp(Σ_X ev E_0^#(X)) · exp(I(Ψ^c))`.

**Weaker than the print, said first.** A FRAME theorem in the determinant family, and a REDUCTION:
its premises are those of `FL1₀` (`hF`, `F_0` invertible, assumed at the given pair; `hD`, the
determinant quotient) and those of B3 at `ev` (`h𝒴` at every box point, `hΓ₀` at the block
integration's `F`, `hFb`, `κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1`). `(EX₀)`, `(IN₀)`, the clause
l.12739–12741 and the reblocking of `E_0^det + E_0^*(m, 0)` into `𝓔⁺` are NOT stated; the
integrability of the fluctuation integral over the box is not stated (print l.10703–10705). The
rescaling `R_48 : W ↦ 48 W`, `W̄ ↦ W̄` enters through B3 at `ev`; no norm statement is made (it
does not preserve the weighted coefficient norms off the balanced sector).

* `AbelianGauge.add_weakenedBasisFluctuation_one_eq_levelZero`: the box connection of the block
  integration, `A(ζ) + 𝒞 + A_χ`, is the background `B = L^{1/2} H^ph A' + 𝒞 + A_χ` plus the weakened
  photon field `Z(ζ)(1)` of lane C9 (no premise).
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero`: `FL3₀`
  without the reblocking.

## References

* QED3.tex 31a47c5: l.10574–10576, l.10703–10705, l.10863–10875, l.12730–12741, l.12807–12817.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer SimpleGraph
  EuclideanSpace CubicalCell

/-- **The box connection of the block integration is the background plus the weakened photon
field at `s' = 1`** (QED3.tex 31a47c5 eq:rg-step-photon-fields l.10574–10576 at `k = 0`,
`A_0(ζ) = A_0^min(A') + Sq_0 ζ`; prop:photon-domain-preservation l.6258–6260, `𝒵(1, ζ) =
H^ph C C^{1/2} ζ`): on the level-zero torus `(ℤ/L^0 L M K')³`, for the cubes of side `M` with
`M K = L M K'`, `2 ≤ M`, `2 ≤ K`, `L^{1/2} H^ph A' + 𝒞 + X + Z(ζ)(1)` is the complexified block
field `L^{1/2} H_1 A' + Sq_0 ζ` (relabelled) plus `𝒞 + X`, for every `𝒞`, `X` (no premise;
`chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation` at `k = 0`). -/
theorem add_weakenedBasisFluctuation_one_eq_levelZero (L : ℕ) [NeZero L] (hLo : Odd L)
    {M K K' : ℕ} [NeZero M] [NeZero K] [NeZero K'] (hMK : M * K = L * (M * K'))
    (h2M : 2 ≤ L ^ 0 * M) (h2K : 2 ≤ K) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C X : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) :
    (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' + C + X +
        weakenedBasisFluctuation (L ^ 0) L M K M K' 0 bE z 1 =
      (fun l ↦ (((L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L (M * K') 1 A') l +
        linkTransport h₁ (chamberBlockFluctuation L (M * K') 0 bE z) l : ℝ) : ℂ)) + C + X := by
  rw [← chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L (M * K') 0 bE
    hLo M K' hMK h2M h2K z, chamberPhotonField_zero_eq_linkTransport L (L * (M * K')) rfl h₁]
  funext l
  have hp : chamberPhotonField L (0 + 1) (M * K') h A' l =
      ((linkTransport h₂ (lineLandauMinimizer L (M * K') 1 A') l : ℝ) : ℂ) := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, Complex.ofReal_add, Complex.ofReal_mul]
  ring

section LevelZero

variable (L : ℕ) [NeZero L] {M K' : ℕ} [NeZero M] [NeZero K']

/-- **`FL3₀` without the reblocking: the step at level zero with its fluctuation factor
evaluated, a FRAME theorem in the determinant family and a REDUCTION** (not a statement of the
print; QED3.tex 31a47c5 l.12730–12741 with l.10863–10875 and l.12807–12817 at `k = 0`). WEAKER THAN
THE PRINT, said first: PREMISES, named first: `h𝒴` (the component restriction of the first
localization, prop:rgnl-finite-locality l.11593, at every box point; open at level zero), `hΓ₀`
(`Γ_0(1) = F⁻¹` at the block integration's `F`, bound by `hFm`; on `R̃_0^- × 𝔛_0` it is
`exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain`), `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`), `κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1`, and the premises
of `FL1₀`: `hF` (`F_0` invertible at the given pair; the print derives it on the domain,
l.10341–10345) and `hD` (the determinant quotient). Not stated: `(EX₀)`, `(IN₀)`, the clause
l.12739–12741, the reblocking of `E_0^det + E_0^*(m, 0)` into `𝓔⁺`, the integrability of the
fluctuation integral over the box (l.10703–10705); no norm statement (the rescaling `R_48`, which
enters through B3 at `ev`, does not preserve the weighted coefficient norms off the balanced
sector). STATEMENT: at the data of
`exists_stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_of_det` with `N = M K'`,
the pair `ζ` with `ζ.1 + ζ.2 = B` (`hζ`) and the data of
`inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero` at the penalty `b_L = 1/L`, for
`φ` the `W`-free part of the block integration's substitution (`hφ`, `Ψ^c` of the step),
`u = φ_* G_{48⁻¹ m}` (`hu`, the mass slot `I(Ψ^c)`) and `Ψ X = (φ ∘ pairMap R R̄)_* E_0^#(X)`
(`hΨ`, `ev E_0^#` on the activity legs): `T_0^x` of the level-zero densities at the photon block
fields is `(det D_1(A'_χ))⁻¹ exp(-L³(ε^v + δε_0^0) n_1 + Σ_X (𝔓(X, 𝒞'_L) + E^d(X)) + Σ_X δE^d(X))`
times `exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩) · (exp(Σ_{X ∈ 𝒫} Ψ X) · exp u)`. Proof: `FL1₀`, B3 at `ev` at its
fluctuation integral, and `add_weakenedBasisFluctuation_one_eq_levelZero` for the box
connections. -/
theorem stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero (hL : 1 < L)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K'))) (h : L ^ 0 * (L * (M * K')) = L ^ (0 +
        1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')) (e : L * L ^ 0 * (M * K') = L ^ 0 * (L *
        (M * K')))
    (A : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℝ)
    (hA : A = fun ζ l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L (M * K') 1
        A') l +
      linkTransport h₁ (chamberBlockFluctuation L (M * K') 0 bE ζ) l)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hC : C = (connectionScale L (L ^ 0) (M * K') (C', 0)).1)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det)
    (Ed dE : Finset Cb → ℂ)
    (hD : (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det /
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i
              +
            (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (1 / (L : ℝ))).det =
      Complex.exp (∑ X ∈ Pol, dE X + ∑ X ∈ Pol, Ed X))
    {K sc : ℕ} [NeZero K]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
        [NeZero ℓ]
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (α : ℝ) {𝒳 : Finset (Finset (Fin 3 → ZMod K))} [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl
        j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (h𝒴 : ∀ z ∈ Set.univ.pi
        (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀)
            p₀),
      ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
        X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
          Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 bE z) i X) = 0)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) (hζ : ζ.1 + ζ.2 = B)
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
        * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (hFm : Fm =
      ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    {κ eF ε : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α L m
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ eF)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * ε) ≤ 1)
    (hT3 : 3 ≤ L ^ 0 * (L * (M * K'))) (hsc : 1 ≤ sc) (hNK : sc * K = L ^ 0 * (L * (M * K')))
    (h2ℓ : 2 * ℓ ≤ sc) (hβ : IsTorusBlocks ℓ β)
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (hLo : Odd L) (hMK : M * K = L * (M * K')) (h2M : 2 ≤ L ^ 0 * M) (h2K : 2 ≤ K)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Fin 3 → ZMod K)
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M K x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hφ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hu : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod K) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hΨ : ∀ X ∈ connectedPolymers K, WeightedEven.val _ 1 (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α m 𝒳 bE p₀ wl 𝒳 𝒳 X
            ζ)) :
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              x.1))
          (fun x ↦ chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m Pol 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' ζ))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) :
                ℝ)⁻¹
            (blockPenaltyCoeff L (0 + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
        Complex.exp (-((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) *
            (Fintype.card (Fin 3 → ZMod (M * K')) : ℂ)) +
          ∑ X ∈ Pol, (𝔓 X C + Ed X) + ∑ X ∈ Pol, dE X)) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) :
              ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) (M * K') hT' A' +
              C' +
            chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
              chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          (NormedSpace.exp (∑ X ∈ connectedPolymers K, Ψ X) * NormedSpace.exp u)) := by
  subst hζ hFm hφ
  obtain ⟨Φ, hΦ, hT⟩ := exists_stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_of_det L
    (M * K') hL hρ hμ q αχ εv m Pol 𝔓 bE hp₀ A' C' h₀ h₁ h₂ h hT' e A hA C hC (ζ.1 + ζ.2) hB hF
    Ed dE hD
  have hc : ∀ (r : ℝ) (x : WeightedEven
      (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1),
      ((r : ℂ))⁻¹ • x = r⁻¹ • x := fun r x ↦ by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  have : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (1 : ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | _
      exacts [Real.sqrt_pos.2 (by norm_num), one_pos]⟩
  have hBz : ∀ z, ζ.1 + ζ.2 + weakenedBasisFluctuation (L ^ 0) L M K M K' 0 bE z 1 =
      (fun l ↦ (A z l : ℂ)) + C + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ := fun z ↦ by
    rw [hB, hA, hC]
    exact add_weakenedBasisFluctuation_one_eq_levelZero L hLo hMK h2M h2K bE h₁ h₂ h A' _ _ z
  have key := inv_smul_setIntegral_berezinPartial_eq_exp_sum_mul_exp_levelZero β ℓ ρ μ Γ
    (1 / (L : ℝ)) τ q α m bE p₀ wl h𝒴 ζ _ hΓ₀ hFb hκ he hcS hT3 hsc hNK h2ℓ hβ h𝒳 hLo hMK lblk
    hlblk (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 _
    (fun z ↦ (fun l ↦ (A z l : ℂ)) + C + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) hBz Φ
    (fun z _ ↦ hΦ z) u hu Ψ hΨ
  rw [hT, hc, key]

end LevelZero

end AbelianGauge
