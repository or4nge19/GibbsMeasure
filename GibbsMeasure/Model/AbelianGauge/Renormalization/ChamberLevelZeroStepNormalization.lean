/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepAssembly
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableOn

/-!
# The step at level zero in the normalisation of the output density (a frame in `E^d`)

QED3.tex 31a47c5 prop:rg-step-density-identity at `k = 0` (proof l.10863–10875: "Normalizing the
photon-box restriction in eq:rg-step-box-normalization adds `-δε_k^0 n_k` to the vacuum term …
Finally eq:rg-step-zero-normalization turns the remaining constant factor into
`det D_{k+1}(0)⁻¹ δZ_k(0)⁻¹`") with the determinant quotient l.12819–12825, in the proof of
thm:rgnl-current-step at level zero (l.12730–12741): the first part of the frame theorem FL3₀,
the level-zero twin of `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_smul_of_
blockTransform_of_det` (FL1; `k ≥ 1`, extracted densities, its premise `hF` on the block
transformation). NOT a statement of the print; (EX₀) and (IN₀) are not stated.

* `AbelianGauge.exp_mul_div_mul_exp_eq_inv_mul_exp`: the scalar algebra of the normalisation.
* `AbelianGauge.exists_stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_of_det` (a FRAME
  theorem in the determinant family; its premise `hD` is named first): `T_0^x` of the level-zero
  densities at the photon block fields is
  `(det D_1(A'_χ))⁻¹ exp(-L³(ε^v + δε_0^0) n_1 + Σ_X (𝔓(X, 𝒞'_L) + E^d(X)) + Σ_X δE^d(X))` times
  `exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩)` times the normalised box integral `μ_I(Box_0)⁻¹ ∫_{Box_0} Φ dμ_I`
  (`Ξ_0` of eq:rg-step-fluctuation-exponent at `k = 0`, before the evaluation of its exponent).

## References

* QED3.tex 31a47c5: l.10522–10525, l.10585–10589, l.10863–10875, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The scalar algebra of the output normalisation** (QED3.tex 31a47c5 l.10863–10875): if
`(det D_0)⁻¹ = (det D_1 · δZ(0))⁻¹`, `δZ(𝒯)/δZ(0) = e^{s}` with `δZ(0) ≠ 0` and `n_0 = L³ n_1`, then
`e^{-ε^v n_0 + P} δZ(𝒯) / det D_0 · e^{-n_1 L³ δ} = (det D_1)⁻¹ e^{-L³(ε^v + δ) n_1 + P + s}`. -/
theorem exp_mul_div_mul_exp_eq_inv_mul_exp {εv P E dEs δ ℓ n₀ n₁ dF dFχ dD₀ dD₁ : ℂ}
    (hD₀ : dD₀⁻¹ = (dD₁ * dFχ)⁻¹) (hFχ : dFχ ≠ 0) (hD : dF / dFχ = Complex.exp (dEs + E))
    (hn : n₀ = ℓ * n₁) :
    Complex.exp (-(εv * n₀) + P) * dF / dD₀ * Complex.exp (-(n₁ * (ℓ * δ))) =
      dD₁⁻¹ * Complex.exp (-(ℓ * (εv + δ) * n₁) + (P + E) + dEs) := by
  have hF : dF = Complex.exp (dEs + E) * dFχ := ((eq_div_iff hFχ).1 hD.symm).symm
  have hexp : Complex.exp (-(ℓ * (εv + δ) * n₁) + (P + E) + dEs) =
      Complex.exp (-(εv * (ℓ * n₁)) + P) * Complex.exp (dEs + E) *
        Complex.exp (-(n₁ * (ℓ * δ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [div_eq_mul_inv, hD₀, hF, hn, mul_inv, hexp]
  linear_combination (Complex.exp (-(εv * (ℓ * n₁)) + P) * Complex.exp (dEs + E) *
    Complex.exp (-(n₁ * (ℓ * δ))) * dD₁⁻¹) * mul_inv_cancel₀ hFχ

section LevelZero

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **The step at level zero in the normalisation of the output density: a FRAME theorem in the
determinant family** (not a statement of the print; QED3.tex 31a47c5 l.10863–10875 at `k = 0`
with l.12819–12825). Its premise, named first: `hD`, the determinant quotient
`δZ_0(𝒯 + A_χ)/δZ_0(A_χ) = det F_0(𝒯 + A_χ)/det F_0(A_χ) = exp(Σ_X δE^d(X) + Σ_X E^d(X))` for the
family `(δE^d, E^d)` (at `E^d = chamberDeterminantTerm … 0` it is route step B4 at level zero,
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift`, in its frame). Weaker
than the print, first: `(EX₀)` is not stated; the box integral is the normalised
`μ_I(Box_0)⁻¹ ∫_{Box_0} Φ dμ_I` of the fluctuation integral `Φ` of the step assembly, before the
evaluation of its exponent (first vertex, `h𝒴₀`, `hFb₀`). The other premise `hF`
(`F_0(𝒯 + A_χ)` invertible) is a PREMISE, not discharged: the print derives it on the domain
(l.10341–10345); here it is assumed at the given `(A', 𝒞')` and witnessed at `A' = 0`, `𝒞' = 0`
only (label RV124-i of the step assembly). The integrability of the fluctuation integral
`ζ ↦ Φ(ζ)` over the box is not stated (print l.10703–10705). Label FRAME (review RV124, part E3).
Statement: at the step data of `(EX₀)`, for `ρ > 0`, `μ > 0`
and a box radius `p₀ > 0`, `T_0^x 𝓕_0` at the photon block fields is
`(det D_1(A'_χ))⁻¹ exp(-L³(ε^v + δε_0^0) n_1 + Σ_X (𝔓(X, 𝒞'_L) + E^d(X)) + Σ_X δE^d(X))` times
`exp(-⟨Ψ̄', D_1(𝒯') Ψ'⟩)` times the normalised box integral (`D_1` the operators of the OUTPUT
density, `n_1 = |(ℤ/N)³|`, `δε_0^0 = sliceBoxEnergy`). Proof: the step assembly
(`exists_stepTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral`), route step A5
(`pi_gaussianReal_box_toReal_eq_exp_step`), the zero normalization at level zero
(`inv_det_levelZero_chamberSeamField_eq`) and `hD`. -/
theorem exists_stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_of_det (hL : 1 < L)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h₁ : L * N = L ^ 0 * (L * N))
    (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (A : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℝ)
    (hA : A = fun ζ l ↦ (L : ℝ) ^ (1 / 2 : ℝ) * linkTransport h₂ (lineLandauMinimizer L N 1 A') l +
      linkTransport h₁ (chamberBlockFluctuation L N 0 bE ζ) l)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hC : C = (connectionScale L (L ^ 0) N (C', 0)).1)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det)
    (Ed dE : Finset Cb → ℂ)
    (hD : (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det /
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
            (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
            (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q (chamberSeamField (L ^ 0 * (L * N)) αχ)
            (siteCast h₀ v.1))
        (1 / (L : ℝ))).det =
      Complex.exp (∑ X ∈ Pol, dE X + ∑ X ∈ Pol, Ed X)) :
    ∃ Φ : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) →
        WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      (∀ ζ, WeightedEven.val _ 1 (Φ ζ) =
        berezinPartial (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) (IsNilpotent.exp (gaussianForm 1)) *
            ExteriorAlgebra.map (LinearMap.inl ℂ _
                (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
                pairMap (((48 : ℂ)⁻¹ • ChamberDirac.terminalFineMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))⁻¹ᵀ) 1 +
              LinearMap.inr ℂ (((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
                _ ∘ₗ
                ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
                  (1 / (L : ℝ)))ᵀ
                  (ChamberDirac.terminalFieldMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
                    fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
                  (1 / (L : ℝ)))ᵀ))
            (WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1
              ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N)))
                chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A ζ l : ℂ)) + C +
                  chamberSeamField (L ^ 0 * (L * N)) αχ)) i + ((μ : ℂ) + m) • 1) -
                (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N)))
                  chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))))))) ∧
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
          (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 N q A')
          (fun ζ ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
            (linkTransport h₁ (chamberBlockField L N 0 bE A' ζ))
            (connectionScale L (L ^ 0) N (C', 0)).1) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L (0 + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
        Complex.exp (-((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb N p₀ : ℂ)) *
            (Fintype.card (Fin 3 → ZMod N) : ℂ)) +
          ∑ X ∈ Pol, (𝔓 X C + Ed X) + ∑ X ∈ Pol, dE X)) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (0 + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          ((((Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
              ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal :
                ℂ)⁻¹ •
            ∫ ζ in (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀), Φ ζ ∂(Measure.pi
              fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
                ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨Φ, hΦ, hT⟩ := exists_stepTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral
    L N hL ρ μ q αχ εv m Pol 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e A hA C hC B hB hF
  refine ⟨Φ, hΦ, ?_⟩
  have hbox := (pi_gaussianReal_box_toReal_eq_exp_step (L := L) (κb := κb) N hp₀).1
  have hr : (((Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal : ℂ) =
      Complex.exp (-((Fintype.card (Fin 3 → ZMod N) : ℂ) *
        ((L : ℂ) ^ 3 * (sliceBoxEnergy (Fin 3) L κb N p₀ : ℂ)))) := by
    simp only [hbox, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  have hr0 : (((Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal : ℂ) ≠
      0 := by
    rw [hr]
    exact Complex.exp_ne_zero _
  have hn : ((L ^ 0 * (L * N) : ℕ) : ℂ) ^ 3 =
      (L : ℂ) ^ 3 * (Fintype.card (Fin 3 → ZMod N) : ℂ) := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [hT, mul_smul_comm, smul_smul]
  congr 1
  refine (eq_mul_inv_iff_mul_eq₀ hr0).2 ?_
  rw [hr, Finset.sum_add_distrib]
  exact exp_mul_div_mul_exp_eq_inv_mul_exp
    (inv_det_levelZero_chamberSeamField_eq L N hL hT' h₀ h e hρ hμ q αχ)
    (isUnit_det_terminalFineMaps_levelZero_chamberSeamField L N h₀ hρ hμ q αχ).ne_zero hD hn

/-- **Witness of the domain premise of the step at level zero** (prop:rg-step-real-inverses
l.10297–10302): at `A' = 0`, `𝒞' = 0` the background `𝒯 + A_χ` of the step is the boundary
character, and `F_0(A_χ) = D_0(A_χ) + b_L 𝒜_0♯ 𝒜_0` is invertible for `ρ > 0`, `μ > 0` (the
premise `hF` of `exists_stepTransform_chamberLevelZeroDensity_eq_smul_exp_mul_setIntegral` and
`exists_stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_of_det` with its equation `hB`). -/
theorem isUnit_det_terminalFineMaps_levelZero_step_zero (h₀ : L ^ 0 * (L * N) = L * N)
    (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N) {ρ : ℝ} (hρ : 0 < ρ) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h 0 +
      (connectionScale L (L ^ 0) N (0, 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ) :
    IsUnit (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
        fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det := by
  subst hB
  have hB0 : (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h 0 +
      (connectionScale L (L ^ 0) N (0, 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ =
      chamberSeamField (L ^ 0 * (L * N)) αχ := by
    have hz : chamberPhotonField L (0 + 1) N h 0 = 0 := by
      funext l
      simp only [chamberPhotonField, map_zero, Pi.zero_apply, Complex.ofReal_zero]
    have hc : (connectionScale (ι := Fin 3) L (L ^ 0) N (0, 0)).1 = 0 := by
      funext l
      simp only [connectionScale, Pi.zero_apply, mul_zero]
    rw [hz, hc, smul_zero, zero_add, zero_add]
  rw [hB0]
  exact isUnit_det_terminalFineMaps_levelZero_chamberSeamField L N h₀ hρ hμ q αχ

end LevelZero

end AbelianGauge
