/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroExponentForm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFirstLocality

/-!
# The level-zero step at the choices of the reblocking: the frame theorem in the exponent

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12730–12741), proof l.12819–12841, with the
step identity prop:rg-step-density-identity at `k = 0` (l.10863–10875): the frame theorem of the
level-zero step (`stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero_of_dvd`)
at the polymers `𝒫_0 = connectedPolymers (L K')`, the leg cutoff `L^0 M`, the pair
`ζ₀ = (ζ_L.1 + A_χ, ζ_L.2)` of the scaled outgoing pair `ζ_L`, and the determinant terms
`δE^det(·; ζ_L)`, `E^det(·, ζ_L.2)`; its exponent is put in the form of the OUTPUT density,
`-⟨Ψ̄', D_1(B') Ψ'⟩ + I_1^x[L m, 𝓔⁺](H_1^ph A', 𝒞')`
(`chamberStepInteraction_levelZeroStepActivity_eq_map_gaussianForm_add`): the determinant shift
leaves the scalar and enters the exponent ("All exponents are even and commute", l.12838–12839).

* `ExteriorAlgebra.WeightedEven.exp_add_eq_exp_mul_exp`,
  `ExteriorAlgebra.WeightedEven.smul_exp_mul_exp_mul_exp_eq`: the exponential law of the even
  Grassmann algebra and the scalar algebra of the insertion.
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_exp_add_levelZero_of_det`
  (a REDUCTION, every determinant family `E^d`; its premise `hD`, the determinant quotient in the
  determinant terms of `E^d`, named first, with the premises `hF`, `hΓ₀`, `hFb` and the constants
  of the frame theorem).

At `E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q α_χ` the premise `hD` is the conclusion of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`, in its
frame (one charge ceiling and one cube threshold fixed by `(ρ, L, ε)` before the data of the step,
a mass `μ ∈ [0, 1]`, a real character, the background in `G̃_0`).

Not stated here: that composition as one statement; the identification of the right side with the
input density of level one (`(EX₀)`), `(IN₀)` and the clause l.12739–12741; the premises `hF`,
`hΓ₀`, `hFb` at the step data.

## References

* QED3.tex 31a47c5: l.7730–7732, l.8289–8292, l.10341–10343, l.10863–10875, l.11822–11824,
  l.12730–12741, l.12819–12841.
-/

@[expose] public section

noncomputable section

namespace ExteriorAlgebra.WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis I ℂ M} {w : I → ℝ}
  [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **The exponential law of the even Grassmann algebra** (a commutative Banach algebra):
`exp(x + y) = exp x exp y`. -/
theorem exp_add_eq_exp_mul_exp (x y : WeightedEven b w) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add

/-- **The scalar algebra of the insertion of the exponent** (l.12837–12841: "All exponents are
even and commute"): `(c e^{a+s}) · exp g exp y exp u = (c e^a) · exp(g + (u + (s + y)))` for
scalars `c, a, s`. -/
theorem smul_exp_mul_exp_mul_exp_eq (c a s : ℂ) (g u y : WeightedEven b w) :
    (c * Complex.exp (a + s)) • (NormedSpace.exp g * (NormedSpace.exp y * NormedSpace.exp u)) =
      (c * Complex.exp a) •
        NormedSpace.exp (g + (u + (algebraMap ℂ (WeightedEven b w) s + y))) := by
  have h1 : NormedSpace.exp (g + (u + (algebraMap ℂ (WeightedEven b w) s + y))) =
      NormedSpace.exp g * (NormedSpace.exp u * (Complex.exp s • NormedSpace.exp y)) := by
    rw [exp_add_eq_exp_mul_exp g, exp_add_eq_exp_mul_exp u, exp_algebraMap_add]
  rw [h1, Complex.exp_add]
  simp only [Algebra.smul_def, map_mul]
  ring

end ExteriorAlgebra.WeightedEven

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroFrame

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The level-zero step at the choices of the reblocking, in the exponent of the output
density: a REDUCTION in the determinant family** (QED3.tex 31a47c5 l.12730–12741 at `k = 0`, proof
l.12819–12841, with l.10863–10875). PREMISES, named first: `hD` (the determinant quotient
`det F_0(B) / det F_0(A_χ)` is `exp(∑_X δE^det(X; ζ_L) + ∑_X E^det(X, ζ_L.2))` for the family `E^d`,
l.12819–12825, eq:local-determinant-quotient l.8289–8292 at `k = 0`); `hF` (`F_0(B)` invertible;
the print asserts `det F_0 ≠ 0` in eq:level-zero-covariance l.7730–7732 and states the step
identities whenever `Γ_0(B)` exists, l.10341–10343); `hΓ₀` (`Γ_0(1) = F⁻¹` at the block
integration's `F`, bound by `hFm`; the print's `Γ_0 = F_0⁻¹`, l.7732); `hFb` (eq:rgnl-F-bound
l.11822–11824 at `k = 0`); the constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`, `c_S e_F^{1/4-5ε_F} ≤ 1`.
WEAKER THAN THE PRINT, said first:
those premises; `L ∣ M`, which follows from the print's standing `M = L^m` (l.6072, l.7210,
l.10243); the external scalar of the level-zero density is the family `𝔓` on `𝒫_0`. STATEMENT:
for every even `V` whose value is the evaluated interaction `I_1^x[L m, 𝓔⁺](H_1^ph A', 𝒞')` of
the OUTPUT density (`hV`; such a `V` exists, `u + (∑ δE^det + ∑ Ψ)` by
`chamberStepInteraction_levelZeroStepActivity_eq_map_gaussianForm_add`), `T_0^x` of the level-zero
densities at the photon block fields is
`(det D_1(A'_χ))⁻¹ exp(-L³(ε^v + δε_0^0) n_1 + ∑_{X ∈ 𝒫_0} (𝔓(X, 𝒞'_L) + E^det(X, 𝒞'_L)))`
times `exp(-⟨Ψ̄', D_1(B') Ψ'⟩ + V)`, `B' = H_1^ph A' + 𝒞' + A'_χ`
(`stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero_of_dvd` at
`Pol = 𝒫_0`, `sc = L^0 M`, `K = L K'`, `ζ₀`, and `smul_exp_mul_exp_mul_exp_eq`). -/
theorem stepTransform_chamberLevelZeroDensity_eq_smul_exp_add_levelZero_of_det
    (hL : 1 < L) (hLo : Odd L) (hLM : L ∣ M) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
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
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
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
      Complex.exp (∑ X ∈ connectedPolymers (L * K'),
          determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ) +
        ∑ X ∈ connectedPolymers (L * K'),
          externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2))
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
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
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) (L ^ 0 * M)
      (expLinkC q fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod (L * K')) → ℂ) = Fm⁻¹)
    {κ eF εF : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ₀ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ eF)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (h2ℓ : 2 * ℓ ≤ L ^ 0 * M) (hβ : IsTorusBlocks ℓ β)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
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
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hΨ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α m 𝒳 bE p₀ wl 𝒳 𝒳 X
            ζ₀))
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K'))
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hV : WeightedEven.val _ 1 V =
      chamberStepInteraction ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (chamberPhotonField L (0 + 1) (M * K') hT' A') C') :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
        (fun x ↦ chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 (M * K') q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
          (connectedPolymers (L * K')) 𝔓
          (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
          (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
            ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
        Complex.exp (-((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) *
            (Fintype.card (Fin 3 → ZMod (M * K')) : ℂ)) +
          ∑ X ∈ connectedPolymers (L * K'), (𝔓 X (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
            externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2))) •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
          (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) (M * K') hT' A' +
            C' + chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
              chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))) + V) := by
  have hp₀ : 0 < p₀ := Fact.out
  have hM2 : 2 ≤ M := hL.trans_le (Nat.le_of_dvd (NeZero.pos M) hLM)
  have hT3 : 3 ≤ L ^ 0 * (L * (M * K')) := by
    rw [pow_zero, one_mul]
    calc 3 ≤ 2 * 2 := by norm_num
      _ ≤ L * M := Nat.mul_le_mul hL hM2
      _ ≤ L * (M * K') := Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M (NeZero.pos K'))
  have hsc1 : 1 ≤ L ^ 0 * M := by
    rw [pow_zero, one_mul]
    exact NeZero.pos M
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hMK : M * (L * K') = L * (M * K') := by ring
  have h2M : 2 ≤ L ^ 0 * M := by
    rw [pow_zero, one_mul]
    exact hM2
  have h2K : 2 ≤ L * K' := hL.trans_le (Nat.le_mul_of_pos_right L (NeZero.pos K'))
  have hsum : ζ₀.1 + ζ₀.2 = B := by
    rw [hζ₀, hζ, hB, ← connectionScale_fst_add_snd_add_chamberSeamField_levelZero L (M * K') hT' h
      αχ A' C']
    exact add_right_comm _ _ _
  have H := stepTransform_chamberLevelZeroDensity_eq_inv_det_smul_exp_sum_levelZero_of_dvd L hL hρ
    hμ q αχ εv m (connectedPolymers (L * K')) 𝔓 bE hp₀ A' C' h₀ h₁ h₂ h hT' e _ rfl _ rfl B hB hF
    (fun X ↦ externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2)
    (fun X ↦ determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) hD β ℓ Γ τ α wl ζ₀ hsum
    Fm hFm hΓ₀ hFb hκ he hcS hT3 hsc1 hNK h2ℓ hβ h𝒳 hLo hMK h2M h2K hLM lblk hlblk φ hφ u hu Ψ hΨ
  have hc := chamberStepInteraction_levelZeroStepActivity_eq_map_gaussianForm_add hL e.symm
    (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) hT' h₀ h ρ μ q α αχ A' C' β
    ℓ Γ τ m h𝒳 bE p₀ wl f Ed ζ hζ ζ₀ hζ₀ B hB _ rfl φ hφ Ψ hΨ cube
  have h𝒳c : 𝒳 = connectedPolymers (L * K') :=
    Finset.ext fun X ↦ (h𝒳 X).trans mem_connectedPolymers.symm
  have hVeq : V = u + (algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K'),
      determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
        ∑ X ∈ connectedPolymers (L * K'), Ψ X) := by
    apply WeightedEven.val_injective
    rw [hV, hc, h𝒳c]
    simp only [map_add, AlgHom.commutes, map_sum, hu]
  rw [H, hVeq]
  exact WeightedEven.smul_exp_mul_exp_mul_exp_eq _ _ _ _ _ _

end LevelZeroFrame

end AbelianGauge
