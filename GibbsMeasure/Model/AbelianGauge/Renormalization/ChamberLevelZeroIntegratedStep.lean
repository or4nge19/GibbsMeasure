/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDataInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepTransformMarginal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservable

/-!
# The integrated step at level zero

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-integrated-step (l.12710–12716),
`y_1^x(A'; 𝒞') = ∫_{Box_0} dμ_I(ζ) y_0^x(A_0^min(A') + Sq_0 ζ; 𝒞'_L)`, with `y_j^x = ∫ dΨ 𝓕_j^x`;
proof l.12843–12848: "Integrating the outgoing generators and using eq:rg-step-block-marginal
gives eq:rgnl-integrated-step", with the integrability sentence "the analytic density
coefficients are continuous there and thus integrable" (l.12845–12847, l.10703–10705).

* `AbelianGauge.continuous_chamberLevelZeroDensity`: the level-zero density is continuous in the
  real photon field (the reference and the scalar are fixed; no invertibility is needed).
* `AbelianGauge.integrableOn_chamberLevelZeroDensity_chamberBlockField`: the integrand of the
  block marginal at level zero is integrable on the photon box.
* `AbelianGauge.berezin_val_chamberInputDensity_eq_setIntegral_levelZero_of_det_quotient`:
  `(IN₀)`, a REDUCTION on the premises of the exact step at level zero without `hF`.

Not stated here: the integrated step in the abstract token of the iterate
(`towerFineDensity_eq_of_integratedStep`: the normaliser `Λ_1`, the trajectory data, `y_0 = w_N`,
the sides of the tower).

## References

* QED3.tex 31a47c5: l.10688–10705, l.12702–12716, l.12819–12848.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroBox

/-- **The level-zero density is continuous in the real photon field** (QED3.tex 31a47c5
l.10703–10705 at `k = 0`, "all coefficients in eq:rg-step-input-density, including those of its
even Grassmann exponentials, continuous"; l.12845–12847): for every fixed `C`, the map
`A ↦ 𝓕_0^x(A, C)` (`chamberLevelZeroDensity`) into the Banach algebra `WeightedEven` is
continuous. The reference determinant `det(48⁻¹ D_0(A_χ))` and the scalar `-ε^v T³ + ∑ 𝔓` do not
depend on `A`; the matrix `48⁻¹ (∑_i Δ_i(e^{i q (A + C + A_χ)}) + μ + m)` has continuous entries
(the link phases do not vanish); the Gaussian form is linear and the exponential continuous. -/
theorem continuous_chamberLevelZeroDensity (ρ μ : ℝ) (T : ℕ) [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    Continuous fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦
      chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C := by
  have hB : Continuous fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦
      (fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ :=
    ((continuous_pi fun l ↦ Complex.continuous_ofReal.comp (continuous_apply l)).add
      continuous_const).add continuous_const
  have hz : ∀ l, ContinuousOn (fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦
      linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ) l) Set.univ :=
    fun l ↦ ((continuous_linkPhaseC_apply q l).comp' hB).continuousOn
  have hsum : ContinuousOn (fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦
      ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ)) i) Set.univ := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine continuousOn_const.sub (continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ ?_)
    simp only [Matrix.hoppingMatrix_apply]
    by_cases h : chamberNeighbor (ZMod.torusCast T) a.1 i = c.1
    · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      exact (continuousOn_bondPhaseC (ZMod.torusCast T) hz
        (fun _ _ _ ↦ Complex.exp_ne_zero _) a.1 i).mul continuousOn_const
    · simp only [h, ↓reduceIte]
      exact continuousOn_const
  have hX : Continuous fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦
      (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ))
          i + ((μ : ℂ) + m) • 1) :=
    ((continuousOn_univ.1 hsum).add continuous_const).const_smul ((48 : ℂ)⁻¹)
  let G : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) → (ChamberSite T × (Fin 2 ⊕ Fin 2)) → ℂ) →ₗ[ℂ]
      WeightedEven (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
    { toFun := fun f ↦ WeightedEven.gaussianFormEven 1 (Matrix.of f)
      map_add' := fun f g ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_add (WeightedEven.val (Pi.basisFun ℂ
          ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1), WeightedEven.val_gaussianFormEven]
        exact gaussianForm_add (Matrix.of f) (Matrix.of g))
      map_smul' := fun c f ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_smul (WeightedEven.val (Pi.basisFun ℂ
          ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1), WeightedEven.val_gaussianFormEven,
          RingHom.id_apply]
        exact gaussianForm_smul c (Matrix.of f)) }
  have hG := G.toContinuousLinearMap.continuous.comp
    (continuous_pi fun a ↦ continuous_pi fun c ↦ hX.matrix_elem a c)
  have hE : Continuous fun A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ ↦ NormedSpace.exp
      ((G fun a c ↦ ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ))
          i + ((μ : ℂ) + m) • 1)) a c) + 0) :=
    continuous_iff_continuousAt.2 fun A ↦
      (NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp (hG.add continuous_const).continuousAt
  unfold chamberLevelZeroDensity WeightedEven.gaussianDensity
  exact hE.const_smul (_ : ℂ)

/-- **The integrand of the level-zero block marginal is integrable on the photon box** (QED3.tex
31a47c5 l.10703–10705 and l.12845–12847 at `k = 0`, "continuous … and hence integrable"): the
map `ζ ↦ 𝓕_0^x(A_0(ζ), C)`, with `A_0(ζ) = A_0^min(A') + Sq_0 ζ` (`chamberBlockField` at level
zero) moved to the level-zero torus, is integrable on `Box_0 = [-p₀, p₀]^Λ` for the standard
Gaussian of the coordinates, at every radius `p₀` and every `C`: it is continuous
(`continuous_chamberLevelZeroDensity`) on the compact box. -/
theorem integrableOn_chamberLevelZeroDensity_chamberBlockField (L : ℕ) [NeZero L] {M K' : ℕ}
    [NeZero M] [NeZero K'] (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) (p₀ : ℝ) :
    IntegrableOn (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m Pol 𝔓
        (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z)) C)
      (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) :=
  ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    ((continuous_chamberLevelZeroDensity ρ μ _ q αχ εv m Pol 𝔓 C).comp'
      (((linkTransport (ι := Fin 3) h₁).toLinearMap.continuous_of_finiteDimensional).comp'
        (continuous_chamberBlockField L 0 (M * K') bE A'))).continuousOn

end LevelZeroBox

section LevelZeroIntegratedStep

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **`(IN₀)`: the integrated step at level zero, a REDUCTION** (QED3.tex 31a47c5
eq:rgnl-integrated-step l.12710–12716 at `k = 0`; proof l.12843–12848 with
eq:rg-step-block-marginal l.10688–10691). PREMISES, named first: those of
`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient`: `hD`
(the determinant quotient, l.12819–12825), `hΓ₀` (`Γ_0(1) = F⁻¹`, l.7732), `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`), the constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT, said first: those premises; `L ∣ M`, which
follows from the print's standing `M = L^m` (l.6072, l.7210, l.10243); `y_j^x` are the carrier's
counting Berezin integrals (at level zero that of `chamberLevelZeroDensity`, whose integral is the
printed `y_0^x`, `berezin_val_chamberLevelZeroDensity`); the data of level one are the exact
step's output (`ε^{v,+} = L³(ε^v + δε_0^0)`, `m⁺ = L m`, `𝓔⁺`, `𝔓_1`), not those of a trajectory.
The integrability of l.12845–12847 is proved
(`integrableOn_chamberLevelZeroDensity_chamberBlockField`). STATEMENT: `y_1^x(A'; 𝒞') =
∫_{Box_0} dμ_I(ζ) y_0^x(A_0(ζ); 𝒞'_L)`: the counting Berezin integral of the input density of
level one at `(A', 𝒞')` is the box integral, for the standard Gaussian of the coordinates, of the
counting Berezin integral of the level-zero density at the block field
`A_0(ζ) = A_0^min(A') + Sq_0 ζ` and `𝒞'_L`. -/
theorem berezin_val_chamberInputDensity_eq_setIntegral_levelZero_of_det_quotient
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
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (WeightedEven.val _ 1 (
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl
          𝒳 𝒳 𝒳 f Ed)
        A' C')) =
    ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
      berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
          (connectedPolymers (L * K')) 𝔓
          (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
          (connectionScale L (L ^ 0) (M * K') (C', 0)).1))
      ∂(Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        ProbabilityTheory.gaussianReal 0 1) := by
  rw [← stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient hL
    hLo hLM hρ hμ q α αχ εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB Ed ζ hζ hD β ℓ Γ τ h𝒳 wl ζ₀
    hζ₀ Fm hFm hΓ₀ hFb hκ he hcS h2ℓ hβ lblk hlblk φ hφ u hu Ψ hΨ f cube]
  exact berezin_val_stepTransform_one p₀ _ _ L _
    (integrableOn_chamberLevelZeroDensity_chamberBlockField L ρ μ q αχ εv m _ 𝔓 bE h₁ A' _ p₀)

end LevelZeroIntegratedStep

end AbelianGauge
