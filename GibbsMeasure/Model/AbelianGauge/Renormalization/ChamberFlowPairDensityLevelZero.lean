/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairDensityStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeLevelZero

/-!
# The level-zero step onto the native density of level one, at the density level

QED3.tex 31a47c5 eq:rgnl-exact-step at `k = 0` (l.12702–12706, data l.12730–12741) along the
first identity of the iteration in the proof of thm:term-density (l.14173–14189), and
QED3_supplement.tex l.4968–4983 (Step 1 of the proof of Proposition 6.3, the factor `𝐓_0 𝓕_0`).
The carrier states the level-zero step onto the native density of level one for the Berezin
integrals (`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`); this
file states it for the densities themselves, as elements of the even algebra, with the native
density of level one read at a coarse side given by an equation (the reading of
`ChamberFlowPairDensityStep`).

* `exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity`: the exact step
  at level zero with the bound of `F` supplied and the data of the step built.
* `exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_rate`: the output
  density of the level-zero step is the native density of level one read at the output side.
* `AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform`: the
  native density of level one read at a side `S` is the level-zero block transformation of the
  level-zero density at the print's level-zero data.
* the `_of_le` forms of the last two: the window asked below a level `0 < n ≤ k_*` only (the print's
  `|m_j| ≤ w_j` for `j < k`, QED3_supplement.tex l.4977).

## References

* QED3.tex (31a47c5): eq:rgnl-exact-step (l.12702–12706), l.12730–12741, l.11822–11824,
  l.13421, l.13520–13531, l.13612–13613, thm:term-density (proof l.14173–14189).
* QED3_supplement.tex: Proposition 6.3, proof, Step 1 (l.4968–4983).
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace Filter Topology

namespace AbelianGauge

open Extraction Polymer SimpleGraph CubicalCell

/-- **The exact step at level zero with the bound of `F` supplied and the data of the step built**
(QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step l.12702–12706 for
`A' ∈ Dom_1` and `𝒞' ∈ 𝔛_1`, l.12699–12701, with the data l.12730–12741; eq:rgnl-F-bound at
`k = 0`, l.11822–11824, supplied): `exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_
levelZero` with its data binders (the total connection `B`, the pair `ζ₀`, the block map `φ`, the
mass part `u` and the polymer parts `Ψ`, each given there by an equation) built here; the same
frame, the same order of constants (every sufficiently large power `M` of `L`, then a charge
ceiling depending on `M`) and the same hypotheses otherwise. The density form of the second
conjunct of `exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_
externalField` at `S = M K'`; its first conjunct (the pair of the step in the domain of the
supply) does not involve the densities and is not repeated. -/
theorem exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (p : ℝ) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧ ∀ (K' : ℕ) [NeZero K'],
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) →
      ∀
    (α : ℝ) (_ : 0 ≤ α) (εv m : ℂ) (_ : ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (p₀ : ℝ) [Fact (0 < p₀)] (_ : p₀ = (-Real.log q) ^ p)
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (_ : ∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex g).1)
    (_ : A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ)
    (_ : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X : Finset (Fin 3 → ZMod (L * K')) ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
                torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ
              (1 / (L : ℝ)) (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
                ZMod.torusLift) q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m
          𝒳 bE p₀ wl 𝒳 𝒳 𝒳 f (chamberDeterminantTerm ρ L M K' 0 μ q αχ))
        A' C' := by
  filter_upwards [exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero
    (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p] with M HM
  intro hM0
  obtain ⟨ē, hē, H⟩ := @HM hM0
  refine ⟨ē, hē, fun q hq hqē ↦ ⟨(H q hq hqē).1, ?_⟩⟩
  intro K' _ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 _ _ _ _ p₀ _ hp₀ A' C' h₀ h₁ hT'
    𝒳 h𝒳 wl _ _ hwl hdomA hC' lblk hlblk f cube
  have h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K') := by ring
  have h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')) := h₁
  have e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')) := by rw [pow_zero, mul_one, one_mul]
  obtain ⟨B, hB⟩ : ∃ B :
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ,
      B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ :=
    ⟨_, rfl⟩
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ :
      ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      φ =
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
        (1 / (L : ℝ)))ᵀ) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u :
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))) :=
    ⟨⟨ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))),
      ExteriorAlgebra.map_mem_even φ (ExteriorAlgebra.gaussianForm_mem_even _)⟩, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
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
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀) :=
    ⟨fun X ↦ ⟨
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
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀), ExteriorAlgebra.map_mem_even _ (by
      unfold levelZeroFluctuationLogarithm
      exact fluctuationActivity_mem_even _ _ _ _ _ _ _ _ _ _)⟩, fun X _ ↦ rfl⟩
  exact (H q hq hqē).2 K' hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α hα εv m hm 𝔓 p₀ hp₀ A' C' h₀ h₁
    h₂ h hT' e B hB h𝒳 wl hwl ζ₀ hζ₀ hdomA hC' lblk hlblk φ hφ u hu Ψ hΨ f cube

/-- **The output density of the level-zero step is the native density of level one, with the
window asked below a level `n ≥ 1` only** (QED3_supplement.tex 4c4750b l.4977; QED3.tex 31a47c5
l.13603–13605): the statement of
`exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_rate` for a mass
sequence in the window below a level `0 < n ≤ k_*` only; same frame, binders, hypotheses and
weaker-than-print items. Proof: as at the stop, with the activity identification at the level `n`
(`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le`). The statement at the
stop is the case `n = k_*`. -/
theorem exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ μ : ℕ → ℝ, (∀ i < n,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      0 < n →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α,
      ∀ h𝓔 : ∀ Y ζ,
            reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberInputDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
          (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
          (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)
          h𝓔 A' 0 =
        chamberInputDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L ^ (0 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A' 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le hρ hρ1 L hL
    hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop nl hnl μ hμ hn0 h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ := (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop nl hnl μ hμ).2.1 hn0
    h
  intro μk αχ' εv ms 𝔓 𝔓' h𝔓 A' hA' h𝓔
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact activityLegWeight_pos hw₁ hw₂ _⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hdom := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L (0 + 1)
    (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (L * L ^ 0) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA'
  have hside := chamberInputDensity_castSide ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
    (pow_succ' L 0).symm
    (show L ^ m * chamberFlowSide L m T K 0 =
        L * (L ^ m * chamberFlowSide L m T K (0 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
        Real.exp (-depthLogCharge L vK (K - (0 + 1))) by
      have hs : K = K - (0 + 1) + 1 := by omega
      rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
        ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
    (show L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) F αχ' εv ms 𝔓 𝔓' h𝔓 A'
  refine (chamberInputDensity_congr_of_apply_eq ρ μk L (0 + 1)
    (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
      L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' 0 rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans
        (restrictFamily_apply _ _ X ⟨_, hdom⟩))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (0 + 1) ↦
      chamberInputDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
        (L ^ (0 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (fun y ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) y.1)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x)) A' 0)
      hcast.symm

/-- WEAKER than the print, said first: only the ACTIVITY part of "Its coupling maps are the actual
trajectory maps" (l.14185–14186) is stated, at the first step `j = 0`. FREE DATA: the reference
mass `μ_k`, the output character `α_χ'`, the vacuum `ε^v` and the mass `m_s` (complex) are arbitrary
and the same on both sides; the external families are TWO families, `𝔓` on the output side of the
level-zero step and `𝔓'` on the native side of level `1`, tied only by
`∑_X 𝔓'(X, 0) = ∑_X 𝔓(X, 0)`; both densities are read at the zero external connection only, at a
background of `Dom_1`. The data of the level-zero step, the frame and the hypotheses on `L` are
those of `exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_
rate`.

**The output density of the level-zero step is the native density of level one, read at the
output side** (QED3.tex 31a47c5 thm:term-density, proof l.14185–14186 at `j = 0`, the step's
activity l.12730–12734, the level-zero data l.13587–13588): for every background `A' ∈ Dom_1` on
the output torus of the level-zero step, the input density of level `1` on the output side
`L^m K'_0` with the activity `𝓛δE_0^det + E_0^*(μ_0, ·)` of the step equals the input density of
level `1` with the fine torus `L^1 (L (L^m K'_1))`, the cube map, polymers and family `𝔓'` of that
level and the activity `𝓔_1` of the pair trajectory, on the same coarse side `L^m K'_0`, at `A'`
and the zero external connection, as elements of the even algebra. The density twin of
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`;
proof as there, with `chamberInputDensity_congr_of_apply_eq` and `chamberInputDensity_castSide`. -/
theorem exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α,
      ∀ h𝓔 : ∀ Y ζ,
            reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberInputDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
          (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
          (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)
          h𝓔 A' 0 =
        chamberInputDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L ^ (0 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A' 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le hρ hρ1 L
      hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl μ hμ⟩

/-- WEAKER THAN THE PRINT, said first: the external family of level one is a PARAMETER (one member
of a family `𝔓_i` vanishing at the zero connection, l.13612–13613) and the level-zero family is
`0` (the print's `𝔓_0 = 0`, l.13520); both sides are read at the zero external connection. The
masses and vacua are the produced ones from `(m_in, ε_in^v)`, and the window `|m_i| ≤ e_i^{3/4-8ε}`
below a level `0 < n ≤ k_*` is a PREMISE (the print's `|m_j| ≤ w_j` for `j < k`,
QED3_supplement.tex l.4977). The frame is
that of `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral` (`p₀` fixed
before the threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales).

**The level-zero step onto the native density of level one, at the density level** (QED3.tex
31a47c5 eq:rgnl-exact-step at `k = 0`, l.12702–12706, along thm:term-density, proof
l.14185–14189, at `a = 0`; QED3_supplement.tex l.4981, the factor `𝐓_0 𝓕_0`): for every side `S`
with `S = L^m K'_0` and `S = L (L^m K'_1)` and every `A ∈ Dom_1` on `S`, the native density of level
one read at `S` (the input density with the fine torus `L (L (L^m K'_1))`, the reference mass
`L m̄_K`, the charge `e_1`, the character `π/e_1`, the produced vacuum `ε^v_1` and mass `m_1`, the
family `𝔓_1` and the pair activity `𝓔_1`, with the coarse side `S`) at `A` equals the level-zero
block transformation (radius `v̂_K^{p₀}`, charge `e_0`, character `π/e_0`, zero external
connection) of the level-zero density at `(m̄_K, e_0, π/e_0, ε_in^v, m_in)`, the connected
polymers and the zero family, on the fine torus `L^0 (L S)`, at the photon block fields
`A_0^min(A) + Sq_0 ζ` — as elements of the even algebra over the sites of `S`. The density twin of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`. Proof: the exact
step at level zero
(`exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity`) at the
trajectory's level-zero data, its output read as the native density of level one
(`exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le`), the
reblocked determinant shift a scalar (`reblockFamily_algebraMap`), then the slots: `L^1 m̄_K`,
the character (l.13421), the vacuum `chamberFlowPairVacuum_one`, the mass
`chamberFlowPairProduced_fst_one`. HYPOTHESES ON `L`: odd, and the print's condition
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone (`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ n, n ≤ stopLevel L m r T K vK → 0 < n → ∀ mIn εIn : ℝ, (∀ i < n,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (h₀ : L ^ 0 * (L * S) = L * S) (h₁ : L * S = L ^ 0 * (L * S))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1) S
          (L ^ (0 + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK K ^ p0)
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ torusBlockIndex L S (siteCast h₀ x.1))
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ chamberStepBlockPhase L 0 S
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A 0 (siteCast h₀ x.1))
          (1 / L) L (chamberStepOutgoingPhase L 0 S (Real.exp (-depthLogCharge L vK K)) A)
          (fun z ↦ chamberLevelZeroDensity ρ (depthMass L mbar K) (L ^ 0 * (L * S))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
            (linkTransport h₁ (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) S (0, 0)).1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  have hL1 : 1 < L := by omega
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    Filter.eventually_map.1
      (exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity
        (κb := κb) (G := Unit) hρ hρ1 L hL hL5 hε hεbar bE hα0 hα1 p0)] with m H1m H2m
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := @H2m ⟨pow_ne_zero m (NeZero.ne L)⟩
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop
    nl hnl hnl0 mIn εIn hμ 𝔓 h𝔓 S _ hS hS' h₀ h₁ A hA ↦ ?_⟩
  subst hS
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hTs hKs
  have ht : 0 < stopLevel L m r T K vK := hdat.1
  have h0d := hdat.2.2.1 0 ht
  have hlog : 0 < depthLogCharge L vK K :=
    (zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)
  have h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) :=
    ⟨hL1, hlog, h0d.1, h0d.2⟩
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
      Real.exp (-depthLogCharge L vK (K - (0 + 1))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hc : ∀ (n₁ n₂ : ℕ)
      (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0))
      (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0)) (e : ℝ), n₁ = n₂ →
      chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₁ h₁ (L ^ m) e ε α =
        chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₂ h₂ (L ^ m) e ε α := by
    intro n₁ n₂ h₁ h₂ e h
    subst h
    rfl
  have hA' : A ∈ chamberPhotonDomain L (0 + 1)
      (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α := by
    have hce := hc (L ^ (0 + 1)) (L * L ^ 0) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hA
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact activityLegWeight_pos hw₁ hw₂ _⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have he0 : Real.exp (-depthLogCharge L vK K) ≤ ē₂ := by
    have h0le := exp_neg_depthLogCharge_le_of_le_stopLevel (m := m) (r := r) (T := T) (K := K)
      (vK := vK) hL1.le (Nat.zero_le (stopLevel L m r T K vK))
    rw [Nat.sub_zero] at h0le
    exact h0le.trans (hstop.trans (min_le_right _ _))
  obtain ⟨-, HEB⟩ := H2 _ he he0
  have hK13 : 13 ≤ chamberFlowSide L m T K 0 := by
    have hexp : T + (K - 0) - m - 1 ≠ 0 := by omega
    exact hL13.trans (le_self_pow (by omega) hexp)
  have hμ0 : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      ((div_le_one (by exact_mod_cast pow_pos (NeZero.pos L) _)).2
        (by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)))
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have hm : ‖((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn 0).1 : ℂ)‖ ≤
      8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    have h0 := hμ 0 hnl0
    rw [Nat.sub_zero] at h0
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.rpow_nonneg he.le (3 / 4 - 8 * ε)]
  have hp0eq : depthLogCharge L vK K ^ p0 =
      (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0 := by
    rw [Real.log_exp, neg_neg]
  let lblk : (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
      NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K 0) :=
    fun Υ ↦ cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0)
      (sliceBasisPoints_nonempty (L := L) Υ).choose
  have hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (L ^ m * chamberFlowSide L m T K 0) Υ,
      cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0) x = lblk Υ :=
    fun Υ ↦ ⟨_, sliceBasisPoints_subset_sliceBasisSites Υ
      (sliceBasisPoints_nonempty (L := L) Υ).choose_spec, rfl⟩
  have HE := HEB (chamberFlowSide L m T K 0) hK13 (depthMass L mbar K) hμ0 hμ1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ by rw [exp_I_mul_ofReal_mul_ofReal_pi_div he.ne']; norm_num)
    chamberGammaFive isHermitian_chamberGammaFive chamberGammaFive_mul_self hanti α hα0 (εIn : ℂ)
    ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn 0).1 : ℂ) hm (fun _ _ ↦ 0)
    (depthLogCharge L vK K ^ p0) hp0eq A 0 h₀ h₁ (by ring) (fun _ ↦ mem_connectedPolymers)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl) hA' (zero_mem_differenceDomain_chamber hpos) lblk hlblk 0
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
  have h0 : (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0)
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
        (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  have S1 := H1 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_left _ _))
    nl hnl (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ hnl0 h
    ((L : ℝ) * depthMass L mbar K)
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    ((L : ℂ) ^ 3 * ((εIn : ℂ) + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
      (depthLogCharge L vK K ^ p0) : ℂ)))
    ((L : ℂ) * ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn 0).1 : ℂ))
    (fun (Y : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)))
        (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
          (Fin 3) → ℂ) ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0) with
          X.image (torusCoarse L (chamberFlowSide L m T K 0)) = Y,
        ((fun _ _ ↦ (0 : ℂ)) X (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0)
            (C'', 0)).1 +
          externalDeterminant (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K 0) 0
            (depthMass L mbar K) (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X
            (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C'', 0)).1))
    (𝔓 (0 + 1))
    (by simp only [h0, h𝔓, externalDeterminant, sub_self, add_zero, Finset.sum_const_zero])
    A hA' (fun Y ζ ↦ by apply levelZeroStepActivity_mem_even)
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ →
      chamberInputDensity ρ μ₁ L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L ^ (0 + 1) * L ^ m) (by rw [← hS'])
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        chamberInputDensity ρ μ₂ L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L ^ (0 + 1) * L ^ m) (by rw [← hS'])
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  have e1 : (L : ℝ) ^ (0 + 1) * depthMass L mbar K = (L : ℝ) * depthMass L mbar K := by ring
  have e2 : (fun _ : Set.powersetCard (Fin 3) 1 ↦
      Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1)))) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) • fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K) := by
    funext I
    have h := pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h
  have e3 : (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ) =
      (L : ℂ) ^ 3 * ((εIn : ℂ) + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0) : ℂ)) := by
    exact_mod_cast chamberFlowPairVacuum_one ρ L m T K vK ε α κd bE mbar p0 mIn εIn
  have e4 : ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ) =
      (L : ℂ) * (mIn : ℂ) := by
    exact_mod_cast chamberFlowPairProduced_fst_one ρ L m T K vK ε α κd bE mbar p0 mIn
  refine Eq.trans ?_ ((S1.symm.trans ?_).trans HE.symm)
  · exact hcongr _ _ _ _ _ _ _ _ e1 e2 e3 e4
  · apply chamberInputDensity_congr_of_apply_eq
    · rfl
    · intro X
      simp only [reblockFamily_algebraMap, one_div]

/-- **The level-zero step onto the native density of level one, at the density level**: the
statement of `exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le`
at `n = k_*`, the window below the stop (QED3_supplement.tex l.4977, l.4981); same frame,
binders, hypotheses and weaker-than-print items. -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (h₀ : L ^ 0 * (L * S) = L * S) (h₁ : L * S = L ^ 0 * (L * S))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1) S
          (L ^ (0 + 1) * L ^ m) (by rw [hS'])
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK K ^ p0)
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ torusBlockIndex L S (siteCast h₀ x.1))
          (fun x : ChamberSite (L ^ 0 * (L * S)) ↦ chamberStepBlockPhase L 0 S
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) A 0 (siteCast h₀ x.1))
          (1 / L) L (chamberStepOutgoingPhase L 0 S (Real.exp (-depthLogCharge L vK K)) A)
          (fun z ↦ chamberLevelZeroDensity ρ (depthMass L mbar K) (L ^ 0 * (L * S))
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
            (linkTransport h₁ (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) S (0, 0)).1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le hρ hρ1 L
      hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m H
  obtain ⟨ē, hē, H'⟩ := H
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop mIn εIn hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop _ le_rfl
      (chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num)
        (four_pow_le_and_le_rpow_of_flowParameter hLfl).1) hL (zero_lt_one.trans_le hvK) hscale
        h31 hTs hKs).1 mIn εIn hμ⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_pow_chargeCeiling_stepTransform_levelZeroDensity_eq_chamberInputDensity

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_rate

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_levelZeroStep_eq_flowPairActivity_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_one_eq_stepTransform_of_le
