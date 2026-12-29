/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerSideStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPhotonDomainStep

/-!
# The integrated step at level zero on the sides of the tower, on the printed domain

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` and `𝒞' = 0` with the printed
domain hypothesis `A' ∈ Dom_1` of thm:rgnl-current-step (l.12699–12701; `Dom_1` is l.6221–6224,
the carrier's `chamberPhotonDomain`), in the shape in which the iteration of thm:term-density
(l.14173–14194) uses it: the level-one density read on a side `S = M K'` of the tower, the
level-zero density read on the side `L S`.

* `exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_photonDomain` (in
  `AbelianGauge`): `(IN₀)` with the side transport, `𝒞' = 0`, the data of the step built at every
  field and the domain premise `A ∈ Dom_1`, a REDUCTION on the bound of `F` only. The background
  premise of `exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_towerSide`
  is discharged from `A ∈ Dom_1` and `0 ∈ 𝔛_1` (eq:rg-scaled-domain-inclusion l.9540–9546).

## References

* QED3.tex 31a47c5: l.6221–6224, l.9540–9546, l.11822–11824, l.12699–12716, l.14173–14194.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerPhoton

/-- **`(IN₀)` on the sides of the tower at `𝒞' = 0` on the printed domain `A ∈ Dom_1`, a REDUCTION
on the bound of `F`** (QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0`, proof
l.12843–12848, with the domain hypothesis `A' ∈ Dom_1` of l.12699–12701, `Dom_1` of l.6221–6224; the
level-zero step of the iteration l.14173–14194). WEAKER THAN THE PRINT, said first: `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`, at the pair `(A'_L + A_χ, 0)`, with the constants
`κ ≥ 7κ₀ + 7`, `0 ≤ e_F`, `c_S e_F^{1/4-5ε_F} ≤ 1`) is the one named premise; the frame of
`exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_towerSide` (one ceiling
`ē₀` and one threshold `M₀` after `(ρ, L, ε)`; `L ≥ 5`, `0 < ε ≤ 1/200`, `L ∣ M`, `M/L` odd,
`4L < M`, `K' ≥ 13`, `μ ∈ (0, 1]`, a real character, the conditions on `Γ`), with `θ ≥ 0` added; the
external field is `𝒞' = 0` (the trajectory of l.14173–14184 carries `a^{[1]}`); the `y_j^x` are the
carrier's counting Berezin integrals; the data of level one are the output of the exact step, not
those of a trajectory (l.14185–14186 is not stated). DISCHARGED here: the premise on the background
`A'_L + A_χ ∈ R̃_0^-`, from `A ∈ Dom_1` at `e_1 = L^{1/2} q` and `0 ∈ 𝔛_1`
(eq:rg-scaled-domain-inclusion l.9540–9546 with the seam,
`connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain` at `k = 0`, and
`levelZeroStepPair_eq_of_external_zero`); the side condition `q^ε ≤ 1 - L^{-7/8+ε/2}` of that
inclusion is absorbed into the ceiling. STATEMENT: for every field `A` on the side `S` with
`A ∈ Dom_1` (read on `M K'`) the counting Berezin integral of the input density of level one at
`(A read on M K', 0)` is the box integral, for the standard Gaussian of the coordinates, of the
counting Berezin integral of the level-zero density at the block field `A_0^min(A) + Sq_0 ζ` read on
`L^0 (L (M K'))` and `0`. BINDER ORDER: that of the source statement, with `0 ≤ θ` after `θ` and the
premise `A ∈ Dom_1` in place of the background premise. -/
theorem exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_photonDomain
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) → ∀ θ : ℝ, 0 ≤ θ →
      ∀
    (α : ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {κ eF εF : ℝ}
    (_ : 7 * decay₀ + 7 ≤ κ) (_ : 0 ≤ eF)
    (_ : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K'))
    (S : ℕ) [NeZero S] (hS : S = M * K') (hT : L * S = L ^ 0 * (L * (M * K')))
    (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ →
      (∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h
            (linkTransport hS A) + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ,
            (0 : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) →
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
        (linkTransport hS A) 0)) =
      ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2))
          (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓 (linkTransport hT (chamberBlockField L S 0 bE A z))
            0))
        ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
          ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_towerSide
      (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε'
  have hL1 : (1 : ℝ) < L := Nat.one_lt_cast.2 (by omega)
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)
  refine ⟨min ē₀ ē₂, lt_min hē₀ hē₂, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 _ _ _ _
    bE p₀ _ h hT' 𝒳 h𝒳 wl _ _ κ eF εF hκ he hcS lblk hlblk f cube S _ hS hT A hdomA hFbA
  have hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (q ^ ε)).symm.le.trans (H₂ q hq (hqē.trans (min_le_right _ _)))
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hX := zero_mem_differenceDomain_chamber (n := L * L ^ 0) (N := M * K') (ε := ε) hLq
  have hzdom :=
    connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain (k := 0)
      (by omega) hK' hq (by linarith) hθ hc αχ hT' hdomA hX
  have hpair := levelZeroStepPair_eq_of_external_zero L αχ (linkTransport hS A) 0 rfl h hT'
  exact H q hq (hqē.trans (min_le_left _ _)) M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ
    hanti θ α εv m 𝔓 bE p₀ h hT' h𝒳 wl hκ he hcS lblk hlblk f cube S hS hT A
    (Set.mem_of_eq_of_mem (congrArg Prod.fst hpair).symm (Set.mem_prod.1 hzdom).1) hFbA

end LevelZeroTowerPhoton

end AbelianGauge
