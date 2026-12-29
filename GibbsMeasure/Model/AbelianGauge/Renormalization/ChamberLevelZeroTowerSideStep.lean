/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroJointStepFrame
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroIntegratedStep

/-!
# The integrated step at level zero on the sides of the tower

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` and `𝒞' = 0`, in the shape in
which the iteration of thm:term-density (l.14173–14194) uses it: the level-one density read on a
side `S = M K'` of the tower, the level-zero density read on the side `L S`, at every field of the
domain, in the frame of the exact step at level zero in which the determinant quotient and the
covariance are discharged.

* `AbelianGauge.levelZeroStepPair_eq_of_external_zero`: at `𝒞' = 0` the pair of the level-zero
  step is `(A'_L + A_χ, 0)`.
* `exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_towerSide` (in
  `AbelianGauge`): `(IN₀)` with the side transport, `𝒞' = 0` and the data of the step built at
  every field, a REDUCTION on the bound of `F` and the domain of the background at every field.

## References

* QED3.tex 31a47c5: l.10444–10454, l.11580–11582, l.11822–11824, l.12710–12716, l.12746,
  l.12843–12848, l.14173–14194.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerSide

/-- **The pair of the level-zero step at a vanishing external field** (QED3.tex 31a47c5 l.12746,
`B = A + 𝒞` with `A = 𝒜'_L`; eq:rg-connection-scaling l.10444–10454 at `k = 0`): at `𝒞' = 0` the
pair `ζ₀ = (ζ_L.1 + A_χ, ζ_L.2)` of `ζ = (H_1^ph A', 𝒞')` is `(L^{1/2} H_1^ph A' + A_χ, 0)`: the
scaled external field vanishes and the first entry is the background of the block integration. -/
theorem levelZeroStepPair_eq_of_external_zero (L : ℕ) [NeZero L] {M K' : ℕ} [NeZero M] [NeZero K']
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) (hC : C' = 0)
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')) :
    (((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ, 0) := by
  subst hC
  have h2 : (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A',
      (0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))).2 = 0 := by
    funext l
    simp [connectionScale]
  have h0 : (connectionScale L (L ^ 0) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  have hs := levelZeroStepPair_fst_add_snd_eq L αχ A' 0 h hT' _ rfl _ rfl _ rfl
  rw [h0, add_zero] at hs
  refine Prod.ext ?_ h2
  simp only [h2, add_zero] at hs
  exact hs

/-- Label RV138-f. REDUCTION ON hFb IN A FRAME THAT IS NOT THE PRINT'S ORDER OF CONSTANTS. The frame
binds one charge ceiling ē₀ and one cube floor M₀ after (ρ, L, ε), before the charge q and the cube
side M. QED3.tex 31a47c5 chooses M, a large power of L (l.20912–20921), before the charge ceiling
(l.20847–20849, l.21145–21148), and its charge conditions contain M (3Me^ε ≤ 1, 96M³e^{1/4} ≤ 1,
88M³e^{1/4−6ε} ≤ 1, l.11252–11258; 'All are imposed by the fixed choice of the charge ceiling',
l.11268). The premise hFb is supplied on the carrier only below a ceiling that depends on M:
exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives it for a basis bE, 0 ≤ θ < 1 and p
fixed first, every sufficiently large power M of L and 0 < q ≤ ē(M), at κ = 9κ₀ + 7, e_F = q, ε_F =
ε, the printed weight h_0/4, the printed radius p₀ = (−log q)^p, ‖m‖ ≤ 8q^{3/4−8ε}, μ ≥ 0, α ≥ 0.
With no premise on F this statement is therefore known at those data and at q ≤ min(ē₀, ē(M)) only
[TowerSideStep:103: no statement at 375d52a4 applies it with the premise supplied]. For ē(M) < q ≤
ē₀, for M not a power of L, for θ ≥ 1, another weight, radius or mass slot, no statement supplies
hFb and it is not shown that hFb holds: the uniformity of ē₀ in M is a property of the reduction,
not of the exact step.
**`(IN₀)` on the sides of the tower at `𝒞' = 0`, a REDUCTION on the bound of `F` and the
domain of the background at every field** (QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716
at `k = 0`, proof l.12843–12848; the level-zero step of the iteration l.14173–14194). PREMISES at
every field `A`, named first: the background `A'_L + A_χ` of `A' = A` read on the side `M K'`
lies in `R̃_0^-` (prop:rgnl-finite-locality l.11580–11582), and `hFb` (eq:rgnl-F-bound
l.11822–11824 at `k = 0`) at the pair `(A'_L + A_χ, 0)`, with the constants `κ ≥ 7κ₀ + 7`,
`0 ≤ e_F`, `c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT, said first: the frame of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain` (one ceiling
`ē₀` and one threshold `M₀` after `(ρ, L, ε)`; `L ≥ 5`, `0 < ε ≤ 1/200`, `L ∣ M`, `M/L` odd,
`4L < M`, `K' ≥ 13`, `μ ∈ (0, 1]`, a real character, the conditions on `Γ`); the external field is
`𝒞' = 0` (the trajectory of l.14173–14184 carries `a^{[1]}` with `(a^{[1]})_L = a^{[0]}`); the
`y_j^x` are the carrier's counting Berezin integrals; the data of level one are the output of the
exact step (`ε^{v,+} = L³(ε^v + δε_0^0)`, `m⁺ = L m`, `𝓔⁺`, `𝔓_1`), not those of a trajectory
(l.14185–14186 is not stated); the domain premise is on the background, not `A ∈ Dom_1`.
SUPPLIED here: the side transport (a free side `S = M K'`, the level-one density read through
`linkTransport` along `S = M K'`, the level-zero density read on `L S` through `linkTransport`
along `L S = L^0 (L (M K'))`); the vanishing external field (`levelZeroStepPair_eq_of_external_zero`
and `𝒞'_L = 0`); the data of the step at every field (`B`, `ζ₀`, `F`, `φ`, the Gaussian lift `u`
and the logarithms `Ψ`, by `ExteriorAlgebra.map_mem_even`, `ExteriorAlgebra.gaussianForm_mem_even`,
`fluctuationActivity_mem_even`). STATEMENT: for every field `A` on the side `S` the counting
Berezin integral of the input density of level one at `(A read on M K', 0)` is the box integral,
for the standard Gaussian of the coordinates, of the counting Berezin integral of the level-zero
density at the block field `A_0^min(A) + Sq_0 ζ` read on `L^0 (L (M K'))` and `0`. BINDER ORDER:
that of the frame, then the data, then `S`, `hS`, `hT`, `A`. -/
theorem exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_towerSide
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) → ∀ θ : ℝ,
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
      (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h
          (linkTransport hS A) + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ ∈
        splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
        ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
        (connectionThreshold q ε 2) (connectionThreshold q ε 3) →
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
    exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain (κb := κb)
      (G := G) hρ hρ1 L hLo hL5 hε hε'
  refine ⟨ē₀, hē₀, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ α εv m 𝔓 _ _ _ _
    bE p₀ _ h hT' 𝒳 h𝒳 wl _ _ κ eF εF hκ he hcS lblk hlblk f cube S _ hS hT A hdomA hFbA
  obtain ⟨A', hA'⟩ : ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
      A' = linkTransport hS A := ⟨_, rfl⟩
  rw [← hA'] at hdomA hFbA ⊢
  obtain ⟨C', hC'⟩ : ∃ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ,
      C' = 0 := ⟨_, rfl⟩
  have h₀ : L ^ 0 * (L * (M * K')) = L * (M * K') := by rw [pow_zero, one_mul]
  have h₁ : L * (M * K') = L ^ 0 * (L * (M * K')) := h₀.symm
  have h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')) := h₁
  have e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')) := by rw [pow_zero, mul_one, one_mul]
  have hpair := levelZeroStepPair_eq_of_external_zero L αχ A' C' hC' h hT'
  obtain ⟨B, hB⟩ : ∃ B :
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ,
      B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ :=
    ⟨_, rfl⟩
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ₀ = ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ, 0) := ⟨_, rfl⟩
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
  have key := H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ α εv m 𝔓 bE p₀
    A' C' h₀ h₁ h₂ h hT' e B hB h𝒳 wl ζ₀ (hζ₀.trans hpair.symm)
    (by rw [hζ₀]; exact Set.mk_mem_prod hdomA (zero_mem_differenceDomain_chamber hq))
    (by rw [hζ₀]; exact hFbA) hκ he hcS lblk hlblk φ hφ u hu Ψ hΨ f cube
  subst hC'
  have hc0 : (connectionScale L (L ^ 0) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  rw [← key, hc0]
  refine (berezin_val_stepTransform_one p₀ _ _ L _
    (integrableOn_chamberLevelZeroDensity_chamberBlockField L ρ μ q αχ εv m _ 𝔓 bE h₁ A' _
      p₀)).trans ?_
  subst hA' hS
  rfl

end LevelZeroTowerSide

end AbelianGauge
