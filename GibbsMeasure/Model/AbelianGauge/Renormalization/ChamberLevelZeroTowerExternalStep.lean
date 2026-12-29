/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroTowerPhotonStep

/-!
# The integrated step at level zero on the sides of the tower at the trajectory's external field

QED3.tex 31a47c5 eq:rgnl-integrated-step (l.12710–12716) at `k = 0` with the printed domain
hypothesis `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` (l.12699–12701), in the shape of the first step of the
iteration of thm:term-density (l.14173–14194) along the trajectory: "`y_{j+1}^x(A'; a^{[j+1]}) =
∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`. Its external connection has the
required scaling because `(a^{[j+1]})_L = a^{[j]}`" (l.14175–14184), at `j = 0` and
`𝒞' = a^{[1]}`.

* `exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField` (in
  `AbelianGauge`): `(IN₀)` on the sides of the tower at every external field `𝒞' ∈ 𝔛_1`, with
  `A ∈ Dom_1`, the level-zero density at `𝒞'_L`, a REDUCTION on the bound of `F` only. At
  `𝒞' = 0` it is
  `exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_photonDomain`.

## References

* QED3.tex 31a47c5: l.6221–6224, l.11822–11824, l.12699–12716, l.14173–14194.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroTowerExternal

/-- Label RV142-l. A REDUCTION on the bound of `F`, NOT counted as the first step of the iteration
of thm:term-density. PREMISE, named first: `hFb`, eq:rgnl-F-bound (QED3.tex 31a47c5 l.11822–11824)
at `k = 0`, for every polymer and every box point, at the pair `((ζ_L).1 + A_χ, (ζ_L).2)` of
`ζ = (H_1^ph A', 𝒞')`, with free constants `κ ≥ 7κ₀ + 7`, `e_F ≥ 0`, `ε_F` and
`c_S e_F^{1/4-5ε_F} ≤ 1`; the print's theorem (thm:rgnl-current-step, l.12695–12716) has no such
premise. THE FRAME: one charge ceiling `ē₀` and one cube threshold `M₀` after `(ρ, L, ε)` and the
two index types, before the charge `q` and the cube side `M`. Conclusion: eq:rgnl-integrated-step
(l.12710–12714) at `k = 0`, at every `A' ∈ Dom_1` and every `𝒞' ∈ 𝔛_1` (l.12699–12701), with the
unnormalised box Gaussian (l.14195) and the level-zero density at `𝒞'_L`; the identity of
l.14175–14181 at `j = 0` is its case `𝒞' = a^{[1]}`. Not in this statement: that the data of level
one are the trajectory's (l.14185–14186); `y_0 = w_N` (l.14193); the iteration, continuity and gauge
invariance (l.14191–14198). Against l.12696–12699: `ε^v`, `m` are complex (the print: real); the
mass ball is not a hypothesis; the box radius and the leg weights are free; `L ≥ 5`, `ε ≤ 1/200`,
`K' ≥ 13`, `μ ∈ (0, 1]`, `θ ≥ 0`, a real character, `L ∣ M`, `M/L` odd.
Label RV138-f. REDUCTION ON hFb IN A FRAME THAT IS NOT THE PRINT'S ORDER OF CONSTANTS. The frame
binds one charge ceiling ē₀ and one cube floor M₀ after (ρ, L, ε) and the two index types, before
the charge q and the cube side M. QED3.tex 31a47c5 chooses M, a large power of L (l.20912–20921),
before the charge ceiling (l.20847–20849, l.21145–21148), and its charge conditions contain M (3Me^ε
≤ 1, 96M³e^{1/4} ≤ 1, 88M³e^{1/4−6ε} ≤ 1, l.11252–11258; 'All are imposed by the fixed choice of the
charge ceiling', l.11268). The premise hFb is supplied on the carrier only below a ceiling that
depends on M: exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives it for a basis bE, 0 ≤ θ
< 1 and p fixed first, every sufficiently large power M of L and 0 < q ≤ ē(M), at κ = 9κ₀ + 7, e_F =
q, ε_F = ε, the printed weight h_0/4, the printed radius p₀ = (−log q)^p, ‖m‖ ≤ 8q^{3/4−8ε}, μ ≥ 0,
α ≥ 0. With no premise on F this statement is therefore known at those data and at q ≤ min(ē₀, ē(M))
only [ChamberLevelZeroTowerExternalStep:67: not composed with that supply in this file; its
application in ChamberLevelZeroTowerExternalWitness keeps hFb as a premise]. For ē(M) < q ≤ ē₀, for
M not a power of L, for θ ≥ 1, another weight, radius or mass slot, no statement supplies hFb and it
is not shown that hFb holds: the uniformity of ē₀ in M is a property of the reduction, not of the
exact step.
**`(IN₀)` on the sides of the tower at the trajectory's external field, on the printed domain, a
REDUCTION on the bound of `F`** (QED3.tex 31a47c5 eq:rgnl-integrated-step l.12710–12716 at `k = 0`,
proof l.12843–12848, with the domain hypothesis `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` of l.12699–12701; the first
step of the iteration l.14173–14184, `𝒞' = a^{[1]}` with `(a^{[1]})_L = a^{[0]}`). WEAKER THAN THE
PRINT, said first: `hFb` (eq:rgnl-F-bound l.11822–11824 at `k = 0`, at the pair
`ζ₀ = ((ζ_L).1 + A_χ, (ζ_L).2)` of `ζ = (H_1^ph A', 𝒞')`, with the constants `κ ≥ 7κ₀ + 7`,
`0 ≤ e_F`, `c_S e_F^{1/4-5ε_F} ≤ 1`) is the one named premise; the frame of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain` (one ceiling
`ē₀` and one threshold `M₀` after `(ρ, L, ε)`; `L ≥ 5`, `0 < ε ≤ 1/200`, `L ∣ M`, `M/L` odd,
`4L < M`, `K' ≥ 13`, `μ ∈ (0, 1]`, a real character, the conditions on `Γ`, `θ ≥ 0`); the `y_j^x`
are the carrier's counting Berezin integrals; the data of level one are the output of the exact step
at `𝒞'`, not those of a trajectory (the identification of the trajectory's data, l.14185–14186, is
not stated). SUPPLIED here: the side transport, the domain of the step's pair from `A ∈ Dom_1` and
`𝒞' ∈ 𝔛_1` (inside the frame), the data of the step at every field (`B`, `ζ₀`, `φ`, `u`, `Ψ`).
STATEMENT: for every field `A` on the side `S` with `A ∈ Dom_1` (read on `M K'`) and every
`𝒞' ∈ 𝔛_1` on the output torus `(ℤ/L L^0 (M K'))³`, the counting Berezin integral of the input
density of level one at `(A read on M K', 𝒞')` is the box integral, for the standard Gaussian of the
coordinates, of the counting Berezin integral of the level-zero density at the block field
`A_0^min(A) + Sq_0 ζ` read on `L^0 (L (M K'))` and the scaled external field
`𝒞'_L = (connectionScale L (L ^ 0) (M * K') (𝒞', 0)).1`. BINDER ORDER: that of
`exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_photonDomain` with `𝒞'`
after `A` and the premise `𝒞' ∈ 𝔛_1` after `A ∈ Dom_1`; the side identity
`L^0 (L (M K')) = L^1 (M K')`, a binder there, is proved inside. -/
theorem exists_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField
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
    (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ),
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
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
          ((connectionScale L (L ^ 0) (M * K')
              (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).1 +
            fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
            (connectionScale L (L ^ 0) (M * K')
              (chamberPhotonField L (0 + 1) (M * K') hT' (linkTransport hS A), C')).2) Y) ≤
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
        (linkTransport hS A) C')) =
      ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2))
          (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓 (linkTransport hT (chamberBlockField L S 0 bE A z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1))
        ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
          ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain (κb := κb)
      (G := G) hρ hρ1 L hLo hL5 hε hε'
  refine ⟨ē₀, hē₀, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 _ _ _ _
    bE p₀ _ hT' 𝒳 h𝒳 wl _ _ κ eF εF hκ he hcS lblk hlblk f cube S _ hS hT A C' hdomA hC' hFbA
  have h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K') := by ring
  obtain ⟨A', hA'⟩ : ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
      A' = linkTransport hS A := ⟨_, rfl⟩
  rw [← hA'] at hdomA hFbA ⊢
  have h₀ : L ^ 0 * (L * (M * K')) = L * (M * K') := by rw [pow_zero, one_mul]
  have h₁ : L * (M * K') = L ^ 0 * (L * (M * K')) := h₀.symm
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
  have key := H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 bE p₀
    A' C' h₀ h₁ h₂ h hT' e B hB h𝒳 wl ζ₀ hζ₀ hdomA hC' (by rw [hζ₀]; exact hFbA) hκ he hcS lblk
    hlblk φ hφ u hu Ψ hΨ f cube
  rw [← key]
  refine (berezin_val_stepTransform_one p₀ _ _ L _
    (integrableOn_chamberLevelZeroDensity_chamberBlockField L ρ μ q αχ εv m _ 𝔓 bE h₁ A' _
      p₀)).trans ?_
  subst hA' hS
  rfl

end LevelZeroTowerExternal

end AbelianGauge
