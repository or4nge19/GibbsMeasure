/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroLegScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroReblock
public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDeterminantQuotient

/-!
# The determinant terms and the evaluated outgoing activity of the level-zero step

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12730–12741), proof l.12819–12841: the
determinant quotient is `exp{∑_X δE_0^det(X; A, 𝒞) + ∑_X E_0^det(X, 𝒞)}` (l.12819–12825,
eq:local-determinant-quotient l.8289–8292), "Finally `ev = ev' S_L` … Thus the three activity sums
combine into the outgoing `𝓔⁺`" (l.12831–12836; at `k = 0` the incoming activity is `0`, so two
sums remain) and the sums are inserted in the exponent (l.12837–12841).

* `exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`: the
  determinant quotient of the level-zero block integration in the determinant terms
  `δE_0^det(·; ζ_L)` and `E_0^det(·, ζ_L.2)` of `chamberDeterminantTerm` at the scaled outgoing
  pair, in the frame of `exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift`.
* `AbelianGauge.map_sum_levelZeroStepActivity_eq_algebraMap_add_sum`: the outgoing evaluation of
  `∑_{Y ∈ 𝒫_1} 𝓔⁺(Y; ζ)` is the sum of the determinant terms plus the sum of the level-zero
  activities of the exponent (a theorem, in the generator algebra).

Not stated here: the exponent form `exp(∑ dE) · exp(∑ Ψ) = exp(ev' ∑ 𝓔⁺)`, `(EX₀)`, `(IN₀)` and
the clause l.12739–12741.

## References

* QED3.tex 31a47c5: l.8280–8297, l.10444–10454, l.12659–12663, l.12730–12741, l.12819–12841.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace


section DeterminantTerms

/-- **The determinant terms of the level-zero step at the scaled outgoing pair** (QED3.tex
31a47c5 l.12819–12825 at `k = 0`: "eq:local-determinant-quotient gives `δZ_k(B)/δZ_k(0) =
exp{∑_X δE_k^det(X; A, 𝒞) + ∑_X E_k^det(X, 𝒞)}`", with `A = 𝒜'_L`, `B = A + 𝒞`, l.12746).
WEAKER THAN THE PRINT, said first: the frame of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift` — one charge ceiling `ē₀`
and one cube threshold `M₀` fixed by `(ρ, L, ε)` from the carrier's FBM1 Proposition 6.1 at level
zero (periodic boundary, carrier threshold; not the source statement), a unit-mesh mass
`μ ∈ [0, 1]`, a real character `α_χ`, and the background `B` in `G̃_0` (bound `q^{-1+ε}`,
enlargement `5 M`). A THEOREM in that frame: for the outgoing pair `ζ = (H_1^ph A', 𝒞')` of
`(ℤ/L L^0 (M K'))³`, its scaling `ζ_L = connectionScale L (L^0) (M K') ζ` and the background
`B = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ = ζ_L.1 + ζ_L.2 + A_χ` (bound by `hB`), the determinant
quotient `det F_0(B) / det F_0(A_χ)` of the level-zero block integration is
`exp(∑_{X ∈ 𝒫_0} δE_0^det(X; ζ_L) + ∑_{X ∈ 𝒫_0} E_0^det(X, ζ_L.2))` with
`E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q α_χ`: the premise `hD` of the level-zero step at
`Pol = 𝒫_0`, `dE = δE_0^det(·; ζ_L)` (the determinant terms of the outgoing activity,
`sum_levelZeroStepActivity_connectedPolymers`) and `Ed = E_0^det(·, ζ_L.2)` (those of the external
scalar map eq:rgnl-external-scalar-map l.12659–12663).

Label RV133-ab. THE DETERMINANT QUOTIENT OF THE LEVEL-ZERO STEP AT THE SCALED OUTGOING PAIR, IN
THE CARRIER'S FRAME. QED3.tex 31a47c5 l.12819–12825 at k = 0: det F_0(B)/det F_0(A_χ) = exp(Σ_X
δE_0^det(X; ζ_L) + Σ_X E_0^det(X, ζ_L.2)), with ζ_L the scaling of ζ = (H_1^ph A′, 𝒞′), B =
ζ_L.1 + ζ_L.2 + A_χ, δZ_0 = det F_0 (l.10270–10274), and the print's reference 0 read at the
seam A_χ. FRAME, weaker than the print: ∃ ē₀, M₀ after (ρ, L, ε) only; q ≤ ē₀; L ∣ M, M/L odd,
4L < M, M ≥ M₀; K′ ≥ 13; a unit-mesh mass μ in [0, 1]; a real character. HYPOTHESIS, not
discharged: B in G̃_0 (the print: R̃ + 𝔛 ⊂ G̃, l.8742–8745). It is the carrier's level-zero
determinant-quotient identity at (𝒜, 𝒞) = ζ_L. -/
theorem exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
        (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
        (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K'))
        (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
          (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ 0 * (L * (M * K'))) αχ →
        IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
          (1 / (L : ℝ))).det /
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K')
              (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q
              (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) (siteCast h₀ v.1))
          (1 / (L : ℝ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K')
                  (chamberPhotonField L (0 + 1) (M * K') hT' A', C')) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K')
                  (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ0 hμ1 αχ hχ hT' h h₀ A' C'
    B hB hdom ↦ ?_⟩
  have hsum := (connectionScale_fst_add_snd_add_chamberSeamField_levelZero L (M * K') hT' h αχ A'
    C').trans hB.symm
  have hdom' : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
      ((connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
        (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2 +
        chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) := by
    rw [hsum]
    exact hdom
  have H' := H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ0 hμ1 αχ hχ
    (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1
    (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2 hdom'
  rw [hsum] at H'
  exact H'

end DeterminantTerms

section LevelZeroAssembly

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The outgoing activity of the level-zero step, evaluated, is the exponent of the step**
(QED3.tex 31a47c5 l.12831–12836 at `k = 0`: "Finally `ev = ev' S_L` … Each fine polymer has
exactly one outgoing reblocking polymer. Thus the three activity sums combine into the outgoing
`𝓔⁺`", with l.12837–12841; `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` of l.12730–12734). WEAKER THAN THE
PRINT, said first: the identity is in the generator algebra, not yet in the exponent
(`exp(∑ dE) · exp(∑ Ψ) = exp(ev' ∑ 𝓔⁺)` is not stated); the determinant family `E^d` is any
family (at `E^d_0 = chamberDeterminantTerm … 0` its sums are those of the determinant quotient,
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`). A
THEOREM: at the data of the level-zero
step — the outgoing pair `ζ = (H_1^ph A', 𝒞')` (`hζ`), the pair `ζ₀ = (ζ_L.1 + A_χ, ζ_L.2)` at
which the level-zero activities are read (`hζ₀`), the background `B` (`hB`), the outgoing
connection `B'` (`hB'`), the map `φ` of the level-zero exponent (`hφ`) and the level-zero
activities `Ψ X` of the exponent (`hΨ`, the evaluated `E_0^#(X; ζ₀)` on the wall-connected
polymers) — the outgoing evaluation `ev'` (the level-one mean fields of `B'` at `L^{1/2} q`, the
quotients `chamberPairQuotient L 1` of `±B'`) of `∑_{Y ∈ 𝒫_1} 𝓔⁺(Y; ζ)` is
`∑_{X ∈ 𝒫_0} δE^det(X; ζ_L) + ∑_{X ∈ 𝒫_0} Ψ X` (`sum_levelZeroStepActivity_connectedPolymers`,
`comp_pairMap_evalMatrix_one_eq_comp_chamberLegScaling_levelZero`).

Label RV133-ac. THE OUTGOING ACTIVITY EVALUATED, IN THE GENERATOR ALGEBRA. QED3.tex 31a47c5
l.12831–12836 at k = 0: ev′(Σ_{Y∈𝒫_1} 𝓔⁺(Y; ζ)) = Σ_{X∈𝒫_0} δE^det(X; ζ_L) + Σ_{X∈𝒫_0} Ψ(X),
with 𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0) (l.12734), at the one outgoing pair ζ = (H_1^ph A′, 𝒞′), for
every determinant family E^d. NOT STATED of l.12835–12841: that the two scalar external sums
combine into eq:rgnl-external-scalar-map; the exponent form exp(Σ δE^det)·exp(Σ Ψ) = exp(ev′ Σ
𝓔⁺) ('All exponents are even and commute'); the insertion in eq:rg-step-density-identity that
gives eq:rgnl-exact-step at k = 0; its 'previously derived mass, vacuum and determinant
normalization' (m⁺ = Lm, ε^{v,+} = L³(ε^v + δε_0^0), det D_1(0)⁻¹). The hypotheses hB, hB′, hφ,
hΨ are the texts of the level-zero step statement. -/
theorem map_sum_levelZeroStepActivity_eq_algebraMap_add_sum (hL : 1 < L)
    (hT : L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K')) (hsc : L ^ 0 * M ≤ L * L ^ 0 * M)
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K'))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K')) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] (m : ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
      chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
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
            ζ₀)) :
    ExteriorAlgebra.map (pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))))
      (∑ Y ∈ connectedPolymers K',
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (connectionScale L (L ^ 0) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ +
          levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
            wl 𝒳 𝒳 𝒳 Y ζ)) =
      algebraMap ℂ _ (∑ X ∈ 𝒳, determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
        ∑ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) := by
  have hsum : ζ₀.1 + ζ₀.2 = B := by
    rw [hζ₀, hζ, hB, ← connectionScale_fst_add_snd_add_chamberSeamField_levelZero L (M * K') hT' h
      αχ A' C']
    exact add_right_comm _ _ _
  have hev := comp_pairMap_evalMatrix_one_eq_comp_chamberLegScaling_levelZero L (M * K') hL hT
    hsc hT' h₀ h chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ μ q α αχ A' C' B hB B' hB' φ hφ
  have h𝒳c : 𝒳 = connectedPolymers (L * K') :=
    Finset.ext fun X ↦ (h𝒳 X).trans mem_connectedPolymers.symm
  rw [hsum] at hΨ
  subst hζ₀
  rw [sum_levelZeroStepActivity_connectedPolymers chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳
      h𝒳 f Ed ζ, map_add, AlgHom.commutes]
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr h𝒳c fun X hX ↦ ?_
  rw [hΨ X hX, hev, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

end LevelZeroAssembly

end AbelianGauge
