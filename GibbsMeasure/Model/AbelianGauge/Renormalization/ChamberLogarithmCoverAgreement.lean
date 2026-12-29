/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberCoverLocalTermProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily

/-!
# The connected logarithms of two tori at the levels `k ≥ 1` are images of one covering element

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13288 at `k ≥ 1` ("These verify
every hypothesis of lem:rgnl-local-calculus ... The lemma's logarithm clause identifies `E_k^#`
on each flat polymer"), in the cover form: the logarithm comparison at the covering polymers
(`val_fluctuationLogarithm_connectedPolymers_eq_map_cover`) applied twice with ONE family of
covering local terms (`Renormalization/ChamberCoverLocalTerm`,
`Renormalization/ChamberCoverLocalTermProjected`), once to the smaller torus at the projected
photon family with the identity of the box coordinates, once to the top torus at its own family
along the measure-preserving map of the box coordinates. It is the level `k ≥ 1` form of
`Renormalization/LevelZeroLogarithmCoverAgreement`, before the restriction to the activity legs.

* `chamberFluctuationLogarithmOf_image_latticeProj_eq_map_coverFirstGenMap`: for every datum of
  the logarithm at a photon family, the logarithm at the polymers `connectedPolymers` at the
  reduction of a set `X̃` of covering cubes is the image under `coverFirstGenMap` of the covering
  cluster sum, once the local terms at the reductions of the covering polymers inside `X̃` are
  the images of covering local terms along a measure-preserving map of the box coordinates.
* **`exists_chamberFluctuationLogarithmOf_eq_map_coverFirstGenMap_projected`**: at the data of
  the flow, the logarithm `E_k^#` of the smaller torus at the projected photon family and the
  logarithm of the top torus at its own family, at the reductions of a covering polymer `Ỹ`, are
  the images under the cover maps of the generators of the first localization of ONE covering
  element. The Mayer identification is derived inside the comparison, not assumed.

NOT HERE, said first: the restriction to the activity legs and the relation
`Extraction.AgreeOnFlat` of `chamberActivityLogarithmOf` at every set `B` of that relation (the
connections there agree on the links meeting `B` only; here they agree on the links meeting the
neighbourhood `R'` of the common lift, as for a pair and its global pullback, l.13097–13100);
the hypotheses at the data of the flow. NARROWER THAN THE PRINT: the photon family only. Nothing
here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace
  Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge

open Extraction OddCover Polymer

/-- **The logarithm at a photon family at the reduction of `X̃` is the image of the covering
cluster sum, at the levels `k ≥ 1`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13276–13288; `val_fluctuationLogarithm_connectedPolymers_eq_map_cover` at
`chamberFluctuationLogarithmOf` with the cover maps `coverUnitGenMap`, `coverFirstGenMap`, the
mode weights `1` and the box laws; the level `k ≥ 1` form of
`levelZeroFluctuationLogarithmOf_image_latticeProj_eq_map_coverGenMap`): for every datum of the
logarithm, photon family `Z` and connection pair on a torus with `K` cubes per side, let `X̃` be a
set of covering cubes with `|x_a - y_a| + 1 < K`, `Λ` the set of the wall-connected sets inside
`X̃`, `B_u` and `B` sets of covering unit sites and covering sites on which the reductions are
injective, with linear orders on the covering modes and generators and positive covering weights
`wc` carried by the reduction of the generators. If, along a map `pc` carrying the product of
the box Gaussians to a product law `μc` of covering coordinates, the local term of the torus at
the reduction of every `t ∈ Λ` is the image under the two cover maps of a covering local term
`Vc t`, then the logarithm at the polymers `connectedPolymers K` at the reduction of `X̃` is the
image under `coverFirstGenMap` of the covering cluster sum over `Λ` of the integrated Mayer
activities of `exp Vc - 1` (pairings: `diagonalGaussianMoment_coverUnitGenMap_pair`; signs:
`norm_coverFirstGenSign`). The local-term premise is the conclusion of
`val_liftContinuous_chamberFiniteActivity_eq_map_cover` and of
`exists_measurePreserving_val_liftContinuous_chamberFiniteActivity_eq_map_cover`. -/
theorem chamberFluctuationLogarithmOf_image_latticeProj_eq_map_coverFirstGenMap
    {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
    [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
    (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
    (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
      (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {X : Finset (Fin 3 → ℤ)} (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ a, |x a - y a| + 1 < (K : ℤ))
    {Λ : Finset (Finset (Fin 3 → ℤ))}
    (hΛ : ∀ t, t ∈ Λ ↔ t ⊆ X ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected)
    {Bu B : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    [LinearOrder (Bu × s)] [LinearOrder (CoverFirstLeg Bu B sc s)]
    (wc : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wc j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wc (ofLex g : ((Bu × s) ×ₗ Fin 2) ⊕ _))]
    (hwc : ∀ j, wl (lexMap (coverFirstLegProj (L * (M * K')) hB) j) = wc j)
    {Lc : Type*} [Fintype Lc] {Ωc : Lc → Type*} [∀ l, TopologicalSpace (Ωc l)]
    [∀ l, CompactSpace (Ωc l)] [∀ l, MeasurableSpace (Ωc l)] [∀ l, BorelSpace (Ωc l)]
    [∀ l, SecondCountableTopology (Ωc l)] (μc : ∀ l, Measure (Ωc l))
    [∀ l, IsProbabilityMeasure (μc l)]
    (pc : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) → (∀ l, Ωc l))
    (hpc : MeasurePreserving pc (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀)
      (Measure.pi μc))
    (Vc : ↥Λ → C((∀ l, Ωc l), WeightedEven
      (((Pi.basisFun ℂ ((Bu × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (CoverFirstLeg Bu B sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) wc (ofLex g))))
    (hV : ∀ (t : ↥Λ) (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
            (Z fun c ↦ (z c : ℝ)) ζ ((t : Finset (Fin 3 → ℤ)).image (latticeProj K))) z) =
        ExteriorAlgebra.map ((coverUnitGenMap Bu s (L * (M * K'))).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) (L * (M * K')) hB))
          (val _ _ (Vc t (pc z)))) :
    chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        𝒳 Z p₀ wW wl (connectedPolymers K) (connectedPolymers K) (X.image (latticeProj K)) ζ =
      ExteriorAlgebra.map (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) (L * (M * K')) hB)
        (val _ _ ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).overlapGraph.localClusterSum id
          (fun X₀ ↦ fieldGaussianIntegral (Pi.basisFun ℂ (CoverFirstLeg Bu B sc s ×ₗ Fin 2)) wc
            wW (fun _ : Bu × s ↦ (1 : ℂˣ)) μc
            ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).mayerActivity
              (Subtype.val : ↥Λ → Finset (Fin 3 → ℤ))
              (fun t ↦ NormedSpace.exp (Vc t) - 1) X₀)) Λ X)) := by
  unfold chamberFluctuationLogarithmOf fluctuationActivity coverFirstGenMap
  exact val_fluctuationLogarithm_connectedPolymers_eq_map_cover
    (κ := Bu × s) (κ' := (Fin 3 → ZMod (L * (M * K'))) × s) (w := wc) (w' := wl) wW wW
    (fun _ ↦ 1) (fun _ ↦ 1) μc
    (Ω' := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) hX hΛ pc hpc
    (coverUnitGenMap Bu s (L * (M * K')))
    (diagonalGaussianMoment_coverUnitGenMap_pair hBu (fun _ ↦ 1) (fun _ ↦ 1) fun _ ↦ rfl)
    (lexMap_injective (coverFirstLegProj_injective hBu hB))
    (c := coverFirstGenSign (L ^ k * (L * (M * K'))) (L * (M * K')))
    (norm_coverFirstGenSign _ _) hwc Vc
    (fun Y : ↥(connectedPolymers K) ↦ liftContinuous _ _
      fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-p₀) p₀ ↦
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
          (Z fun c ↦ (z c : ℝ)) ζ (Y : Finset (Fin 3 → ZMod K)))
    (fun t _ z ↦ hV t z)

/-- HYPOTHESES, said first: those of
`exists_measurePreserving_val_liftContinuous_chamberFiniteActivity_eq_map_cover` (the data of the
flow on the two tori: sizes, the common lift `R`, `R'`, `B_u`, `B` over the admissible set
`Ũ ⊇ Ỹ^{~1}`, the incoming agreement on flat polymers, the contour frame, `A_i ∈ R̃_k^-`,
`𝒞_i ∈ 𝔛_k`, the photon bounds at every box point, the connections with equal lifts on the links
meeting `R'`, the set `B_s` of covering unit sites), positive weights `wl_i` of the generators of
the two tori that agree on the reductions of every covering generator (`hw`; l.13278–13279, "the
contour radii, coefficient weights and pairings ... agree"), linear orders on the modes of the
two tori.
**The connected logarithms of the two tori at the levels `k ≥ 1` are images of ONE covering
element** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288: "These verify
every hypothesis of lem:rgnl-local-calculus ... The lemma's logarithm clause identifies `E_k^#`
on each flat polymer"; the level `k ≥ 1` form of the core of
`agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber`, at the generators of the first
localization): there is one element `x` of the algebra of the covering generators over `B_u`,
`B` such that the logarithm of the smaller torus at the projected photon family, at the polymers
`connectedPolymers` at the reduction of `Ỹ` and the connection `(A₁ + A_χ, 𝒞₁)`, is the image of
`x` under `coverFirstGenMap` of the smaller torus, and the logarithm of the top torus at its own
family at the reduction of `Ỹ` and `(A₂ + A_χ, 𝒞₂)` is the image of `x` under `coverFirstGenMap`
of the top torus. `x` is the covering cluster sum of the integrated Mayer activities of the
cover local terms over the wall-connected covering polymers inside `Ỹ`
(`chamberFluctuationLogarithmOf_image_latticeProj_eq_map_coverFirstGenMap` twice, with the
identity of the box coordinates on the smaller torus and the measure-preserving restriction on
the top torus). No continuity of the finite activities and no summability is assumed.
NARROWER THAN THE PRINT: the photon family only; the connections agree on the links meeting
`R'`. -/
theorem exists_chamberFluctuationLogarithmOf_eq_map_coverFirstGenMap_projected
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ)
    (ρ : ℝ) {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'') [LinearOrder
    (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))))] [LinearOrder
    (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))))] (hL : Odd L)
    (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M) (h3 : 3 * M + L ≤ L * (M
    * K')) (h4 : 4 * L < M) (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M *
    K''))) → Bc₂) (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L *
    (M * K')))) (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M
    * K'')))) (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ) {κb :
    Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0
    < p₀)] (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) (𝒜₂ 𝒞₂ :
    LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) (c' bT μT hT ν' : ℝ) (m' : ℂ)
    {R : Set (Fin 3 → ℤ)} {R' Bu B Yt Yn : Finset (Fin 3 → ℤ)} (hR' : Set.InjOn (latticeProj (L ^ k
    * (L * (M * K')))) (R' : Set (Fin 3 → ℤ))) (hRR' : ∀ z ∈ R, z ∈ R' ∧ ∀ ν, z + Pi.single ν 1 ∈
    R') (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ))) (hB : Set.InjOn
    (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ))) (hBR' : ∀ z ∈ B, z ∈ R') (hcR' : ∀
    bt ∈ Bu, blockCenter (L ^ k) bt ∈ R') (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hBBu₃ : ∀
    z ∈ B, ∀ g : SignedPerm (Fin 3), latticeCoarse (L ^ k) (z + g • translationPart (wallReflection
    (Fin.last 3))) ∈ Bu) (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R) (hR₃ : ∀ z ∈ B, ∀ (g :
    SignedPerm (Fin 3)) ν, z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1 ∈
    R) (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B) (hBn : ∀ z ∈
    B, latticeCoarse (L ^ k * M) z ∈ Yn) (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) →
    c ∈ Yn) (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ)
    : ℤ)) (hK'6 : 6 ≤ K') (hK''6 : 6 ≤ K'') {Md r : ℕ} {Rg θ e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε
    : 0 ≤ ε) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε) {𝓔₁ : Finset (Fin
    3 → ZMod (L * K')) → ↥(connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md Rg θ
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2
    * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
    s ×ₗ Fin 2 → ℂ)} {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) → ↥(connectionDomain (ι := Fin 3) (L ^ k)
    (L * (M * K'')) Md Rg θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
    (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) → ExteriorAlgebra ℂ
    (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s ×ₗ Fin 2 → ℂ)} (hagree : AgreeOnFlat (L ^ k
    * M) r 𝓔₁ 𝓔₂) (h0₁ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) Md Rg θ
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2
    * ε)) (e ^ (-1 + 3 * ε))) (h0₂ : 0 ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'')) Md Rg
    θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 +
    2 * ε)) (e ^ (-1 + 3 * ε))) (hr : 1 ≤ r) (hflat : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + (r : ℤ)
    < ((L * K' : ℕ) : ℤ) ∧ |x μ - y μ| + (r : ℤ) < ((L * K'' : ℕ) : ℤ)) (h𝓔 : ∀ X ζ, extendFamily _
    𝓔₁ X ζ ∈ supportAlg ℂ {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s | IsActivityLeg
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}) (hA₁ : 𝒜₁ ∈
    splitGaugeDomain (L ^ k) (L * (M * K')) Md Rg θ ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 -
    e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (hA₂ : 𝒜₂ ∈
    splitGaugeDomain (L ^ k) (L * (M * K'')) Md Rg θ ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 -
    e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (hC₁ : 𝒞₁ ∈
    differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (hC₂ : 𝒞₂ ∈ differenceDomain (L
    ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (hZ₁ : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
    NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 →
    ZMod K') → ℂ), (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) /
    2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) ((projectedFluctuationFamily hL h
    (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) fun c ↦ (z c : ℝ)) σ')) (hZ₂ : ∀ (z
    : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''), Set.Icc (-p₀) p₀)
    (σ' : (Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ), (∀ c, σ' c = 0 ∨ σ' c = 1) →
    IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
    ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE fun c ↦ (z c : ℝ)) σ')) (hζ : ∀ l :
    LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (R' : Set (Fin 3 → ℤ)) → 𝒜₁
    (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒜₂ (linkLatticeProj (L ^ k * (L * (M * K''))) l)
    ∧ 𝒞₁ (linkLatticeProj (L ^ k * (L * (M * K'))) l) = 𝒞₂ (linkLatticeProj (L ^ k * (L * (M *
    K''))) l)) (wW : ℝ) [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] [LinearOrder ((Fin 3 →
    ZMod (L * (M * K''))) × s)] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s)]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s)] (wl₁ : FirstLeg (L ^ k * (L
    * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl₁ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₁ (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin
    2) ⊕ _))] (wl₂ : FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'')))
    ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl₂ j)] [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₂ (ofLex g :
    (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))] (hw : ∀ g : CoverFirstLeg Bu B (L ^ k *
    M) s ×ₗ Fin 2, wl₂ (lexMap (coverFirstLegProj (L * (M * K'')) (injOn_latticeProj_of_dvd
    (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB)) g) = wl₁ (lexMap
    (coverFirstLegProj (L * (M * K')) hB) g)) {Bs : Finset (Fin 3 → ℤ)} (hBs : Set.InjOn
    (latticeProj (L * (M * K'))) (Bs : Set (Fin 3 → ℤ))) (hBsY : ∀ z, ∀ y ∈ Yn, (∀ μ, |latticeCoarse
    M z μ - y μ| ≤ 1) → z ∈ Bs) :
    ∃ x : ExteriorAlgebra ℂ (CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 → ℂ),
      chamberFluctuationLogarithmOf γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex
      (L ^ k) (L * (M * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
      ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'))))
      L k (L * (M * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 →
      ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M *
      K')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3
      → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L
      * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X
      ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^
      k * (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
      ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M *
      K'))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M *
      K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M)
      s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3
      → ZMod (L * (M * K'))) 1) ν' m' 0) (connectedPolymers (L * K')) (projectedFluctuationFamily hL
      h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)) p₀ wW wl₁ (connectedPolymers (L
      * K')) (connectedPolymers (L * K')) (Yt.image (latticeProj (L * K'))) (𝒜₁ + (chamberSeamField
      (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁) = ExteriorAlgebra.map (coverFirstGenMap (Bu
      := Bu) (sc := L ^ k * M) (s := s) (L * (M * K')) hB) x ∧ chamberFluctuationLogarithmOf γ w ρ
      (ZMod.torusCast (L ^ k * (L * (M * K'')))) (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k ZMod.torusLift) π₂ (expPhaseC q
      (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k (L * (M * K'')))) q a b' α
      (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M *
      K'')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)) ↦
      remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L *
      K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'')))
      0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1)
      (smallPolymers (L * K'') L) ν' (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k *
      (L * (M * K''))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 →
      ZMod (L * (M * K'')))))) (extendFamily _ 𝓔₂ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M
      * K''))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M *
      K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k *
      M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))) 1) ν' m' 0) (connectedPolymers (L * K''))
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) p₀ wW wl₂ (connectedPolymers (L *
      K'')) (connectedPolymers (L * K'')) (Yt.image (latticeProj (L * K''))) (𝒜₂ + (chamberSeamField
      (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂) = ExteriorAlgebra.map (coverFirstGenMap
      (Bu := Bu) (sc := L ^ k * M) (s := s) (L * (M * K'')) (injOn_latticeProj_of_dvd
      (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB)) x := by
  let _ : LinearOrder (Bu × s) := LinearOrder.lift' _ (Fintype.equivFin (Bu × s)).injective
  let _ : LinearOrder (CoverFirstLeg Bu B (L ^ k * M) s) :=
    LinearOrder.lift' _ (Fintype.equivFin (CoverFirstLeg Bu B (L ^ k * M) s)).injective
  have : Fact (∀ j : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2,
      0 < wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB) j)) :=
    ⟨fun _ ↦ (Fact.out : ∀ j, 0 < wl₁ j) _⟩
  have : Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW)
      (fun j : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 ↦
        wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB) j))
      (ofLex g : ((Bu × s) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with a | b
      · exact (Fact.out : ∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₁
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))
          (toLex (Sum.inl (toLex ((latticeProj (L * (M * K'))
            (((ofLex a).1.1 : Bu) : Fin 3 → ℤ), (ofLex a).1.2), (ofLex a).2))))
      · exact (Fact.out : ∀ j, 0 < wl₁ j) _⟩
  obtain ⟨Λ, hΛ⟩ := exists_finset_forall_mem_iff_subset_connected Yt
  have hsubΛ : ∀ t : ↥Λ, (t : Finset (Fin 3 → ℤ)) ⊆ Yt := fun t ↦ ((hΛ t.1).1 t.2).1
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hXs : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < ((L * K' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).1
      linarith
  have hXt : ∀ x ∈ Yt, ∀ y ∈ Yt, ∀ μ, |x μ - y μ| + 1 < ((L * K'' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).2
      linarith
  have hsz₁ : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
    (mul_dvd_mul_left M h))) hB
  have hBu₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left L (mul_dvd_mul_left M h)) hBu
  refine (exists_measurePreserving_val_liftContinuous_chamberFiniteActivity_eq_map_cover γ w ρ h hL
    hL1 hk hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE p₀ 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ c' bT μT hT ν' m'
    hR' hRR' hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃ hBY hBn hYn hadm hK'6 hK''6 he he1 hε hsmall hr₁
    hagree h0₁ h0₂ hr hflat h𝓔 hA₁ hA₂ hC₁ hC₂ hZ₁ hZ₂ hζ wW wW wl₂ (fun j : CoverFirstLeg Bu B (L ^
    k * M) s ×ₗ Fin 2 ↦ wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB) j)) hBs hBsY).elim fun pc
    hp ↦ ?_
  let Vc : ↥Λ → C((∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), Set.Icc
    (-p₀) p₀), WeightedEven (((Pi.basisFun ℂ ((Bu × s) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (CoverFirstLeg
    Bu B (L ^ k * M) s ×ₗ Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) (fun j :
    CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 ↦ wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB)
    j)) (ofLex g))) := fun t ↦ liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
    NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦ ExteriorAlgebra.map ((LinearMap.mulLeft ℂ
    (fun g : (Bu × s) ×ₗ Fin 2 ↦ latticeFermionSign (L * (M * K')) (((ofLex g).1.1 : Bu) : Fin 3 →
    ℤ)) ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap (Prod.map (fun b : Bu ↦ latticeProj (L * (M * K')) (b : Fin
    3 → ℤ)) (id : s → s)))).prodMap (LinearMap.mulLeft ℂ (coverFirstGenSign (L ^ k * (L * (M * K')))
    (L * (M * K')) : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 → ℂ) ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap
    (coverFirstLegProj (L * (M * K')) hB)))) (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k *
    (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L
    ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast
    (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ
    : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod
    (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M
    * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M)
    s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
    ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) 0
    (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
    (L ^ k * (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3
    → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M *
    K'))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M *
    K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s
    (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 →
    ZMod (L * (M * K'))) 1) ν' m' 0) (connectedPolymers (L * K')) (projectedFluctuationFamily hL h
    (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) fun c ↦ (z c : ℝ)) (𝒜₁ +
    (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁) ((t : Finset (Fin 3 →
    ℤ)).image (latticeProj (L * K')))))
  have A₁ := chamberFluctuationLogarithmOf_image_latticeProj_eq_map_coverFirstGenMap γ w ρ
    (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁ (expPhaseC q
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q a b' α (L ^
    k) c' V V' bT μT hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin
    3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
    (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen
    (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L
    * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
    (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ ExteriorAlgebra.map
    (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^
    k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))))))
    (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi /
    q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k *
    M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
    K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1) ν'
    m' 0) (connectedPolymers (L * K')) (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L
    ^ k) L M (L * K'') M K'' k bE)) p₀ wW wl₁ (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _
    ↦ Real.pi / q), 𝒞₁) hXs hΛ hBu hB (fun j : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 ↦ wl₁
    (lexMap (coverFirstLegProj (L * (M * K')) hB) j)) (fun _ ↦ rfl) (Ωc := fun _ : (Fin 3 → ZMod (M
    * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀) (fun _ ↦
    ProbabilityTheory.boxGaussian p₀) id (MeasurePreserving.id _) Vc
    (fun t z ↦ by
      refine val_liftContinuous_chamberFiniteActivity_eq_map_cover hsz₁ hdvd γ w ρ m Γ _ π₁ hπ₁ _ q
        a b' α (L ^ k) c' V V' bT μT hT ν' m' ?_ ?_ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦ (projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)) fun c ↦ (z c : ℝ)) _ hBu hB hBY
        hBBu (image_subset_image (hsubΛ t)) wW wW wl₁ (fun j : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ
        Fin 2 ↦ wl₁ (lexMap (coverFirstLegProj (L * (M * K')) hB) j)) z
      · exact fun X ζ ↦
          remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily h𝓔 _ _ _ X _
      · exact fun X ↦ localInteraction_mem_supportAlg_of_mem _ ν' m' (zero_mem _)
          (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩))
  have A₂ := chamberFluctuationLogarithmOf_image_latticeProj_eq_map_coverFirstGenMap γ w ρ
    (ZMod.torusCast (L ^ k * (L * (M * K'')))) (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k ZMod.torusLift) π₂ (expPhaseC q
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k (L * (M * K'')))) q a b' α (L
    ^ k) c' V V' bT μT hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K''))))
    (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)) ↦
    remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'')
    x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0)
    (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1)
    (smallPolymers (L * K'') L) ν' (polymerLiftSign (L ^ k * M) (L * K'')) 0 (fun X ζ ↦
    ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k *
    (L * (M * K''))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod
    (L * (M * K'')))))) (extendFamily _ 𝓔₂ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M *
    K''))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M *
    K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M)
    s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3
    → ZMod (L * (M * K''))) 1) ν' m' 0) (connectedPolymers (L * K'')) (weakenedBasisFluctuation (L ^
    k) L M (L * K'') M K'' k bE) p₀ wW wl₂ (𝒜₂ + (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦
    Real.pi / q), 𝒞₂) hXt hΛ hBu₂ hB₂ (fun j : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 ↦ wl₁
    (lexMap (coverFirstLegProj (L * (M * K')) hB) j)) hw (Ωc := fun _ : (Fin 3 → ZMod (M * K')) × κb
    ⊕ NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀) (fun _ ↦ ProbabilityTheory.boxGaussian
    p₀) pc hp.1 Vc
    (fun t z₂ ↦ by
      have H := hp.2 _ (image_subset_image (hsubΛ t)) z₂
      rw [image_image_copyLift_latticeProj (mul_dvd_mul_left L h)
        (injOn_latticeProj_of_abs_sub_add_one_lt hXs) (hsubΛ t)] at H
      exact H)
  exact ⟨_, A₁, A₂⟩

end AbelianGauge
