/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberCoverLocalTerm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCopyLiftProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftLocalTerm

/-!
# The cover local terms of the top torus at the data of the flow, levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13283 at `k ≥ 1` ("Give its common
photon coordinates values in the prescribed box ... Each common photon coordinate has the same
normalized truncated Gaussian law; unused coordinates and modes integrate to one"): the level
`k ≥ 1` form of `exists_measurePreserving_val_liftContinuous_levelZeroFiniteActivity_eq_map_cover`
(`Renormalization/LevelZeroCoverLocalTerm`).

* **`exists_measurePreserving_val_liftContinuous_chamberFiniteActivity_eq_map_cover`**: at the
  data of the flow there is ONE map of the box coordinates of the top torus to those of the
  smaller torus, preserving the products of the box Gaussians, along which the local term of the
  top torus at the cube lift of a polymer set is the image under the cover maps of the top torus
  of the cover local term of the smaller torus (the continuous even lift of the signed pullback
  of its finite activity at the projected photon family). It is
  `val_liftContinuous_eq_map_cover_of_copyFirstAlgMap_eq` at the comparison along the signed
  generator map `map_chamberFiniteActivity_copyLift_seam_chain_projected` and the RANGE statement
  `map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity`, with the restriction
  along a section of the reduction of the fluctuation indices
  (`exists_leftInverse_sliceIndexReduce`, `measurePreserving_pi_restrict_injective`).

The cover local term is the one of `val_liftContinuous_chamberFiniteActivity_eq_map_cover` on the
smaller torus, so the two tori have ONE family of covering local terms. No continuity of the
finite activities in the box coordinates is used.

NOT HERE, said first: the comparison of the logarithms
(`Renormalization/ChamberLogarithmCoverAgreement`). NARROWER THAN THE PRINT: the photon family
only (the projection of the top torus's own family). Nothing here is a claim about a mass gap.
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

/-- HYPOTHESES, said first: those of `map_chamberFiniteActivity_copyLift_seam_chain_projected`
(sizes, the common lift `R`, `R'`, `B_u`, `B` over the admissible set `Ũ ⊇ Ỹ^{~1}`, the incoming
agreement on flat polymers, the contour frame of prop:rgnl-contour-domains, `A_i ∈ R̃_k^-`,
`𝒞_i ∈ 𝔛_k`, the connections with equal lifts on the links meeting `R'`), with the photon bounds
`hZ_i` at EVERY box point (QED3.tex 31a47c5 l.13246–13248, l.13256–13258: at every parameter
point with coordinates in `{0, 1}` and every point `z` of the box the photon field of each torus
has `|Z_i|_*` at most `½ e^{-ε/2}`); a finite set `B_s` of covering unit sites on which the
reduction to the unit torus of the smaller torus is injective and which contains the unit sites
over the `M`-cubes at distance at most one from `Ũ` (eq:rgcov-lift-separation l.13080–13084);
positive weights and linear orders on the generators of the top torus and of the cover.
**One measure-preserving map of the box coordinates along which the local terms of the top
torus are the images of the cover local terms, at the levels `k ≥ 1`** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13245–13283; the premises `hp` and `hV` of
`val_fluctuationLogarithm_connectedPolymers_eq_map_cover` on the top torus): there is a map `p`
from the box coordinates of the top torus to those of the smaller torus that carries the product
of the box Gaussians of the top torus to that of the smaller torus, and for every polymer set
`Y` in the reduction of `Ỹ` and every box point `z₂` of the top torus, the local term of the top
torus at its own photon family at the cube lift of `Y` at `z₂` is the image under the cover maps
of the top torus (`coverUnitGenMap`, `coverFirstGenMap`) of the cover local term of `Y` at
`p z₂`: the continuous even lift of the signed pullback to the covering generators of the finite
activity of the smaller torus at the projected family. `p` is the restriction along a section of
the reduction of the fluctuation indices; no continuity of the finite activities is used.
NARROWER THAN THE PRINT: the photon family only. -/
theorem exists_measurePreserving_val_liftContinuous_chamberFiniteActivity_eq_map_cover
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
    K''))) l)) (wW wWc : ℝ) [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] [LinearOrder ((Fin 3 →
    ZMod (L * (M * K''))) × s)] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s)]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s)] (wl₂ : FirstLeg (L ^ k * (L
    * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 <
    Sum.elim (fun _ ↦ wW) wl₂ (ofLex g : (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))]
    [LinearOrder (Bu × s)] [LinearOrder (CoverFirstLeg Bu B (L ^ k * M) s)] (wc : CoverFirstLeg Bu B
    (L ^ k * M) s ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wWc) wc (ofLex g : ((Bu × s) ×ₗ
    Fin 2) ⊕ _))] {Bs : Finset (Fin 3 → ℤ)} (hBs : Set.InjOn (latticeProj (L * (M * K'))) (Bs : Set
    (Fin 3 → ℤ))) (hBsY : ∀ z, ∀ y ∈ Yn, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ Bs) :
    ∃ pc : (∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''), Set.Icc (-p₀)
      p₀) → (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀)
      p₀), MeasurePreserving pc (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Measure.pi
      fun _ ↦ ProbabilityTheory.boxGaussian p₀) ∧ ∀ Y : Finset (Fin 3 → ZMod (L * K')), Y ⊆ Yt.image
      (latticeProj (L * K')) → ∀ z₂ : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L
      (M * K''), Set.Icc (-p₀) p₀, val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin
      2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L *
      (M * K''))) ×ₗ Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl₂ (ofLex g))
      (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M
      * K''), Set.Icc (-p₀) p₀ ↦ chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * (L * (M *
      K'')))) (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k *
      (L * (M * K'')))) L k ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^
      k * (L * (M * K'')))) L k (L * (M * K'')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ
      : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 →
      ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x : ChamberSite (L ^ k *
      (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen (L ^ k * (L * (M * K'')))
      (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k * (L * (M * K''))) (L ^ k
      * M) s (Fin 3 → ZMod (L * (M * K''))) 1) (smallPolymers (L * K'') L) ν' (polymerLiftSign (L ^
      k * M) (L * K'')) 0 (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M *
      K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'')))))) (extendFamily _ 𝓔₂ X ζ)) X (ζ.1 -
      (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun
      x : ChamberSite (L ^ k * (L * (M * K''))) ↦ cubeIndex (L ^ k * M) (L * K'') x.1) (ordinaryGen
      (L ^ k * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 0) (ordinaryGen (L ^ k
      * (L * (M * K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K''))) 1) ν' m' 0) (connectedPolymers
      (L * K'')) (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE fun c ↦ (z c : ℝ)) (𝒜₂ +
      (chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂) (Y.image (copyLift
      (mul_dvd_mul_left L h) Yt))) z₂) = ExteriorAlgebra.map ((coverUnitGenMap Bu s (L * (M *
      K''))).prodMap (coverFirstGenMap (Bu := Bu) (sc := L ^ k * M) (s := s) (L * (M * K''))
      (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M
      h))) hB))) (val (((Pi.basisFun ℂ ((Bu × s) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (CoverFirstLeg Bu B
      (L ^ k * M) s ×ₗ Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wWc) wc (ofLex g))
      (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M
      * K'), Set.Icc (-p₀) p₀ ↦ ExteriorAlgebra.map ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2
      ↦ latticeFermionSign (L * (M * K')) (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ LinearMap.funLeft ℂ
      ℂ (lexMap (Prod.map (fun b : Bu ↦ latticeProj (L * (M * K')) (b : Fin 3 → ℤ)) (id : s →
      s)))).prodMap (LinearMap.mulLeft ℂ (coverFirstGenSign (L ^ k * (L * (M * K'))) (L * (M * K'))
      : CoverFirstLeg Bu B (L ^ k * M) s ×ₗ Fin 2 → ℂ) ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap
      (coverFirstLegProj (L * (M * K')) hB)))) (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k *
      (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ (nestedPhaseMap (ZMod.torusCast
      (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q a b' α (L ^ k) c' V V' bT μT
      hT ν' m' (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x :
      ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k
      * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M
      * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ ExteriorAlgebra.map
      (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L
      ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))))))
      (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi /
      q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k *
      M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M *
      K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1)
      ν' m' 0) (connectedPolymers (L * K')) (projectedFluctuationFamily hL h
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) fun c ↦ (z c : ℝ)) (𝒜₁ +
      (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁) Y)) (pc z₂))) := by
  obtain ⟨lam, hρl, hlam⟩ := exists_leftInverse_sliceIndexReduce hL h κb hBs hBsY
  have hinj : Function.Injective lam := fun a b hab ↦ by rw [← hρl a, hab, hρl b]
  have : IsProbabilityMeasure (ProbabilityTheory.boxGaussian p₀) :=
    ProbabilityTheory.isProbabilityMeasure_boxGaussian (Fact.out : 0 < p₀)
  have hsz₁ : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have h2 : 2 * (L ^ k * M) < L ^ k * (L * (M * K')) := by
    have hLkM : 0 < L ^ k * M := Nat.pos_of_ne_zero (NeZero.ne _)
    have h5 : L ^ k * (3 * M + L) ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h3
    have h6 : L ^ k * (3 * M + L) = 3 * (L ^ k * M) + L ^ k * L := by ring
    omega
  refine ⟨fun z₂ Υ₁ ↦ z₂ (lam Υ₁), measurePreserving_pi_restrict_injective
    (fun _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') ↦
      ProbabilityTheory.boxGaussian p₀) hinj, fun Y hY z₂ ↦ ?_⟩
  refine val_liftContinuous_eq_map_cover_of_copyFirstAlgMap_eq
    (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
    (mul_dvd_mul_left L (mul_dvd_mul_left M h)) hBu hB h2 wW wWc wl₂ wc
    (pc := fun (z₂ : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
      Set.Icc (-p₀) p₀) Υ₁ ↦ z₂ (lam Υ₁))
    (sx := fun (z₁ : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) Υ₂ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ₂))
    (continuous_pi fun Υ₁ ↦ continuous_apply (lam Υ₁))
    (continuous_pi fun Υ₂ ↦ continuous_apply _)
    (fun z₁ ↦ funext fun Υ₁ ↦ congrArg z₁ (hρl Υ₁)) (fun z₁ ↦ ?_) (fun z ↦ ?_) z₂
  · refine map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity hsz₁ hdvd γ w ρ m
      Γ _ π₁ hπ₁ _ q a b' α (L ^ k) c' V V' bT μT hT ν' m' ?_ ?_ _ _ _ hBu hB hBY hBBu hY
    · exact fun X ζ ↦
        remainderFamily_mem_supportAlg_inr_isActivityLeg_of_extendFamily h𝓔 _ _ _ X _
    · exact fun X ↦ localInteraction_mem_supportAlg_of_mem _ ν' m' (zero_mem _)
        (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩)
  · exact map_chamberFiniteActivity_copyLift_seam_chain_projected γ w ρ h hL hL1 hk hM hK'' hLM
      h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE
      (fun c ↦ ((z (lam c) : Set.Icc (-p₀) p₀) : ℝ)) (fun c ↦ (z c : ℝ)) 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ c' bT μT hT
      ν' m' hR' hRR' hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃ hBY hBn hYn hadm hY
      (fun Υ hΥ ↦ congrArg (fun y ↦ ((z y : Set.Icc (-p₀) p₀) : ℝ)) (hlam Υ hΥ)) hK'6 hK''6 he
      he1 hε hsmall hr₁ hagree h0₁ h0₂ hr hflat h𝓔 hA₁ hA₂ hC₁ hC₂
      (hZ₁ fun Υ₁ ↦ z (lam Υ₁)) (hZ₂ z) hζ

end AbelianGauge
