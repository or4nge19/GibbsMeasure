/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLogarithmCoverAgreement

/-!
# The logarithms of two tori at the activity legs are images of one covering element

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13283–13288 at `k ≥ 1` ("The lemma's
logarithm clause identifies `E_k^#` on each flat polymer"), read at the activity legs: `E_k^#` is
the restriction to the activity legs of the connected logarithm at the generators of the first
localization (`chamberActivityLogarithmOf`), and agreement on flat polymers
(`Extraction.AgreeOnFlat`) is stated with the cover map `coverGenMap` of the activity legs.

* `Extraction.funLeft_lexMap_inr_comp_coverFirstGenMap`: the restriction to the activity legs
  after the cover map of the generators of the first localization is `coverGenMap` after the
  restriction to the covering legs.
* `Extraction.map_funLeft_lexMap_inr_map_coverFirstGenMap`: the same for the algebra maps.
* **`exists_map_funLeft_chamberFluctuationLogarithmOf_eq_map_coverGenMap_projected`**: at the
  data of the flow, the restrictions to the activity legs of the logarithm of the smaller torus
  at the projected photon family and of the logarithm of the top torus at its own family, at the
  reductions of a covering polymer `Ỹ`, are the images under `coverGenMap` of ONE element of the
  algebra of the covering legs over `B`
  (`exists_chamberFluctuationLogarithmOf_eq_map_coverFirstGenMap_projected`).

NOT HERE, said first: the relation `Extraction.AgreeOnFlat` of `chamberActivityLogarithmOf` at
every set `B` of that relation (the global pullback of the connection pair, the coefficient
locality `chamberFluctuationLogarithmOf_congr_of_meets`, the covering element moved to a larger
`B`), the common mass `m' = m_k + m(𝓔_i)` of the two tori, the common lift of a general flat
polymer, the hypotheses at the data of the flow. NARROWER THAN THE PRINT: the photon family
only; the connections agree on the links meeting `R'`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace
  Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge

namespace Extraction

open OddCover

variable {Bu B : Finset (Fin 3 → ℤ)} {sc N Nu : ℕ} {s : Type*}

/-- **The restriction to the activity legs after the cover map of the first localization is
`coverGenMap` after the restriction to the covering legs** (QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13076; the restriction form of
`coverFirstGenMap_comp_extendByZero_lexMap_inr`): on sets `B_u`, `B` on which the reductions are
injective. A function on the covering generators is the sum of the extensions by zero of its two
restrictions; the cover map carries the first to an extension along the unit labels, which
restricts to zero, and the second to the extension of its image under `coverGenMap`
(`coverFirstGenMap_comp_extendByZero_lexMap_inl`,
`coverFirstGenMap_comp_extendByZero_lexMap_inr`). -/
theorem funLeft_lexMap_inr_comp_coverFirstGenMap [NeZero N] [Finite s]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu))) ∘ₗ
      coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB =
      coverGenMap hB ∘ₗ LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, a = LinearMap.funLeft ℂ ℂ
      (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = LinearMap.funLeft ℂ ℂ
      (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) v := ⟨_, rfl⟩
  have hv : v = Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) a +
      Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) b := by
    rw [ha, hb]
    funext q
    obtain ⟨⟨x | y, c⟩, rfl⟩ := toLex.surjective q
    · have h1 := extend_lexMap_inl_toLex_inl (β := CoverLeg B sc s)
        (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) v) x c
      have h2 := extend_lexMap_inr_toLex_inl
        (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s))
          v) x c
      exact ((congrArg₂ (fun p r : ℂ ↦ p + r) h1 h2).trans (add_zero _)).symm
    · have h1 := extend_lexMap_inl_toLex_inr
        (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) v) y c
      have h2 := extend_lexMap_inr_toLex_inr (α := Bu × s)
        (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s))
          v) y c
      exact ((congrArg₂ (fun p r : ℂ ↦ p + r) h1 h2).trans (zero_add _)).symm
  have e1 : coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB
        (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : Bu × s → CoverFirstLeg Bu B sc s)) a) =
      Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inl : (Fin 3 → ZMod Nu) × s → FirstLeg N sc s (Fin 3 → ZMod Nu)))
        (coverUnitGenMap Bu s Nu a) :=
    LinearMap.congr_fun (coverFirstGenMap_comp_extendByZero_lexMap_inl hBu hB) a
  have e2 : coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB
        (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s)) b) =
      Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu)))
        (coverGenMap hB b) :=
    LinearMap.congr_fun (coverFirstGenMap_comp_extendByZero_lexMap_inr hBu hB) b
  have z1 : ∀ u, LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu)))
        (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inl : (Fin 3 → ZMod Nu) × s → FirstLeg N sc s (Fin 3 → ZMod Nu))) u) =
      0 := fun u ↦ LinearMap.congr_fun funLeft_lexMap_inr_comp_extendByZero_lexMap_inl u
  have z2 : ∀ u, LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu)))
        (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu))) u) =
      u := fun u ↦ LinearMap.congr_fun funLeft_lexMap_inr_comp_extendByZero_lexMap_inr u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hb, hv, map_add, e1, e2, map_add, z1, z2,
    zero_add]

/-- **The restriction to the activity legs of an image under the cover map of the first
localization** is the image under `coverGenMap` of the restriction to the covering legs
(`funLeft_lexMap_inr_comp_coverFirstGenMap`, `ExteriorAlgebra.map_comp_map`). -/
theorem map_funLeft_lexMap_inr_map_coverFirstGenMap [NeZero N] [Finite s]
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (x : ExteriorAlgebra ℂ (CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
          (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s (Fin 3 → ZMod Nu))))
        (ExteriorAlgebra.map (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) Nu hB) x) =
      ExteriorAlgebra.map (coverGenMap hB) (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : CoverLeg B sc s → CoverFirstLeg Bu B sc s))) x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, funLeft_lexMap_inr_comp_coverFirstGenMap hBu hB]

end Extraction

open Extraction OddCover Polymer

/-- HYPOTHESES, said first: those of
`exists_chamberFluctuationLogarithmOf_eq_map_coverFirstGenMap_projected`.
**The logarithms of the two tori at the levels `k ≥ 1`, restricted to the activity legs, are
images of ONE covering element under `coverGenMap`** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13283–13288, "The lemma's logarithm clause identifies `E_k^#` on
each flat polymer", in the form of the conclusion of `Extraction.AgreeOnFlat` at the set `B` of
the common lift): there is one element `x` of the algebra of the covering legs over `B` such
that the restriction to the activity legs of the logarithm of the smaller torus at the projected
photon family, at the reduction of `Ỹ` and the connection `(A₁ + A_χ, 𝒞₁)`, is the image of `x`
under `coverGenMap` of the smaller torus, and the restriction of the logarithm of the top torus
at its own family at `(A₂ + A_χ, 𝒞₂)` is the image of `x` under `coverGenMap` of the top torus.
`x` is the restriction to the covering legs of the covering cluster sum
(`map_funLeft_lexMap_inr_map_coverFirstGenMap`). These restrictions are the bodies of
`chamberActivityLogarithmOf` at the chamber data with one mass `m'`; that specialization and the
common mass are not stated here. NARROWER THAN THE PRINT: the photon family only; the
connections agree on the links meeting `R'`. -/
theorem exists_map_funLeft_chamberFluctuationLogarithmOf_eq_map_coverGenMap_projected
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
    ∃ x : ExteriorAlgebra ℂ (CoverLeg B (L ^ k * M) s ×ₗ Fin 2 → ℂ), ExteriorAlgebra.map
      (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s →
      FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))))))
      (chamberFluctuationLogarithmOf γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'))))
      (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M
      * K')))) L k ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L *
      (M * K')))) L k (L * (M * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' (fun X (ζ :
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod
      (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L *
      (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k
      * M) s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
      * K')) 0 (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k
      * M) s (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X ζ)) X (ζ.1 - (chamberSeamField (L
      ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), ζ.2)) (localInteraction (fun x : ChamberSite (L ^
      k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M *
      K'))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L
      ^ k * M) s (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0) (connectedPolymers (L * K'))
      (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE))
      p₀ wW wl₁ (connectedPolymers (L * K')) (connectedPolymers (L * K')) (Yt.image (latticeProj (L
      * K'))) (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁)) =
      ExteriorAlgebra.map (coverGenMap hB) x ∧ ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (lexMap
      (Sum.inr : ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s → FirstLeg (L ^ k * (L * (M *
      K''))) (L ^ k * M) s (Fin 3 → ZMod (L * (M * K'')))))) (chamberFluctuationLogarithmOf γ w ρ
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
      (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q), 𝒞₂)) = ExteriorAlgebra.map (coverGenMap
      (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M
      h))) hB)) x := by
  refine (exists_chamberFluctuationLogarithmOf_eq_map_coverFirstGenMap_projected γ w ρ h hL hL1 hk
    hM hK'' hLM h3 h4 π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' bE p₀ 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ c' bT μT hT ν' m' hR'
    hRR' hBu hB hBR' hcR' hBBu hBBu₃ hR hR₃ hBY hBn hYn hadm hK'6 hK''6 he he1 hε hsmall hr₁ hagree
    h0₁ h0₂ hr hflat h𝓔 hA₁ hA₂ hC₁ hC₂ hZ₁ hZ₂ hζ wW wl₁ wl₂ hw hBs hBsY).elim fun x hx ↦
    ⟨ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : CoverLeg B (L ^ k * M) s →
    CoverFirstLeg Bu B (L ^ k * M) s))) x, ?_, ?_⟩
  · exact (congrArg _ hx.1).trans (map_funLeft_lexMap_inr_map_coverFirstGenMap hBu hB x)
  · exact (congrArg _ hx.2).trans (map_funLeft_lexMap_inr_map_coverFirstGenMap
      (injOn_latticeProj_of_dvd (mul_dvd_mul_left L (mul_dvd_mul_left M h)) hBu)
      (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M
      h))) hB) x)

end AbelianGauge
