/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftLocalTerm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityCoverRange

/-!
# The cover local terms of the two level-zero logarithms

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13283 at `k = 0`, in the cover form
of the local calculus (`val_fluctuationLogarithm_image_eq_map_of_localTerms`): ONE family of local
terms on the covering generators over `B` whose images under the cover maps of the two tori are
the local terms of the two level-zero logarithms.

The cover local term of a polymer set `Y` in the reduction of the covering set `Ỹ` is the
continuous even lift, in the box coordinates of the smaller torus, of the signed pullback to the
covering generators of the finite activity of the smaller torus at the projected photon family.

* `val_liftContinuous_map_levelZeroFiniteActivity_of_continuous`: the continuous even lift of a
  linear image of the level-zero `F` at a continuous family has the values of that image.
* `val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover` (the
  premise `hV` of the local calculus on the smaller torus, with `p = id`): the local term of the
  smaller torus at the projected family is the image under its cover maps of the cover local
  term (the range statement
  `map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity`).
* `exists_measurePreserving_val_liftContinuous_levelZeroFiniteActivity_eq_map_cover` (the
  premises `hp` and `hV` on the top torus): at the chamber data there is one map of the box
  coordinates of the top torus to those of the smaller torus, preserving the products of the box
  Gaussians, along which the local term of the top torus at the cube lift is the image under
  the cover maps of the top torus of the cover local term (round 72's comparison along the
  signed generator map, and `copyAlgMap` after the cover maps of the smaller torus).

The hypotheses of the last statement are those of
`exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`, whose
joint witness is `LevelZeroCommonLiftLocalTermWitness`, together with the instance and weight
binders of the cover: linear orders on the two finite covering index sets (any linear order,
e.g. `LinearOrder.lift'` along `Fintype.equivFin`) and positive covering weights (e.g. the
constant `1`). No witness of the last statement with these binders is compiled in this file.

NOT HERE, said first: the correspondence of the covering polymers with the torus polymers, the
two applications of the local calculus, the agreement on flat polymers of the two logarithms.
NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Polymer

/-- **The continuous even lift of a linear image of the level-zero `F` has the values of the
image**: for a photon field continuous in a topological parameter `z`, a linear map `φ` of the
generators into a module with a basis `bc` and positive weights `wc`, the lift of
`z ↦ φ_* F(Zf(z), Y)` into the weighted even algebra of `bc`, `wc` has value `φ_* F(Zf(z), Y)` at
every `z` (`ExteriorAlgebra.continuous_repr_linearMap_apply`,
`continuous_repr_levelZeroFiniteActivity`, `ExteriorAlgebra.map_mem_even`). -/
theorem val_liftContinuous_map_levelZeroFiniteActivity_of_continuous {N K K' sc : ℕ} [NeZero N]
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₁ : Type*} [DecidableEq B₁]
    (β : (Fin 3 → ZMod N) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) [LinearOrder (ActivityLeg N sc s)] [LinearOrder (ChamberSite N × s)]
    {J Mc : Type*} [AddCommGroup Mc] [Module ℂ Mc] [Fintype J] [LinearOrder J]
    (bc : Module.Basis J ℂ Mc) (wc : J → ℝ) [Fact (∀ j, 0 < wc j)]
    (φ : (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) × (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) →ₗ[ℂ] Mc)
    {D : Type*} [TopologicalSpace D]
    {Zf : D → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hZf : ∀ σ' l, Continuous fun z ↦ Zf z σ' l)
    (c : ℂ) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) (z : D) :
    val bc wc (liftContinuous bc wc (fun z ↦ ExteriorAlgebra.map φ
        (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y)) z) =
      ExteriorAlgebra.map φ
        (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y) := by
  refine val_liftContinuous (fun S ↦ ?_)
    (fun z ↦ map_mem_even φ
      (levelZeroFiniteActivity_mem_even γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y)) z
  exact (ExteriorAlgebra.continuous_repr_linearMap_apply
    (((Pi.basisFun ℂ ((ChamberSite N × s) ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))).reindex toLex) bc
    (ExteriorAlgebra.map φ).toLinearMap
    (g := fun z ↦ levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L c (Zf z) 𝒳 ζ Y)
    (fun T ↦ continuous_repr_levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L _ c hZf 𝒳 ζ Y T)
    S).congr fun _ ↦ rfl

/-- **The local term of the smaller torus at the projected family is the image under its cover
maps of the cover local term** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13262–13266 at `k = 0`; the premise `hV` of
`val_fluctuationLogarithm_image_eq_map_of_localTerms` on the smaller torus, with the identity of
the box coordinates): for a covering set `Ỹ`, a set `B` of covering sites on which the reduction
is injective and which contains the sites over the cubes within one of `Ỹ`, a polymer set `Y` in
the reduction of `Ỹ` and every level-zero datum and connection pair, the value at a box point of
the continuous even lift of the finite activity at the projected photon family is the image
under `coverSpinorGenMap` and `coverGenMap` of the value of the continuous even lift of its signed
pullback to the covering generators over `B` (the cover local term). -/
theorem val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (h : K' ∣ K'')
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {sc : ℕ} (hsc : sc = M) {s B₁ : Type*} [DecidableEq s] [Fintype s] [DecidableEq B₁]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    [LinearOrder (CoverSite B × s)] [LinearOrder (CoverLeg B sc s)]
    (wc : CoverLeg B sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wc
      (ofLex g : ((CoverSite B × s) ×ₗ Fin 2) ⊕ _))]
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) :
    val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
      (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
        levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ bL τ q α
          L m'
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
          𝒳 ζ Y) z) =
      ExteriorAlgebra.map ((coverSpinorGenMap B s (L ^ 0 * (L * (M * K')))).prodMap
          (coverGenMap hB))
        (val (((Pi.basisFun ℂ ((CoverSite B × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wc (ofLex g))
          (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
              NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
            ExteriorAlgebra.map
              ((LinearMap.mulLeft ℂ (fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
                    latticeFermionSign (L ^ 0 * (L * (M * K')))
                      (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)) ∘ₗ
                  LinearMap.funLeft ℂ ℂ (lexMap (Prod.map
                    (coverSiteProj (B := B) (L ^ 0 * (L * (M * K')))) (id : s → s)))).prodMap
                (LinearMap.mulLeft ℂ
                    (coverGenSign (L ^ 0 * (L * (M * K'))) : CoverLeg B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
                  LinearMap.funLeft ℂ ℂ (coverGenProj hB)))
              (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ m Γ
                bL τ q α L m'
                (projectedFluctuationFamily hL h
                  (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
                  fun c ↦ (z c : ℝ))
                𝒳 ζ Y)) z)) := by
  subst sc
  refine (val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily hL h bE γ w ρ _ β
    ℓ m Γ bL τ q α m' 𝒳 p₀ wl ζ Y z).trans ?_
  refine Eq.trans ?_ (congrArg
    (ExteriorAlgebra.map ((coverSpinorGenMap B s (L ^ 0 * (L * (M * K')))).prodMap
      (coverGenMap hB)))
    (val_liftContinuous_map_levelZeroFiniteActivity_of_continuous γ w ρ _ β ℓ m Γ bL τ q α L
      (((Pi.basisFun ℂ ((CoverSite B × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (CoverLeg B M s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wc (ofLex g)) _
      (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀ ↦ projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
      (fun σ' l ↦ (continuous_projectedFluctuationFamily_weakenedBasisFluctuation hL h bE σ' l).comp
        (continuous_pi fun c ↦ continuous_subtype_val.comp (continuous_apply c))) m' 𝒳 ζ Y
      z).symm)
  exact (map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity (K := L * K')
    (by ring) γ w ρ β ℓ m Γ bL τ q α L m' _ 𝒳 ζ hB hBY hY).symm

/-- **One measure-preserving map of the box coordinates along which the local terms of the top
torus are the images of the cover local terms** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13283 at `k = 0`; the premises `hp` and `hV` of
`val_fluctuationLogarithm_image_eq_map_of_localTerms` on the top torus): under the hypotheses on
the chamber data, `Ỹ` and `B` of
`exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`, with
linear orders on the covering modes and legs over `B` and positive covering weights, there is a
map `p` from the box coordinates of the top torus to those of the smaller torus that carries the
product of the box Gaussians of the top torus to that of the smaller torus, and for all
connection pairs whose lifts agree on the links meeting `B`, every polymer set `Y` in the
reduction of `Ỹ` and every box point `z₂` of the top torus, the local term of the top torus at
its own family at the cube lift of `Y` at `z₂` is the image under the cover maps of the top torus
(`coverSpinorGenMap`, `coverGenMap`) of the cover local term of `Y` at `p z₂`: the continuous
even lift of the signed pullback to the covering generators of the finite activity of the
smaller torus at the projected family. The cover local term is the one of
`val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover`, so the two
tori have ONE family of covering local terms. NARROWER THAN THE PRINT: the photon family only. -/
theorem exists_measurePreserving_val_liftContinuous_levelZeroFiniteActivity_eq_map_cover
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} (hsc : sc = M)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K''))) × s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ}
    (hq : q ≠ 0) (α : ℝ) (m' : ℂ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₁
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₂
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))]
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    [LinearOrder (CoverSite B × s)] [LinearOrder (CoverLeg B sc s)]
    (wc : CoverLeg B sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wc
      (ofLex g : ((CoverSite B × s) ×ₗ Fin 2) ⊕ _))] :
    ∃ pc : (∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
        Set.Icc (-p₀) p₀) →
        (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-p₀) p₀),
      MeasurePreserving pc (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀)
        (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀) ∧
      ∀ (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
        (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ),
        (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
            𝒜₁ (linkLatticeProj _ l) = 𝒜₂ (linkLatticeProj _ l) ∧
              𝒞₁ (linkLatticeProj _ l) = 𝒞₂ (linkLatticeProj _ l)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * K')), Y ⊆ Yt.image (latticeProj (L * K')) →
        ∀ z₂ : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
          Set.Icc (-p₀) p₀,
        val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl₂ (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K''), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
            (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α
            L m'
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE fun c ↦ (z c : ℝ))
            (connectedPolymers (L * K''))
            (𝒜₂ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₂)
            (Y.image (copyLift (mul_dvd_mul_left L h) Yt))) z₂) =
          ExteriorAlgebra.map ((coverSpinorGenMap B s (L ^ 0 * (L * (M * K'')))).prodMap
              (coverGenMap (injOn_latticeProj_of_dvd
                (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB)))
            (val (((Pi.basisFun ℂ ((CoverSite B × s) ×ₗ Fin 2)).prod
                (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2))).reindex toLex)
              (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wc (ofLex g))
              (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
                  NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
                ExteriorAlgebra.map
                  ((LinearMap.mulLeft ℂ (fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
                        latticeFermionSign (L ^ 0 * (L * (M * K')))
                          (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)) ∘ₗ
                      LinearMap.funLeft ℂ ℂ (lexMap (Prod.map
                        (coverSiteProj (B := B) (L ^ 0 * (L * (M * K')))) (id : s → s)))).prodMap
                    (LinearMap.mulLeft ℂ
                        (coverGenSign (L ^ 0 * (L * (M * K'))) : CoverLeg B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
                      LinearMap.funLeft ℂ ℂ (coverGenProj hB)))
                  (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
                    bL
                    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
                      ZMod.torusLift) q α L m'
                    (projectedFluctuationFamily hL h
                      (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
                      fun c ↦ (z c : ℝ))
                    (connectedPolymers (L * K'))
                    (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
                      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
                    Y)) (pc z₂))) := by
  have h2 : 2 * sc < L ^ 0 * (L * (M * K')) := by
    rw [hsc, pow_zero, one_mul]
    have hM0 := NeZero.pos M
    omega
  refine (exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber
    hL hL2 hM hK'' h hLM hoddM h4 h3 bE hsc γ w ρ m Γ bL hq α m' p₀ wl₁ wl₂ hadm hB hBY).elim
    fun pc hp ↦ ⟨pc, hp.1, fun 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζ Y hY z₂ ↦ ?_⟩
  refine (hp.2 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζ Y hY z₂).symm.trans ?_
  refine (congrArg
    (copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s)
    (val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover hL h bE
      hsc γ w ρ _ L m Γ bL _ q α m' _ p₀ wl₁ _ hB hBY wc hY (pc z₂))).trans ?_
  exact (AlgHom.comp_apply _ _ _).symm.trans (AlgHom.congr_fun
    (copyAlgMap_comp_map_coverSpinorGenMap_prodMap_coverGenMap
      (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB h2) _)

end AbelianGauge
