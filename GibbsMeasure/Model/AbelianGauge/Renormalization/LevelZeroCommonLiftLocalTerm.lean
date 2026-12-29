/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionNonconstant
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiBlocks

/-!
# The local terms of the level-zero logarithms along the common lift

The level-zero connected logarithm at a photon family (`levelZeroFluctuationLogarithmOf`) reads
its local terms as continuous even lifts of the level-zero finite activity in the box coordinates
(`WeightedEven.liftContinuous`), integrated against the product of the box Gaussians. This file
carries the comparison of the finite activities at the chamber
(`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`) to those local terms
and to the two coordinate sets (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13271–13283: "the common photon field identifies the vertex factors", "each common photon
coordinate has the same normalized truncated Gaussian law; unused coordinates and modes integrate
to one").

* `continuous_projectedFluctuationFamily_weakenedBasisFluctuation`,
  `val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily`: the projected top
  family is continuous in the box coordinates, so the continuous even lift of the finite activity
  at that family has its values (the statement recorded as owed in the docstring of
  `levelZeroFluctuationLogarithmOf`, at this family).
* `injOn_torusReduce_cubeIndex_mem_image`, `exists_leftInverse_sliceIndexReduce`: the reduction of
  the fluctuation indices has a section that inverts it on the indices over the covering set.
* `copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`: the signed generator map
  carries the local term of the smaller torus at the projected family to the local term of the
  top torus at the cube lift, at box points agreeing over the copy.
* `exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber`: there
  is ONE map of the box coordinates of the top torus to those of the smaller torus, preserving
  the products of the box Gaussians, along which the local terms correspond for every connection
  pair and every polymer set in the reduction of the covering set.

NOT HERE, said first: the agreement on flat polymers of the two logarithms (the transport of the
Mayer activities and of the field integral along the signed generator map, which is not an
injection of the generators of the smaller torus, and the support of the logarithm on the legs
over `B`). NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass
gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Polymer

/-- **The projected top family is continuous in the box coordinates**: it is the top torus's
weakened photon field, a finite sum of constants times coordinates, at the coordinates pulled
back along the reduction of the fluctuation indices. -/
theorem continuous_projectedFluctuationFamily_weakenedBasisFluctuation {L M K' K'' : ℕ}
    [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (h : K' ∣ K'') {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3)) :
    Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
      projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z σ' l := by
  simp only [projectedFluctuationFamily, weakenedBasisFluctuation, mulVec, dotProduct]
  exact continuous_finsetSum _ fun Υ _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_apply _))

/-- **The continuous even lift of the level-zero `F` at the projected top family has the values
of `F`** (the local terms of `levelZeroFluctuationLogarithmOf` at the family
`projectedFluctuationFamily hL h (weakenedBasisFluctuation …)`; the instance of
`val_liftContinuous_levelZeroFiniteActivity_of_continuous` at that family, whose continuity in
the box coordinates is `continuous_projectedFluctuationFamily_weakenedBasisFluctuation`). -/
theorem val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily {L M K' K'' : ℕ}
    [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (h : K' ∣ K'') {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ}
    {s B : Type*} [DecidableEq s] [Fintype s] [DecidableEq B]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod (L * K')))
    (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) :
    val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
      (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
          𝒳 ζ Y) z) =
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
        𝒳 ζ Y :=
  val_liftContinuous_levelZeroFiniteActivity_of_continuous γ w ρ p β ℓ m Γ bL τ q α L wl
    (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀ ↦ projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
    (fun σ' l ↦ (continuous_projectedFluctuationFamily_weakenedBasisFluctuation hL h bE σ' l).comp
      (continuous_pi fun c ↦ continuous_subtype_val.comp (continuous_apply c))) m' 𝒳 ζ Y z

/-- **The reduction of the sites is injective over the covering set** (QED3.tex 31a47c5
eq:rgcov-lift-separation l.13080–13084): if `B` contains the covering sites over the cubes
within one of `Ỹ` and the reduction to `(ℤ/N₁)³` is injective on `B`, then for `N₁ ∣ N₂ = M K₂`
the reduction `(ℤ/N₂)³ → (ℤ/N₁)³` is injective on the sites whose `M`-cube is the reduction of a
cube of `Ỹ` (each is the reduction of a site of `B`,
`exists_latticeProj_eq_of_cubeIndex_mem_image`). -/
theorem injOn_torusReduce_cubeIndex_mem_image {M K₂ N₁ N₂ : ℕ} [NeZero M] [NeZero N₂]
    (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) :
    Set.InjOn (torusReduce (Fin 3) hN)
      {x : Fin 3 → ZMod N₂ | cubeIndex M K₂ x ∈ Yt.image (latticeProj K₂)} := by
  intro x hx y hy hxy
  obtain ⟨u, ⟨yu, hyu, hu⟩, rfl, -⟩ := exists_latticeProj_eq_of_cubeIndex_mem_image hN₂ hx
  obtain ⟨v, ⟨yv, hyv, hv⟩, rfl, -⟩ := exists_latticeProj_eq_of_cubeIndex_mem_image hN₂ hy
  rw [torusReduce_latticeProj, torusReduce_latticeProj] at hxy
  rw [hB (mem_coe.2 (hBY u yu hyu hu)) (mem_coe.2 (hBY v yv hyv hv)) hxy]

/-- **A section of the reduction of the fluctuation indices that inverts it over the covering
set** (the common photon coordinates, QED3.tex 31a47c5 l.13246–13248 and l.13271–13274): under
the hypotheses on `B` of the agreement on flat polymers there is a map `λ` from the fluctuation
indices of the smaller torus to those of the top torus with `ρ ∘ λ = id` (`ρ = sliceIndexReduce`;
so `λ` is injective) and `λ (ρ Υ) = Υ` for every index `Υ` of the top torus all of whose sites
lie in `M`-cubes of the reduction of `Ỹ` (`injOn_sliceIndexReduce_of_injOn`,
`sliceIndexReduce_surjective`). -/
theorem exists_leftInverse_sliceIndexReduce {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [NeZero K''] (hL : Odd L) (h : K' ∣ K'') (κb : Type*) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L * (M * K'))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) :
    ∃ lam : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
      (∀ Υ, sliceIndexReduce κb hL (mul_dvd_mul_left M h) (lam Υ) = Υ) ∧
        ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
            cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
          lam (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = Υ := by
  classical
  have hT := injOn_torusReduce_cubeIndex_mem_image (M := M) (K₂ := L * K'')
    (N₂ := L * (M * K'')) (Nat.mul_left_comm M L K'')
    (mul_dvd_mul_left L (mul_dvd_mul_left M h)) hB hBY
  have hinj : Set.InjOn (sliceIndexReduce κb hL (mul_dvd_mul_left M h))
      {Υ | ∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))} :=
    (injOn_sliceIndexReduce_of_injOn hL (mul_dvd_mul_left M h) hT).mono
      (by exact fun Υ hΥ x hx ↦ hΥ x (sliceBasisPoints_subset_sliceBasisSites Υ hx))
  refine ⟨fun Υ₁ ↦ if hΥ : ∃ Υ₂ ∈ {Υ | ∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))},
        sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ₂ = Υ₁ then hΥ.choose
      else (sliceIndexReduce_surjective (κ := κb) hL (mul_dvd_mul_left M h) Υ₁).choose,
    fun Υ₁ ↦ ?_, fun Υ₂ hΥ₂ ↦ ?_⟩
  · dsimp only
    split_ifs with hΥ
    · exact hΥ.choose_spec.2
    · exact (sliceIndexReduce_surjective (κ := κb) hL (mul_dvd_mul_left M h) Υ₁).choose_spec
  · dsimp only
    split_ifs with hΥ
    · exact hinj hΥ.choose_spec.1 hΥ₂ hΥ.choose_spec.2
    · exact absurd ⟨Υ₂, hΥ₂, rfl⟩ hΥ

/-- **The local terms of the two level-zero logarithms correspond along the common lift**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`, the hypothesis of
the local calculus on the local terms, l.13276–13283): under the hypotheses of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`, at box points `z₁`,
`z₂` of the two tori that agree over the copy (`z₁ (ρ Υ) = z₂ Υ` for the fluctuation indices `Υ`
of the top torus whose sites lie in `M`-cubes of the reduction of `Ỹ`), the signed generator map
carries the value at `z₁` of the continuous even lift of the finite activity of the smaller torus
at the projected photon family (the local term of `levelZeroFluctuationLogarithmOf` there) to the
value at `z₂` of the continuous even lift of the finite activity of the top torus at its own
family (the local term of `levelZeroFluctuationLogarithm`) at the cube lift of `Y`. Both lifts
have the values of the finite activities
(`val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily`,
`val_liftContinuous_levelZeroFiniteActivity`). NARROWER THAN THE PRINT: the photon family only. -/
theorem copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber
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
    (hq : q ≠ 0) (α : ℝ) (m' : ℂ) (p₀ : ℝ)
    (wl₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₁
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2 → ℝ)
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₂
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))]
    (z₁ : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀)
    (z₂ : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
      Set.Icc (-p₀) p₀)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      (z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) : ℝ) = z₂ Υ)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (hζ : (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
        𝒜₁ (linkLatticeProj _ l) = 𝒜₂ (linkLatticeProj _ l) ∧
          𝒞₁ (linkLatticeProj _ l) = 𝒞₂ (linkLatticeProj _ l)))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s
      (val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl₁ (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
            L m'
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
            (connectedPolymers (L * K'))
            (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
            Y) z₁)) =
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
            (Y.image (copyLift (mul_dvd_mul_left L h) Yt))) z₂) := by
  refine (congrArg
    (copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s)
    (val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily hL h bE γ w ρ _ _ L m
      Γ bL _ q α m' _ p₀ wl₁ _ Y z₁)).trans ?_
  refine Eq.trans ?_ (val_liftContinuous_levelZeroFiniteActivity γ w ρ _ _ L m Γ bL _ q α m' _
    bE p₀ wl₂ _ _ z₂).symm
  exact map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber hL hL2 hM hK'' h
    hLM hoddM h4 h3 bE hsc γ w ρ m Γ bL hq α m' (fun c ↦ (z₁ c : ℝ)) (fun c ↦ (z₂ c : ℝ)) hadm
    hB hBY hz 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζ hY

/-- **One measure-preserving map of the box coordinates along which the local terms of the two
logarithms correspond** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13283:
"each common photon coordinate has the same normalized truncated Gaussian law; unused coordinates
and modes integrate to one"): under the hypotheses on the chamber data, `Ỹ` and `B` of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber` there is a map `p` from
the box coordinates of the top torus to those of the smaller torus (the restriction along a
section of the reduction of the fluctuation indices, `exists_leftInverse_sliceIndexReduce`) such
that `p` carries the product of the box Gaussians of the top torus to that of the smaller torus
(`MeasureTheory.measurePreserving_pi_restrict_injective`), and for all connection pairs whose
lifts agree on the links meeting `B`, every polymer set `Y` in the reduction of `Ỹ` and every box
point `z₂` of the top torus the signed generator map carries the local term of the smaller torus
at the projected family at `p z₂` to the local term of the top torus at the cube lift of `Y` at
`z₂`. These are the premises `hp` and `hV` of the comparison of the logarithms from local terms
(`val_fluctuationLogarithm_image_eq_map_of_localTerms`), in the torus-to-torus form, with the
signed generator map `copyAlgMap` in the place of an injection of generators; the comparison of
the logarithms itself is not proved here. NARROWER THAN THE PRINT: the photon family only. -/
theorem exists_measurePreserving_copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber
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
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) :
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
        copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s
          (val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl₁ (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
            L m'
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) fun c ↦ (z c : ℝ))
            (connectedPolymers (L * K'))
            (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
              (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁)
            Y) (pc z₂))) =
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
            (Y.image (copyLift (mul_dvd_mul_left L h) Yt))) z₂) := by
  have hB' : Set.InjOn (latticeProj (L * (M * K'))) (B : Set (Fin 3 → ℤ)) := by
    have hB0 := hB
    rw [pow_zero, one_mul] at hB0
    exact hB0
  obtain ⟨lam, hρl, hlam⟩ := exists_leftInverse_sliceIndexReduce hL h κb hB' hBY
  have hinj : Function.Injective lam := fun a b hab ↦ by rw [← hρl a, hab, hρl b]
  have : IsProbabilityMeasure (ProbabilityTheory.boxGaussian p₀) :=
    ProbabilityTheory.isProbabilityMeasure_boxGaussian (Fact.out : 0 < p₀)
  refine ⟨fun z₂ Υ₁ ↦ z₂ (lam Υ₁), measurePreserving_pi_restrict_injective
    (fun _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') ↦
      ProbabilityTheory.boxGaussian p₀) hinj, fun 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζ Y hY z₂ ↦ ?_⟩
  exact copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber hL hL2 hM hK'' h hLM hoddM
    h4 h3 bE hsc γ w ρ m Γ bL hq α m' p₀ wl₁ wl₂ (fun Υ₁ ↦ z₂ (lam Υ₁)) z₂ hadm hB hBY
    (fun Υ hΥ ↦ congrArg (fun y ↦ ((z₂ y : Set.Icc (-p₀) p₀) : ℝ)) (hlam Υ hΥ)) 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂
    hζ hY

end AbelianGauge
