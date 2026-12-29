/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCoverLocalTerm

/-!
# The incoming level-zero logarithms of two tori agree on flat polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0` ("These verify
every hypothesis of lem:rgnl-local-calculus ... The lemma's logarithm clause identifies `E_k^#`
on each flat polymer"), in the cover form: the logarithm comparison at the covering polymers
(`val_fluctuationLogarithm_connectedPolymers_eq_map_cover`) applied twice with ONE family of
covering local terms (`LevelZeroCoverLocalTerm`), once to the smaller torus at the projected
photon family with the identity of the box coordinates, once to the top torus at its own family
along the measure-preserving map of the box coordinates.

* `levelZeroFluctuationLogarithmOf_image_latticeProj_eq_map_coverGenMap`: for every level-zero
  datum and photon family, the logarithm at the polymers `connectedPolymers` at the reduction of
  a set `X̃` of covering cubes is the image under `coverGenMap` of the covering cluster sum, once
  the local terms at the reductions of the covering polymers inside `X̃` are the images of
  covering local terms along a measure-preserving map of the box coordinates.
* `agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber`: at the chamber data (blocks of side `L`,
  the nested phase map, the seam at `π / q`, the polymers `connectedPolymers`), the level-zero
  logarithm of the top torus at its own photon family and the level-zero logarithm of the smaller
  torus at the projected family, each read at its seam-translated connection, agree on flat
  polymers (`Extraction.AgreeOnFlat`) at every margin `r ≥ 2L + 2`, on arbitrary connection
  domains. The Mayer identification is derived inside the comparison, not assumed.

The hypotheses are the window conditions of
`exists_measurePreserving_val_liftContinuous_levelZeroFiniteActivity_eq_map_cover` and the
equality of the weights of corresponding legs of the two tori; they hold at the data of the flow
(`agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`,
`Renormalization/LevelZeroScaledCorrectionAgreement`).

NARROWER THAN THE PRINT: the photon family only; level zero only. Nothing here is a claim about a
mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm MeasureTheory EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Polymer

/-- **The level-zero logarithm at the reduction of `X̃` is the image of the covering cluster
sum** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13276–13288 at `k = 0`;
`val_fluctuationLogarithm_connectedPolymers_eq_map_cover` at the level-zero logarithm with the
cover maps `coverSpinorGenMap`, `coverGenMap`, the mode weights `1/48` and the box laws): for
every level-zero datum, photon family `Z` and connection pair on a torus with `K` cubes per side,
let `X̃` be a set of covering cubes with `|x_a - y_a| + 1 < K`, `Λ` the set of the wall-connected
sets inside `X̃`, `B` a set of covering sites on which the reduction is injective, with linear
orders on the covering modes and legs over `B` and positive covering weights `wc` carried by the
reduction of the legs. If, along a map `pc` carrying the product of the box Gaussians to a
product law `μc` of covering coordinates, the local term of the torus at the reduction of every
`t ∈ Λ` is the image under the two cover maps of a covering local term `V t`, then the logarithm
at the polymers `connectedPolymers K` at the reduction of `X̃` is the image under `coverGenMap` of
the covering cluster sum over `Λ` of the integrated Mayer activities of `exp V - 1`. The
local-term premise is `LevelZeroCoverLocalTerm`'s conclusion at the chamber data. -/
theorem levelZeroFluctuationLogarithmOf_image_latticeProj_eq_map_coverGenMap
    {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B₁ : Type*} [DecidableEq B₁]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    {X : Finset (Fin 3 → ℤ)} (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ a, |x a - y a| + 1 < (K : ℤ))
    {Λ : Finset (Finset (Fin 3 → ℤ))}
    (hΛ : ∀ t, t ∈ Λ ↔ t ⊆ X ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (t : Set (Fin 3 → ℤ))).Connected)
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    [LinearOrder (CoverSite B × s)] [LinearOrder (CoverLeg B sc s)]
    (wc : CoverLeg B sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wc j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wc
      (ofLex g : ((CoverSite B × s) ×ₗ Fin 2) ⊕ _))]
    (hwc : ∀ j, wl (coverGenProj hB j) = wc j)
    {Lc : Type*} [Fintype Lc] {Ωc : Lc → Type*} [∀ l, TopologicalSpace (Ωc l)]
    [∀ l, CompactSpace (Ωc l)] [∀ l, MeasurableSpace (Ωc l)] [∀ l, BorelSpace (Ωc l)]
    [∀ l, SecondCountableTopology (Ωc l)] (μc : ∀ l, Measure (Ωc l))
    [∀ l, IsProbabilityMeasure (μc l)]
    (pc : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) → (∀ l, Ωc l))
    (hpc : MeasurePreserving pc (Measure.pi fun _ ↦ ProbabilityTheory.boxGaussian p₀)
      (Measure.pi μc))
    (V : ↥Λ → C((∀ l, Ωc l), WeightedEven
      (((Pi.basisFun ℂ ((CoverSite B × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wc (ofLex g))))
    (hV : ∀ (t : ↥Λ) (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' (Z fun c ↦ (z c : ℝ)) 𝒳 ζ
            ((t : Finset (Fin 3 → ℤ)).image (latticeProj K))) z) =
        ExteriorAlgebra.map ((coverSpinorGenMap B s (L ^ 0 * (L * (M * K')))).prodMap
          (coverGenMap hB)) (val _ _ (V t (pc z)))) :
    levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl
        (connectedPolymers K) (connectedPolymers K) (X.image (latticeProj K)) ζ =
      ExteriorAlgebra.map (coverGenMap hB)
        (val _ _ ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).overlapGraph.localClusterSum id
          (fun X₀ ↦ fieldGaussianIntegral (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2)) wc
            (Real.sqrt 48)
            (fun _ : CoverSite B × s ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) μc
            ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).mayerActivity
              (Subtype.val : ↥Λ → Finset (Fin 3 → ℤ))
              (fun t ↦ NormedSpace.exp (V t) - 1) X₀)) Λ X)) := by
  unfold levelZeroFluctuationLogarithmOf fluctuationActivity coverGenMap
  exact val_fluctuationLogarithm_connectedPolymers_eq_map_cover
    (κ := CoverSite B × s) (κ' := ChamberSite (L ^ 0 * (L * (M * K'))) × s) (w := wc)
    (w' := wl) (Real.sqrt 48) (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) μc
    (Ω' := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) hX hΛ pc hpc
    (coverSpinorGenMap B s (L ^ 0 * (L * (M * K'))))
    (diagonalGaussianMoment_coverSpinorGenMap_pair hB
      (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
      (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) fun _ ↦ rfl)
    (coverGenProj_injective hB) (c := coverGenSign (L ^ 0 * (L * (M * K'))))
    (norm_coverGenSign _) hwc V
    (fun Y : ↥(connectedPolymers K) ↦ liftContinuous _ _
      fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-p₀) p₀ ↦
        levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' (Z fun c ↦ (z c : ℝ)) 𝒳 ζ
          (Y : Finset (Fin 3 → ZMod K)))
    (fun t _ z ↦ hV t z)

/-- **The incoming level-zero logarithms agree on flat polymers** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13288 at `k = 0`: "The lemma's logarithm clause identifies
`E_k^#` on each flat polymer"): at the chamber data on the tori of sides `L M K'` and `L M K''`,
`K' ∣ K''`, under the window conditions of the local-term comparison (`L` odd, `2 ≤ L`, `M` and
`K''` odd, `L ∣ M`, `M / L` odd, `4 L < M`, `3 M + L ≤ L M K'`, `q ≠ 0`) and for leg weights of
the two tori that agree on the reductions of every covering leg, the level-zero logarithm of the
top torus at its own photon family and the level-zero logarithm of the smaller torus at the
projected family, each at the polymers `connectedPolymers` and at the seam-translated connection
`(𝒜 + A_χ, 𝒞)`, `A_χ` the seam at `π / q`, agree on flat polymers at every margin `r ≥ 2L + 2`,
on arbitrary connection domains: for a wall-connected covering polymer `X̃` with spans below the
cube counts by `r`, a set `B` of covering sites with the two injectivities containing the sites
over the cubes within one of `X̃`, and connection pairs whose lifts agree on the links meeting
`B`, both values are the images under `coverGenMap` of the covering cluster sum of the
integrated Mayer activities of the covering local terms over the wall-connected covering
polymers inside `X̃` (`val_fluctuationLogarithm_connectedPolymers_eq_map_cover` twice). The
covering weights are those of the smaller torus on the reductions; the Mayer identification is
derived in the comparison. NARROWER THAN THE PRINT: the photon family only. -/
theorem agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber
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
    (wl₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl₁ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₁
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl₂ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₂
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K''))) × s) ×ₗ Fin 2) ⊕ _))]
    (hw : ∀ (B : Finset (Fin 3 → ℤ))
      (hB₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
      (hB₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) (B : Set (Fin 3 → ℤ)))
      (g : CoverLeg B sc s ×ₗ Fin 2), wl₂ (coverGenProj hB₂ g) = wl₁ (coverGenProj hB₁ g))
    {r : ℕ} (hr : 2 * L + 2 ≤ r)
    (dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)))
    (dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    AgreeOnFlat sc r
      (fun X (ζ : dom₂) ↦ levelZeroFluctuationLogarithmOf γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α m'
        (connectedPolymers (L * K''))
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) p₀ wl₂
        (connectedPolymers (L * K'')) (connectedPolymers (L * K'')) X
        (ζ.1.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.1.2))
      (fun X (ζ : dom₁) ↦ levelZeroFluctuationLogarithmOf γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m'
        (connectedPolymers (L * K'))
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)) p₀ wl₁
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) X
        (ζ.1.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.1.2)) := by
  intro X _ hflat B hBt hBs hBX ζt ζs hζ
  let _ : LinearOrder (CoverSite B × s) :=
    LinearOrder.lift' _ (Fintype.equivFin (CoverSite B × s)).injective
  let _ : LinearOrder (CoverLeg B sc s) :=
    LinearOrder.lift' _ (Fintype.equivFin (CoverLeg B sc s)).injective
  have : Fact (∀ j : CoverLeg B sc s ×ₗ Fin 2, 0 < wl₁ (coverGenProj hBs j)) :=
    ⟨fun _ ↦ (Fact.out : ∀ j, 0 < wl₁ j) _⟩
  have : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j))
      (ofLex g : ((CoverSite B × s) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact (Fact.out : ∀ j, 0 < wl₁ j) _⟩
  obtain ⟨Λ, hΛ⟩ := exists_finset_forall_mem_iff_subset_connected X
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr2 : ((2 * L + 1 : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by
    exact_mod_cast (by omega : 2 * L + 1 + 1 ≤ r)
  have hXs : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < ((L * K' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).2
      linarith
  have hXt : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 1 < ((L * K'' : ℕ) : ℤ) :=
    fun x hx y hy μ ↦ by
      have h1 := (hflat x hx y hy μ).1
      linarith
  have hadm : ∀ y ∈ X, ∀ y' ∈ X, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ) :=
    fun y hy y' hy' μ ↦ by
      have h1 := (hflat y hy y' hy' μ).2
      have h2 := le_abs_self (y μ - y' μ)
      linarith
  have hBY : ∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B := by
    rw [← hsc]
    exact hBX
  have hsubΛ : ∀ t : ↥Λ, (t : Finset (Fin 3 → ℤ)) ⊆ X := fun t ↦ ((hΛ t.1).1 t.2).1
  obtain ⟨pc, hpc, Htop⟩ :=
    exists_measurePreserving_val_liftContinuous_levelZeroFiniteActivity_eq_map_cover hL hL2 hM
      hK'' h hLM hoddM h4 h3 bE hsc γ w ρ m Γ bL hq α m' p₀ wl₁ wl₂ hadm hBs hBY
      (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j))
  -- the covering local terms: the signed pullbacks of the local terms of the smaller torus
  let V : ↥Λ → C((∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      WeightedEven (((Pi.basisFun ℂ ((CoverSite B × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (CoverLeg B sc s ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
          (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j)) (ofLex g))) :=
    fun t ↦ liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
      ExteriorAlgebra.map
        ((LinearMap.mulLeft ℂ (fun g : (CoverSite B × s) ×ₗ Fin 2 ↦
              latticeFermionSign (L ^ 0 * (L * (M * K')))
                (((ofLex g).1.1.1 : B) : Fin 3 → ℤ)) ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Prod.map
              (coverSiteProj (B := B) (L ^ 0 * (L * (M * K')))) (id : s → s)))).prodMap
          (LinearMap.mulLeft ℂ
              (coverGenSign (L ^ 0 * (L * (M * K'))) : CoverLeg B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
            LinearMap.funLeft ℂ ℂ (coverGenProj hBs)))
        (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ
          bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
            ZMod.torusLift) q α L m'
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)
            fun c ↦ (z c : ℝ))
          (connectedPolymers (L * K'))
          (ζs.1.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
            (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζs.1.2)
          ((t : Finset (Fin 3 → ℤ)).image (latticeProj (L * K')))))
  -- the smaller torus: the identity of the box coordinates
  have A₁ := levelZeroFluctuationLogarithmOf_image_latticeProj_eq_map_coverGenMap γ w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m'
    (connectedPolymers (L * K'))
    (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE))
    p₀ wl₁
    (ζs.1.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζs.1.2)
    hXs hΛ hBs (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j)) (fun _ ↦ rfl)
    (Ωc := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀) (fun _ ↦ ProbabilityTheory.boxGaussian p₀) id (MeasurePreserving.id _) V
    (fun t z ↦
      val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily_eq_map_cover hL h
        bE hsc γ w ρ _ L m Γ bL _ q α m' _ p₀ wl₁ _ hBs hBY
        (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j))
        (image_subset_image (hsubΛ t)) z)
  -- the top torus: the measure-preserving map of the box coordinates
  have A₂ := levelZeroFluctuationLogarithmOf_image_latticeProj_eq_map_coverGenMap γ w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
    (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α m'
    (connectedPolymers (L * K''))
    (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) p₀ wl₂
    (ζt.1.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
      (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζt.1.2)
    hXt hΛ hBt (fun j : CoverLeg B sc s ×ₗ Fin 2 ↦ wl₁ (coverGenProj hBs j)) (hw B hBs hBt)
    (Ωc := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀) (fun _ ↦ ProbabilityTheory.boxGaussian p₀) pc hpc V
    (fun t z₂ ↦ by
      have H := Htop ζs.1.1 ζs.1.2 ζt.1.1 ζt.1.2
        (fun l hl ↦ ⟨(hζ l hl).1.symm, (hζ l hl).2.symm⟩) _
        (image_subset_image (hsubΛ t)) z₂
      rw [image_image_copyLift_latticeProj (mul_dvd_mul_left L h)
        (injOn_latticeProj_of_abs_sub_add_one_lt hXs) (hsubΛ t)] at H
      exact H)
  exact ⟨_, A₂, A₁⟩

end AbelianGauge
