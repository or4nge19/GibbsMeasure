/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityCoverRange

/-!
# A joint witness of the cover maps on the modes and of the range of the finite activity

At the single covering cube `Ỹ = {0}` and the box `B` of covering sites of
`Extraction.exists_coverSiteBox`, on tori with `K₁ ∣ K₂` cubes per side, `10 ≤ K₁`: the reduction
is injective on `B`, the signed generator map between the tori after the signed cover map of the
smaller torus on the fluctuation modes is that of the top torus
(`Extraction.copySpinorMap_comp_coverSpinorGenMap`), the signed cover map preserves the pairings
of ordered products for every mode weights of the torus pulled back to the cover
(`Extraction.diagonalGaussianMoment_coverSpinorGenMap_pair`, at weights that need not be
constant), and the level-zero finite activity of the smaller torus at the reduction of `Ỹ` lies
in the range of the algebra map of the two cover maps
(`levelZeroFiniteActivity_mem_range_map_coverSpinorGenMap_prodMap_coverGenMap`), for every
level-zero datum, photon field, polymer set, mass and connection pair. The hypotheses of those
statements (the injectivity on `B`, the sites over the cubes within one of `Ỹ` in `B`, the weights
carried) hold together. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Localization

/-- **A joint witness at a single cube** (QED3.tex 31a47c5 prop:rgcov-common-lifts
l.13070–13093 and the proof of thm:rgcov-step-comparison l.13262–13266, l.13277–13279 at
`k = 0`): for cubes of side `M`, `K₁ ∣ K₂` cubes per side with `10 ≤ K₁`, there is a set `B` of
covering sites on which the reduction to `(ℤ/M K₁)³` is injective, containing the sites over the
cubes within one of `0`, with `Φ ∘ ι^{K₁} = ι^{K₂}` on the fluctuation modes, the pairings of the
modes preserved by `ι^{K₁}` at every torus weights, and the level-zero `F` of the smaller torus at
the cube `pr 0` in the range of the two cover maps. -/
theorem exists_coverSiteBox_coverSpinorGenMap_levelZeroFiniteActivity_mem_range {M K₁ K₂ K' : ℕ}
    [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero K'] (hK : K₁ ∣ K₂) (h10 : 10 ≤ K₁) {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (ActivityLeg (M * K₁) M s)]
    [LinearOrder (ChamberSite (M * K₁) × s)] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    {B₁ : Type*} [DecidableEq B₁] (β : (Fin 3 → ZMod (M * K₁)) → B₁) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (M * K₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (M * K₁)) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (M * K₁)) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K₁)))
    (ζ : (LatticeLink (Fin 3 → ZMod (M * K₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (M * K₁)) (Fin 3) → ℂ))
    (ν' : ChamberSite (M * K₁) × s → ℂˣ) :
    ∃ (B : Finset (Fin 3 → ℤ))
      (hB : Set.InjOn (latticeProj (M * K₁)) (B : Set (Fin 3 → ℤ))),
      (∀ z, (∀ μ, |latticeCoarse M z μ - (0 : Fin 3 → ℤ) μ| ≤ 1) → z ∈ B) ∧
      copySpinorMap (mul_dvd_mul_left M hK) B s ∘ₗ coverSpinorGenMap B s (M * K₁) =
        coverSpinorGenMap B s (M * K₂) ∧
      (∀ [LinearOrder (CoverSite B × s)] (u v : (CoverSite B × s) ×ₗ Fin 2 → ℂ),
        diagonalGaussianMoment ν' (ι ℂ (coverSpinorGenMap B s (M * K₁) u) *
            ι ℂ (coverSpinorGenMap B s (M * K₁) v)) =
          diagonalGaussianMoment
            (fun t ↦ ν' (Prod.map (coverSiteProj (B := B) (M * K₁)) (id : s → s) t))
            (ι ℂ u * ι ℂ v)) ∧
      levelZeroFiniteActivity (sc := M) γ w ρ (ZMod.torusCast (M * K₁)) β ℓ m Γ bL τ q α L m' Zf
          𝒳 ζ (({0} : Finset (Fin 3 → ℤ)).image (latticeProj K₁)) ∈
        (ExteriorAlgebra.map ((coverSpinorGenMap B s (M * K₁)).prodMap
          (coverGenMap (sc := M) hB))).range := by
  have hZL : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
      Set (Fin 3 → ℤ))) ≤ ((0 : ℕ) : ENNReal) := by
    have h0 : treeLength Set.univ (unitCube '' (({0} : Finset (Fin 3 → ℤ)) :
        Set (Fin 3 → ℤ))) = 0 := by
      refine treeLength_eq_zero_of_mem
        (Set.mem_univ (WithLp.toLp 2 fun i ↦ ((0 : Fin 3 → ℤ) i : ℝ))) ?_
      rintro Q ⟨n, hn, rfl⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hn
      subst hn
      exact toLp_mem_unitCube 0
    rw [h0]
    exact zero_le
  obtain ⟨B, hB₁, -, hBX1, -, -, -⟩ := exists_coverSiteBox (sc := M) (K₁ := K₁) (K₂ := K₁)
    (N₁ := M * K₁) (N₂ := M * K₁) (L := 0) rfl rfl (by rw [mul_zero, zero_add]; exact h10)
    (by rw [mul_zero, zero_add]; exact h10) (mem_singleton_self 0) hZL
  refine ⟨B, hB₁, fun z hz ↦ hBX1 z 0 (mem_singleton_self 0) hz,
    copySpinorMap_comp_coverSpinorGenMap (mul_dvd_mul_left M hK) hB₁, ?_, ?_⟩
  · intro _ u v
    exact diagonalGaussianMoment_coverSpinorGenMap_pair hB₁ _ ν' (fun _ ↦ rfl) u v
  · exact levelZeroFiniteActivity_mem_range_map_coverSpinorGenMap_prodMap_coverGenMap rfl γ w ρ β
      ℓ m Γ bL τ q α L m' Zf 𝒳 ζ hB₁ hBX1 subset_rfl

end AbelianGauge
