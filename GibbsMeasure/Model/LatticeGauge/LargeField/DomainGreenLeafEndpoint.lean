/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainGreenLeaf
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenSecondDifference

/-!
# The `L²` endpoints of the Green function of the `1`-forms of a domain on the leaf's torus

Entries 2–6 of (3.46) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G = (Δ_a↾Ω₀)⁻¹`
(`MultiscaleDomainGreenEndpoint`, `MultiscaleDomainGreenSecondDifference`) read on the torus
`(ℤ/2L^p)^ι` at the levels `k` with `volumeFloor L y + k ≤ p`, as in `DomainGreenLeaf`.

* `exists_eventuallyChosenAt_endpoints_inv_torusHessianMatrixOn_add_le_of_volumeFloor`:
  entries 2, 3 and 5;
* `exists_eventuallyChosenAt_secondDiff_inv_torusHessianMatrixOn_add_le_of_volumeFloor`:
  entries 4 and 6.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open LargeField Multiscale

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

section Domain

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- **Entries 2, 3 and 5 of (3.46) on the leaf's torus**
(`exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem` at the leaf's levels, with the
hypotheses of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor`): there are
`B, t` chosen from `L` alone such that, far enough along the order with the class constant, the
operator `T` of `Ω₀` at the cast data of the tower of depth `k` over `N' = 2L^{p-k}` is invertible
and `∇_U T⁻¹`, `T⁻¹ ∇_U*`, `∇_U T⁻¹ ∇_U*` decay as `B e^{-D₀}` where `t · dist(·, Z) ≥ D₀`. -/
theorem exists_eventuallyChosenAt_endpoints_inv_torusHessianMatrixOn_add_le_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ B t : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ B L ∧ 0 < t L ∧ ∀ [NeZero L],
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ ν, ν ∈ o) →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
        (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ α : ℝ, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      let U' : LatticeLink (ι → ZMod (towerSize L N' k)) ι → unitary A :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (ι → ZMod (towerSize L N' k)) :=
        S.image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      ∀ Q : Matrix (LevelBond S' L k Ω' × κ) (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r s ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (k - r.1.1.1.1))
            (⟨towerIndex L N' k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨s.1.1, s.1.2⟩, s.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S' κ) (BondOn S' κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N' k))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (f : BondOn S' κ → ℂ) (J : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t L * infLayerDist L k Ω' Z hZ r.2.1.1) →
        ‖star J ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then torusDiffMatrix (𝒰 U') r.2 (w.1.1, w.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)) *ᵥ
            (T⁻¹ *ᵥ f))‖ ≤
          B L * Real.exp (-D₀) *
            (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N' k))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (g : BondOn S' κ → ℂ) (J : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t L * infLayerDist L k Ω' Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then torusDiffMatrix (𝒰 U') r.2 (w.1.1, w.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B L * Real.exp (-D₀) *
            (√(∑ i, layerScale L k Ω' i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N' k))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (J₁ J₂ : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Z) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t L * infLayerDist L k Ω' Z hZ r.2.1.1) →
        ‖star J₁ ⬝ᵥ (((of fun (r : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then torusDiffMatrix (𝒰 U') r.2 (w.1.1, w.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)) *ᵥ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N' k)) × ι) × κ))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then torusDiffMatrix (𝒰 U') r.2 (w.1.1, w.2) else 0 :
            Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))ᴴ *ᵥ J₂)))‖ ≤
          B L * Real.exp (-D₀) * (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_endpoints_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  choose! B t hB ht ϱ₀ ε₁ ν₀ hε₁ H using H0
  refine ⟨B, t, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hB L hL, ht L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ

open scoped Matrix.Norms.L2Operator in
/-- **Entries 4 and 6 of (3.46) on the leaf's torus**
(`exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem` at the leaf's levels, with the
hypotheses of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor`): there are
`B, t` chosen from `L` alone such that, far enough along the order with the class constant, the
operator `T` of `Ω₀` at the cast data of the tower of depth `k` over `N' = 2L^{p-k}` is invertible
and `∇_U ∇_U T⁻¹`, `T⁻¹ ∇_U* ∇_U*` decay as `B e^{-D₀}` where `t · dist(·, Z) ≥ D₀`. -/
theorem exists_eventuallyChosenAt_secondDiff_inv_torusHessianMatrixOn_add_le_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ B t : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ B L ∧ 0 < t L ∧ ∀ [NeZero L],
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ ν, ν ∈ o) →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
        (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ α : ℝ, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      let U' : LatticeLink (ι → ZMod (towerSize L N' k)) ι → unitary A :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (ι → ZMod (towerSize L N' k)) :=
        S.image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      ∀ Q : Matrix (LevelBond S' L k Ω' × κ) (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r s ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (k - r.1.1.1.1))
            (⟨towerIndex L N' k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨s.1.1, s.1.2⟩, s.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S' κ) (BondOn S' κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) →
      IsUnit T ∧
      (∀ (Z : Finset (ι → ZMod (towerSize L N' k))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (f : BondOn S' κ → ℂ) (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t L * infLayerDist L k Ω' Z hZ r.2.2.1) →
        ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U') r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U') r.2.1.2) r.2.2 (w.1.1, w.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)))
              (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) *ᵥ
              (T⁻¹ *ᵥ f))‖ ≤
          B L * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N' k))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (g : BondOn S' κ → ℂ) (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)) → ℂ),
        (∀ i, g i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ r, J r ≠ 0 → D₀ ≤ t L * infLayerDist L k Ω' Z hZ r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (((of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)))
            (w : ((ι → ZMod (towerSize L N' k)) × ι) × κ) ↦
          if r.1 = w.1.2 then
            (covariantStep (Pi.single · 1) (𝒰 U') r.2.1.1 *
              covariantStep (Pi.single · 1) (𝒰 U') r.2.1.2) r.2.2 (w.1.1, w.2) else 0 :
            Matrix (ι × ((ι × ι) × ((ι → ZMod (towerSize L N' k)) × κ)))
              (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ).submatrix id
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))ᴴ *ᵥ J))‖ ≤
          B L * Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_secondDiff_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  choose! B t hB ht ϱ₀ ε₁ ν₀ hε₁ H using H0
  refine ⟨B, t, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hB L hL, ht L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ

end Domain

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_endpoints_inv_torusHessianMatrixOn_add_le_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_endpoints_inv_torusHessianMatrixOn_add_le_of_volumeFloor

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_secondDiff_inv_torusHessianMatrixOn_add_le_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_secondDiff_inv_torusHessianMatrixOn_add_le_of_volumeFloor
