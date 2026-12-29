/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainGreenLeaf
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacianGlobal

/-!
# The Laplacian entries of the Green function of a domain on the leaf's torus

The fourth inequalities of (3.42) and of (3.47) (`|γ| ≤ γ₁`) for `G = (Δ_a↾Ω₀)⁻¹` (T. Bałaban,
CMP 99 (1985), 389, p. 397–398; `MultiscaleDomainGreenLaplacianBound`,
`MultiscaleDomainGreenLaplacianGlobal`) read on the torus `(ℤ/2L^p)^ι` at the levels `k` with
`volumeFloor L y + k ≤ p`, as in `DomainGreenLeaf`. The Laplacian entries are for `(Δ_a↾Ω₀)⁻¹`,
not for the `G` or `G₁` of (3.130). The rows `Q` are those of the block-sum average
`towerBlockSumAverage` of the tower of depth `k` at the cast field, as in the bounds read.
-/

@[expose] public section

open Finset Matrix Filter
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
/-- **The fourth inequality of (3.42) on the leaf's torus**
(`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le` at the leaf's levels; the Laplacian
entry is for `G = (Δ_a↾Ω₀)⁻¹`, not for the `G` of (3.130)): there are `C, μ` chosen from `L` alone
such that, far enough along the order with the class constant, at a level `k` read by the
representation (`volumeFloor L y + k ≤ p`), under the premises of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor`, the two Laplacian
bounds of `G J` hold at the cast data `Ω'`, `U'`, `S'` of the tower of depth `k` over
`N' = 2L^{p-k}`, with the rows `Q` of that tower's average. -/
theorem exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_add_le_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ C μ : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ C L ∧ 0 < μ L ∧ ∀ [NeZero L],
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
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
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
      ∀ c : ι → ZMod (towerSize L N' k), layerCorner L k Ω' c = c →
      ∀ J : BondOn S' κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ s, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) J 0) s‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U'))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U')) +
          torusDiffMatrix (𝒰 U') * (torusDiffMatrix (𝒰 U'))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤
        C L * M₀ * Real.exp (-(μ L * layerDist (SimpleGraph.addCayley (Set.range fun ν' : ι ↦
          (Pi.single ν' 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' x) c)) ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U'))ᴴ * torusDiffMatrix (𝒰 U')) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤
        C L * M₀ * Real.exp (-(μ L * layerDist (SimpleGraph.addCayley (Set.range fun ν' : ι ↦
          (Pi.single ν' 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
          (layerCorner L k Ω' x) c)) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  choose! C μ hC hμ ϱ₀ ε₁ ν₀ hε₁ H using H0
  refine ⟨C, μ, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hC L hL, hμ L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ T hTT
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ T hTT

open scoped Matrix.Norms.L2Operator in
/-- **The fourth inequality of (3.47) on the leaf's torus, for `|γ| ≤ γ₁`**
(`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow` at the leaf's levels; the
Laplacian entry is for `G = (Δ_a↾Ω₀)⁻¹`, not for the `G` of (3.130)): there is `B₀` chosen from `L`
alone such that, far enough along the order with the class constant, under the premises of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_rpow_of_volumeFloor`, the two
Laplacian bounds of `G λ` in the norms `ℓ(x)^γ` hold at the cast data of the tower of depth `k`
over `N' = 2L^{p-k}`, with the rows `Q` of that tower's average. -/
theorem exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_rpow_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) (γ₁ : ℝ) :
    ∃ B₀ : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ B₀ L ∧ ∀ [NeZero L],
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
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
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
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S' κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L k Ω' x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U'))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U')) +
          torusDiffMatrix (𝒰 U') * (torusDiffMatrix (𝒰 U'))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤ B₀ L * F₀ * layerScale L k Ω' x ^ γ ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U'))ᴴ * torusDiffMatrix (𝒰 U')) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤ B₀ L * F₀ * layerScale L k Ω' x ^ γ := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow b τ htr hb (ι := ι)
      (κ := κ) hL ha γ₁
  choose! B₀ ϱ₀ ε₁ ν₀ hB₀ hε₁ H using H0
  refine ⟨B₀, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hB₀ L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ T hTT
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ T hTT

end Domain

end LatticeGauge

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_add_le_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_add_le_of_volumeFloor

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_rpow_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_laplacian_inv_torusHessianMatrixOn_rpow_of_volumeFloor
