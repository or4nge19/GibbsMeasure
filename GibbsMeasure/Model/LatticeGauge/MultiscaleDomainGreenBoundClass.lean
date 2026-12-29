/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianDecayClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenBound

/-!
# The Green function of the `1`-forms of a domain for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.46), first inequality, and (3.42), entries 1 and 2 (pp. 397-398),
for `G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only (p. 396), for every matrix of
averages of the `1`-forms in `IsLevelBondRowsOn S` in place of the print's averages.

* `exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`: (3.46),
  first inequality;
* `exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn`: (3.42),
  entries 1 and 2.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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
/-- **The decay of the inverse of the operator of the domain minus `Ξ` from bounds on the torus, for
rows on `S`**: the conclusion of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds` for any rows `Q` on the
bonds of the levels of `S`, with the coercivity and the mass bound at the torus rows `QT` equal to
`Q` on the bonds meeting `S` and to the covariant line sums on the others. -/
theorem exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds_of_eq_dite
    [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {C ν m₀ : ℝ} (hC : 0 < C)
    (hν : 0 < ν) (hm₀ : 0 ≤ m₀) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ ϱ₀ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = (Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              QT a +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val
                Subtype.val) *ᵥ v))) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
              κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
            (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ)) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤ m₀ →
      IsUnit ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = ε₆ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact hε₆
  have hε₁6 : ε₁ ≤ ε₆ := le_of_eq hε₁def
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨Bt, hBtdef⟩ : ∃ Bt : ℝ, Bt = 2 * Fintype.card ι * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
      Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) * m₀ := ⟨_, rfl⟩
  have hBt : 0 ≤ Bt := by
    rw [hBtdef]
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hκ₀))
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hm₀)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) (C⁻¹ / 4 / (Bt + 1))) := ⟨_, rfl⟩
  have hCi : 0 < C⁻¹ / 4 / (Bt + 1) := div_pos (div_pos (inv_pos.2 hC) four_pos) (by linarith)
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (lt_min (by linarith) hCi)
  have ht1 : t ≤ 1 / 2 := by rw [htdef]; exact min_le_left _ _
  have htν : t ≤ ν / 2 := by rw [htdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have htB : t ≤ C⁻¹ / 4 / (Bt + 1) := by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
      t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ C⁻¹ / 4 := by
    have htt : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
    have hd : (0 : ℝ) ≤ 2 * Fintype.card ι * Real.exp 1 := by positivity
    have hle : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ t * Bt := by
      rw [hBtdef]
      nlinarith only [mul_le_mul_of_nonneg_left htt hd]
    have hB1 : 0 < Bt + 1 := by linarith
    have h2 : t * Bt ≤ C⁻¹ / 4 / (Bt + 1) * Bt := mul_le_mul_of_nonneg_right htB hBt
    have h3 : C⁻¹ / 4 / (Bt + 1) * Bt ≤ C⁻¹ / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
      nlinarith only [hCi, hB1, hBt, div_pos (inv_pos.2 hC) four_pos]
    linarith only [hle, h2, h3]
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨2 * C * Real.exp (2 * Fintype.card ι * t), t,
    mul_pos (mul_pos two_pos hC) (Real.exp_pos _), ht0,
    max ϱ₆ (rP * L + 4), ε₁, hε₁,
    fun N K _ k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q QT hQT Ξ h3 hM ↦ ?_⟩
  have hϱ6 : ϱ₆ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hrP0 : 0 ≤ rP * L := by rw [hrPdef]; positivity
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱP, hrP0]
  have hsep6 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₆ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ6 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
        (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ)
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  have hCT := isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le
    h3 hC hId hgeom (fun x μ ↦ layer_add_single_le hgeom hsep hϱ1.le x μ) hκ₀ hUall hν hM
    ht0.le ht1 htν hbud S
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK hsep6 o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge hnear
  rw [torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le hγ
    hK6.1
    (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      have h1 : (1 : ℝ) < ϱ := hϱ1
      exact_mod_cast h1.trans (hsepS x hx y hy)) _ Q o QT hQT Ξ]
  exact hCT

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The first inequality of (3.46) for `G = (Δ_a↾Ω₀)⁻¹` for rows in the class**: the conclusion of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem` for every `Q` in
`IsLevelBondRowsOn S` at the print's averages of the gauge functions, the radius `R`, every
`K_Q` and `|q| ≤ q₀`, the constants chosen after `R`. -/
theorem exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q KQ : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      IsUnit ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨C, ϱ₃, ε₃, q₀, ν₃, hC, hε₃, hq₀, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha (max R (Fintype.card ι + 1))
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      (max R (Fintype.card ι + 1)) q₀
  obtain ⟨K₀, t, hK₀, ht, ϱ₀, ε₀, hε₀, HA⟩ :=
    exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds_of_eq_dite b τ htr
      hb (ι := ι) (κ := κ) hL ha hC hν hm₀
  refine ⟨K₀, t, hK₀, ht, max ϱ₀ (max ϱ₃ ϱ₄), min ε₀ (min ε₃ ε₄), q₀, max ν₃ ν₄,
    lt_min hε₀ (lt_min hε₃ hε₄), hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q KQ hqQ hQc ↦
      ?_⟩
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hε0 : min ε₀ (min ε₃ ε₄) ≤ ε₀ := min_le_left _ _
  have hε3 : min ε₀ (min ε₃ ε₄) ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : min ε₀ (min ε₃ ε₄) ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  have h₀ := hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p := ⟨_, rfl⟩
  have hnearT := exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1))
    h₀.near
  have hreadT := block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read
  have h3 := H3 N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F
    hF U S hS hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε3 (sq_nonneg _)))
    QT q₀ (le_of_eq (abs_of_pos hq₀)) hnearT
  have hM := H4 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε4 (sq_nonneg _))) QT hreadT
    hnearT
  have key := HA N K k Ω o hkK hgeom ho ho' ϱ hϱ0 hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε0 (sq_nonneg _))) Q QT hQT 0
    (fun v ↦ by simpa only [sub_zero] using h3 v) (by simpa only [sub_zero] using hM)
  simpa only [sub_zero] using key

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The weighted decay of the Green function of the domain for rows near the line sums**: the
conclusion of `exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem` for every
matrix `QT` of averages on the bonds of the levels of the torus that reads the balls of radius
`R L^{j(c)}` and is within `q₀` of unitary images of the covariant line sums, the constants and
`q₀ > 0` chosen after `R`. -/
theorem exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_rows [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (QT *ᵥ y) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (𝒰 U) *ᵥ y) (c, i)))‖ ^
              2 ≤
            q₀ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField y x‖ ^ 2) →
      IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
        torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ +
        (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
            κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
          (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
          (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)))))
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)).det ∧
      ∀ (Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty) (D₀ : ℝ)
        (f g : BondOn S κ → ℂ), (∀ i, f i ≠ 0 → i.1.1.1 ∈ Z) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Z hZ i.1.1.1) →
        ‖star g ⬝ᵥ
          ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
        torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ +
        (QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
            κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
          (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
          (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)))))
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ f)‖ ≤
          C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
            √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨C₃, ϱ₃, ε₃, q₀, ν₃, hC₃, hε₃, hq₀, H3⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  obtain ⟨ν, m₀, ϱ₄, ε₄, ν₄, hν, hm₀, hε₄, H4⟩ :=
    exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha
      R q₀
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε₃ ε₄ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε₃ hε₄
  have hε₁3 : ε₁ ≤ ε₃ := by rw [hε₁def]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ ε₄ := by rw [hε₁def]; exact min_le_right _ _
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * (ε₁ + 2) := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad (by linarith)
  obtain ⟨t, ht0, ht1, htν, hbud⟩ :=
    exists_pos_combesThomas_rate_le (Fintype.card ι) L hC₃ hκ₀ hν hm₀
  refine ⟨2 * C₃, t, by positivity, ht0, max (max ϱ₃ ϱ₄) 2, ε₁, q₀, max ν₃ ν₄, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT hread
      hnearQ ↦ ?_⟩
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 : ϱ₄ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [(le_max_right (max ϱ₃ ϱ₄) 2).trans hϱ]
  have h3 := H3 N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱ3 hsep F
    hF U S hS hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁3 (sq_nonneg _)))
    QT q₀ (le_of_eq (abs_of_pos hq₀)) hnearQ
  have hM := H4 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ hϱ4 hsep F hF U S hS
    hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁4 (sq_nonneg _))) QT hread
    hnearQ
  have hS1 : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ1, hsepS x hx y hy]) (dist_le_torusDist x y)
  have hUall : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hκ₀def]
    exact norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b hτ hb
      (norm_plaquetteHolonomy_sub_one_le_add_two_of_mem hgeom.nested hS1
        (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hU) p
  exact isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_le h3 hC₃ hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hκ₀ hUall hν hM ht0.le ht1 htν hbud S

open scoped Matrix.Norms.L2Operator in
/-- **`exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_mem` for rows in the class**:
there are `μ₀ > 0` and `q₀ > 0`, chosen after the radius `Rq`, such that for every `μ ∈ (0, μ₀]` the
reduction holds at the rate `μ` for every `Q` in `IsLevelBondRowsOn S` at the print's averages of
the gauge functions with `|q| ≤ q₀` and every `K_Q`, the premise (a') named at the torus rows `QT`
equal to `Q` on the bonds meeting `S` and to the covariant line sums on the others. -/
theorem exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (Rq : ℕ) :
    ∃ μ₀ q₀ : ℝ, 0 < μ₀ ∧ 0 < q₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q KQ : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a Rq q KQ
        Q →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = (Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p) →
      ∀ v : ℝ, 0 ≤ v →
      (∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
          (ν : ι),
        ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω q.1.1 : ℂ)) *
            ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                  Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
                (torusDiffMatrix (𝒰 U)).submatrix id
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                  (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                  ((torusDiffMatrix (𝒰 U)).submatrix id
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
              of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
                (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                  diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                    ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                  Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                  (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
            diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
          v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) z)) *
              √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2)) →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        (A₀ + A₁ * v) * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        (A₀ + A₁ * v) * M₀ * layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨C, t, hC, ht, ϱW, εW, q₀, νW, hεW, hq₀, HW⟩ :=
    exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_rows b τ htr hb (ι := ι)
      (κ := κ) hL ha (max Rq (Fintype.card ι + 1))
  obtain ⟨c_p, δ, R, ϱG, εG, νG, hcp, hδ, hR, hεG, HG⟩ :=
    exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨min t δ, q₀, lt_min ht hδ, hq₀, fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ / 2 ≤ δ := by
    have h : μ ≤ δ := hμ₀.trans (min_le_right _ _)
    linarith only [h, hμ]
  have hκ4 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 4) :=
    (layerSumConst_pos _ _ (by omega) (by positivity)).le
  have hκ2 : 0 ≤ layerSumConst (Fintype.card ι) L (μ / 2) :=
    (layerSumConst_pos _ _ (by omega) (by positivity)).le
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L))) := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by
    rw [hYdef]
    exact mul_nonneg (mul_nonneg hcp hκ4) (by positivity)
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min εW εG) (min ε₆ (1 / (2 * (Y + 1)))) :=
    ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min (lt_min hεW hεG) (lt_min hε₆ (div_pos one_pos (by linarith)))
  have hε₁W : ε₁ ≤ εW := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁G : ε₁ ≤ εG := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁Y : ε₁ * Y ≤ 1 / 2 := by
    have h1 : ε₁ ≤ 1 / (2 * (Y + 1)) := by
      rw [hε₁def]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε₁ * (2 * (Y + 1)) ≤ 1 := (le_div_iff₀ (by linarith)).1 h1
    nlinarith only [h2, hε₁, hY]
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ,
      κ₀ = (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε₁ := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ₀ := by rw [hκ₀def]; exact mul_nonneg hCad hε₁.le
  have hcE : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
            4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L)) := by positivity
  have hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
            4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L))) ≤ 1 / 2 := by
    have e : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
        (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
            4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L))) = ε₁ * Y := by
      rw [hκ₀def, hYdef]
      ring
    rw [e]
    exact hε₁Y
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) :=
    ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hC.le (Real.exp_pos _).le)) hκ2) (Real.sqrt_nonneg _)
  obtain ⟨A₀, hA₀def⟩ : ∃ A₀ : ℝ, A₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ + 4 * Fintype.card ι) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
            4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L))) * Z) +
      2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * Z := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁def⟩ : ∃ A₁ : ℝ, A₁ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * Z :=
    ⟨_, rfl⟩
  have hA₀ : 0 ≤ A₀ := by
    rw [hA₀def]
    have h1 : 0 ≤ (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ + 4 * Fintype.card ι) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          (1 + (L : ℝ) ^ 2) * ε₁ * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
            4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2 * L)) :=
      add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by positivity) hκ₀) (by positivity))
        (Real.exp_pos _).le) hcE
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) hκ4)
      (add_nonneg zero_le_one (mul_nonneg h1 hZ0)))
      (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) hZ0)
  have hA₁ : 0 ≤ A₁ := by
    rw [hA₁def]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hcp) hκ4) hZ0
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  refine ⟨A₀, A₁, hA₀, hA₁, max (max ϱW ϱG) (max ϱ₆ (max (R + 5) (max (4 * L)
    (max (rP * L + 4) (1 + 16 * Fintype.card ι * Real.log L / μ))))), ε₁, max νW νG, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q KQ hqQ hQc QT
      hQT v hv hV c hc J hJ M₀ hM x ν ↦ ?_⟩
  have hϱW : ϱW ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱG : ϱG ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱR : R + 5 ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱP : rP * L + 4 ≤ ϱ := (((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱθ : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := (((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hϱ
  have hϱ1 : (1 : ℝ) < ϱ := by linarith only [hϱR, hR]
  have hrate : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) := by
    have hlog : 0 < Real.log L := Real.log_pos hL1
    have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd1
    have hϱ1' : 0 < ϱ - 1 := by linarith only [hϱ1]
    have h1 : 16 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * μ :=
      (div_le_iff₀ hμ).1 (by linarith only [hϱθ])
    refine ⟨?_, by linarith only [h1]⟩
    rw [mul_div_assoc', div_le_iff₀ hϱ1']
    nlinarith only [mul_nonneg (sub_nonneg.2 hd') hlog.le, h1, hlog, hd']
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hW := HW N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱW hsep
    F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁W (sq_nonneg _))) QT
    (block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT
      (hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)).read)
    (exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left Rq (Fintype.card ι + 1))
      (hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)).near)
  have hGg := HG N K hN hN2 ((le_max_right _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ hϱG
    hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁G (sq_nonneg _)))
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK6 := H6 N K k Ω hgeom hkK (hsepr hϱ6) o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrPdef.ge
    hnear
  have hid := torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite b τ htr hb hgeom F U ha.le
    hγ
    hK6.1 (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      exact_mod_cast hϱ1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q o QT hQT 0
  simp only [sub_zero] at hid
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (𝒰 U)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a
    (torusHessianMatrixOn b τᵣ
      (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 U)))
  rw [hid, ← hId, submatrix_val_submatrix_bondOn_univ]
  have key := norm_euclideanField_extend_inv_le_of_dirichlet hgeom
    (layer_add_single_le hgeom hsep hϱ1.le) hϱ1 hsep
    (filter_exists_dist_le_subset (R := R) (by linarith only [hϱR]) hsepS)
    (fun x hx ↦ layer_eq_zero_of_not_mem_filter_exists_dist_le hgeom hR hx)
    hW.1 hC.le hW.2 hκ₀
    (fun x hx p hp ↦ by
      rw [hκ₀def]
      exact norm_plaquetteHolonomy_adjointColour_sub_one_le_of_mem_filter b τ htr hb
        (by linarith only [hϱR]) hsepS hU hx p hp)
    (fun w g hw hg ↦ eq_of_extend_inv_multiscaleOperatorOn_mulVec hGg.1 w g hw hg)
    (fun p q hp hq ↦ conjTranspose_mul_diagonal_mul_cellKernelMatrix_apply_eq_zero _ _
      (fun hpq ↦ hq (mem_filter_exists_dist_le_of_layerCorner_eq hgeom hR hpq hp)))
    hcp hGg.2 hv hμ hμt (fun w x _ ν ↦ hV w x ν) hrate.1 hrate.2 hμδ hc hcE
    (fun g n₀ hn₀ hg z hz ν ↦
      norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_mem_filter b τ htr
        hb hgeom (by linarith only [hϱR]) hϱ4 hsep hsepS hε₁.le hU (by linarith only [hμ]) c g
        n₀ hn₀ hg z hz ν)
    hsmall hJ hM x ν
  refine ⟨key.1.trans (le_of_eq ?_), fun μ' ↦ (key.2 μ').trans (le_of_eq ?_)⟩
  · rw [hA₀def, hA₁def, hZdef]
    ring
  · rw [hA₀def, hA₁def, hZdef]
    ring

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The first two inequalities of (3.42) for the Green function of the `1`-forms of `Ω₀`, for rows
in the class**: the conclusion of
`exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le`
for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge functions, the radius
`R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen after `R` and `K_Q`. -/
theorem exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C μ : ℝ, 0 ≤ C ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ J : BondOn S κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ p, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨μ₀, q₀, hμ₀, hq₀, HG⟩ :=
    exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  obtain ⟨v, μ₃, ϱ₃, ε₃, ν₃, hv, hμ₃, hε₃, H3⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha (max R (Fintype.card ι + 1)) q₀
      (le_max_of_le_left hKQ : (0 : ℝ) ≤ max KQ 1)
  obtain ⟨A₀, A₁, hA₀, hA₁, ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    HG (min μ₀ μ₃) (lt_min hμ₀ hμ₃) (min_le_left _ _)
  refine ⟨A₀ + A₁ * v, min μ₀ μ₃, add_nonneg hA₀ (mul_nonneg hA₁ hv), lt_min hμ₀ hμ₃,
    max ϱ₀ ϱ₃, min ε₁ ε₃, q₀, max ν₀ ν₃, lt_min hε₁ hε₃, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q hqQ hQc c hc
      J hJ M₀ hM x ν ↦ ?_⟩
  obtain ⟨QT, hQT⟩ : ∃ QT : Matrix
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p := ⟨_, rfl⟩
  have h₀ := hQc.mono (q' := q₀) (by rw [abs_of_pos hq₀]; exact hqQ)
  have hV := H3 N K ((le_max_right _ _).trans hNν) k Ω o hkK hgeom ho ho' ϱ
    ((le_max_right _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    QT (block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h₀.read)
    (exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left R (Fintype.card ι + 1)) h₀.near)
    (norm_block_le_of_eq_dite o _ Q QT hQT h₀.entry)
  exact H N K hN hN2 ((le_max_left _ _).trans hNν) k Ω o hkK hgeom h4L ho ho' ϱ
    ((le_max_left _ _).trans hϱ) hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    Q q KQ hqQ hQc QT hQT v hv (fun w x' ν' ↦ (hV w x' ν').trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) (Real.sqrt_nonneg _))
      (mul_nonneg hv (inv_nonneg.2 (Real.sqrt_nonneg _))))) c hc J hJ M₀ hM x ν

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_bounds_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_rows

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn

end LatticeGauge.Multiscale
