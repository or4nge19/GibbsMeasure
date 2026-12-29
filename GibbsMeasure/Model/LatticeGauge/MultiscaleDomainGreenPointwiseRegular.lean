/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainScalarDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletCollarBackground

/-!
# Pointwise bounds of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, (3.42), entries 1 and 2 (p. 397), for `G = (Δ_a↾Ω₀)⁻¹` under
(3.35) on the plaquettes of `Ω₀` only (p. 396): the Dirichlet bootstrap of
`MultiscaleDomainGreenPointwise` at the print's operator, its premises discharged by
`MultiscaleDomainGreenWeighted` (the weighted decay), `MultiscaleDomainScalarDirichlet` (the scalar
Dirichlet operator of a collar of `Ω₁`) and `MultiscaleDirichletCollarBackground` (the plaquettes
and the local part `E_P` at the collar), REDUCTION on the row-to-cell bound (a') of the mass part.

* `submatrix_val_submatrix_bondOn_univ`: compressions to the bonds of `S` through all bonds;
* `exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_mem`: the value and
  covariant gradient bounds of `G J` for `J` on one cell.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [Fintype κ] [DecidableEq κ] in
/-- The compression to the bonds of `S` of the compression to all bonds is the compression to the
bonds of `S`. -/
theorem submatrix_val_submatrix_bondOn_univ {n : ℕ} [NeZero n] {S : Finset (ι → ZMod n)}
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val).submatrix
        (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))
        (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)) =
      M.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Subtype.val :=
  rfl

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
/-- **`exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_mem` at every smaller
rate**: there is `μ₀ > 0` such that for every `μ ∈ (0, μ₀]` the reduction holds at the rate `μ`,
with `A₀, A₁ ≥ 0`, `ϱ₀`, `ε₁ > 0` and `ν₀` chosen after `μ`. -/
theorem exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_mem
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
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
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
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
  obtain ⟨C, t, hC, ht, ϱW, εW, νW, hεW, HW⟩ :=
    exists_isUnit_det_and_norm_star_dotProduct_inv_submatrix_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨c_p, δ, R, ϱG, εG, νG, hcp, hδ, hR, hεG, HG⟩ :=
    exists_isUnit_multiscaleOperatorOn_and_norm_extend_inv_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨min t δ, lt_min ht hδ, fun μ hμ hμ₀ ↦ ?_⟩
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
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ QT hQT
      v hv hV c hc J hJ M₀ hM x ν ↦ ?_⟩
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
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁W (sq_nonneg _))) QT hQT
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
  have hid := torusHessianMatrixOn_sub_add_eq_submatrix_univ b τ htr hb hgeom F U ha.le hγ
    hK6.1 (fun S' hS' ↦ (hK6.2 S' hS').1) S hS (fun x hx y hy ↦ by
      exact_mod_cast hϱ1.trans (hsepS x hx y hy))
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) Q hQ QT hQT 0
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
(1985), 389, p. 396), with the readings of
`exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_le_of_mem`.

**Reduction of the first two inequalities of (3.42) for the Green function of the `1`-forms of
`Ω₀` to the row-to-cell bound (a')** (p. 397, for `G = (Δ_a↾Ω₀)⁻¹`, `Δ_a↾Ω₀` the operator of
(3.27) at the Hessian of the action of the plaquettes of `Ω₀`; the premise named is (a') at the
rate `μ` for `ℓ (M - M_s ⊗ 1) ℓ`, `M = Qᴴ W Q - X (1 - R) Xᴴ` the averaged mass part on the torus
and `M_s` the cell mass of the scalar operator): there are `A₀, A₁ ≥ 0`, `μ > 0`, `ϱ₀`, `ε₁ > 0`
and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such that for `J` on the
bonds of `S` based in the cell of a corner `c`, with colour vectors of norm at most `M₀`,
`‖(G J)(x, ν)‖ ≤ (A₀ + A₁ v) M₀ ℓ(x)² e^{-(μ/4) D(r(x), c)}` and
`‖(∇_U (G J)_ν)(x, μ')‖ ≤ (A₀ + A₁ v) M₀ ℓ(x) e^{-(μ/4) D(r(x), c)}`, `G J` extended by `0`. -/
theorem exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_mem [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ A₀ A₁ μ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 < μ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧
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
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (QT = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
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
  obtain ⟨μ₀, hμ₀, H⟩ :=
    exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨A₀, A₁, hA₀, hA₁, ϱ₀, ε₁, ν₀, hε₁, H'⟩ := H μ₀ hμ₀ le_rfl
  exact ⟨A₀, A₁, μ₀, hA₀, hA₁, hμ₀, ϱ₀, ε₁, ν₀, hε₁, H'⟩

end Domain

/-- info:
'LatticeGauge.Multiscale.submatrix_val_submatrix_bondOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_val_submatrix_bondOn_univ

/-- info:
'LatticeGauge.Multiscale.exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_forall_le_norm_extend_inv_torusHessianMatrixOn_add_le_of_mem

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_mem

end LatticeGauge.Multiscale
