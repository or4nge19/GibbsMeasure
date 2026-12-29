/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.WardCorrectionSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColour

/-!
# The constrained Green operator of the pulled form on a colour subspace

For a real subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, let
`T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q`, `S = 1 - P Dᴴ`, `P = D G' R`, be the pulled form of the background
Hessian on `𝔤`-valued fields, and `H_π` its constrained minimiser. By
`exists_pullbackGauge_constrainedGreen_eq` the operator `(1 - H_π Q) T_π⁻¹ - P Pᴴ` is the
constrained Green operator of `T = H + D R Dᴴ + Qᴴ w Q` minus a Ward correction. Every operator is
compressed to `𝔤` before it is inverted.

* `exists_norm_wardSource_le_subrepresentation`: the source of the correction for a `1`-form on the
  bonds of one cell;
* `exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation`: the value of
  `((1 - H_π Q) T_π⁻¹ - P Pᴴ) f` for such a `1`-form.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

open scoped Matrix.Norms.L2Operator in
/-- **The constrained Green operator and the Ward source for a `1`-form on one cell, on a colour
subspace, every `L ≥ 2`**: in the situation of
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation` let `G̃` be the constrained
Green operator of the background Hessian on `𝔤`-valued fields, `P = D G' R` and `𝒲 = H P`. There is
`μ₀ > 0` such that for `0 < μ ≤ μ₀` there are `C, C₁, C₂ ≥ 0`, `ε_* > 0`, `ϱ_*`, `ν_*`, all bound
before the volume, the depth, the geometry and the background, such that at a background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, a `1`-form `f` with `‖f‖ ≤ m`
which vanishes off the bonds based in the cell of the corner `c₀` satisfies
`‖G̃ f‖ ≤ C m ℓ² e^{-(μ/256) D(·, c₀)}` and
`‖Pᴴ f - 𝒲ᴴ G̃ f‖ ≤ (C₁ + C₂ ε_J) m ℓ e^{-(μ/256) D(·, c₀)}`. -/
theorem exists_norm_wardSource_le_subrepresentation [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C C₁ C₂ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := torusDiffMatrix (fun l ↦ ρ𝔤 (W l))
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    let Gt := (1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹
    ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m : ℝ), 0 ≤ m →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ m) →
    ∀ x : ι → ZMod (towerSize L N K),
      (∀ ν : ι, ‖euclideanField (fun l' ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * m * layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ‖euclideanField ((fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
        (C₁ + C₂ * εJ) * m * layerScale L k Ω x *
          Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨C₁, lam₁, ϱ₁, ε₁, ν₁, hC₁, hlam₁, hε₁, H₁⟩ :=
    exists_norm_landau_inv_conjTranspose_torusDiffMatrix_le_cell_contourFrame (ι := ι) ρ𝔤
      (Cρ := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) (by positivity)
      (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
        (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha
  obtain ⟨C₂, lam₂, ε₂, ϱ₂, ν₂, hC₂, hlam₂, hε₂, H₂⟩ :=
    exists_norm_conjTranspose_inv_landau_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 proj
      hproj hL ha 2
  obtain ⟨μ₃, hμ₃, HG⟩ := exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation
    (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  refine ⟨min μ₃ (min (256 * lam₁) (256 * lam₂)),
    lt_min hμ₃ (lt_min (by positivity) (by positivity)), fun μ hμ hμμ₀ ↦ ?_⟩
  simp only [le_min_iff] at hμμ₀
  obtain ⟨hμ₃, hμ₁, hμ₂⟩ := hμμ₀
  obtain ⟨CG, ε₃, ϱ₃, ν₃, hCG, hε₃, HG⟩ := HG μ hμ hμ₃
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = μ / 8 / 32 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  refine ⟨CG * Real.exp (lam * Fintype.card ι), C₁, C₂ * (CG * Real.exp (lam * Fintype.card ι)),
    min ε₁ (min ε₂ ε₃), max ϱ₁ (max ϱ₂ ϱ₃), max ν₁ (max ν₂ ν₃), by positivity, hC₁, by positivity,
    lt_min hε₁ (lt_min hε₂ hε₃),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε
  have hL0 : 0 < L := by omega
  intro Q' H D G' R T Q₁ Gt c₀ hc₀ f m hm hfc hfm x
  have hG := (HG N K k Ω hgeom hkK hN.2.2 ϱ hϱ.2.2 hsep W ε hε0 hε.2.2 hW Q hQ).2.2 0 (by decide)
    c₀ (fun j ↦ f j.1) m (μ / 8 / 32) le_rfl
    (norm_euclideanField_le_zpow_zero_of_cell hL0 c₀ f hm hfc hfm)
  rw [← hlam] at hG ⊢
  have hGf := norm_euclideanField_le_zpow_two_of_layerCorner hgeom hlam0 hCG hm c₀
    (fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f j.1)
      ⟨l', Or.inl (mem_univ _)⟩)
    fun x ν ↦ (hG x ν _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
  have h1 := H₁ N K k Ω hgeom hkK hN.1 (fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ.1 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)) W ε hε0
    hε.1 hW lam hlam0 (by rw [hlam]; linarith) c₀ hc₀ f m hm hfc hfm x
  have h2 := (H₂ N K k Ω hgeom hkK hN.2.1 ϱ hϱ.2.1 hsep W ε hε0 hε.2.1 hW εJ hεJ hJ lam hlam0
    (by rw [hlam]; linarith) c₀ _ (CG * Real.exp (lam * Fintype.card ι) * m) (by positivity) hGf
      x).1
  refine ⟨fun ν ↦ hGf (x, ν), ?_⟩
  rw [euclideanField_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [show (2 : ℤ) - 1 = 1 from rfl, zpow_one]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **The constrained Green operator of the pulled form on a colour subspace, every `L ≥ 2`**: `𝔤`
is a real subspace of the self-adjoint elements invariant under the conjugations, `b` a basis of
`𝔤` orthonormal for `re τ (x y)`, which is definite on the self-adjoint elements. There are a rate
`λ > 0`, `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth,
the geometry and the background, with the following property at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and current `Im D⋆ ∂W` composed with `proj` at most `ε_J ℓ⁻³`,
`ε_J ≤ ε_J*`.

Let `T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q` be the pulled form, with `H` the Hessian of the plaquette
action on `𝔤`-valued fields, `P = D G' R` and `S = 1 - P Dᴴ`, and let
`H_π = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹` be its constrained minimiser. A `1`-form `f` with `‖f‖ ≤ m` which
vanishes off the bonds based in the cell of the corner `c₀` satisfies
`‖(((1 - H_π Q) T_π⁻¹ - P Pᴴ) f)(x)‖ ≤ (C₀ + C₁ ε_J) m ℓ(x)² e^{-λ D(x, c₀)}`.

AGAINST THE PRINT: this is the operator `𝔊` of T. Bałaban, CMP 99 (1985), 389, (3.153), p. 426, at
`Δ_π^(2) = 0`, and of Theorem 3.13, p. 426, the value entry alone. The other readings are those of
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation`. -/
theorem exists_norm_pullbackGauge_constrainedGreen_mulVec_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ,
      0 < lam ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹ * R
    let S := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S + D * R * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m : ℝ), 0 ≤ m →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ m) →
    ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
        (C₀ + C₁ * εJ) * m * layerScale L k Ω x ^ 2 *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 1, 1, 0, 0, one_pos, le_rfl, le_rfl, one_pos, one_pos,
      fun N K _ k Ω _ _ _ ϱ _ _ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D R P S Tπ c₀ _ f m _ _ _ x ν
    exact (norm_of_subsingleton _).trans_le (by simp)
  obtain ⟨εP, ϱP, νP, hεP, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨μ₁, hμ₁, HS⟩ := exists_norm_wardSource_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0
    proj hproj hL ha
  obtain ⟨μ₂, hμ₂, HW⟩ := exists_norm_wardCorrection_zpow_le_subrepresentation (ι := ι) b τ htr hb
    h𝔤 hτ0 proj hproj hL ha (p := 1) (by decide)
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = min μ₁ μ₂ := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμd]; exact lt_min hμ₁ hμ₂
  have hμμ₀ := hμd.le
  simp only [le_min_iff] at hμμ₀
  obtain ⟨C, C₁, C₂, ε₁, ϱ₁, ν₁, hC, hC₁, hC₂, hε₁, HS⟩ := HS μ hμ hμμ₀.1
  obtain ⟨Cw, εw, εJw, ϱw, νw, hCw, hεw, hεJw, HW⟩ := HW μ hμ hμμ₀.2
  refine ⟨μ / 8 / 32, C + Cw * C₁, Cw * C₂, min εP (min ε₁ εw), εJw, max ϱP (max ϱ₁ ϱw),
    max νP (max ν₁ νw), by positivity, by positivity, by positivity,
    lt_min hεP (lt_min hε₁ hεw), hεJw,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε
  have hL0 : 0 < L := by omega
  obtain ⟨hB, hK, hQD, hpos⟩ := HP N K k Ω hgeom hkK hN.1 ϱ hϱ.1 hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε.1 (sq_nonneg _))) Q hQ
  obtain ⟨hT, hS⟩ := hpos _ rfl
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  intro Q' H D R P S Tπ c₀ hc₀ f m hm hfc hfm x ν
  have hsrc := HS N K k Ω hgeom hkK hN.2.1 ϱ hϱ.2.1 hsep W ε hε0 hε.2.1 hW εJ hεJ hJ Q hQ c₀ hc₀ f m
    hm hfc hfm
  have hward := HW N K k Ω hgeom hkK hN.2.2 ϱ hϱ.2.2 hsep W ε hε0 hε.2.2 hW εJ hεJ hεJs hJ Q hQ c₀ _
    ((C₁ + C₂ * εJ) * m) (by positivity) fun y ↦ by rw [zpow_one]; exact (hsrc y).2
  refine (norm_pullbackGauge_constrainedGreen_mulVec_le hgeom hsupp hB hK hQD hT hS
    (isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W) f (fun x ν ↦ (hsrc x).1 ν)
    (fun u hu ↦ (hward u hu).1) x ν).trans_eq ?_
  rw [show (1 : ℤ) + 1 = (2 : ℕ) from rfl, zpow_natCast]
  ring

end LatticeGauge.Multiscale
