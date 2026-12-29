/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.GaugeDefectSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscaleWardCorrectionColour

/-!
# The Ward correction on a colour subspace

For a real subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, let
`H` be the Hessian of the plaquette action on `𝔤`-valued fields, `D`, `R`, `G'` the covariant
differences, the Landau projection and the scalar Green operator at the colour of `𝔤`, `P = D G' R`
and `𝒲 = H P`. The entries of `H D` are of the size of the current of the background, so `𝒲` is
small when the current is.

* `exists_norm_conjTranspose_inv_landau_le_subrepresentation`: `𝒲ᴴ` in the scale-weighted norms;
* `exists_norm_wardCorrection_zpow_le_subrepresentation`: the solutions of
  `u = s₀ + 𝒲ᴴ (P u - G̃ 𝒲 u)`, `G̃` the constrained Green operator on `𝔤`.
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
/-- **The adjoint gauge defect on a colour subspace, every `L ≥ 2`**: `𝔤` is a real subspace of the
self-adjoint elements invariant under the conjugations, `b` a basis of `𝔤` orthonormal for
`re τ (x y)`, which is definite on the self-adjoint elements, and `q` an integer. There are `C ≥ 0`,
`λ₀ > 0`, `ε_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the geometry and the
background, such that at a background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and current at most
`ε_J ℓ⁻³`, a `1`-form with `‖h‖ ≤ A₀ ℓ^q e^{-λ D(·, c₀)}`, `0 ≤ λ ≤ λ₀`, has
`‖R G' (H D)ᴴ h‖ ≤ C ε_J A₀ ℓ^{q-1} e^{-λ D(·, c₀)}`, and the covariant gradient is at most the same
with `ℓ^{q-2}`. -/
theorem exists_norm_conjTranspose_inv_landau_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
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
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L N K))
      (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A₀ : ℝ), 0 ≤ A₀ →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField h l‖ ≤
        A₀ * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := torusDiffMatrix (fun l ↦ ρ𝔤 (W l))
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
        C * εJ * A₀ * layerScale L k Ω x ^ (q - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (D *ᵥ fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) (x, μ)‖ ≤
        C * εJ * A₀ * layerScale L k Ω x ^ (q - 2) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hτs (x : A) : τᵣ (star x) = τᵣ x :=
    (congrArg Complex.re (map_star_of_forall_mul_star_nonneg τ
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x)).trans (Complex.conj_re _)
  have hCρ : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := fun u : unitary A ↦
    Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC, hlam₀, hε₂, HW⟩ :=
    exists_norm_conjTranspose_inv_landau_le_contourFrame (ι := ι) ρ𝔤 hCρ hρ hL ha q
  obtain ⟨CJ, hCJ, HJ⟩ :=
    exists_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le_subrepresentation (ι := ι) b hτ hb
      h𝔤 hτ0 hτs proj hproj
  refine ⟨C * (CJ * (L : ℝ) ^ 2), lam₀, ε₂, max ϱ₀ 1, ν₀, by positivity, hlam₀, hε₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hJ lam hlam hlamle c₀ h A₀ hA₀ hh ↦
      ?_⟩
  simp only [max_le_iff] at hϱ
  intro Q' H D G' R x
  have h1 := HW N K k Ω hgeom hkK hN (fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ.1 (by positivity)).trans_lt (hsep j hj hjk x hx y hy)) W ε hε0
    hε hW (H * D) (CJ * (L : ℝ) ^ 2 * εJ) (by positivity) (HJ hgeom hϱ.2 hsep hεJ W hJ) lam hlam
    hlamle c₀ h A₀ hA₀ hh x
  exact ⟨h1.1.trans_eq (by ring), fun μ ↦ (h1.2 μ).trans_eq (by ring)⟩

open scoped Matrix.Norms.L2Operator in
/-- **The Ward correction on a colour subspace, every `L ≥ 2` and every weight `p`, `|p - 1| ≤ 3`**:
in the situation of `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation` let `G̃`
be the constrained Green operator of the background Hessian on `𝔤`-valued fields. There is `μ₀ > 0`
such that for `0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`, `ν_*`, all bound before
the volume, the depth, the geometry and the background, such that at a background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and current `current … proj` at most `ε_J ℓ⁻³`,
`ε_J ≤ ε_J*`, the following holds. The map `proj` is any map with
`re τ ([x, y] proj z) = re τ ([x, y] z)`, for instance the identity. If
`‖s₀‖ ≤ S ℓ^p e^{-(μ/256) D(·, c₀)}` and `u = s₀ + (𝒲ᴴ P u - 𝒲ᴴ G̃ 𝒲 u)`, then `P u` and `G̃ 𝒲 u`
are together at most `C S ℓ^{p+1} e^{-(μ/256) D(·, c₀)}`; if moreover the gradient of `s₀` is at
most `S ℓ^{p-1} e^{-(μ/256) D(·, c₀)}`, their covariant gradients are at most
`C S ℓ^p e^{-(μ/256) D(·, c₀)}`. -/
theorem exists_norm_wardCorrection_zpow_le_subrepresentation [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {p : ℤ} (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧ 0 < εJs ∧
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
    let D := torusDiffMatrix (fun l ↦ ρ𝔤 (W l))
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    let Gt := (1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹
    ∀ (c₀ : ι → ZMod (towerSize L N K)) (s₀ : (ι → ZMod (towerSize L N K)) × κ → ℂ) (S : ℝ),
      0 ≤ S →
      (∀ y, ‖euclideanField s₀ y‖ ≤ S * layerScale L k Ω y ^ p *
        Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
    ∀ u : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      u = s₀ +
        (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ (D *ᵥ (G' *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1)
            ⟨w, mem_univ _⟩) →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (D *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
          ‖euclideanField (fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)
            (x, ν)‖ ≤ C * S * layerScale L k Ω x ^ (p + 1) *
              Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ((∀ y ξ, ‖euclideanField (D *ᵥ s₀) (y, ξ)‖ ≤ S * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
        ‖euclideanField (D *ᵥ fun s ↦
            (D *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
          ‖euclideanField (D *ᵥ fun s ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * S * layerScale L k Ω x ^ p *
            Real.exp (-(μ / 8 / 32 * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hτs (x : A) : τᵣ (star x) = τᵣ x :=
    (congrArg Complex.re (map_star_of_forall_mul_star_nonneg τ
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x)).trans (Complex.conj_re _)
  have hCρ : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := fun u : unitary A ↦
    Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)
  obtain ⟨μ₂, hμ₂, HG⟩ := exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation
    (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨lam₀, hlam₀, HW⟩ :=
    exists_norm_wardCorrection_zpow_le_contourFrame (ι := ι) ρ𝔤 hCρ hρ hL ha p
  obtain ⟨CJ, hCJ, HJ⟩ :=
    exists_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le_subrepresentation (ι := ι) b hτ hb
      h𝔤 hτ0 hτs proj hproj
  obtain ⟨CD, hCD, HD⟩ := exists_norm_plaquetteDivergence_le_of_current_subrepresentation (ι := ι)
    b hτ hb h𝔤 hτ0 proj hproj
  refine ⟨min μ₂ (256 * lam₀), lt_min hμ₂ (by positivity), fun μ hμ hμμ₀ ↦ ?_⟩
  simp only [le_min_iff] at hμμ₀
  obtain ⟨hμμ₂, hμl⟩ := hμμ₀
  obtain ⟨CG, ε₂, ϱG, νG, hCG, hε₂, HG⟩ := HG μ hμ hμμ₂
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = μ / 8 / 32 := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlamle : lam ≤ lam₀ := by rw [hlam]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (lam * Fintype.card ι) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨C, ϱw, εw, ew, νw, hC, hεw, hew, HW⟩ :=
    HW (CG * (L : ℝ) ^ (p - 1).natAbs * E * E) (by positivity)
  have hKd : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εa, εJa, hεa, hεJa, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCD hKd hεw
  refine ⟨C, min ε₂ εa, min εJa (ew / (CJ * (L : ℝ) ^ 2 + 1)), max ϱG (max ϱw (4 * L)),
    max νG νw, hC, lt_min hε₂ hεa, lt_min hεJa (by positivity),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hε hεJs
  obtain ⟨hϱG, hϱw, hϱ4⟩ := hϱ
  have hL0 : 0 < L := by omega
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hG := (HG N K k Ω hgeom hkK hN.1 ϱ hϱG hsep W ε hε0 hε.1 hW Q hQ).2.2 (p - 1) hp
  intro Q' H D G' R T Q₁ Gt c₀ s₀ S hS hs u hu
  rw [← hlam] at hs ⊢
  have hℓ (z) := layerScale_pos (k := k) (Ω := Ω) hL0 z
  -- decay from the corners of the cells and from the sites
  have hdown (z : ι → ZMod (towerSize L N K)) :
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c₀)) ≤
        E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
    rw [hE]
    exact exp_neg_mul_layerDist_layerCorner_le hgeom hlam0 le_rfl z c₀
  have hup (z : ι → ZMod (towerSize L N K)) :
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) ≤
        E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c₀)) := by
    rw [hE]
    exact exp_neg_mul_layerDist_le_mul_layerCorner hgeom hlam0 z c₀
  have hX : 0 ≤ CD * (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) := by
    positivity
  have hdiv := HD hgeom.one_le hgeom.nested hsep (by linarith) W hε0 hW hJ
  have hE₀ : CJ * (L : ℝ) ^ 2 * εJ ≤ ew :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hεJ).trans
      ((le_div_iff₀' (by positivity)).1 hεJs.2)
  refine HW N K k Ω hgeom hkK hN.2 (fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱw (by positivity)).trans_lt (hsep j hj hjk x hx y hy)) W _
    (add_nonneg hε0 hX) (HS ε εJ hε0 hε.2 hεJ hεJs.1)
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hX) (sq_nonneg _)))
    (fun l ↦ (hdiv l).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hε0)
      (pow_nonneg (hℓ _).le 3)))
    (H * D) (CJ * (L : ℝ) ^ 2 * εJ) (by positivity) hE₀ (HJ hgeom (by linarith) hsep hεJ W hJ) lam
    hlam0 hlamle c₀ Gt (fun f B hB hf x ν ↦ ?_) s₀ S hS hs u hu
  have h := hG c₀ (fun j ↦ f j.1) (B * E) lam hlam.ge (fun z ν₂ ↦ (hf (z, ν₂)).trans (by
    have := hℓ z
    calc _ ≤ B * layerScale L k Ω z ^ (p - 1) *
          (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c₀))) := by
          gcongr
          exact hup z
      _ = _ := by ring)) x ν _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hx := hℓ x
  rw [← hlam] at h
  refine ⟨h.1.trans ?_, fun μ' ↦ (h.2 μ').trans ?_⟩
  · calc _ ≤ CG * (L : ℝ) ^ (p - 1).natAbs * (B * E) * layerScale L k Ω x ^ (p - 1 + 2) *
          (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
          gcongr
          exact hdown x
      _ = _ := by
          rw [show p - 1 + 2 = p + 1 by ring]
          ring
  · calc _ ≤ CG * (L : ℝ) ^ (p - 1).natAbs * (B * E) * layerScale L k Ω x ^ (p - 1 + 1) *
          (E * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
          gcongr
          exact hdown x
      _ = _ := by
          rw [show p - 1 + 1 = p by ring]
          ring

end LatticeGauge.Multiscale
