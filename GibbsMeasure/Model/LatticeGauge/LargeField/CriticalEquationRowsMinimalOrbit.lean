/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstraintFibre
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedGreenWard

/-!
# The equation (133) of CMP 102 for `A₀ = A₁′ - H₀ B`

T. Bałaban, CMP 102 (1985), 277, (128)–(133), E.md:93–141: at the print's objects
`Δ_a = Δ + D R D⋆ + Q⋆ a Q`, `H₀ = G Q⋆ (Q G Q⋆)⁻¹` (129) and `P₀ = 1 - H₀ Q` (131), every
solution `A₁′` of the variational equation (128) on `ker Q` splits as `A₁′ = A₀ + H₀ B`,
`B = Q A₁′`, with `Q A₀ = 0` and `(Δ + D R D⋆) A₀ = -P₀⋆ f` (133), `f` the source of (128).

* `exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette`: (131)–(133) at every
  background with small plaquettes.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **The equation (133) of CMP 102 for `A₀`** (T. Bałaban, CMP 102 (1985), 277, (128)–(133),
E.md:93–141; the operators on all links of the torus in the place of `Ω₀` with Dirichlet
conditions, the carrier's averages `Qb` and weights `Wb`): there are thresholds, chosen before the
volume, such that at every background with plaquettes within `ε₁ ℓ(p)⁻²` of `1`, for
`Δ_a = Δ + D R Dᴴ + Qbᴴ Wb Qb`, `H₀ = constrainedMinimizer Δ_a⁻¹ Qb` (129) and
`P₀ = 1 - H₀ Qb` (131): if `x` solves (128), `⟨δ, Δ_a x + f⟩ = 0` for every `δ` with
`Qb δ = 0`, then `A₀ = P₀ x` has `Qb A₀ = 0` and `(Δ + D R Dᴴ) A₀ = -P₀ᴴ f` (133). Proof:
`Matrix.forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub` at the premises of
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`, and
`Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq`. -/
theorem exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ f x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
        Qb *ᵥ ((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x) = 0 ∧
        (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ) *ᵥ ((1 - Matrix.constrainedMinimizer
          (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x) =
          -((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ Qb * Qb)ᴴ *ᵥ f) := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ f x hfx ↦ ?_⟩
  obtain ⟨-, -, -, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  obtain ⟨hT, hS⟩ := HT (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) (by
    subst hWb hQ' hD hRℓ
    rfl)
  have hTu := hT.isUnit.map detMonoidHom
  have hA := (Matrix.forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub
    hT.isHermitian hTu hS x f).1 hfx
  have hQx : Qb *ᵥ ((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
      Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_one_sub_constrainedMinimizer_mul hS, zero_mulVec]
  have hPx : (1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
      Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x =
      -(((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) * (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹) *ᵥ f) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    linear_combination hA
  have hPT := Matrix.conjTranspose_one_sub_constrainedMinimizer_mul_mul_eq hT.isHermitian.eq hTu Qb
  have hTG : (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *
      ((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) * (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹) =
      (1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb * Qb)ᴴ := by
    rw [← Matrix.mul_assoc, ← hPT, Matrix.mul_assoc, mul_nonsing_inv _ hTu, Matrix.mul_one]
  have hTx : (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
      ((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x) =
      (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ) *ᵥ
        ((1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x) := by
    generalize (1 - Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
      Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *ᵥ x = v at hQx ⊢
    rw [add_mulVec (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ) (Qbᴴ * Wb * Qb) v,
      Matrix.mul_assoc Qbᴴ Wb Qb, ← mulVec_mulVec, ← mulVec_mulVec, hQx]
    simp only [mulVec_zero, add_zero]
  refine ⟨hQx, ?_⟩
  rw [← hTx, hPx, mulVec_neg, mulVec_mulVec, hTG]

include htr hb in
/-- **The equation (143) of CMP 102 at the print's objects** (T. Bałaban, CMP 102 (1985), 277,
(128)–(133), (143), E.md:93–141, 213–229; the readings of
`exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette`): in the same regime, with
`Δ_a = Δ + D R Dᴴ + Qbᴴ Wb Qb`, `G = Δ_a⁻¹`, `H₀ = constrainedMinimizer G Qb` and
`P₀ = 1 - H₀ Qb`, the operator `G̃ = P₀ G` equals `G P₀ᴴ` (E.md:223), and `x` solves (128),
`⟨δ, Δ_a x + f⟩ = 0` for every `δ` with `Qb δ = 0`, iff `x = H₀ (Qb x) - G P₀ᴴ f`: (143) for
`A₀ = x - H₀ B`, `B = Qb x`. Proof: `Matrix.one_sub_constrainedMinimizer_mul_mul_inv_eq` and
`Matrix.forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub`. -/
theorem exists_forall_star_dotProduct_eq_zero_iff_eq_sub_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      (1 - Matrix.constrainedMinimizer
          (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb) *
          (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ =
        (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *
          (1 - Matrix.constrainedMinimizer
            (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb)ᴴ ∧
      ∀ f x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ
          ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ x + f) = 0) ↔
        x = Matrix.constrainedMinimizer
            (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ (Qb *ᵥ x) -
          ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ *
            (1 - Matrix.constrainedMinimizer
              (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb)ᴴ) *ᵥ f := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ ↦ ?_⟩
  obtain ⟨-, -, -, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  obtain ⟨hT, hS⟩ := HT (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) (by
    subst hWb hQ' hD hRℓ
    rfl)
  have hTu := hT.isUnit.map detMonoidHom
  have hG := Matrix.one_sub_constrainedMinimizer_mul_mul_inv_eq hT.isHermitian.eq hTu Qb
  refine ⟨hG, fun f x ↦ ?_⟩
  rw [← hG]
  exact Matrix.forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub
    hT.isHermitian hTu hS x f

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_forall_star_dotProduct_eq_zero_iff_eq_sub_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_forall_star_dotProduct_eq_zero_iff_eq_sub_of_plaquette
