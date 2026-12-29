/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenGradient

/-!
# The weighted bound of the covariant differences of the constrained Green operator

T. Bałaban, CMP 99 (1985), 389, (3.47), Theorem 3.13: for `𝔊 = (1 - H_π Qb) G - P Pᴴ` of the
pulled form (3.126) at `Δ_π^{(2)} = 0` the covariant differences map `|·|_(-3)` to `|·|_(-2)`
(`exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le`, with a curved witness).
Readings as in `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.41)–(3.47), Theorem 3.13.
* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. II*,
  Comm. Math. Phys. 96 (1984), 223–250, Lemma 2.1.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

open scoped Matrix.Norms.L2Operator in
/-- **The weighted bound of the covariant differences of `𝔊` at the print's objects** (of the
shape of the covariant-difference entry of (3.47) that T. Bałaban, CMP 99 (1985), 389,
Theorem 3.13 states for `𝔊`, here at `Δ_π^{(2)} = 0` and `γ = -3`; the gradient twin of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le`, under its hypotheses and
readings): `‖f(x, ν)‖ ≤ F ℓ(x)⁻³` gives `‖D_{μ'} (𝔊 f)(·, ν)(x)‖ ≤ (B₀ + B₁ ε_J) F ℓ(x)⁻²`.
Proof: `exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le` summed over the cells
(`norm_euclideanField_mulVec_le_of_forall_cell_bond`, `m = 2`, `p = 1`) for the matrix `D 𝔊_ν`. -/
theorem exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ B₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) ((s.1, ν₁), s.2)) (x, μ')‖ ≤
          (B₀ + B₁ * εJ) * F * (layerScale L k Ω x ^ 2)⁻¹ := by
  have hL0 : 0 < L := by omega
  refine (exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hδ : 0 < μ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ, Wc = Real.exp (μ / 8 / 32 * Fintype.card ι) *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) * (L : ℝ) ^ (2 + 1) *
        (Real.exp (μ / 8 / 32 / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) * Fintype.card ι) := ⟨_, rfl⟩
  have hWc0 : 0 ≤ Wc := by
    rw [hWc]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (Nat.cast_nonneg L) _)) (mul_nonneg (Real.exp_pos _).le
        (layerSumConst_nonneg _ _ _))) (Nat.cast_nonneg _))
  obtain ⟨ϱ₂, hϱ₂⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop (1 : ℝ)).and
    ((eventually_le_mul_sub_one (((2 + 1 : ℕ) : ℝ) * Real.log L) (half_pos hδ)).and
      (eventually_le_mul_sub_one (2 * Fintype.card ι * Real.log L) (half_pos (half_pos hδ)))))
  refine ⟨C₀ * Wc, C₁ * Wc, εs, εJs, max ϱs ϱ₂, νs, mul_nonneg H.1 hWc0, mul_nonneg H.2.1 hWc0,
    H.2.2.1, H.2.2.2.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb
      Wb hWb Q' hQ' Dm hDm Rℓ hRℓ Pm hPm f F hf x ν₁ μ' ↦ ?_⟩
  have e := hϱ₂ ϱ ((le_max_right _ _).trans hϱ)
  have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hF : 0 ≤ F := by
    have h0 := (norm_nonneg _).trans (hf x ν₁)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (inv_pos.2 (pow_pos hx 3))
  have hB : 0 ≤ C₀ + C₁ * εJ := add_nonneg H.1 (mul_nonneg H.2.1 hεJ)
  have key := norm_euclideanField_mulVec_le_of_forall_cell_bond (p := 1) (B := C₀ + C₁ * εJ)
    (δ := μ / 8 / 32) hgeom hsep e.1 (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *
      (((1 - Matrix.constrainedMinimizer
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + Dm * Rℓ * Dmᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          Qb) *
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + Dm * Rℓ * Dmᴴ + Qbᴴ * Wb * Qb)⁻¹ -
          Pm * Pmᴴ).submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν₁), s.2)) id))
    hB hδ (fun c hc g M hM hgc hgM x' ν' ↦ by
      rw [← mulVec_mulVec, pow_one]
      exact H.2.2.2.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hεs hW εJ
        hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ Pm hPm c hc g M hM hgc hgM x' ν₁ ν')
    2 e.2.1 e.2.2 f hF hf x μ'
  rw [← mulVec_mulVec] at key
  refine key.trans_eq ?_
  rw [hWc]
  ring

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb
/-- **WITNESS: the hypotheses of
`exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le` on the background hold
together at the curved background of `exists_curved_plaquette_current_depth_one`** (`2 × 2`
matrices, `K = k = 1`), with its conclusion there.
Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε > 0` and a bond of the
levels in the same example. Not (ii); not shown: `ε_J > 0`, a nonzero source, a lower bound. -/
theorem grad_pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L 1 Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) ((s.1, ν₁), s.2)) (x, μ')‖ ≤
          (B₀ + B₁ * εJ) * F * (layerScale L 1 Ω x ^ 2)⁻¹ := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨B₀, B₁, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le

/-- info:
'LatticeGauge.Multiscale.grad_pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.grad_pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness
