/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianLandauCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm

/-!
# The form `G₁` with the second jets and its constrained minimiser

Let `Ξ` be the matrix of second jets of the averages at a small real multiplier, `F = Δ - Ξ` and
`T = Δ_a - Ξ`. Then `T` and `G₁⁻¹ = (1 - P Dᴴ)ᴴ F (1 - P Dᴴ) + D R Dᴴ + Qbᴴ Wb Qb` are positive
definite, and the constrained minimiser of `G₁` is that of `T⁻¹` plus a Ward correction.

* `posDef_sub_of_sum_mul_norm_sq_le_re_of_norm_star_dotProduct_le`: a weighted lower bound on the
  `1`-forms of the torus absorbs a small Hermitian form;
* `exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette`: positivity, `H₁` through `T⁻¹`;
* `pullbackGauge_constrainedMinimizer_sub_eq_curved_witness`: a curved witness.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.128)–(3.136).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Layer

variable {n : ℕ} [NeZero n]

omit [DecidableEq κ] in
/-- A lower bound `∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, M↾ v⟩` on the `1`-forms of the torus absorbs a Hermitian
form at most `e ∑ ℓ⁻² ‖w‖²` when `C e ≤ 1/2`. -/
theorem posDef_sub_of_sum_mul_norm_sq_le_re_of_norm_star_dotProduct_le
    {M Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} (hM : M.IsHermitian)
    (hΞ : Ξ.IsHermitian) {ℓ : (ι → ZMod n) → ℝ} (hℓ : ∀ x, 0 < ℓ x) {C e : ℝ} (hC : 0 < C)
    (he : C * e ≤ 1 / 2)
    (h : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ v)))
    (hf : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖star w ⬝ᵥ (Ξ *ᵥ w)‖ ≤ e * ∑ b, (ℓ b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2) :
    (M - Ξ).PosDef := by
  have hinj : Function.Injective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  refine posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ (hM.sub hΞ) hℓ
    (C := 2 * C) (mul_pos two_pos hC) fun v ↦ ?_
  have h1 := h v
  have h2 := hf (Function.extend Subtype.val v 0)
  rw [← star_dotProduct_submatrix_mulVec hinj Ξ v,
    sum_mul_norm_sq_extend hinj (fun b ↦ (ℓ b.1.1 ^ 2)⁻¹) v] at h2
  have hS : 0 ≤ ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have h3 : RCLike.re (star v ⬝ᵥ ((M - Ξ).submatrix Subtype.val Subtype.val *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ v)) -
        RCLike.re (star v ⬝ᵥ (Ξ.submatrix Subtype.val Subtype.val *ᵥ v)) := by
    rw [← map_sub, ← dotProduct_sub, ← sub_mulVec]
    rfl
  have h4 : RCLike.re (star v ⬝ᵥ (Ξ.submatrix Subtype.val Subtype.val *ᵥ v)) ≤
      e * ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := (RCLike.re_le_norm _).trans h2
  have h5 := mul_le_mul_of_nonneg_left h4 hC.le
  have h6 : C * (e * ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ≤
      1 / 2 * ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hS
  rw [h3, mul_sub]
  linarith

end Layer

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
/-- **Positivity of `G₁` and its constrained minimiser through `T⁻¹`**: for `L ≥ 3` and `a > 0`
there are `ϱ₀`, `ε₁ > 0`, `B_* > 0` and `ν₀` such that, for every background with plaquettes at most
`ε₁ / ℓ²` and every real multiplier of class `B_φ ≤ B_*` with second-jet matrix `Ξ`, `F = Δ - Ξ`,
`T = Δ_a - Ξ`, `H = constrainedMinimizer T⁻¹ Qb` and `K = (1 - H Qb) T⁻¹`: `T` and `G₁⁻¹` are
positive definite, `(R - Pᴴ F P + (F P)ᴴ K F P) N = R` has a solution, and every solution gives
`constrainedMinimizer G₁ Qb = H + (P - K F P) N (F P)ᴴ H`. -/
theorem exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ Bs : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < Bs ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb - Ξ →
      T.PosDef ∧
      ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb).PosDef ∧
      (∃ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * ((torusHessianMatrix b τᵣ W - Ξ) * P) - ((torusHessianMatrix b τᵣ W - Ξ) * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            ((torusHessianMatrix b τᵣ W - Ξ) * P))) * N₁ = Rℓ) ∧
      ∀ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * ((torusHessianMatrix b τᵣ W - Ξ) * P) - ((torusHessianMatrix b τᵣ W - Ξ) * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            ((torusHessianMatrix b τᵣ W - Ξ) * P))) * N₁ = Rℓ →
        Matrix.constrainedMinimizer ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
            (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
          Matrix.constrainedMinimizer T⁻¹ Qb + (P - (1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) *
            T⁻¹ * ((torusHessianMatrix b τᵣ W - Ξ) * P)) * N₁ *
              ((torusHessianMatrix b τᵣ W - Ξ) * P)ᴴ * Matrix.constrainedMinimizer T⁻¹ Qb := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨K₃, ϱ₃, ε₃, hK₃, hε₃, HC⟩ :=
    exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₁, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨ϱS, εS, νS, hεS, HS⟩ := exists_towerLevelLineSum_mul_eq_one_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL
  have hκ : 0 < √(Fintype.card κ : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hX : 0 < 4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)) :=
    mul_pos (mul_pos (by norm_num) hK₃) (mul_pos (mul_pos hL0 hκ) (by linarith))
  refine ⟨max (max ϱ₀ ϱ₃) (max (max ϱ₁ ϱS) (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)),
    min (min ε₁ ε₃) (min α₁ εS), (4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)))⁻¹,
    max (max ν₀ ν₁) (max νS (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min hε₁ hε₃) (lt_min hα₁ hεS), inv_pos.2 hX,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP φm Bφ hBφ0
      hBφs hφ hφr Ξ hΞ T hT ↦ ?_⟩
  have hN₀ : ν₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₁ : ν₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNS : νS ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNv : 12 * L + 16 * Fintype.card ι + 16 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ))
  have hϱS : ϱS ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ))
  have hϱR : 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hW₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
          ((min_le_left _ _).trans (min_le_left _ _)) (sq_nonneg _))
  have hW₃ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₃ / layerScale L k Ω p.site ^ 2 := fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
          ((min_le_left _ _).trans (min_le_right _ _)) (sq_nonneg _))
  have hWα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _))
  have hWS : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εS / layerScale L k Ω p.site ^ 2 := fun p ↦ (hW p).trans (div_le_div_of_nonneg_right
          ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hNv
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W hW₀ Qb hQb
  have Hc := H7q N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hWα Qb hQb
  have HCv := HC N K hV.1 hV.2.1 k Ω univ.toList hkK hgeom hV.2.2.1 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱ₃ hsep contourFamily isContourChoice_contourFamily W
    hW₃ Qb hQb
  obtain ⟨Tr, hTr⟩ := HS N K hNS k Ω hkK hgeom ϱ hϱS hsep W hWS Qb hQb
  have hinj0 := Matrix.injective_vecMul_of_mul_eq_one hTr
  have hinj : Function.Injective Qb.vecMul := fun x y hxy ↦ hinj0 (funext fun j ↦ by
    simpa only [vecMul, dotProduct, submatrix_apply, id] using congrFun hxy j.1)
  have hTF : T = (torusHessianMatrix b τᵣ W - Ξ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb := by
    rw [hT]
    abel
  subst hWb hQ' hD hRℓ hP hΞ
  have hΔa := (HT _ rfl).1
  have hBφe : 2 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ * Bφ)) ≤ 1 / 2 := by
    have h1 : CΞ * Bφ ≤ (CΞ + 1) * (4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)))⁻¹ :=
      mul_le_mul (by linarith) hBφs hBφ0 (by linarith)
    have h2 : 0 ≤ 2 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ)) :=
      (mul_pos (mul_pos two_pos hK₃) (mul_pos hL0 hκ)).le
    calc 2 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ * Bφ)) =
          2 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ)) * (CΞ * Bφ) := by ring
      _ ≤ 2 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ)) *
          ((CΞ + 1) * (4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)))⁻¹) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = 4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)) *
          (4 * K₃ * ((L : ℝ) * √(Fintype.card κ : ℝ) * (CΞ + 1)))⁻¹ / 2 := by ring
      _ = 1 / 2 := by rw [mul_inv_cancel₀ hX.ne']
  have hTd : T.PosDef := by
    rw [hT]
    exact posDef_sub_of_sum_mul_norm_sq_le_re_of_norm_star_dotProduct_le hΔa.isHermitian
      (Hc.2.2.2.2.2 φm hφr) (fun x ↦ layerScale_pos hgeom.one_le x) (mul_pos two_pos hK₃) hBφe
      HCv (norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
        (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (e := CΞ * Bφ) hgeom.one_le
        hgeom.nested hsep (Nat.cast_nonneg _) hϱR (mul_nonneg hCΞ hBφ0) _
        (Hc.2.2.2.2.2 φm hφr) (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ))
  have hS := hTd.isUnit_det_mul_inv_mul_conjTranspose hinj
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hPr := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a hK
  refine ⟨hTd, Matrix.PosDef.pullbackGaugeForm_of_landau hg hQ'gR hPr.isIdempotentElem.eq
    hPr.isSelfAdjoint hQD (by rw [← hTF]; exact hTd),
    (Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau hg hQ'gR
      hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hTF hTd hS).1, fun N₁ hN₁ ↦ ?_⟩
  exact Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau hg hQ'gR
    hPr.isIdempotentElem.eq hPr.isSelfAdjoint hQD hTF hTd hS hN₁


end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb


/-- A curved witness of `exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette` at `2 × 2`
complex matrices, depth `1` and `B_φ = B_*`: a background whose `(μ₀, ν₀)` plaquette is nowhere `1`
and a nowhere vanishing real multiplier satisfy its hypotheses, and its conclusions hold there.
Exercises: (i) joint premise satisfiability; (iii) curvature and the nonvanishing multiplier, stated
in the conclusion. `Ξ ≠ 0` and `F P ≠ 0` are not shown here. -/
theorem pullbackGauge_constrainedMinimizer_sub_eq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
      (let Q' := cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → _)
      let Rℓ := multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a
      let P := D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb := diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
      let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb - Ξ
      let Hm := Matrix.constrainedMinimizer T⁻¹ Qb
      T.PosDef ∧
      ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb).PosDef ∧
      ∃ N₁ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
        (Rℓ - (Pᴴ * ((torusHessianMatrix b τᵣ W - Ξ) * P) -
          ((torusHessianMatrix b τᵣ W - Ξ) * P)ᴴ * ((1 - Hm * Qb) * T⁻¹) *
            ((torusHessianMatrix b τᵣ W - Ξ) * P))) * N₁ = Rℓ ∧
        Matrix.constrainedMinimizer ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) *
            (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb =
          Hm + (P - (1 - Hm * Qb) * T⁻¹ * ((torusHessianMatrix b τᵣ W - Ξ) * P)) * N₁ *
            ((torusHessianMatrix b τᵣ W - Ξ) * P)ᴴ * Hm) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, Bs, ν₀, hε₁, hBs, H⟩ :=
    exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ)
      hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν ν₀ hε₁ hBs
  refine ⟨ν₀, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Q' D Rℓ P Qb Wb Ξ T Hm
  have H' := H (ν₀ + 1) 1 (Nat.le_succ ν₀) 1 Ω le_rfl hgeom ϱ₀ le_rfl (hsep ϱ₀) W hW Qb rfl Wb
    rfl Q' rfl D rfl Rℓ rfl P rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl T rfl
  refine H'.2.2.1.elim fun N₁ hN₁ ↦ ⟨H'.1, H'.2.1, N₁, hN₁, H'.2.2.2 N₁ hN₁⟩


end Witness

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.posDef_sub_of_sum_mul_norm_sq_le_re_of_norm_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.posDef_sub_of_sum_mul_norm_sq_le_re_of_norm_star_dotProduct_le

/-- info: 'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette

/-- info: 'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_eq_curved_witness
