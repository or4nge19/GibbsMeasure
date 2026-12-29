/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletTransfer

/-!
# Pointwise bounds of the `1`-form Green operator on a first domain

T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, (3.42) entries 1 and 2, p. 397, for the operator on
a domain `Ω₀ ⊇ Ω₁` with Dirichlet conditions on `Ω₀ᶜ` (pp. 394–395). The torus operator plus
`Δ' - Ξ` at the print's averages is positive definite and bounded above; its compression to `Ω₀`
inherits the value and covariant gradient bounds of the torus through the Schur identity.

* `sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul`,
  `sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_four_mul`: `∑ ‖C(U) A‖² ≤ 16 d ∑ ‖A‖²` and
  `∑ ‖D(U)ᴴ A‖² ≤ 4 d ∑ ‖A‖²` at every field;
* `re_star_dotProduct_multiscaleOneFormOperator_add_le`: `Re ⟨v, (T + E) v⟩ ≤ (12 d + m + e) ‖v‖²`;
* `exists_posDef_and_re_le_hessianCurlDefect_sub`: the torus operator plus `Δ' - Ξ` is positive
  definite and bounded above, uniformly;
* `exists_pointwise_inv_hessianCurlDefect_sub_le_on`: the `Ω₀` form of
  `exists_pointwise_inv_hessianCurlDefect_sub_le`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Bounds

variable {n : ℕ} [NeZero n]

/-- **The covariant curl is bounded uniformly in the field**: `∑ ‖C(U) A‖² ≤ 16 d ∑ ‖A‖²`. -/
theorem sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 ≤
      16 * Fintype.card ι * ∑ b, ‖A b‖ ^ 2 := by
  refine (sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul U A).trans ?_
  have h1 : ∀ (x : ι → ZMod n) (μ ν : ι),
      ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField A (x + Pi.single μ 1, ν)) - euclideanField A (x, ν)‖ ^ 2 ≤
        2 * ‖euclideanField A (x + Pi.single μ 1, ν)‖ ^ 2 +
          2 * ‖euclideanField A (x, ν)‖ ^ 2 := fun x μ ν ↦ by
    simpa only [Unitary.norm_map] using norm_sub_sq_le_two_mul_add
      ((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField A (x + Pi.single μ 1, ν))) (euclideanField A (x, ν))
  have h2 : ∀ μ : ι, ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField A (x + Pi.single μ 1, ν)‖ ^ 2 =
      ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2 := fun μ ↦
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1))
      (fun x ↦ ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2)
  have h3 : ∑ b, ‖A b‖ ^ 2 = ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_euclideanField_sq, Fintype.sum_prod_type]
  have h4 : ∑ x : ι → ZMod n, ∑ _μ : ι, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2 =
      Fintype.card ι * ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have h5 : ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ‖euclideanField A (x + Pi.single μ 1, ν)‖ ^ 2 =
      Fintype.card ι * ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2 := by
    rw [sum_comm]
    simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  calc 4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField A (x + Pi.single μ 1, ν)) - euclideanField A (x, ν)‖ ^ 2
      ≤ 4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (2 * ‖euclideanField A (x + Pi.single μ 1, ν)‖ ^ 2 +
          2 * ‖euclideanField A (x, ν)‖ ^ 2) := by
        gcongr with x _ μ _ ν _
        exact h1 x μ ν
    _ = 4 * (2 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
          ‖euclideanField A (x + Pi.single μ 1, ν)‖ ^ 2 +
        2 * ∑ x : ι → ZMod n, ∑ _μ : ι, ∑ ν : ι, ‖euclideanField A (x, ν)‖ ^ 2) := by
        simp only [sum_add_distrib, mul_sum]
    _ = 16 * Fintype.card ι * ∑ b, ‖A b‖ ^ 2 := by
        rw [h4, h5, h3]
        ring

/-- **The covariant divergence is bounded uniformly in the field**:
`∑ ‖D(U)ᴴ A‖² ≤ 4 d ∑ ‖A‖²`. -/
theorem sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_four_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖((torusDiffMatrix U)ᴴ *ᵥ A) r‖ ^ 2 ≤ 4 * Fintype.card ι * ∑ b, ‖A b‖ ^ 2 := by
  refine (sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul U A).trans ?_
  have h1 : ∀ (x : ι → ZMod n) (μ : ι),
      ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField A (x + Pi.single μ 1, μ)) - euclideanField A (x, μ)‖ ^ 2 ≤
        2 * ‖euclideanField A (x + Pi.single μ 1, μ)‖ ^ 2 +
          2 * ‖euclideanField A (x, μ)‖ ^ 2 := fun x μ ↦ by
    simpa only [Unitary.norm_map] using norm_sub_sq_le_two_mul_add
      ((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField A (x + Pi.single μ 1, μ))) (euclideanField A (x, μ))
  have h2 : ∀ μ : ι, ∑ x : ι → ZMod n, ‖euclideanField A (x + Pi.single μ 1, μ)‖ ^ 2 =
      ∑ x : ι → ZMod n, ‖euclideanField A (x, μ)‖ ^ 2 := fun μ ↦
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1)) (fun x ↦ ‖euclideanField A (x, μ)‖ ^ 2)
  calc (Fintype.card ι : ℝ) * ∑ x : ι → ZMod n, ∑ μ : ι,
        ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField A (x + Pi.single μ 1, μ)) - euclideanField A (x, μ)‖ ^ 2
      ≤ Fintype.card ι * ∑ x : ι → ZMod n, ∑ μ : ι,
        (2 * ‖euclideanField A (x + Pi.single μ 1, μ)‖ ^ 2 +
          2 * ‖euclideanField A (x, μ)‖ ^ 2) := by
        gcongr with x _ μ _
        exact h1 x μ
    _ = Fintype.card ι * (2 * ∑ μ : ι, ∑ x : ι → ZMod n,
          ‖euclideanField A (x + Pi.single μ 1, μ)‖ ^ 2 +
        2 * ∑ μ : ι, ∑ x : ι → ZMod n, ‖euclideanField A (x, μ)‖ ^ 2) := by
        rw [sum_comm]
        simp only [sum_add_distrib, mul_sum]
    _ = 4 * Fintype.card ι * ∑ b, ‖A b‖ ^ 2 := by
        rw [sum_norm_sq_eq_sum_norm_link_sq A]
        simp only [h2]
        ring

/-- **The operator of the `1`-forms of the torus with a part `E` is bounded above**: on one
multiscale geometry, if `𝒩_ν(S Qᴴ W Q S) ≤ m` (`S` the scale of the base site) and
`‖⟨w, E w⟩‖ ≤ e ∑ ℓ⁻² ‖w‖²`, then `Re ⟨v, (T + E) v⟩ ≤ (12 d + m + e) ‖v‖²` on the `1`-forms of
the torus, `T` the operator of the `1`-forms with the averaging `Q'` and the rows `Q`
(`re_star_dotProduct_multiscaleOneFormOperator_univ_le`, `ℓ ≥ 1`). -/
theorem re_star_dotProduct_multiscaleOneFormOperator_add_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) {ν m e : ℝ} (hν : 0 ≤ ν) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hQ : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖star w ⬝ᵥ (E *ᵥ w)‖ ≤ e * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2)
    (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) ≤
      (12 * Fintype.card ι + m + e) * RCLike.re (star v ⬝ᵥ v) := by
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun p ↦ v ⟨p, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hv : v = fun i ↦ w i.1 := by
    rw [hw]
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hs : RCLike.re (star v ⬝ᵥ v) = ∑ p, ‖w p‖ ^ 2 := by
    rw [Matrix.re_star_dotProduct_self, hv]
    exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
  have hEv : star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v) = star w ⬝ᵥ (E *ᵥ w) := by
    rw [hv, star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ]
  have hsplit : RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)) +
        RCLike.re (star w ⬝ᵥ (E *ᵥ w)) := by
    rw [add_mulVec, dotProduct_add, map_add, hEv]
  have h0 := re_star_dotProduct_multiscaleOneFormOperator_univ_le U Q' Q a w
  rw [← hv] at h0
  have hC := sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul U w
  have hD := sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_four_mul U w
  have hscale : ∀ p : ((ι → ZMod n) × ι) × κ, 1 ≤ layerScale L k Ω p.1.1 ^ 2 := fun p ↦
    one_le_pow₀ (one_le_layerScale hgeom.one_le _)
  have hWQ : ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ w) r‖ ^ 2 ≤
      m * ∑ p, ‖w p‖ ^ 2 := by
    have hre : RCLike.re (star w ⬝ᵥ ((Qᴴ * diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *ᵥ w)) =
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ w) r‖ ^ 2 :=
      re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec Q _ w
    have hab := abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν
      (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) w
    rw [hre] at hab
    refine (le_abs_self _).trans (hab.trans ?_)
    exact mul_le_mul hQ (sum_le_sum fun p _ ↦ div_le_self (sq_nonneg _) (hscale p))
      (sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hm
  have hE' : RCLike.re (star w ⬝ᵥ (E *ᵥ w)) ≤ e * ∑ p, ‖w p‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans ((hE w).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun p _ ↦ ?_) he))
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (hscale p))
  rw [hsplit, hs]
  linarith

end Bounds

open scoped ComplexOrder Real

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

/-- REDUCTION to the bound of the multiplier of `Ξ`, a premise as in
`exists_pointwise_inv_hessianCurlDefect_sub_le`; all links of the torus and the plaquette bound
in the place of (3.35).

**`G⁻¹(Q) + Δ' - Ξ` on the torus is positive definite and bounded above, uniformly**: for `L ≥ 3`
and `a > 0` there are `C₁ > 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume,
the geometry, the background and the multiplier, such that under the hypotheses of
`exists_pointwise_inv_hessianCurlDefect_sub_le` the operator `T` is positive definite and
`Re ⟨v, T v⟩ ≤ C₁ ‖v‖²`: the lower bound of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup` at the rows of
`exists_towerLevelLineSum_rows_of_plaquette` and the sup form of `Δ' - Ξ`, and
`re_star_dotProduct_multiscaleOneFormOperator_add_le`. -/
theorem exists_posDef_and_re_le_hessianCurlDefect_sub [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      T.PosDef ∧ ∀ v, RCLike.re (star v ⬝ᵥ (T *ᵥ v)) ≤ C₁ * RCLike.re (star v ⬝ᵥ v) := by
  have hL2 : 2 ≤ L := by omega
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₀ hC hCad hρ hL2 ha
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκ1 := layerSumConst_nonneg (Fintype.card ι) L 1
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ one_pos
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min ε₂ α₁) (min α₂ ε₃) := lt_min (lt_min hε₂ hα₁) (lt_min hα₂ hε₃)
  refine ⟨12 * Fintype.card ι + (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((0 + 1) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L 1)) ^ 2 +
      L * √(Fintype.card κ) * (cH * min (min ε₂ α₁) (min α₂ ε₃) + CΞ * B₀) + 1,
    by positivity, B₀, min (min ε₂ α₁) (min α₂ ε₃),
    max (max ϱ₀ ϱ₂) (max ϱ₃ (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
      (1 + 4 * Fintype.card ι * Real.log L / 1))),
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  intro T
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱ₀, hϱ₂⟩, hϱ₃, hϱR, hϱc⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεε₂ : ε ≤ ε₂ := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hεs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have hcond := counting_le_of_one_add_le (L := (L : ℝ)) (Fintype.card ι) one_pos hϱc
  have hR0 : (0 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hϱ1 : 1 < ϱ := by nlinarith
  have hϱR' : 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hlow : ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        4 * K₀ * RCLike.re (star v ⬝ᵥ (T *ᵥ v)) :=
    H8 N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱ₀ hsep contourFamily isContourChoice_contourFamily
      W ε hε0 hεε₂ hW (2 * (Fintype.card ι + 1) * L) hϱR 1 one_pos hcond Qb q₂ Hc.2.1
      (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1 He.2
      (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ)
  have hHerm : T.IsHermitian :=
    (posSemidef_multiscaleOneFormOperator univ (fun l ↦ 𝒜 (W l)) _ Qb ha.le).isHermitian.add
      (He.1.submatrix Subtype.val)
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hl := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) i.1.1.1
    have hpos : 0 < ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
      sum_pos' (fun j _ ↦ by positivity)
        ⟨i, mem_univ _, mul_pos (inv_pos.2 (pow_pos hl 2)) (pow_pos (norm_pos_iff.2 hi) 2)⟩
    have hre : 0 < RCLike.re (star v ⬝ᵥ (T *ᵥ v)) :=
      pos_of_mul_pos_right (hpos.trans_le (hlow v)) (by positivity)
    exact Complex.lt_def.2 ⟨hre, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩
  · have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows univ.toList hgeom
      hϱ1 hsep hϱR one_pos hcond le_rfl (fun l ↦ 𝒜 (W l)) ha.le Qb Hc.1 Hc.2.1
    have hEf := fun w ↦ norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
      hgeom.one_le hgeom.nested hsep hR0 hϱR' he0 _ He.1 He.2 w
    have hup := re_star_dotProduct_multiscaleOneFormOperator_add_le hgeom (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
      Qb a le_rfl (sq_nonneg _) (by positivity) hQd (hessianCurlDefect b τ htr hb W - Ξ) hEf v
    have hvv : 0 ≤ RCLike.re (star v ⬝ᵥ v) := by
      rw [Matrix.re_star_dotProduct_self]
      positivity
    have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min ε₂ α₁) (min α₂ ε₃) + CΞ * B₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
    have he2 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ L * √(Fintype.card κ))
    refine hup.trans (mul_le_mul_of_nonneg_right ?_ hvv)
    linarith

/-- WEAKER THAN THE PRINT, FIRST: the plaquette bound on every plaquette of the torus in the place
of (3.35) on `Ω₀` (no constraint outside `Ω₀`, p. 396), as in
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on`.

**The value and covariant gradient bounds of `(Δ_a↾Ω₀ + Δ' - Ξ)⁻¹` on a first domain**: the `Ω₀`
form of `exists_pointwise_inv_hessianCurlDefect_sub_le` (the same REDUCTION to the bound of the
multiplier of `Ξ`, the same reading of the print's averages, constants and premises there), for
the operator `T_S` on `S = Ω₀ ⊇ Ω₁`, `dist(Sᶜ, Ω₁) > 1`, with Dirichlet conditions on `Sᶜ`
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395): `T_S` is invertible and for every datum
`f` on the `1`-forms of `S` supported in the cell of a corner `c` with `‖f‖ ≤ M₀` the zero
extension `u` of `T_S⁻¹ f` has `‖u(x)‖ ≤ C M₀ ℓ(x)² e^{-δ₀ D(y_x, c)}` and covariant differences
at most `C M₀ ℓ(x) e^{-δ₀ D(y_x, c)}`; at `φ = 0` these are (3.42), entries 1 and 2, p. 397, for
`G = (Δ_a↾Ω₀)⁻¹`. Proof: `T_S` is the compression of the torus operator
(`multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ`), which is positive definite and
bounded above (`exists_posDef_and_re_le_hessianCurlDefect_sub`), with the block decay of
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` and the bounds of
`exists_pointwise_inv_hessianCurlDefect_sub_le`;
`norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_posDef` at the value and at the covariant
difference. -/
theorem exists_pointwise_inv_hessianCurlDefect_sub_le_on [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
    ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
    ∀ QbS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QbS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator S L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          QbS a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      let e : BondOn S κ → BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ :=
        fun i ↦ ⟨i.1, Or.inl (mem_univ _)⟩
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn S κ → ℂ, (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ Function.extend e f 0 ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ Function.extend e (T⁻¹ *ᵥ f) 0 ⟨y, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ Function.extend e (T⁻¹ *ᵥ f) 0 ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩)
            (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨Cp, δp, hCp, hδp, Bp, εp, ϱp, νp, hBp, hεp, HP⟩ :=
    exists_pointwise_inv_hessianCurlDefect_sub_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨K₀, t, hK₀, ht, Bd, εd, ϱd, νd, hBd, hεd, HD⟩ :=
    exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨C₁, hC₁, Bu, εu, ϱu, νu, hBu, hεu, HU⟩ :=
    exists_posDef_and_re_le_hessianCurlDefect_sub b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) 𝒜 hCad hρ hL2 ha
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) :=
    ⟨_, rfl⟩
  have hb₀p : 0 < b₀ := by
    rw [hb₀]
    positivity
  have htH : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))) := by
    positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = min δp (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2))))) / 2 :=
    ⟨_, rfl⟩
  have hm0 := lt_min hδp htH
  have hw0 : 0 < w := by
    rw [hw]
    exact half_pos hm0
  have hwδ : w < δp := by
    have := min_le_left δp (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))))
    rw [hw]
    linarith
  have hwt : w < min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))) := by
    have := min_le_right δp (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))))
    rw [hw]
    linarith
  have hκ1 := layerSumConst_nonneg (Fintype.card ι) L (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
    (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))) - w)
  have hκ2 := layerSumConst_nonneg (Fintype.card ι) L (δp - w)
  refine ⟨Cp + Cp ^ 2 * (2 * C₁ * Fintype.card ι * layerSumConst (Fintype.card ι) L
      (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
        (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))) - w)) *
      layerSumConst (Fintype.card ι) L (δp - w), w, by positivity, hw0,
    min (min Bp Bd) Bu, min (min εp εd) (min εu εa),
    max (max (max ϱp ϱd) (max ϱu ϱa)) (max 2 (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
      (max (1 + 4 * Fintype.card ι * Real.log L / (δp - w))
        (1 + 4 * Fintype.card ι * Real.log L / (min (t / 2 / 2) (Real.exp 1 * (t / 2) /
          (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t / 2)))) - w))))),
    max (max νp νd) νu, lt_min (lt_min hBp hBd) hBu, lt_min (lt_min hεp hεd) (lt_min hεu hεa),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ S hS hsepS
      QbS hQbS ↦ ?_⟩
  subst hQbS
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱp, hϱd⟩, hϱu, hϱa⟩, h2, hc1, hc2, hc3⟩ := hϱ
  obtain ⟨⟨hNp, hNd⟩, hNu⟩ := hN
  simp only [le_min_iff] at hεs hBφ
  obtain ⟨⟨hεp', hεd'⟩, hεu', hεa'⟩ := hεs
  obtain ⟨⟨hBp', hBd'⟩, hBu'⟩ := hBφ
  have hPw := HP N K k Ω hgeom hkK hNp ϱ hϱp hsep W ε hε0 hεp' hW _ rfl φm Bφ hBφ0 hBp' hφ hφr
    Ξ hΞ
  have hDk := HD N K k Ω hgeom hkK hNd ϱ hϱd hsep W ε hε0 hεd' hW _ rfl φm Bφ hBφ0 hBd' hφ hφr
    Ξ hΞ
  have hUp := HU N K k Ω hgeom hkK hNu ϱ hϱu hsep W ε hε0 hεu' hW _ rfl φm Bφ hBφ0 hBu' hφ hφr
    Ξ hΞ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0
    hεa' hW
  dsimp only
  rw [multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ b 𝒜 hgeom W ha.le hγa hQa
    (fun S' hS' ↦ (hKa S' hS').1) S hS hsepS _ rfl _ rfl]
  have he : Function.Injective (fun i : BondOn S κ ↦
      (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
    intro i i' h
    apply Subtype.ext
    exact congrArg (fun z : BondOn univ κ ↦ z.1) h
  have hT := norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_posDef (σ := δp) (w := w)
    hgeom S hS
    (by linarith : (1 : ℝ) < ϱ) hCp hC₁ hb₀p ht hsep
    (counting_le_of_one_add_le (L := (L : ℝ)) (Fintype.card ι) (half_pos ht) hc1) _ hUp.1 hUp.2
    (fun y z _ hz ↦ (hDk.2 y z hz).trans_eq (by rw [hb₀]))
  have hcσ := counting_le_of_one_add_le (L := (L : ℝ)) (Fintype.card ι) (sub_pos.2 hwδ) hc2
  have hcr := counting_le_of_one_add_le (L := (L : ℝ)) (Fintype.card ι) (sub_pos.2 hwt) hc3
  refine ⟨(hUp.1.submatrix he).isUnit, fun c hc f hf M₀ hM x ν' ↦ ⟨?_, fun μ' ↦ ?_⟩⟩
  · have key := hT.2 hw0 hwδ hwt hcσ hcr
      (fun c' hc' f' hf' M hM' x' ν'' ↦ (hPw.2 c' hc' f' hf' M hM' x' ν'').1.trans_eq (by ring))
      (Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x, ν')) (layerCorner L k Ω x)
      (layerScale L k Ω x ^ 2) (sq_nonneg _)
      (fun c' hc' f' hf' M hM' ↦ (hPw.2 c' hc' f' hf' M hM' x ν').1.trans_eq (by ring))
      c hc f hf M₀ hM
    exact key.trans_eq (by ring)
  · let Rg : (((ι → ZMod (towerSize L N K)) × ι) → EuclideanSpace ℂ κ) →+
        EuclideanSpace ℂ κ :=
      AddMonoidHom.mk' (fun u ↦ euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u (s.1, ν') s.2) (x, μ')) fun u u' ↦ by
        have h1 : (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (u + u') (s.1, ν') s.2) =
            (fun s ↦ u (s.1, ν') s.2) + fun s ↦ u' (s.1, ν') s.2 := by
          funext s
          rfl
        change euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (u + u') (s.1, ν') s.2) (x, μ') = _
        rw [h1, mulVec_add, euclideanField_add]
    have key := hT.2 hw0 hwδ hwt hcσ hcr
      (fun c' hc' f' hf' M hM' x' ν'' ↦ (hPw.2 c' hc' f' hf' M hM' x' ν'').1.trans_eq (by ring))
      Rg (layerCorner L k Ω x) (layerScale L k Ω x)
      (layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) x).le
      (fun c' hc' f' hf' M hM' ↦ ((hPw.2 c' hc' f' hf' M hM' x ν').2 μ').trans_eq (by ring))
      c hc f hf M₀ hM
    exact key.trans_eq (by ring)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul

/-- info:
'LatticeGauge.Multiscale.sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_four_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_four_mul

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le

/-- info:
'LatticeGauge.Multiscale.exists_posDef_and_re_le_hessianCurlDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_posDef_and_re_le_hessianCurlDefect_sub

/-- info:
'LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_sub_le_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_sub_le_on
