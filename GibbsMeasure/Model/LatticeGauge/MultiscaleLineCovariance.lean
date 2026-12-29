/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineRightInverse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.MinimalRightInverse

/-!
# The line covariance `Q G Q*` of the multiscale line sums at the trivial gauge field

Research note rs17 §14.4–§14.5 and §19.3 on the torus `(ℤ/n)^ι`, for the operator of the
`1`-forms `T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a` (CMP 99 (1985), 389, (3.26)), its
Green operator `G = T⁻¹`, the line sums `Q` on the bonds of the levels (sum normalisation,
`levelLineSumMatrix`), `m_r = L^{j_r}`, `S = m^{d+2}` (so that `S⁻¹ Q` is the normalised line
average), the coarse norm `‖b‖²_F = ∑_r m_r^d ‖b_r‖²` and `C_J = 4 K_d + a`,
`K_d = oneFormLiftConst d`:

* **`T` is the flat gauge-fixed form** for every averaging `Q'` of the cells with the kernel of the
  axial cell sum (`multiscaleOneFormOperator_one_eq_submatrix`); it is positive semidefinite
  (`posSemidef_gaugeFixed_one`) and positive definite when the gauge-fixed form is coercive
  (`posDef_multiscaleOneFormOperator_one`).
* **The gauge-fixed lift on the `1`-forms of the torus** has line sums `S b`
  (`levelLineSumMatrix_submatrix_mulVec_lineLift`) and energy
  `⟨J b, T J b⟩ ≤ C_J ‖b‖²_F` (rs17 (14.14),
  `re_star_dotProduct_multiscaleOneFormOperator_lineLift_le`).
* **The coarse lower bound** (rs17 (14.15); CMP 99 (1985), 389, Proposition 2.7, lower bound,
  `sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec`): `‖b‖²_F ≤ C_J ⟨b, 𝒞 b⟩_F` for
  `𝒞 = S⁻¹ Q G Q* S⁻¹`, from the weighted Hilbert lemma
  `Matrix.sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`.
  Uniformly: `exists_sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec`.
* **The line covariance is positive definite** (`posDef_levelLineSum_mul_inv_mul_conjTranspose`,
  rows independent by `injective_vecMul_levelLineSumMatrix_submatrix`):
  `Q G Qᴴ` is invertible, the hypothesis of the constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹`.
* **The energy of a constrained minimiser** (rs17 (14.18), (19.8),
  `re_star_dotProduct_multiscaleOneFormOperator_le_of_isLeast`): any minimiser `u` of the energy
  `⟨u, T u⟩` under `Q u = S b` has `⟨u, T u⟩ ≤ C_J ‖b‖²_F`, curl energy
  `½ ‖C u‖² ≤ C_J ‖b‖²_F` and, if the gauge-fixed form is coercive with constant `K`,
  `∑ ℓ⁻² ‖u‖² ≤ 2 (K + 1) C_J ‖b‖²_F`.
* **The constrained minimiser** `H = G Qᴴ (Q G Qᴴ)⁻¹` (`Matrix.constrainedMinimizer`):
  `constrainedMinimizer_multiscaleOneFormOperator_one_spec` (line sums, the energy identity
  (14.18) `⟨H f, T H f⟩ = ⟨f, (Q G Qᴴ)⁻¹ f⟩`, minimality), and (19.8), (19.9) on `H (S b)` and on
  `H_dim B = H (m^d B)` (`constrainedMinimizer_multiscaleOneFormOperator_one_energy_le`, `_dim`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} {a : ℝ}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {γ : ℝ}

/-- The flat curl. -/
local notation "𝒞" => covariantCurlMatrix (Pi.single · 1)
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences read on the gauge functions of the torus. -/
local notation "𝒳" => Matrix.submatrix (torusDiffMatrix
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) id
    (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
      (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum. -/
local notation "ℛ₀" => multiscaleLandauProjection univ L k Ω
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1) 1

/-- The flat line sums on the bonds of the levels. -/
local notation "𝒬" => levelLineSumMatrix univ o L k Ω
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat line sums read on the `1`-forms of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus. -/
local notation "𝒯" => multiscaleOneFormOperator univ L k Ω 1 Q'
  (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) a

/-! ### The operator of the `1`-forms of the torus -/

/-- **The flat gauge-fixed form is positive semidefinite** (`a ≥ 0`). -/
theorem posSemidef_gaugeFixed_one [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (ha : 0 ≤ a) :
    ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
      𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * 𝒬)).PosSemidef := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hP := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB)
  have hR : ℛ₀ = ℛ₀ᴴ * ℛ₀ := by
    rw [show ℛ₀ᴴ = ℛ₀ from hP.isSelfAdjoint, hP.isIdempotentElem.eq]
  refine (((posSemidef_conjTranspose_mul_self 𝒞).smul
    (Complex.zero_le_real.2 (by norm_num))).add ?_).add
    ((posSemidef_diagonal_iff.2 fun b ↦ Complex.zero_le_real.2
      (by unfold levelBondWeight; exact div_nonneg ha (by positivity))).conjTranspose_mul_mul_same
        𝒬)
  rw [hR]
  exact (posSemidef_conjTranspose_mul_self ℛ₀).mul_mul_conjTranspose_same 𝒳

/-- **The operator of the `1`-forms of the torus is the flat gauge-fixed form**, for every
averaging `Q'` of the cells with the kernel of the axial cell sum (the Landau projection depends
only on the kernel, `multiscaleLandauProjection_eq_of_ker`). -/
theorem multiscaleOneFormOperator_one_eq_submatrix [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) :
    𝒯 = ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
      𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * 𝒬)).submatrix
      Subtype.val Subtype.val := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hB₀ := isUnit_multiscaleOperatorOn hgeom zero_le_one
    (cellBound_one_pos (ι := ι) one_pos) hQ₀ univ
  rw [multiscaleOneFormOperator, multiscaleLandauProjection_eq_of_ker hgeom hQ.supp hQ₀.supp univ
    (fun x _ ↦ mem_univ _) (isUnit_multiscaleOperatorOn hgeom ha hγ hQ univ) hKQ hB₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) hker]

/-- **The operator of the `1`-forms of the torus is bounded below in the scale norm** (rs17
(19.4)): `∑ (2 (K + 1) ℓ²)⁻¹ ‖v‖² ≤ ⟨v, T v⟩` if the gauge-fixed form is coercive with constant
`K` (`exists_sum_mul_norm_sq_le_gaugeFixed_one`), for every averaging `Q'` of the cells with the
kernel of the axial cell sum. -/
theorem sum_mul_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator_one [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) {K : ℝ} (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) (v : BondOn univ κ → ℂ) :
    ∑ i, (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (𝒯 *ᵥ v)) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha.le hγ hQ hKQ hker]
  exact sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
    (fun w ↦ (sum_mul_norm_sq_le_re_half_gaugeFixed_one hgeom ho ho' ha.le hK hcoer w).1) v

/-- **The operator of the `1`-forms of the torus is positive definite** if the gauge-fixed form is
coercive. -/
theorem posDef_multiscaleOneFormOperator_one [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) {K : ℝ} (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) :
    (𝒯).PosDef := by
  have hT : (𝒯).PosSemidef := by
    rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha.le hγ hQ hKQ hker]
    exact (posSemidef_gaugeFixed_one hgeom ha.le).submatrix _
  refine PosDef.of_dotProduct_mulVec_pos hT.isHermitian fun v hv ↦
    lt_of_le_of_ne ((posSemidef_iff_dotProduct_mulVec.1 hT).2 v) fun h ↦ hv ?_
  have h0 := sum_mul_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator_one hgeom ho ho' ha
    hK hcoer hγ hQ hKQ hker v
  rw [← h, map_zero] at h0
  have hΓ : ∀ i : BondOn univ κ, 0 < (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ := fun i ↦
    inv_pos.2 (mul_pos (by positivity) (pow_pos (layerScale_pos hgeom.one_le _) 2))
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg ‖v i‖)).1
    (le_antisymm h0 (sum_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _)))
  funext i
  have := hz i (mem_univ i)
  rw [mul_eq_zero, or_iff_right (hΓ i).ne', sq_eq_zero_iff, norm_eq_zero] at this
  exact this

/-! ### The gauge-fixed lift on the `1`-forms of the torus -/

/-- **The line sums of the gauge-fixed lift on the `1`-forms of the torus** (rs17 (14.14)):
`Q J b = S b`, `S = m^{d+2}` (`liftMoment`). -/
theorem levelLineSumMatrix_submatrix_mulVec_lineLift (hgeom : IsMultiscaleGeometry L k Ω)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    𝒬₁ *ᵥ (fun i ↦ lineLift o L k Ω b i.1) =
      fun r ↦ liftMoment (ι := ι) L r.1.1.1.1 * b r.1 r.2 := by
  rw [submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective, extend_val_bondOn_univ]
  funext r
  rw [levelLineSumMatrix_mulVec, levelLineSum_one_lineLift hgeom o b r.1, PiLp.smul_apply,
    smul_eq_mul]

/-- **The energy of the gauge-fixed lift for the operator of the `1`-forms** (rs17 (14.14)):
`⟨J b, T J b⟩ ≤ (4 K_d + a) ‖b‖²_F` for `L ≥ 2`, domains separated by `ϱ > 2 d L + 2` and every
averaging `Q'` of the cells with the kernel of the axial cell sum. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_lineLift_le [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    RCLike.re (star (fun i : BondOn univ κ ↦ lineLift o L k Ω b i.1) ⬝ᵥ
        (𝒯 *ᵥ fun i ↦ lineLift o L k Ω b i.1)) ≤
      (4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha hγ hQ hKQ hker,
    star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ]
  exact re_star_dotProduct_gaugeFixed_mulVec_lineLift_le hL hgeom o hϱ hsep ha b

/-! ### The coarse lower bound and the line covariance -/

/-- **The uniform coarse lower bound** (rs17 (14.15); T. Bałaban, CMP 99 (1985), 389,
Proposition 2.7, lower bound): for `L ≥ 2`, domains separated by `ϱ > 2 d L + 2`, a coupling
`a > 0` and a coercive gauge-fixed form, `‖b‖²_F ≤ (4 K_d + a) ⟨b, 𝒞 b⟩_F` with
`𝒞 = S⁻¹ Q G Q* S⁻¹`, `G = T⁻¹`. In the sum normalisation of the line sums (`S = m^{d+2}`, `Q*`
the adjoint into the coarse space weighted by `m^d`), `⟨b, 𝒞 b⟩_F = ⟨z, Q G Qᴴ z⟩` with
`z = m^{-2} b`. The constant depends only on the dimension and `a`; `K` enters only through the
invertibility of `T`. -/
theorem sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ≤
      (4 * oneFormLiftConst (Fintype.card ι) + a) *
        RCLike.re (star (fun r : LevelBond univ L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2) ⬝ᵥ
          ((𝒬₁ * (𝒯)⁻¹ * 𝒬₁ᴴ) *ᵥ fun r : LevelBond univ L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (LevelBond (univ : Finset (ι → ZMod n)) L k Ω) := ⟨fun r ↦ isEmptyElim r.1.2⟩
    simp
  set d := Fintype.card ι
  set m : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ := fun r ↦ (L : ℝ) ^ (r.1.1.1 : ℕ)
  have hm : ∀ r, 0 < m r := fun r ↦ pow_pos (by exact_mod_cast hgeom.one_le) _
  have hT := posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK hcoer hγ hQ hKQ hker
  set J : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) →ₗ[ℂ] (BondOn univ κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) ∘ₗ
      lineLift o L k Ω ∘ₗ euclideanFieldLinearMap (LevelBond univ L k Ω) κ
  have hJ : ∀ y, J y = fun i ↦ lineLift o L k Ω (fun r ↦ euclideanField y r) i.1 := fun y ↦ rfl
  have hBJ : ∀ y, (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((m r.1 ^ (d + 2))⁻¹ : ℝ) : ℂ)) * 𝒬₁) *ᵥ J y = y := fun y ↦ by
    rw [← mulVec_mulVec, hJ, levelLineSumMatrix_submatrix_mulVec_lineLift hgeom]
    funext r
    simp only [mulVec_diagonal, liftMoment, euclideanField, ← mul_assoc, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ (pow_pos (hm r.1) _).ne', Complex.ofReal_one, one_mul]
  have hJT : ∀ y, RCLike.re (star (J y) ⬝ᵥ (𝒯 *ᵥ J y)) ≤
      (4 * oneFormLiftConst d + a) * ∑ r, m r.1 ^ d * ‖y r‖ ^ 2 := fun y ↦ by
    rw [hJ]
    refine (re_star_dotProduct_multiscaleOneFormOperator_lineLift_le hL hgeom ho ho' hϱ hsep
      ha.le hγ hQ hKQ hker _).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine congrArg _ (sum_congr rfl fun r _ ↦ ?_)
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    rfl
  have h := sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    hT.posSemidef hT.isUnit J hBJ (ω := fun r ↦ m r.1 ^ d) (fun r ↦ pow_pos (hm r.1) d) hJT
    (fun r ↦ b r.1 r.2)
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  have e1 : ∑ r : LevelBond univ L k Ω × κ, m r.1 ^ d * ‖b r.1 r.2‖ ^ 2 =
      ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
  refine (le_of_eq e1.symm).trans (h.trans (le_of_eq ?_))
  congr 2
  set D := diagonal (fun r : LevelBond univ L k Ω × κ ↦ (((m r.1 ^ (d + 2))⁻¹ : ℝ) : ℂ))
  have hs : ∀ r : LevelBond univ L k Ω × κ,
      (((m r.1 ^ (d + 2))⁻¹ : ℝ) : ℂ) * ((m r.1 ^ d : ℝ) : ℂ) = (((m r.1 ^ 2)⁻¹ : ℝ) : ℂ) :=
    fun r ↦ by
      have := (hm r.1).ne'
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
      ring
  have hDh : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    funext r
    simp
  have hz : D *ᵥ (fun r ↦ ((m r.1 ^ d : ℝ) : ℂ) * b r.1 r.2) =
      fun r ↦ (((m r.1 ^ 2)⁻¹ : ℝ) : ℂ) * b r.1 r.2 := by
    funext r
    rw [mulVec_diagonal, ← mul_assoc, hs]
  have hz' : star (fun r ↦ ((m r.1 ^ d : ℝ) : ℂ) * b r.1 r.2) ᵥ* D =
      star fun r ↦ (((m r.1 ^ 2)⁻¹ : ℝ) : ℂ) * b r.1 r.2 := by
    funext r
    simp only [D, vecMul_diagonal, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    linear_combination (starRingEnd ℂ) (b r.1 r.2) * hs r
  beta_reduce
  rw [conjTranspose_mul, hDh, show D * 𝒬₁ * (𝒯)⁻¹ * (𝒬₁ᴴ * D) = D * (𝒬₁ * (𝒯)⁻¹ * 𝒬₁ᴴ) * D by
      simp only [Matrix.mul_assoc], ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hz, hz']

variable (ι κ) in
/-- **The uniform coarse lower bound** (rs17 (14.15), uniform form; CMP 99 (1985), 389,
Proposition 2.7, lower bound): for `L ≥ 2` and `a > 0` there is `ϱ₀` such that on every multiscale
geometry with `3 L^k < n` separated by `ϱ ≥ ϱ₀`, for every averaging `Q'` of the cells with the
kernel of the axial cell sum, `‖b‖²_F ≤ (4 K_d + a) ⟨z, Q G Qᴴ z⟩`, `z = m^{-2} b`. The constant
`4 K_d + a` depends only on the dimension and `a`, not on `n`, the depth, the domains, `Q'` or the
order of the axes; `ϱ₀` comes from the coercivity of the gauge-fixed form. -/
theorem exists_sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec [Nonempty ι]
    [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ : ℝ), 0 < γ →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
      ∀ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼,
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ≤
          (4 * oneFormLiftConst (Fintype.card ι) + a) *
            RCLike.re (star (fun r : LevelBond univ L k Ω × κ ↦
                ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2) ⬝ᵥ
              (((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *
                  (multiscaleOneFormOperator univ L k Ω 1 Q'
                    (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
                  ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ
                fun r : LevelBond univ L k Ω × κ ↦
                ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) * b r.1 r.2)) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ (L := L)
    (one_le_two.trans hL) ha
  refine ⟨max ϱ₀ (2 * Fintype.card ι * L + 3),
    fun n _ k Ω o hgeom ho ho' h3 ϱ hϱ hsep Q' γ hγ hQ hKQ hker b ↦ ?_⟩
  have h2 : 2 * (Fintype.card ι : ℝ) * L + 2 < ϱ := by
    have := (le_max_right ϱ₀ (2 * Fintype.card ι * L + 3 : ℝ)).trans hϱ
    linarith
  have hc := H n k Ω o hgeom ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep
  exact sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec hL hgeom ho ho' h2 hsep ha
    hK hc hγ hQ hKQ hker b

/-- **The line sums on the `1`-forms of the torus are onto** (R17-3 through the gauge-fixed lift):
`Q J (S⁻¹ y) = y`. -/
theorem levelLineSumMatrix_submatrix_mulVec_lineLift_inv (hgeom : IsMultiscaleGeometry L k Ω)
    (y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    𝒬₁ *ᵥ (fun i ↦ lineLift o L k Ω (fun r ↦ euclideanField
      (fun r' ↦ (liftMoment (ι := ι) L r'.1.1.1.1)⁻¹ * y r') r) i.1) = y := by
  rw [levelLineSumMatrix_submatrix_mulVec_lineLift hgeom]
  funext r
  simp only [euclideanField, ← mul_assoc]
  rw [mul_inv_cancel₀ (liftMoment_ne_zero hgeom.one_le _), one_mul]

/-- **The rows of the line sums on the `1`-forms of the torus are independent**: `v ↦ vᴴ Q` is
injective, since `Q` is onto (`levelLineSumMatrix_submatrix_mulVec_lineLift_inv`). -/
theorem injective_vecMul_levelLineSumMatrix_submatrix (hgeom : IsMultiscaleGeometry L k Ω) :
    Function.Injective (𝒬₁).vecMul := fun v w hvw ↦ funext fun r ↦ by
  classical
  have h := congrArg (· ⬝ᵥ (fun i ↦ lineLift o L k Ω (fun r' ↦ euclideanField
    (fun r'' ↦ (liftMoment (ι := ι) L r''.1.1.1.1)⁻¹ *
      (Pi.single r 1 : LevelBond univ L k Ω × κ → ℂ) r'') r') i.1)) hvw
  simp only at h
  rw [← dotProduct_mulVec, ← dotProduct_mulVec,
    levelLineSumMatrix_submatrix_mulVec_lineLift_inv hgeom, dotProduct_single,
    dotProduct_single, mul_one, mul_one] at h
  exact h

/-- **The line covariance `Q G Qᴴ` is positive definite** (rs17 (7.5), `C > 0`): `G` is positive
definite and `Q` is onto. In particular `Q G Qᴴ` is invertible, the hypothesis of the constrained
minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` (CMP 99 (1985), 389, (2.9)). -/
theorem posDef_levelLineSum_mul_inv_mul_conjTranspose [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) :
    (𝒬₁ * (𝒯)⁻¹ * 𝒬₁ᴴ).PosDef := by
  exact (posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK hcoer hγ hQ hKQ hker).inv
    |>.mul_mul_conjTranspose_same (injective_vecMul_levelLineSumMatrix_submatrix hgeom)

/-- **The flat gauge-fixed form dominates half the curl energy** (`a ≥ 0`). -/
theorem half_mul_sum_norm_sq_le_re_gaugeFixed_one [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    1 / 2 * ∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
        𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * 𝒬) *ᵥ w)) := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hP := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB)
  refine le_trans ?_ (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec 𝒳 𝒞 𝒬
    (fun b : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    hP.isSelfAdjoint hP.isIdempotentElem.eq w).symm)
  have h2 : 0 ≤ ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ w)) x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ b : LevelBond univ L k Ω × κ, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
      ‖(𝒬 *ᵥ w) b‖ ^ 2 := sum_nonneg fun b _ ↦ mul_nonneg
        (by unfold levelBondWeight; exact div_nonneg ha (by positivity)) (sq_nonneg _)
  linarith

/-- **The energy of a constrained minimiser** (rs17 (14.18), (19.8); CMP 99 (1985), 389,
Corollary 2.8 in the Hilbert norm): for `L ≥ 2`, domains separated by `ϱ > 2 d L + 2` and `a ≥ 0`,
every minimiser `u` of the energy `⟨u, T u⟩` on the `1`-forms with line sums `Q u = S b` has
`⟨u, T u⟩ ≤ (4 K_d + a) ‖b‖²_F` and curl energy `½ ‖C u‖² ≤ (4 K_d + a) ‖b‖²_F`: the
gauge-fixed lift is a competitor. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_le_of_isLeast [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) {u : BondOn univ κ → ℂ}
    (hu : 𝒬₁ *ᵥ u = fun r ↦ liftMoment (ι := ι) L r.1.1.1.1 * b r.1 r.2)
    (hmin : ∀ v, 𝒬₁ *ᵥ v = 𝒬₁ *ᵥ u →
      RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ RCLike.re (star v ⬝ᵥ (𝒯 *ᵥ v))) :
    RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ (4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ∧
      1 / 2 * ∑ p, ‖((𝒞).submatrix id Subtype.val *ᵥ u) p‖ ^ 2 ≤
        (4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  have h1 := (hmin _ (by rw [hu, levelLineSumMatrix_submatrix_mulVec_lineLift hgeom])).trans
    (re_star_dotProduct_multiscaleOneFormOperator_lineLift_le hL hgeom ho ho' hϱ hsep ha hγ hQ
      hKQ hker b)
  refine ⟨h1, le_trans ?_ h1⟩
  rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha hγ hQ hKQ hker,
    star_dotProduct_submatrix_mulVec Subtype.val_injective,
    submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
  exact half_mul_sum_norm_sq_le_re_gaugeFixed_one hgeom ha _

/-- **The scale norm of a constrained minimiser** (rs17 (19.8), first bound): with a coercive
gauge-fixed form (constant `K`, `K_T = 2 (K + 1)`), `∑ ℓ⁻² ‖u‖² ≤ 2 (K + 1) (4 K_d + a) ‖b‖²_F`. -/
theorem sum_inv_mul_norm_sq_le_of_isLeast [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) {u : BondOn univ κ → ℂ}
    (hu : 𝒬₁ *ᵥ u = fun r ↦ liftMoment (ι := ι) L r.1.1.1.1 * b r.1 r.2)
    (hmin : ∀ v, 𝒬₁ *ᵥ v = 𝒬₁ *ᵥ u →
      RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ RCLike.re (star v ⬝ᵥ (𝒯 *ᵥ v))) :
    ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖u i‖ ^ 2 ≤
      2 * (K + 1) * ((4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2) := by
  have h := (sum_mul_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator_one hgeom ho ho' ha
    hK hcoer hγ hQ hKQ hker u).trans (re_star_dotProduct_multiscaleOneFormOperator_le_of_isLeast
      hL hgeom ho ho' hϱ hsep ha.le hγ hQ hKQ hker b hu hmin).1
  have hK1 : (0 : ℝ) < 2 * (K + 1) := by positivity
  rw [← inv_mul_le_iff₀ hK1, mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) h
  simp only [mul_inv]
  ring


/-! ### The constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` -/

/-- **The constrained minimiser of the operator of the `1`-forms** (CMP 99 (1985), 389, (2.9);
rs17 (7.5) and (14.18) as an identity): for `a > 0` and a coercive gauge-fixed form,
`H = constrainedMinimizer G 𝒬₁`, `G = T⁻¹`, sends `f` to a `1`-form with line sums `f` whose
energy is `⟨H f, T H f⟩ = ⟨f, (𝒬₁ G 𝒬₁ᴴ)⁻¹ f⟩`, the least energy among the `1`-forms with line
sums `f`. -/
theorem constrainedMinimizer_multiscaleOneFormOperator_one_spec [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (f : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    𝒬₁ *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ f) = f ∧
      star (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ f) ⬝ᵥ (𝒯 *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ f)) =
        star f ⬝ᵥ ((𝒬₁ * (𝒯)⁻¹ * 𝒬₁ᴴ)⁻¹ *ᵥ f) ∧
      ∀ v, 𝒬₁ *ᵥ v = f → RCLike.re (star (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ f) ⬝ᵥ
        (𝒯 *ᵥ (constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ f))) ≤ RCLike.re (star v ⬝ᵥ (𝒯 *ᵥ v)) := by
  have hT := posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hK hcoer hγ hQ hKQ hker
  have hinj := injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := κ) hgeom
  have hu := mulVec_constrainedMinimizer_mulVec (hT.isUnit_det_mul_inv_mul_conjTranspose hinj) f
  have hval := hT.dotProduct_mulVec_eq_add hinj hu
  rw [sub_self, star_zero, zero_dotProduct, add_zero] at hval
  refine ⟨hu, hval, fun v hv ↦ ?_⟩
  rw [hval, hT.dotProduct_mulVec_eq_add hinj hv, map_add, le_add_iff_nonneg_right]
  exact (RCLike.nonneg_iff.1 (hT.posSemidef.dotProduct_mulVec_nonneg _)).1

/-- **The energy of the constrained minimiser** (rs17 (19.8), with (14.18); CMP 99 (1985), 389,
Corollary 2.8 in the Hilbert norm): for `L ≥ 2`, domains separated by `ϱ > 2 d L + 2`, `a > 0`
and a coercive gauge-fixed form (constant `K`, `K_T = 2 (K + 1)`), `u = H (S b)`,
`H = constrainedMinimizer G 𝒬₁`, `S = m^{d+2}`, has `⟨u, T u⟩ ≤ C_J ‖b‖²_F`,
`½ ‖C u‖² ≤ C_J ‖b‖²_F` and `∑ ℓ⁻² ‖u‖² ≤ K_T C_J ‖b‖²_F`, `C_J = 4 K_d + a`. -/
theorem constrainedMinimizer_multiscaleOneFormOperator_one_energy_le [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) {u : BondOn univ κ → ℂ}
    (hu : u = constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ
      fun r ↦ liftMoment (ι := ι) L r.1.1.1.1 * b r.1 r.2) :
    RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ (4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ∧
      1 / 2 * ∑ p, ‖((𝒞).submatrix id Subtype.val *ᵥ u) p‖ ^ 2 ≤
        (4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 ∧
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖u i‖ ^ 2 ≤
        2 * (K + 1) * ((4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2) := by
  obtain ⟨hQu, -, hmin⟩ := constrainedMinimizer_multiscaleOneFormOperator_one_spec hgeom ho ho' ha
    hK hcoer hγ hQ hKQ hker fun r ↦ liftMoment (ι := ι) L r.1.1.1.1 * b r.1 r.2
  rw [← hu] at hQu hmin
  have hmin' : ∀ v, 𝒬₁ *ᵥ v = 𝒬₁ *ᵥ u →
      RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ RCLike.re (star v ⬝ᵥ (𝒯 *ᵥ v)) :=
    fun v hv ↦ hmin v (hv.trans hQu)
  have h1 := re_star_dotProduct_multiscaleOneFormOperator_le_of_isLeast hL hgeom ho ho' hϱ hsep
    ha.le hγ hQ hKQ hker b hQu hmin'
  exact ⟨h1.1, h1.2, sum_inv_mul_norm_sq_le_of_isLeast hL hgeom ho ho' hϱ hsep ha hK hcoer hγ hQ
    hKQ hker b hQu hmin'⟩


/-- **The energy of the constrained minimiser in the dimensionless normalisation** (rs17 (19.9)):
`H_dim = H_src S_c⁻¹` (`S_c b = m b`) is `B ↦ H (m^d B)` with `H = constrainedMinimizer G 𝒬₁` in
the sum normalisation of the line sums (`H_src S_c b = H (S b)`, `S = m^{d+2}`), and
`u = H (m^d B)` has the bounds of (19.8) with `‖S_c^{-2} B‖²_F`. -/
theorem constrainedMinimizer_multiscaleOneFormOperator_one_energy_le_dim [Nonempty ι]
    (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (ha : 0 < a) {K : ℝ}
    (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) {u : BondOn univ κ → ℂ}
    (hu : u = constrainedMinimizer (𝒯)⁻¹ 𝒬₁ *ᵥ
      fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ) * B r.1 r.2) :
    RCLike.re (star u ⬝ᵥ (𝒯 *ᵥ u)) ≤ (4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι *
          ‖(((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) : ℂ) • B r‖ ^ 2 ∧
      1 / 2 * ∑ p, ‖((𝒞).submatrix id Subtype.val *ᵥ u) p‖ ^ 2 ≤
        (4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι *
            ‖(((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) : ℂ) • B r‖ ^ 2 ∧
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖u i‖ ^ 2 ≤
        2 * (K + 1) * ((4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι *
            ‖(((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) : ℂ) • B r‖ ^ 2) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine constrainedMinimizer_multiscaleOneFormOperator_one_energy_le hL hgeom ho ho' hϱ hsep ha
    hK hcoer hγ hQ hKQ hker
    (fun r ↦ (((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ 2)⁻¹ : ℝ) : ℂ) • B r) (hu.trans ?_)
  refine congrArg _ (funext fun r ↦ ?_)
  simp only [liftMoment, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hL0.ne')), mul_one]

end LatticeGauge.Multiscale
