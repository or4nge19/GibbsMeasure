/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormLowerBoundBackground
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurIter
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The block-spin steps at the operator of the `1`-forms at a background field

AGAINST THE PRINT'S SETTING, FIRST (inherited from
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`): the fine operator is
`T(U) = multiscaleOneFormOperator univ L k Ω U Q'(U) Q(U) a`, the operator `Δ_a(U)` of T. Bałaban,
CMP 99 (1985), 389, (3.26) with the covariant model of the averages (the axial cell sums and the
line sums, another object than the print's `Q_j(U)`, `Q'_j(U)`), on the whole torus (no Dirichlet
condition outside `Ω₀`), without the part `Δ' - Δ'_π` of the Hessian, at backgrounds whose
plaquettes are within `κ₀ ℓ(p)⁻²` of `1`; the volume hypothesis `4 L^k ≤ n`; the carrier's nearer
operator with the print's averages at the uniform geometry
(`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`) is not the one
used here (this file was written at the covariant model before that operator was consulted; the
block-spin steps at it are `GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpin`).
NO PRINTED COUNTERPART: the print states no coercivity of a block-spin step; this is the harmonic
coercivity of `Matrix.penaltySchur` with the coercivity constant `μ` of the fine operator
PROVED at the background, the background-field analogue, for another operator, of
`GibbsMeasure.Model.LatticeGauge.Abelian.LandauBlockSpin` (there the Landau form of CMP 95 (1.69)
at `U = 1`; no theorem identifies the two operators at `U = 1`).

* `exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette`: **`μ` at a background** — there
  are `K₃ > 0`, `ϱ₀`, `κ₀ > 0`, chosen before the volume, the depth, the domains and the field,
  with `(K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, T(U) v⟩` (the scale `ℓ ≤ L^k` of every cell);
* `exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator`: for every
  average `Q` with `‖Q x‖² ≤ c ‖x‖²` and every penalty `b > 0`,
  `(b⁻¹ + c K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, D v⟩`, `D = penaltySchur T(U) Q b`; with the penalty
  `β L^{-2k}` in the units of the finest lattice,
  `exists_inv_add_mul_le_sq_mul_re_penaltySchur_multiscaleOneFormOperator`:
  `(β⁻¹ + c K₃)⁻¹ ‖v‖² ≤ L^{2k} Re ⟨v, D v⟩`, uniformly in `n`, `k`, the domains and the field;
* `exists_inv_le_penaltySchurIter_multiscaleOneFormOperator`: **the
  `m`-step operator** `Matrix.penaltySchurIter` from `T(U)` (read on a tower whose first level
  is identified with the `1`-forms by `e`), for averages with `‖Q_j x‖² ≤ c ‖x‖²`, `c < 1`, and
  penalties `b_j ≥ β > 0`: `(β⁻¹ / (1 - c) + K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, D_m v⟩` for every `m`,
  the field and the geometry;
* `exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator_fin_one`: the
  witness of the hypotheses on `(ℤ/8)¹` at every field (no plaquettes in one dimension).

The contraction `c` of the averages is a hypothesis here: the averages of the next step of the
covariant model are not supplied. For the print's averages (at the carrier's averaging
`contourFamily`, CMP 109 (0.4): a READING, DATA-ID) the bound
`‖P x‖² ≤ L² L^{-d} (1 + E α₀)² ‖x‖²` is proved
(`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le`, in
`GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinTower`): a contraction in counting
norms for `d ≥ 3` only, so `c < 1` does not follow from it for `d ≤ 2`; the iterated statements
there at the print's weights (`exists_inv_le_penaltySchurIter_blockSumStepMatrix`,
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`) replace the iterated theorem of this
file for those averages.
-/

@[expose] public section

open Finset Matrix

universe u

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

/-- **The coercivity constant of the operator of the `1`-forms at a background**: for `L ≥ 2` and
`a > 0` there are `K₃ > 0`, `ϱ₀` and `κ₀ > 0`, chosen before the volume, the depth, the domains
and the background, such that on every multiscale geometry with `4 L^k ≤ n` separated by
`ϱ ≥ ϱ₀`, at every `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`,
`(K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, T(U) v⟩` (from the scale-norm bound
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette` and `ℓ ≤ L^k`). -/
theorem exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
          RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, κ₀, hK, hκ, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette (ι := ι) (κ := κ) hL ha
  refine ⟨K₃, ϱ₀, κ₀, hK, hκ, fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU v ↦ ?_⟩
  have h := H n k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU v
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hle : (((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
    rw [re_star_dotProduct_self, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1.1
    refine inv_anti₀ (pow_pos hℓ 2) (pow_le_pow_left₀ hℓ.le ?_ 2)
    exact pow_le_pow_right₀ hL1 (layer_le k Ω _)
  calc (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v)
      = K₃⁻¹ * ((((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v)) := by rw [mul_inv, mul_assoc]
    _ ≤ K₃⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hK.le)
    _ ≤ K₃⁻¹ * (K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
          (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v))) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
    _ = _ := inv_mul_cancel_left₀ hK.ne' _

/-- **The block-spin step at the operator of the `1`-forms at a background is coercive, with
`μ` proved**: with the constants of
`exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette`, for every average
`Q : X ← BondOn univ κ` with `‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and every penalty `b > 0`,
`(b⁻¹ + c K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, penaltySchur T(U) Q b v⟩`. -/
theorem exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (X : Type u) [Fintype X] [DecidableEq X]
        (Q : Matrix X (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ) (c b : ℝ), 0 ≤ c → 0 < b →
        (∀ x, RCLike.re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ v : X → ℂ,
          (b⁻¹ + c * (K₃ * ((L : ℝ) ^ k) ^ 2))⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
            RCLike.re (star v ⬝ᵥ (penaltySchur (multiscaleOneFormOperator univ L k Ω U
              (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a) Q b *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, κ₀, hK, hκ, H⟩ :=
    exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette (ι := ι) (κ := κ) hL ha
  refine ⟨K₃, ϱ₀, κ₀, hK, hκ,
    fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU X _ _ Q c b hc hb hQ v ↦ ?_⟩
  have hμ : 0 < (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h := Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ hc
    (fun x ↦ H n k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU x) hQ v
  rwa [inv_inv] at h

/-- **The scaled block-spin step at a background, uniformly in the depth**: with the penalty
`β L^{-2k}` (the units of the finest lattice), `(β⁻¹ + c K₃)⁻¹ ‖v‖² ≤ L^{2k} Re ⟨v, D v⟩` for
every average with `‖Q x‖² ≤ c ‖x‖²`, `D = penaltySchur T(U) Q (β L^{-2k})`, uniformly in `n`,
`k`, the domains and the field. -/
theorem exists_inv_add_mul_le_sq_mul_re_penaltySchur_multiscaleOneFormOperator
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (X : Type u) [Fintype X] [DecidableEq X]
        (Q : Matrix X (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ) (c β : ℝ), 0 ≤ c → 0 < β →
        (∀ x, RCLike.re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ v : X → ℂ,
          (β⁻¹ + c * K₃)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤ ((L : ℝ) ^ k) ^ 2 *
            RCLike.re (star v ⬝ᵥ (penaltySchur (multiscaleOneFormOperator univ L k Ω U
              (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a) Q
                (β / ((L : ℝ) ^ k) ^ 2) *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, κ₀, hK, hκ, H⟩ :=
    exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator
      (ι := ι) (κ := κ) hL ha
  refine ⟨K₃, ϱ₀, κ₀, hK, hκ,
    fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU X _ _ Q c β hc hβ hQ v ↦ ?_⟩
  have hℓ : (0 : ℝ) < ((L : ℝ) ^ k) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h := H n k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU X Q c (β / ((L : ℝ) ^ k) ^ 2) hc
    (div_pos hβ hℓ) hQ v
  have e : (β / ((L : ℝ) ^ k) ^ 2)⁻¹ + c * (K₃ * ((L : ℝ) ^ k) ^ 2) =
      ((L : ℝ) ^ k) ^ 2 * (β⁻¹ + c * K₃) := by
    rw [inv_div]
    field_simp
  rw [e, mul_inv] at h
  calc (β⁻¹ + c * K₃)⁻¹ * RCLike.re (star v ⬝ᵥ v)
      = ((L : ℝ) ^ k) ^ 2 *
          ((((L : ℝ) ^ k) ^ 2)⁻¹ * (β⁻¹ + c * K₃)⁻¹ * RCLike.re (star v ⬝ᵥ v)) := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hℓ.le

/-- **The `m`-step block-spin operator from the operator of the `1`-forms at a background, with
`μ` proved**: with the constants of
`exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette`, for every tower `X` whose first
level is identified with the `1`-forms by `e`, averages with `‖Q_j x‖² ≤ c ‖x‖²`, `0 ≤ c < 1`,
and penalties `b_j ≥ β > 0`, the iterated operator `D_m = penaltySchurIter (T(U) ∘ e) Q b m`
has `(β⁻¹ / (1 - c) + K₃ L^{2k})⁻¹ ‖v‖² ≤ Re ⟨v, D_m v⟩` for every `m`, uniformly in `m`, `n`,
the domains and the field. -/
theorem exists_inv_le_penaltySchurIter_multiscaleOneFormOperator
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (X : ℕ → Type u) [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)]
        (e : X 0 ≃ BondOn (univ : Finset (ι → ZMod n)) κ) (Q : ∀ m, Matrix (X (m + 1)) (X m) ℂ)
        (b : ℕ → ℝ) (β c : ℝ), 0 < β → 0 ≤ c → c < 1 → (∀ m, β ≤ b m) →
        (∀ m x, RCLike.re (star (Q m *ᵥ x) ⬝ᵥ (Q m *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ m (v : X m → ℂ),
          (β⁻¹ / (1 - c) + K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
            RCLike.re (star v ⬝ᵥ (penaltySchurIter ((multiscaleOneFormOperator univ L k Ω U
              (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a).submatrix
                e e) Q b m *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, κ₀, hK, hκ, H⟩ :=
    exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette (ι := ι) (κ := κ) hL ha
  refine ⟨K₃, ϱ₀, κ₀, hK, hκ,
    fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU X _ _ e Q b β c hβ hc hc1 hb hQ m v ↦ ?_⟩
  have hμ : 0 < (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hA : ∀ x : X 0 → ℂ, (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ * RCLike.re (star x ⬝ᵥ x) ≤
      RCLike.re (star x ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U
        (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a).submatrix e e *ᵥ
          x)) :=
    fun x ↦ by
      have hTs : ∀ v, ∑ y, (K₃ * ((L : ℝ) ^ k) ^ 2)⁻¹ * ‖v y‖ ^ 2 ≤
          RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v)) :=
        fun v ↦ by
          rw [← Finset.mul_sum, ← re_star_dotProduct_self]
          exact H n k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU v
      have h := Matrix.sum_mul_norm_sq_le_re_submatrix e.injective hTs x
      beta_reduce at h
      rwa [← Finset.mul_sum, ← re_star_dotProduct_self] at h
  have h := Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter hμ hβ hc hc1 hA hb hQ m v
  rwa [inv_inv] at h

/-- **Witness at every field**: on `(ℤ/8)¹` with blocks of side `2`, one layer, one colour and
`a = 1`, the hypotheses on the geometry and on the plaquettes hold for every `U` (there are no
plaquettes in one dimension), so there is `K₃ > 0` with
`(b⁻¹ + c K₃ 2²)⁻¹ ‖v‖² ≤ Re ⟨v, penaltySchur T(U) Q b v⟩` for every field `U`, every average
with `‖Q x‖² ≤ c ‖x‖²` and every `b > 0`. -/
theorem exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator_fin_one :
    ∃ K₃ : ℝ, 0 < K₃ ∧ ∀ U : LatticeLink (Fin 1 → ZMod 8) (Fin 1) →
        unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      ∀ (X : Type) [Fintype X] [DecidableEq X]
        (Q : Matrix X (BondOn (univ : Finset (Fin 1 → ZMod 8)) (Fin 1)) ℂ) (c b : ℝ), 0 ≤ c →
        0 < b → (∀ x, RCLike.re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ v : X → ℂ,
          (b⁻¹ + c * (K₃ * (((2 : ℕ) : ℝ) ^ 1) ^ 2))⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
            RCLike.re (star v ⬝ᵥ (penaltySchur (multiscaleOneFormOperator univ 2 1
              (fun _ ↦ univ) U (layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U)
              (levelLineSumMatrix univ [0] 2 1 (fun _ ↦ univ) U) 1) Q b *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, κ₀, hK, -, H⟩ :=
    exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator
      (ι := Fin 1) (κ := Fin 1) (le_refl 2) one_pos
  refine ⟨K₃, hK, fun U X _ _ Q c b hc hb hQ v ↦ H 8 1 (fun _ ↦ univ) [0]
    ⟨by norm_num, by norm_num, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ _ _ _ ↦ mem_univ _⟩
    (by norm_num) (List.nodup_singleton 0)
    (fun μ ↦ by rw [Subsingleton.elim μ 0]; exact List.mem_singleton_self 0) ϱ₀ le_rfl
    (fun _ _ h2 ↦ absurd h2 (by omega)) U
    (fun p ↦ absurd p.dir1_lt_dir2 (by rw [Subsingleton.elim p.dir1 p.dir2]; exact lt_irrefl _))
    X Q c b hc hb hQ v⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_inv_mul_le_re_multiscaleOneFormOperator_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator

/-- info:
'LatticeGauge.Multiscale.exists_inv_add_mul_le_sq_mul_re_penaltySchur_multiscaleOneFormOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_inv_add_mul_le_sq_mul_re_penaltySchur_multiscaleOneFormOperator

/-- info:
'LatticeGauge.Multiscale.exists_inv_le_penaltySchurIter_multiscaleOneFormOperator' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_inv_le_penaltySchurIter_multiscaleOneFormOperator

/-- info:
'LatticeGauge.Multiscale.exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator_fin_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_inv_add_mul_le_re_penaltySchur_multiscaleOneFormOperator_fin_one
