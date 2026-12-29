/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoerciveWeak

/-!
# The operator of the `1`-forms with rows near unitary images of model rows

On the torus `(ℤ/n)^ι` with the bonds of the levels (`LevelBond univ L k Ω`, T. Bałaban, CMP 99
(1985), 389, (3.16)), the operator of the `1`-forms `T(Q)` (`multiscaleOneFormOperator`) depends on
the line sums `Q` only through the averaging energy `∑_r w_r ‖(Q v)_r‖²`,
`w_r = a m_r^{-(d+4)}` (`re_star_dotProduct_multiscaleOneFormOperator_univ_eq`). For rows `Q` and
model rows `Qm` and a matrix `W` preserving the weighted norm `∑ m^{-(d+4)} ‖y‖²` (one unitary per
row of the levels):

* `half_mul_re_star_dotProduct_multiscaleOneFormOperator_le`: `½ Re ⟨v, T(Qm) v⟩ ≤
  Re ⟨v, T(Q) v⟩ + a ∑_r m_r^{-(d+4)} ‖((Q - W Qm) v)_r‖²`: the curl and divergence energies are
  nonnegative and `‖Qm v‖_w = ‖W Qm v‖_w`, `W Qm v = Q v - (Q - W Qm) v`
  (`Matrix.sum_mul_norm_add_sq_le`);
* `sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator`: a lower bound
  `∑ ℓ⁻² ‖v‖² ≤ K₀ Re ⟨v, T(Qm) v⟩` gives `∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, T(Q) v⟩` when the defect has
  `a ∑ m^{-(d+4)} ‖((Q - W Qm) v)‖² ≤ β ∑ ℓ⁻² ‖v‖²`, `β ≤ (4 K₀)⁻¹`.
* `sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add`: the same with a part `E`,
  `|Re ⟨w, E w⟩| ≤ e ∑ ℓ⁻² ‖w‖²`, added to the operator and `β + e ≤ (4 K₀)⁻¹`, stated on the
  `1`-forms `BondOn univ κ` with the model bound in the same form:
  `∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **Half the model operator is controlled by the operator of nearby rows**: for line sums `Q`,
model line sums `Qm` and a matrix `W` preserving the weighted norm `∑ m^{-(d+4)} ‖y‖²`, at every
field, averaging and coupling `a ≥ 0`,
`½ Re ⟨v, T(Qm) v⟩ ≤ Re ⟨v, T(Q) v⟩ + a ∑_r m_r^{-(d+4)} ‖((Q - W Qm) v)_r‖²`, `T` the operator of
the `1`-forms of the torus: both forms are the same curl and divergence energies plus the averaging
energies `∑ w ‖Q v‖²`, `∑ w ‖Qm v‖²` (`re_star_dotProduct_multiscaleOneFormOperator_univ_eq`), and
`∑ w ‖Qm v‖² = ∑ w ‖W Qm v‖² ≤ 2 ∑ w ‖Q v‖² + 2 ∑ w ‖(Q - W Qm) v‖²`
(`Matrix.sum_mul_norm_add_sq_le`). -/
theorem half_mul_re_star_dotProduct_multiscaleOneFormOperator_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    1 / 2 * RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Qm a *ᵥ fun i ↦ v i.1)) ≤
      RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)) +
      a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2 := by
  have hw : ∀ X : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ,
      ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(X *ᵥ v) r‖ ^ 2 =
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(X *ᵥ v) q‖ ^ 2 :=
    fun X ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [levelBondWeight, div_eq_mul_inv, mul_assoc]
  rw [re_star_dotProduct_multiscaleOneFormOperator_univ_eq U Q' Q a v,
    re_star_dotProduct_multiscaleOneFormOperator_univ_eq U Q' Qm a v, hw Q, hw Qm]
  have hA0 : 0 ≤ ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ v) p‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB0 : 0 ≤ ∑ x, ‖(multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v)) x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  -- the model rows through `W`
  have hWv : W *ᵥ (Qm *ᵥ v) = Q *ᵥ v + -((Q - W * Qm) *ᵥ v) := by
    rw [sub_mulVec, ← mulVec_mulVec]
    abel
  have h2 := Matrix.sum_mul_norm_add_sq_le
    (w := fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
    (fun q ↦ inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
    (Q *ᵥ v) (-((Q - W * Qm) *ᵥ v))
  rw [← hWv, hWω] at h2
  simp only [Pi.neg_apply, norm_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  linarith

/-- **A lower bound of the model operator gives one of the operator of nearby rows**: if
`∑ ℓ⁻² ‖v‖² ≤ K₀ Re ⟨v, T(Qm) v⟩` for every `v` (`K₀ > 0`, `ℓ` the layer scale) and the defect has
`a ∑ m^{-(d+4)} ‖((Q - W Qm) v)‖² ≤ β ∑ ℓ⁻² ‖v‖²` with `β ≤ (4 K₀)⁻¹`, then
`∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, T(Q) v⟩`: with `S`, `M`, `T` and `D` the four quantities,
`S ≤ K₀ M ≤ 2 K₀ (T + D) ≤ 2 K₀ T + S / 2`
(`half_mul_re_star_dotProduct_multiscaleOneFormOperator_le`). -/
theorem sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {K₀ β : ℝ} (hK₀ : 0 < K₀) (hβ : β ≤ (4 * K₀)⁻¹)
    (hmodel : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 ≤
        K₀ * RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
          (multiscaleOneFormOperator univ L k Ω U Q' Qm a *ᵥ fun i ↦ v i.1)))
    (hdef : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2 ≤
        β * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 ≤
      4 * K₀ * RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)) := by
  have h1 := hmodel v
  have h2 := half_mul_re_star_dotProduct_multiscaleOneFormOperator_le U Q' Q Qm ha W hWω v
  have h3 := hdef v
  have hS : 0 ≤ ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 :=
    sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have h4 : 4 * K₀ * β ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 4 * K₀)
    rwa [mul_inv_cancel₀ (by positivity : (4 * K₀ : ℝ) ≠ 0)] at h
  have p1 := mul_le_mul_of_nonneg_left h2 hK₀.le
  have p2 := mul_le_mul_of_nonneg_left h3 hK₀.le
  have p3 := mul_le_mul_of_nonneg_right h4 hS
  linarith

/-- **Witness of the premises of
`sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator` other than `hmodel`, jointly**:
at `Qm = Q`, `W = 1` and `β = 0` the weighted-norm premise, the defect bound and `β ≤ (4 K₀)⁻¹`
hold together for every `a ≥ 0` and `K₀ > 0`, so the lower bound passes from `T(Q)` to itself
with the constant `4 K₀`.
Exercises: (i) premise satisfiability only. The premise `hmodel` is the conclusion of the model
coercivity `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator` at the
covariant line sums of a frame (not instantiated here); the defect bound with `β ≤ (4 K₀)⁻¹` is
regime-dependent (the row comparison with a small constant). -/
theorem sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_self
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hmodel : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 ≤
        K₀ * RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
          (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 ≤
      4 * K₀ * RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)) :=
  sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator U Q' Q Q ha 1
    (fun y ↦ by rw [one_mulVec]) hK₀ (inv_nonneg.2 (by positivity)) hmodel
    (fun w ↦ by simp) v

/-- **The lower bound of the operator of record from the model operator, the row defect and a
bounded part `E`**, on the `1`-forms `BondOn univ κ` of the torus: if
`∑ ℓ⁻² ‖v‖² ≤ K₀ Re ⟨v, T(Qm) v⟩` for every `v` (`K₀ > 0`), the defect of the rows has
`a ∑ m^{-(d+4)} ‖((Q - W Qm) w)‖² ≤ β ∑ ℓ⁻² ‖w‖²`, the part `E` has
`|Re ⟨w, E w⟩| ≤ e ∑ ℓ⁻² ‖w‖²` on the `1`-form coordinates, and `β + e ≤ (4 K₀)⁻¹`, then
`∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩` for every `v`, `T` the operator of the `1`-forms
(`multiscaleOneFormOperator`) and `E` compressed to `BondOn univ κ`: with `S`, `M`, `T`, `D` and
`P` the five quantities, `S ≤ K₀ M ≤ 2 K₀ (T + D) ≤ 2 K₀ (Re ⟨v, (T(Q) + E) v⟩ + e S + β S)`
(`half_mul_re_star_dotProduct_multiscaleOneFormOperator_le`), and `4 K₀ (β + e) ≤ 1`. -/
theorem sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {K₀ β e : ℝ} (hK₀ : 0 < K₀) (hβe : β + e ≤ (4 * K₀)⁻¹)
    (hmodel : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₀ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Qm a *ᵥ v)))
    (hdef : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((Q - W * Qm) *ᵥ w) q‖ ^ 2 ≤
        β * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      |RCLike.re (star w ⬝ᵥ (E *ᵥ w))| ≤ e * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2)
    (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun p ↦ v ⟨p, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hv : v = fun i ↦ w i.1 := by
    rw [hw]
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hS : ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 =
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    rw [hv]
    exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
  have hEv : RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) =
      RCLike.re (star w ⬝ᵥ (E *ᵥ w)) := by
    rw [hv, star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ]
  have hsplit : RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)) +
        RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, map_add]
  have h1 := hmodel v
  have h2 := half_mul_re_star_dotProduct_multiscaleOneFormOperator_le U Q' Q Qm ha W hWω w
  rw [← hv] at h2
  have h3 := hdef w
  have h4 := (abs_le.1 (hE w)).1
  rw [← hEv] at h4
  have hS0 : 0 ≤ ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
    sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have h5 : 4 * K₀ * (β + e) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hβe (by positivity : (0 : ℝ) ≤ 4 * K₀)
    rwa [mul_inv_cancel₀ (by positivity : (4 * K₀ : ℝ) ≠ 0)] at h
  rw [hS] at h1 ⊢
  rw [hsplit]
  have p1 := mul_le_mul_of_nonneg_left h2 hK₀.le
  have p2 := mul_le_mul_of_nonneg_left h3 hK₀.le
  have p3 := mul_le_mul_of_nonneg_right h5 hS0
  have p4 := mul_le_mul_of_nonneg_left h4 hK₀.le
  linarith

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.half_mul_re_star_dotProduct_multiscaleOneFormOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_mul_re_star_dotProduct_multiscaleOneFormOperator_le

/-- info:
'LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator

/-- info:
'LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_self

/-- info:
'LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add
