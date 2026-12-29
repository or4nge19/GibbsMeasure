/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColourFree
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.FiniteSum

/-!
# Pointwise output endpoints of the flat `1`-form Green operator (rs17 §27.2)

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, the Green operator
`G = T⁻¹` of the flat `1`-form operator `T = Δ₁ - P + M` (rs17 (25.10)) satisfies the exact
resolvent identity rs17 (27.8) with the componentwise scalar Green operator `G_s` of the cell
mass `M_s`: `u = G f = G_s (f + V' u)`, `V' = P - M + M_s`.

* `componentwise_inv_mul_laplacian_add_cellMass`: `Δ₁ + M_s` is the scalar multiscale operator at
  coupling `1` on each component (`half_curl_add_diff_one`, `multiscaleOperator_one_apply`), and
  the componentwise `B_flat⁻¹` is its inverse.
* `inv_multiscaleOneFormOperator_mulVec_eq` (**rs17 (27.8)**): the identity
  `u = G_s (f + V' u)` on the bonds of the torus, for every averaging `Q'` of the cells and every
  coupling `a`. No smallness of `V'` is assumed.
* `sqrt_sum_norm_sq_cell_mulVec_le` (reduction of rs17 (27.6) to the first estimate of (25.17)):
  for `f` on one cell, the coordinates of `G f` on the cell of `z` have norm at most
  `C e^{2 d t} e^{-t D(z, c)} ℓ(z) ‖S f‖` (`C = 2/γ`, so `A₀ = 2 e^{2 d t₀} / γ`); the corner
  conversion is `sub_le_infLayerDist_cellSites`.
* `norm_euclideanField_mulVec_inv_cell_le` (reduction of rs17 (27.7) to (27.5) and the first
  estimate of (25.17)): `‖V (G f)(x, ν)‖ ≤ √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2} e^{-μ D(y, c)/4} M`
  for `f` on one cell with colour vectors of norm `≤ M` (`‖S f‖ ≤ ℓ(c) √(d ℓ(c)^d) M`,
  `sqrt_sum_scale_sq_mul_norm_sq_le`; the chain `sum_exp_neg_mul_exp_neg_le`).
* `norm_euclideanField_componentwise_mulVec_add_le` (reduction of rs17 (27.9) to (27.1), (27.7)
  and (27.8)): `u = G_s (f + W)` with `‖W(z)‖ ≤ F₁ e^{-r D(r(z), c)} M` has value
  `≤ c_p F₀ κ_{r/2} ℓ(x)² e^{-(r/2) D(y, c)} M` and first difference
  `≤ c_p F₀ κ_{r/2} ℓ(x) e^{-(r/2) D(y, c)} M`, `F₀ = 1 + F₁` (`norm_sum_smul_le_of_cells`: (27.1)
  summed over the cells; `euclideanField_componentwise_mulVec`).
* `laplacian_mulVec_inv_multiscaleOneFormOperator_eq`: `Δ₁ u = f + (P - M) u` (rs17 (27.10)).
* `exists_norm_sum_inv_flatMultiscaleOperator_smul_le` (**rs17 (27.1)**, every `L ≥ 2`): the
  first two bounds of CMP 99 (3.42) at `U = 1` for vector-valued sources, the case `U = 1` of
  CMP 99 Corollaries 3.5–3.6 (`exists_norm_inv_multiscaleOperator_cellKernel_le_of_global`;
  scalar form `exists_abs_inv_flatMultiscaleOperator_mulVec_le`).
* `exists_norm_euclideanField_scale_nonlocal_mulVec_le` (**rs17 (27.5)**, every `L ≥ 2`,
  uniformly in the volume, the depth, the domains and the colour type): the one-colour instance of
  `norm_euclideanField_scale_nonlocal_mulVec_le`, transferred to every colour type by the Kronecker
  structure `S V' S = X ⊗ₖ 1` at `U = 1` (`exists_norm_toLp_mulVec_le_of_kronecker`).
* `exists_norm_euclideanField_inv_multiscaleOneFormOperator_le` (**rs17 (27.9), (27.10)**, every
  `L ≥ 2`): uniformly, `‖(G f)(x)‖ ≤ C_G ℓ(x)² e^{-δ_G D(y, c)} M`,
  `‖∇_μ (G f)(x)‖ ≤ C_G ℓ(x) e^{-δ_G D(y, c)} M` and `‖(Δ₁ G f)(x)‖ ≤ F₀ e^{-δ_G D(y, c)} M`,
  `δ_G = μ/8`, `C_G = c_p F₀ κ_{μ/8}`, with constants independent of the colour type (the
  one-colour instance, transferred by the Kronecker structure of `MultiscaleColourFree`).

## References

* rs17 `solution-r7.md`, §27.1, (27.5); §27.2, (27.6)–(27.10).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The exact resolvent identity (27.8) -/

section Resolvent

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- **`Δ₁ + M_s` is the scalar multiscale operator on each component** (rs17 (27.8), the operator
`Δ₁ + M_s` of the identity): at `U = 1`, the componentwise inverse of the flat multiscale operator
at coupling `1` is a left inverse of `½ C* C + D D* + M_s`, `M_s` the componentwise scalar cell
mass at coupling `1`. -/
theorem componentwise_inv_mul_laplacian_add_cellMass [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) :
    (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 ∧ b.2 = b'.2 then
        (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 b'.1.1 : ℝ) : ℂ) else 0) *
      (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ +
        of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
            layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
            (b.1.1, b.2) (b'.1.1, b'.2) else 0) = 1 := by
  have hinv := nonsing_inv_mul _ (isUnit_det_flatMultiscaleOperator hgeom one_pos)
  have hA : ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ +
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
            layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
            (b.1.1, b.2) (b'.1.1, b'.2) else 0) =
      of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 ∧ b.2 = b'.2 then
        ((flatMultiscaleOperator L k Ω 1 b.1.1 b'.1.1 : ℝ) : ℂ) else 0 := by
    rw [half_curl_add_diff_one]
    ext b b'
    have h := multiscaleOperator_one_apply (κ := κ) o L k Ω 1 (b.1.1, b.2) (b'.1.1, b'.2)
    simp only [Matrix.add_apply, of_apply]
    by_cases hν : b.1.2 = b'.1.2
    · simp only [hν, ↓reduceIte, true_and]
      exact h
    · simp [hν]
  rw [hA]
  ext b b'
  rw [Matrix.mul_apply]
  simp only [of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have key : ∀ x : (ι → ZMod n) × ι, ∑ y : κ, (if b.1.2 = x.2 ∧ b.2 = y then
      (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 x.1 : ℝ) : ℂ) else 0) *
      (if x.2 = b'.1.2 ∧ y = b'.2 then ((flatMultiscaleOperator L k Ω 1 x.1 b'.1.1 : ℝ) : ℂ)
        else 0) =
      if b.1.2 = x.2 ∧ x.2 = b'.1.2 ∧ b.2 = b'.2 then
        (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 x.1 *
          flatMultiscaleOperator L k Ω 1 x.1 b'.1.1 : ℝ) : ℂ) else 0 := fun x ↦ by
    rw [sum_eq_single b.2 (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
    by_cases h1 : b.1.2 = x.2 <;> by_cases h2 : x.2 = b'.1.2 <;> by_cases h3 : b.2 = b'.2 <;>
      simp [h1, h2, h3]
  rw [sum_congr rfl fun x _ ↦ key x, Fintype.sum_prod_type]
  by_cases h : b.1.2 = b'.1.2 ∧ b.2 = b'.2
  · have hs : ∀ x : ι → ZMod n, ∑ y : ι, (if b.1.2 = (x, y).2 ∧ (x, y).2 = b'.1.2 ∧ b.2 = b'.2
        then (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 (x, y).1 *
          flatMultiscaleOperator L k Ω 1 (x, y).1 b'.1.1 : ℝ) : ℂ) else 0) =
        (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 x *
          flatMultiscaleOperator L k Ω 1 x b'.1.1 : ℝ) : ℂ) := fun x ↦ by
      rw [sum_eq_single b.1.2 (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
      simp [h.1, h.2]
    rw [sum_congr rfl fun x _ ↦ hs x, ← Complex.ofReal_sum]
    have h1 := congrFun (congrFun hinv b.1.1) b'.1.1
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [h1]
    by_cases hx : b.1.1 = b'.1.1
    · have : b = b' := Prod.ext (Prod.ext hx h.1) h.2
      simp [this]
    · have : b ≠ b' := fun hb ↦ hx (by rw [hb])
      simp [hx, this]
  · have : b ≠ b' := fun hb ↦ h ⟨by rw [hb], by rw [hb]⟩
    simp only [this, ↓reduceIte]
    refine sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ ?_
    have : ¬ (b.1.2 = y ∧ y = b'.1.2 ∧ b.2 = b'.2) := fun hh ↦ h ⟨hh.1.trans hh.2.1, hh.2.2⟩
    simp [this]

/-- **The identity `Δ₁ u = f + (P - M) u` of rs17 (27.10)**: at `U = 1` on the torus, for every
averaging `Q'` of the cells and coupling `a` with `T` invertible,
`T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a`, the field `u = T⁻¹ f` read on the bonds
satisfies `Δ₁ u = f + (P - M) u`, `Δ₁ = ½ C* C + D D*` the flat `1`-form Laplacian,
`P = d₀ (I - R) d₀*` with the Landau projection `R` of `Q'` and `M` the line mass: `T` is the
compression of `½ C* C + d₀ R d₀* + M` to the bonds (`T = Δ₁ - P + M`, rs17 (25.10)). -/
theorem laplacian_mulVec_inv_multiscaleOneFormOperator_eq [Nonempty ι] (o : List ι)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {a : ℝ} (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q'
      (levelLineSumMatrix univ o L k Ω 1) a).det) (f : BondOn univ κ → ℂ) :
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
      (fun b : ((ι → ZMod n) × ι) × κ ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) =
      (fun b : ((ι → ZMod n) × ι) × κ ↦ f ⟨b, Or.inl (mem_univ _)⟩) +
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ -
          (levelLineSumMatrix univ o L k Ω 1)ᴴ *
            diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ
          fun b : ((ι → ZMod n) × ι) × κ ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ := by
  set T := multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a
    with hTdef
  set u := T⁻¹ *ᵥ f
  set ut : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩ with hut
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  set X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
      (ι → ZMod n) × κ)
  set R := multiscaleLandauProjection univ L k Ω 1 Q' a
  set M := (levelLineSumMatrix univ o L k Ω 1)ᴴ *
    diagonal (fun r : LevelBond univ L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
  set C := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
    (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
    covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)
  have hTu : T *ᵥ u = f := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
  -- `T` is the compression of `C + X R X* + M` to the bonds of the torus
  have hbig : (C + X * R * Xᴴ + M) *ᵥ ut = ft := by
    funext b
    rw [hft]
    change _ = f ⟨b, Or.inl (mem_univ _)⟩
    rw [← congrFun hTu ⟨b, Or.inl (mem_univ _)⟩]
    simp only [mulVec, dotProduct, hut]
    rw [hTdef, multiscaleOneFormOperator_univ_one_eq]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _
      fun _ ↦ rfl)
  -- `C + X R X* + M + (P - M) = Δ₁`
  have hXX : X * R * Xᴴ + X * (1 - R) * Xᴴ =
      torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    exact submatrix_val_univ_mul_conjTranspose _
  have hsum : C + X * R * Xᴴ + M + (X * (1 - R) * Xᴴ - M) =
      C + torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ := by
    rw [← hXX]
    abel
  rw [← hsum, add_mulVec, hbig]

/-- **rs17 (27.8): the exact resolvent identity** `u = G f = G_s (f + V' u)`: at `U = 1` on the
torus, for every averaging `Q'` of the cells and coupling `a` with `T` invertible,
`T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a`, the field `u = T⁻¹ f` read on the bonds
satisfies `u = G_s (f + V' u)`, `G_s` the componentwise inverse of the flat multiscale operator at
coupling `1` and `V' = P - M + M_s` (`P = d₀ (I - R) d₀*` with the Landau projection `R` of `Q'`,
`M` the line mass, `M_s` the componentwise scalar cell mass at coupling `1`): apply `Δ₁ + M_s` to
`u` and use `Δ₁ u = f + (P - M) u` (`laplacian_mulVec_inv_multiscaleOneFormOperator_eq`,
`componentwise_inv_mul_laplacian_add_cellMass`). -/
theorem inv_multiscaleOneFormOperator_mulVec_eq [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {a : ℝ} (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q'
      (levelLineSumMatrix univ o L k Ω 1) a).det) (f : BondOn univ κ → ℂ) :
    (fun b : ((ι → ZMod n) × ι) × κ ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) =
      (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 ∧ b.2 = b'.2 then
        (((flatMultiscaleOperator L k Ω 1)⁻¹ b.1.1 b'.1.1 : ℝ) : ℂ) else 0) *ᵥ
      ((fun b : ((ι → ZMod n) × ι) × κ ↦ f ⟨b, Or.inl (mem_univ _)⟩) +
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ -
          (levelLineSumMatrix univ o L k Ω 1)ᴴ *
            diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1 +
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
                unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
              diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
              layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
              (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
          fun b : ((ι → ZMod n) × ι) × κ ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) := by
  have hΔ := laplacian_mulVec_inv_multiscaleOneFormOperator_eq o hT f
  have hinv := componentwise_inv_mul_laplacian_add_cellMass (κ := κ) o hgeom (L := L) (k := k)
    (Ω := Ω)
  set ut : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
    (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩
  conv_lhs => rw [← one_mulVec ut, ← hinv, ← mulVec_mulVec, add_mulVec, hΔ]
  rw [add_assoc, ← add_mulVec]

end Resolvent

/-! ### The cell form of the first estimate of (25.17) (rs17 (27.6)) -/

section Cell

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype κ] [DecidableEq κ] in
/-- **The distance from a cell, from the distance between corners**: a site `x` of the cell of
`z` is at layer distance at least `D(z, c) - 2 d` from the cell of the corner `c`. -/
theorem sub_le_infLayerDist_cellSites (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c - 2 * Fintype.card ι ≤
      infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x := by
  have h := exp_neg_mul_infLayerDist_cellSites_le hgeom hc zero_le_one x
  rw [one_mul, one_mul, mul_one, ← Real.exp_add, Real.exp_le_exp] at h
  linarith

omit [DecidableEq κ] in
/-- **Reduction of rs17 (27.6) to the first estimate of (25.17)**: if `G` obeys the first estimate
of (25.17) at rate `t ≥ 0` with constant `C`, then for `f` supported on the bonds based in the cell
of a corner `c`, the coordinates of `G f` on the bonds based in the cell of a corner `z` have
`ℓ²` norm at most `C e^{2 d t} e^{-t D(z, c)} ℓ(z) ‖S f‖`, `S` the scale of the base site. -/
theorem sqrt_sum_norm_sq_cell_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ} {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) (z : ι → ZMod n) :
    √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        layerCorner L k Ω i.1.1.1 = z), ‖(G *ᵥ f) i‖ ^ 2) ≤
      C * Real.exp (2 * Fintype.card ι * t) * Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c)) *
        layerScale L k Ω z * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  set N := √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    layerCorner L k Ω i.1.1.1 = z), ‖(G *ᵥ f) i‖ ^ 2) with hN
  set Sf := √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)
  set g : BondOn univ κ → ℂ := fun i ↦ if layerCorner L k Ω i.1.1.1 = z then (G *ᵥ f) i else 0
    with hg
  set D₀ := t * (layerDist 𝕋 (L : ℝ) k Ω z c - 2 * Fintype.card ι)
  have hℓz := layerScale_pos (n := n) (k := k) (Ω := Ω) hL z
  have h1 := hG (cellSites L k Ω c) (cellSites_nonempty hc) D₀ f g
    (fun i hi ↦ mem_filter.2 ⟨mem_univ _, hf i hi⟩) (fun i hi ↦ by
      have hiz : layerCorner L k Ω i.1.1.1 = z := by
        by_contra h
        exact hi (by simp [hg, h])
      have := sub_le_infLayerDist_cellSites hgeom hc i.1.1.1
      rw [hiz] at this
      exact mul_le_mul_of_nonneg_left this ht)
  -- the form of `g` against `G f` is `N²`
  have hgg : star g ⬝ᵥ (G *ᵥ f) = ((N ^ 2 : ℝ) : ℂ) := by
    rw [hN, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct, sum_filter]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : layerCorner L k Ω i.1.1.1 = z
    · simp only [hg, hi, ↓reduceIte, Pi.star_apply]
      rw [RCLike.star_def, RCLike.conj_mul]
      norm_cast
    · simp [hg, hi]
  have hgS : √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) = layerScale L k Ω z * N := by
    rw [hN, ← Real.sqrt_sq hℓz.le, ← Real.sqrt_mul (sq_nonneg _), mul_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : layerCorner L k Ω i.1.1.1 = z
    · simp only [hg, hi, ↓reduceIte]
      rw [← hi, layerScale_layerCorner hgeom]
    · simp [hg, hi]
  rw [hgg, hgS, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hE : Real.exp (-D₀) = Real.exp (2 * Fintype.card ι * t) *
      Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rcases hN0.lt_or_eq with hpos | h0
  · have h2 : N * N ≤ (C * Real.exp (-D₀) * layerScale L k Ω z * Sf) * N := by
      nlinarith [h1]
    have h3 := le_of_mul_le_mul_right h2 hpos
    rw [hE] at h3
    calc N ≤ C * (Real.exp (2 * Fintype.card ι * t) *
          Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω z c))) * layerScale L k Ω z * Sf := h3
      _ = _ := by ring
  · rw [← h0]
    positivity

end Cell

/-! ### The forcing term of (27.8) (rs17 (27.7)) -/

section Forcing

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **A chain of two exponentials** (the sums of rs17 (27.7) and (27.9)): for a nonnegative `D`
with the triangle inequality, rates `a₁, a₂ ≥ r ≥ 0` and `∑_{z ∈ T} e^{-(r/2) D(y, z)} ≤ κ`,
`∑_{z ∈ T} e^{-a₁ D(y, z)} e^{-a₂ D(z, c)} ≤ κ e^{-(r/2) D(y, c)}`. -/
theorem sum_exp_neg_mul_exp_neg_le {X : Type*} {D : X → X → ℝ} (hD0 : ∀ x y, 0 ≤ D x y)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (T : Finset X) {r a₁ a₂ K : ℝ} (hr : 0 ≤ r)
    (h1 : r ≤ a₁) (h2 : r ≤ a₂) (y c : X)
    (hK : ∑ z ∈ T, Real.exp (-(r / 2 * D y z)) ≤ K) :
    ∑ z ∈ T, Real.exp (-(a₁ * D y z)) * Real.exp (-(a₂ * D z c)) ≤
      K * Real.exp (-(r / 2 * D y c)) := by
  have hhalf : r / 2 ≤ a₂ := by linarith only [hr, h2]
  refine (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hhalf (hD0 z c))))
    (Real.exp_pos _).le).trans ?_
  apply Finset.sum_exp_neg_mul_exp_neg_le_sub T htri (div_nonneg hr zero_le_two) y c
  refine (sum_le_sum fun z _ ↦ Real.exp_le_exp.2 ?_).trans hK
  have hgap : r / 2 ≤ a₁ - r / 2 := by linarith only [h1]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hgap (hD0 y z))

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The source power of (27.7)**: if `ℓ_c ≤ K ℓ_x`, then
`ℓ_c^{(d+2)/2} ≤ K^{(d+2)/2} ℓ_x^{(d+2)/2}`, written `ℓ √(ℓ^d)`. -/
theorem mul_sqrt_pow_le_of_le {ℓx ℓc K : ℝ} (hx : 0 ≤ ℓx) (hc : 0 ≤ ℓc) (hK : 0 ≤ K)
    (h : ℓc ≤ K * ℓx) (d : ℕ) :
    ℓc * √(ℓc ^ d) ≤ √(K ^ (d + 2)) * (ℓx * √(ℓx ^ d)) := by
  have he : ∀ a : ℝ, 0 ≤ a → a * √(a ^ d) = √(a ^ (d + 2)) := fun a ha ↦ by
    rw [pow_add, Real.sqrt_mul (pow_nonneg ha d), Real.sqrt_sq ha, mul_comm]
  rw [he ℓc hc, he ℓx hx, ← Real.sqrt_mul (pow_nonneg hK _), ← mul_pow]
  exact Real.sqrt_le_sqrt (pow_le_pow_left₀ hc h _)

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- `(L e^t)^{m/2} = L^{m/2} e^{(m/2) t}`. -/
theorem sqrt_mul_exp_pow {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (m : ℕ) :
    √((L * Real.exp t) ^ m) = √(L ^ m) * Real.exp ((m : ℝ) / 2 * t) := by
  rw [mul_pow, Real.sqrt_mul (pow_nonneg hL _), ← Real.exp_nat_mul, ← Real.exp_half]
  congr 2
  ring

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **The weighted norm of a source on one cell** (rs17 §27.2, `‖f‖₂ ≤ √d ℓ(c)^{d/2} M_f`): if `f`
is supported on the bonds based in the cell of a corner `c` and its colour vectors have norm at
most `M`, then `‖S f‖ ≤ ℓ(c) √(d ℓ(c)^d) M`, `S` the scale of the base site. -/
theorem sqrt_sum_scale_sq_mul_norm_sq_le [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) :
    √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2) ≤
      layerScale L k Ω c * √(Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι) * M := by
  have hL : 0 < L := hgeom.one_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hℓc := layerScale_pos (n := n) (k := k) (Ω := Ω) hL c
  set ft : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩ with hft
  have hft0 : ∀ x ν, layerCorner L k Ω x ≠ c → euclideanField ft (x, ν) = 0 := fun x ν hx ↦ by
    ext j
    by_contra h
    exact hx (hf _ h)
  have h1 : ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 =
      layerScale L k Ω c ^ 2 * ∑ b, ‖ft b‖ ^ 2 := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun i ↦ ?_
    by_cases hi : f i = 0
    · simp [hft, hi]
    · rw [← layerScale_layerCorner hgeom, hf i hi]
      rfl
  have h2 : ∑ b, ‖ft b‖ ^ 2 ≤ Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι * M ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_link_sq]
    calc ∑ μ, ∑ x, ‖euclideanField ft (x, μ)‖ ^ 2
        ≤ ∑ _μ : ι, ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M ^ 2 := by
          refine sum_le_sum fun μ _ ↦ ?_
          rw [sum_filter]
          refine sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
          · rw [hft0 x μ hx, norm_zero, zero_pow two_ne_zero]
      _ = _ := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
          card_filter_layerCorner_eq hL hgeom.pow_dvd hgeom.nested hgeom.block hc]
        ring
  rw [h1]
  calc √(layerScale L k Ω c ^ 2 * ∑ b, ‖ft b‖ ^ 2)
      ≤ √(layerScale L k Ω c ^ 2 * (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι *
          M ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = _ := by
      rw [show layerScale L k Ω c ^ 2 * (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι *
          M ^ 2) = (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι) *
            (layerScale L k Ω c * M) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      ring

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Reduction of rs17 (27.7) to (27.5) and the first estimate of (25.17)**: if `G` obeys the
first estimate of (25.17) at rate `t` with constant `C` and `V` obeys the row-to-cell bound (27.5)
with constant `v` at rate `μ ≤ t`, then for `f` supported on the bonds based in the cell of a
corner `c` with colour vectors of norm at most `M`, `(d/2 + 1) θ ≤ μ/4` (`θ = log L / (ϱ - 1)`)
and the counting condition at `μ/2`, the colour vector of `V (G f)` at a bond `(x, ν)` has norm
at most `√d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2} e^{-μ D(y, c)/4} M` (`F₀ - 1` of (27.6) when
`C = 2/γ`). -/
theorem norm_euclideanField_mulVec_inv_cell_le [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ} {t C : ℝ}
    (hC : 0 ≤ C)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {v μ : ℝ} (hv : 0 ≤ v)
    (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          V * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (V *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have ht : 0 ≤ t := hμ.le.trans hμt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  set θ := Real.log L / (ϱ - 1) with hθdef
  set ut : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩ with hut
  set w : ((ι → ZMod n) × ι) × κ → ℂ :=
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℂ))⁻¹) *ᵥ ut with hw
  set Sf := √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2) with hSf
  set A := C * Real.exp (2 * Fintype.card ι * t) with hA
  have hA0 : 0 ≤ A := by positivity
  have hSw : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *ᵥ w =
      ut := by
    rw [hw, mulVec_mulVec, diagonal_mul_diagonal]
    convert one_mulVec ut
    rw [← diagonal_one]
    congr 1
    funext b
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hℓ b.1.1).ne')
  have hrow := hV w x ν
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hSw,
    euclideanField_diagonal_mulVec (fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (hℓ x).le] at hrow
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  -- the cells of `w = S⁻¹ G f`
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  have hNwle : ∀ z, Nw z ≤ A * Real.exp (-(t * D z c)) * Sf := fun z ↦ by
    have hcell := sqrt_sum_norm_sq_cell_mulVec_le hgeom ht hC hG hc hf z
    have heq : ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2 = (layerScale L k Ω z)⁻¹ ^ 2 *
          ∑ i ∈ univ.filter (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            layerCorner L k Ω i.1.1.1 = z), ‖(G *ᵥ f) i‖ ^ 2 := by
      rw [mul_sum, sum_filter, sum_filter]
      refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun i ↦ ?_).symm
      change _ = if layerCorner L k Ω i.1.1.1 = z then ‖w i.1‖ ^ 2 else 0
      split_ifs with h
      · rw [hw, mulVec_diagonal, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hℓ _).le, ← layerScale_layerCorner hgeom i.1.1.1, h, mul_pow]
      · rfl
    rw [hNw]
    dsimp only
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 (hℓ z).le)]
    calc (layerScale L k Ω z)⁻¹ * √(∑ i ∈ univ.filter (fun i : BondOn (univ : Finset
          (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1 = z), ‖(G *ᵥ f) i‖ ^ 2)
        ≤ (layerScale L k Ω z)⁻¹ * (A * Real.exp (-(t * D z c)) * layerScale L k Ω z * Sf) :=
          mul_le_mul_of_nonneg_left hcell (inv_nonneg.2 (hℓ z).le)
      _ = _ := by
        have := (hℓ z).ne'
        field_simp
  have hNw0 : ∀ z, z ∉ T → Nw z = 0 := fun z hz ↦ by
    have : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z := fun b h ↦
      hz (mem_filter.2 ⟨mem_univ _, h ▸ layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩)
    simp only [hNw, filter_false_of_mem fun b _ ↦ this b, sum_empty, Real.sqrt_zero]
  -- the sum over the cells
  have hκ : ∑ z ∈ T, Real.exp (-(μ / 2 * D y z)) ≤ layerSumConst (Fintype.card ι) L (μ / 2) :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hμ) le_rfl
      (by rw [show μ / 2 / 2 = μ / 4 by ring]; exact hcond) y
  have hsum : ∑ z, Real.exp (-(μ * D y z)) * Nw z ≤
      A * Sf * (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c))) := by
    have hSf0 : 0 ≤ Sf := Real.sqrt_nonneg _
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z) fun z _ h ↦ by
      by_contra hz
      exact h (by rw [hNw0 z (by simpa [hT] using hz), mul_zero])]
    calc ∑ z ∈ T, Real.exp (-(μ * D y z)) * Nw z
        ≤ ∑ z ∈ T, A * Sf * (Real.exp (-(μ * D y z)) * Real.exp (-(t * D z c))) :=
          sum_le_sum fun z _ ↦ by
            nlinarith [mul_le_mul_of_nonneg_left (hNwle z) (Real.exp_pos (-(μ * D y z))).le]
      _ = A * Sf * ∑ z ∈ T, Real.exp (-(μ * D y z)) * Real.exp (-(t * D z c)) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_exp_neg_mul_exp_neg_le hD0 hDt T hμ.le le_rfl hμt y c hκ) (by positivity)
  -- the ratio of the scales
  have hratio : layerScale L k Ω c * √(layerScale L k Ω c ^ Fintype.card ι) ≤
      √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (((Fintype.card ι : ℝ) / 2 + 1) * θ * D y c) *
        (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) := by
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y c
    rw [layerScale_layerCorner hgeom x] at h
    have h' : layerScale L k Ω c ≤ (L * Real.exp (θ * D y c)) * layerScale L k Ω x := by
      calc _ ≤ _ := h
        _ = _ := by ring
    have h2 := mul_sqrt_pow_le_of_le (hℓ x).le (hℓ c).le (by positivity) h' (Fintype.card ι)
    rw [sqrt_mul_exp_pow hL0'] at h2
    refine h2.trans (le_of_eq ?_)
    push_cast
    ring_nf
  -- assembly
  have hSfle := sqrt_sum_scale_sq_mul_norm_sq_le hgeom hc hf hM
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hSfle
  have hκ0 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hQ : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos (hℓ x) _)
  have hexp : Real.exp (((Fintype.card ι : ℝ) / 2 + 1) * θ * D y c) *
      Real.exp (-(μ / 2 * D y c)) ≤ Real.exp (-(μ / 4 * D y c)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hθ (hD0 y c), hD0 y c]
  have hrow' : layerScale L k Ω x * ‖euclideanField (V *ᵥ ut) (x, ν)‖ ≤
      v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * D y z)) * Nw z := hrow
  have hmain : layerScale L k Ω x * ‖euclideanField (V *ᵥ ut) (x, ν)‖ ≤
      layerScale L k Ω x * (√(Fintype.card ι) * A * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (-(μ / 4 * D y c)) * M) := by
    calc layerScale L k Ω x * ‖euclideanField (V *ᵥ ut) (x, ν)‖
        ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * (A * Sf *
          (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c)))) :=
          hrow'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * (A * (√(Fintype.card ι) * M *
          (layerScale L k Ω c * √(layerScale L k Ω c ^ Fintype.card ι))) *
          (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c)))) := by
          gcongr
          exact hSfle.trans (le_of_eq (by ring))
      _ ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * (A * (√(Fintype.card ι) * M *
          (√((L : ℝ) ^ (Fintype.card ι + 2)) *
            Real.exp (((Fintype.card ι : ℝ) / 2 + 1) * θ * D y c) *
            (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)))) *
          (layerSumConst (Fintype.card ι) L (μ / 2) * Real.exp (-(μ / 2 * D y c)))) := by
          gcongr
      _ = layerScale L k Ω x * (√(Fintype.card ι) * A * v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
          (Real.exp (((Fintype.card ι : ℝ) / 2 + 1) * θ * D y c) *
            Real.exp (-(μ / 2 * D y c))) * M) := by
          field_simp
      _ ≤ _ := by
          gcongr
          exact (hℓ x).le
  exact le_of_mul_le_mul_left hmain (hℓ x)

end Forcing

/-! ### The output endpoints (rs17 (27.9)) -/

section Output

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] [Fintype κ] in
/-- **(27.1) summed over the cells** (rs17 §27.2, the step from (27.8) to (27.9)): if a real kernel
`K` maps every source on the cell of a corner `c'` with values of norm at most `M` to a value of
norm at most `c_p ω(x) e^{-δ D(y, c')} M` at `x` (`y` the corner of `x`), then a source with
`‖F(z)‖ ≤ e^{-r D(r(z), c)} M` (`r(z)` the corner of `z`, `0 < r ≤ δ`) is mapped to a value of norm
at most `c_p κ_{r/2} ω(x) e^{-(r/2) D(y, c)} M`, under the counting condition at `r/2`. -/
theorem norm_sum_smul_le_of_cells (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : (ι → ZMod n) → (ι → ZMod n) → ℝ}
    {ω : (ι → ZMod n) → ℝ} (hω : ∀ x, 0 ≤ ω x) {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → E) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) → ∀ x,
      ‖∑ z, K x z • g z‖ ≤
        c_p * ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 4 * (ϱ - 1)) (c : ι → ZMod n)
    {F : (ι → ZMod n) → E} {M : ℝ}
    (hF : ∀ z, ‖F z‖ ≤ Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M)
    (x : ι → ZMod n) :
    ‖∑ z, K x z • F z‖ ≤ c_p * layerSumConst (Fintype.card ι) L (r / 2) * ω x *
      Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hM0 : 0 ≤ M := by
    have h := (norm_nonneg _).trans (hF 0)
    exact nonneg_of_mul_nonneg_right (by linarith) (Real.exp_pos _)
  -- the decomposition of `F` by the cells
  set g : (ι → ZMod n) → (ι → ZMod n) → E := fun c' z ↦
    if layerCorner L k Ω z = c' then F z else 0 with hg
  have hdec : ∑ z, K x z • F z = ∑ c' ∈ T, ∑ z, K x z • g c' z := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← smul_sum, hg]
    dsimp only
    have hz : layerCorner L k Ω z ∈ T :=
      mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hL0 hgeom.nested hgeom.block z⟩
    rw [sum_ite_eq]
    simp only [hz, ↓reduceIte]
  have hcell : ∀ c' ∈ T, ‖∑ z, K x z • g c' z‖ ≤
      c_p * ω x * Real.exp (-(δ * D y c')) * (Real.exp (-(r * D c' c)) * M) := fun c' hc' ↦ by
    refine hK c' (mem_filter.1 hc').2 (g c') _ (fun z hz ↦ ?_) (fun z ↦ ?_) x
    · by_contra h
      exact hz (by simp [hg, h])
    · by_cases h : layerCorner L k Ω z = c'
      · simpa [hg, h] using hF z
      · simp only [hg, h, ↓reduceIte, norm_zero]
        positivity
  have hκ : ∑ z ∈ T, Real.exp (-(r / 2 * D y z)) ≤ layerSumConst (Fintype.card ι) L (r / 2) :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hr) le_rfl
      (by rw [show r / 2 / 2 = r / 4 by ring]; exact hcond) y
  rw [hdec]
  calc ‖∑ c' ∈ T, ∑ z, K x z • g c' z‖
      ≤ ∑ c' ∈ T, c_p * ω x * Real.exp (-(δ * D y c')) * (Real.exp (-(r * D c' c)) * M) :=
        (norm_sum_le _ _).trans (sum_le_sum hcell)
    _ = c_p * ω x * M * ∑ c' ∈ T, Real.exp (-(δ * D y c')) * Real.exp (-(r * D c' c)) := by
        rw [mul_sum]
        exact sum_congr rfl fun c' _ ↦ by ring
    _ ≤ c_p * ω x * M * (layerSumConst (Fintype.card ι) L (r / 2) *
          Real.exp (-(r / 2 * D y c))) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_mul_exp_neg_le hD0 hDt T hr.le hrδ le_rfl y c hκ)
          (by have := hω x; positivity)
    _ = _ := by ring

/-- **The colour vector of a componentwise real kernel** (`G_s` of rs17 (27.8)): the componentwise
action of a real kernel `K` on a `1`-form `F` has colour vector `∑_z K(x, z) F(z, ν)` at
`(x, ν)`. -/
theorem euclideanField_componentwise_mulVec (K : Matrix (ι → ZMod n) (ι → ZMod n) ℝ)
    (F : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 ∧ b.2 = b'.2 then
        ((K b.1.1 b'.1.1 : ℝ) : ℂ) else 0) *ᵥ F) (x, ν) =
      ∑ z, K x z • euclideanField F (z, ν) := by
  ext j
  simp only [euclideanField, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun z _ ↦ ?_
  simp [ite_and, Complex.real_smul]

omit [NeZero n] [DecidableEq κ] in
/-- **A source on one cell plus an exponentially small field** (the forcing of rs17 (27.8) and the
right side of (27.10)): if `f` is supported on the bonds based in the cell of `c` with colour
vectors of norm at most `M` and `‖W(z, ν)‖ ≤ F₁ e^{-r D(r(z), c)} M`, then
`‖(f + W)(z, ν)‖ ≤ e^{-r D(r(z), c)} (1 + F₁) M`. -/
theorem norm_euclideanField_add_le_of_cell [Nonempty ι] {r : ℝ} {c : ι → ZMod n}
    {f W : ((ι → ZMod n) × ι) × κ → ℂ} (hf : ∀ b, f b ≠ 0 → layerCorner L k Ω b.1.1 = c)
    {M F₁ : ℝ} (hM : ∀ p, ‖euclideanField f p‖ ≤ M)
    (hW : ∀ z ν, ‖euclideanField W (z, ν)‖ ≤
      F₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M)
    (z : ι → ZMod n) (ν : ι) :
    ‖euclideanField (f + W) (z, ν)‖ ≤
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * ((1 + F₁) * M) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  rw [euclideanField_add]
  refine (norm_add_le _ _).trans ?_
  by_cases hz : layerCorner L k Ω z = c
  · have h1 := hW z ν
    rw [hz, layerDist_self hL0', mul_zero, neg_zero, Real.exp_zero] at h1 ⊢
    linarith [hM (z, ν)]
  · have h0 : euclideanField f (z, ν) = 0 := by
      ext j
      by_contra h
      exact hz (hf _ h)
    rw [h0, norm_zero, zero_add]
    refine (hW z ν).trans ?_
    have := Real.exp_pos (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))
    nlinarith [mul_nonneg this.le hM0]

/-- **Reduction of rs17 (27.9) to (27.1), (27.7) and (27.8)**: if `u = G_s (f + W)`, `G_s` the
componentwise action of a real kernel `K` obeying (27.1) at `(c_p, δ)` (the value with weight `ℓ²`,
the first difference with weight `ℓ`), `f` supported on the bonds based in the cell of a corner `c`
with colour vectors of norm at most `M`, `‖W(z, ν)‖ ≤ F₁ e^{-r D(r(z), c)} M` ((27.7), `r = μ/4`)
and `0 < r ≤ δ`, then under the counting condition at `r/2`, for every bond `(x, ν)` and direction
`μ`, with `F₀ = 1 + F₁` and `y` the corner of `x`:
`‖u(x, ν)‖ ≤ c_p F₀ κ_{r/2} ℓ(x)² e^{-(r/2) D(y, c)} M` and
`‖u(x + e_μ, ν) - u(x, ν)‖ ≤ c_p F₀ κ_{r/2} ℓ(x) e^{-(r/2) D(y, c)} M`. -/
theorem norm_euclideanField_componentwise_mulVec_add_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {K : Matrix (ι → ZMod n) (ι → ZMod n) ℝ} {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → 𝔼) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) → ∀ x,
      ‖∑ z, K x z • g z‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖∑ z, (K (x + Pi.single μ 1) z - K x z) • g z‖ ≤ c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 4 * (ϱ - 1)) {c : ι → ZMod n}
    {f W : ((ι → ZMod n) × ι) × κ → ℂ} (hf : ∀ b, f b ≠ 0 → layerCorner L k Ω b.1.1 = c)
    {M F₁ : ℝ} (hM : ∀ p, ‖euclideanField f p‖ ≤ M)
    (hW : ∀ z ν, ‖euclideanField W (z, ν)‖ ≤
      F₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M)
    {u : ((ι → ZMod n) × ι) × κ → ℂ}
    (hu : u = (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 ∧ b.2 = b'.2 then
      ((K b.1.1 b'.1.1 : ℝ) : ℂ) else 0) *ᵥ (f + W)) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤ c_p * (1 + F₁) * layerSumConst (Fintype.card ι) L (r / 2) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M ∧
    ∀ μ : ι, ‖euclideanField u (x + Pi.single μ 1, ν) - euclideanField u (x, ν)‖ ≤
      c_p * (1 + F₁) * layerSumConst (Fintype.card ι) L (r / 2) * layerScale L k Ω x *
        Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hF := fun z ↦ norm_euclideanField_add_le_of_cell (k := k) (Ω := Ω) hf hM hW z ν
  subst hu
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [euclideanField_componentwise_mulVec]
    refine (norm_sum_smul_le_of_cells hgeom hϱ hsep (ω := fun x ↦ layerScale L k Ω x ^ 2)
      (fun _ ↦ sq_nonneg _) hcp (fun c' hc' g M hg hgM x ↦ (hK c' hc' g M hg hgM x).1) hr hrδ
      hcond c hF x).trans (le_of_eq ?_)
    ring
  · rw [euclideanField_componentwise_mulVec, euclideanField_componentwise_mulVec,
      ← sum_sub_distrib]
    simp_rw [← sub_smul]
    refine (norm_sum_smul_le_of_cells hgeom hϱ hsep (K := fun x z ↦ K (x + Pi.single μ 1) z -
      K x z) (ω := fun x ↦ layerScale L k Ω x)
      (fun _ ↦ (layerScale_pos hgeom.one_le _).le) hcp
      (fun c' hc' g M hg hgM x ↦ (hK c' hc' g M hg hgM x).2 μ) hr hrδ hcond c hF x).trans
      (le_of_eq ?_)
    ring

end Output

/-! ### The output endpoints at one geometry (rs17 (27.9), (27.10)) -/

section Geometry

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Reduction of rs17 (27.9) and (27.10) to (27.1), the block bounds of (25.1) and the first
estimate of (25.17)**, at one geometry: if the componentwise scalar Green operator `G_s` at
coupling `1` obeys (27.1) at `(c_p, δ)` with values in the colour space, `J` and `B` obey the
block bounds of (25.1) (`hJ`, `hB`, as in `norm_euclideanField_scale_nonlocal_mulVec_le`), the
Landau projection of `Q'` at the coupling `a ≥ 0` is that of the cell sums at coupling `1`, `T` is
invertible and `T⁻¹` obeys the first estimate of (25.17) at rate `t ≥ μ` with constant `C`, then
for `v ≥ v_∞` (27.5), `(d/2 + 1) θ ≤ μ/4` and the counting condition at `μ/8`, a source `f` on the
cell of a corner `c` with colour vectors of norm at most `M` has
`‖(G f)(x)‖ ≤ c_p F₀ κ_{μ/8} ℓ(x)² e^{-μ D(y, c)/8} M`, the same with `ℓ(x)` for the first
differences, and `‖(Δ₁ G f)(x)‖ ≤ F₀ e^{-μ D(y, c)/8} M`, `F₀ = 1 + √d C e^{2 d t} v κ_{μ/2}
L^{(d+2)/2}`. -/
theorem norm_euclideanField_inv_multiscaleOneFormOperator_le_of_bounds [Nonempty ι] [Nonempty κ]
    (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {c_p δ c_K lamK b_g r_B μ t C v : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hC : 0 ≤ C) (hμ : 0 < μ) (hδ : 8 * μ ≤ δ) (hμt : μ ≤ t)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hθμ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1))
    (hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → 𝔼) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) → ∀ x,
      ‖∑ z, (flatMultiscaleOperator L k Ω 1)⁻¹ x z • g z‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖∑ z, ((flatMultiscaleOperator L k Ω 1)⁻¹ (x + Pi.single μ 1) z -
          (flatMultiscaleOperator L k Ω 1)⁻¹ x z) • g z‖ ≤ c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
            (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hR : multiscaleLandauProjection univ L k Ω 1 Q' a =
      multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q'
      (levelLineSumMatrix univ o L k Ω 1) a).det)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    (hv : c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 +
      8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1 ≤ v)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M)
    (x : ι → ZMod n) (ν : ι) :
      ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        c_p * (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8) * layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M ∧
      (∀ μ' : ι, ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ' 1, ν) -
          euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        c_p * (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8) * layerScale L k Ω x *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
        fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
          v *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hϱ0 : 0 < ϱ - 1 := by linarith
  -- the scalar first difference `hp` of (27.5), through a unit colour vector
  obtain ⟨e₀, he₀⟩ := exists_norm_eq 𝔼 (zero_le_one (α := ℝ))
  have hp : ∀ c', layerCorner L k Ω c' = c' → ∀ (x' : ι → ZMod n) (ν'' : ι),
      |((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c' then 1 else 0) (x' + Pi.single ν'' 1) -
        ((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c' then 1 else 0) x'| ≤
        c_p * layerScale L k Ω x' * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x') c')) := fun c' hc' x' ν'' ↦ by
    have h := (hK c' hc' (fun z ↦ (if layerCorner L k Ω z = c' then 1 else 0 : ℝ) • e₀) 1
      (fun z hz ↦ by by_contra h; simp [h] at hz) (fun z ↦ by split_ifs <;> simp [he₀]) x').2 ν''
    rw [mul_one] at h
    refine le_of_eq_of_le ?_ h
    simp only [smul_smul, ← sum_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    congr 1
    simp only [mulVec, dotProduct, ← sum_sub_distrib, sub_mul]
  have hu := inv_multiscaleOneFormOperator_mulVec_eq o hgeom hT f
  have hΔ := laplacian_mulVec_inv_multiscaleOneFormOperator_eq o hT f
  have hcount1 : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith only [hμ]) hϱ0.le)
  have hcount2 : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith only [hμ]) hϱ0.le)
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  -- (27.9): (27.8), (27.1) and (27.7), with (27.7) from (27.5) and (25.17)
  have key := norm_euclideanField_componentwise_mulVec_add_le hgeom hϱ hsep hcp hK (r := μ / 4)
    (by positivity) (by linarith only [hδ, hμ])
    (by rw [show μ / 4 / 4 = μ / 8 / 2 by ring]; exact hcond) (fun b hb ↦ hf _ hb) hM
    (fun z ν ↦ norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hG hv0 hμ hμt
      (fun w x ν ↦ by
        rw [hR]
        exact (norm_euclideanField_scale_nonlocal_mulVec_le o hgeom hϱ hϱL hsep hcp hcK hbg hμ
          hδ hθ hlamK hrB hcount1 hp hJ hB ha w x ν).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
            (inv_nonneg.2 (Real.sqrt_nonneg _))) (sum_nonneg fun z _ ↦ by positivity)))
      hθμ hcount2 hc hf hM z ν) hu x ν
  rw [show μ / 4 / 2 = μ / 8 by ring] at key
  refine ⟨key.1, key.2, ?_⟩
  -- (27.10): `Δ₁ u = f + (P - M) u` and (27.7) for `P - M`
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hfin : ∀ A e₁ e₂ : ℝ, 0 ≤ A → e₁ ≤ e₂ → e₁ * (A * M) ≤ A * e₂ * M :=
    fun A e₁ e₂ hA he ↦ by nlinarith [mul_nonneg hA hM0]
  rw [hΔ]
  refine (norm_euclideanField_add_le_of_cell (r := μ / 4) (fun b hb ↦ hf _ hb) hM
    (fun z ν ↦ norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hG hv0 hμ hμt
      (fun w x ν ↦ by
        rw [hR]
        exact (norm_euclideanField_scale_landau_sub_lineMass_mulVec_le o hgeom hϱ hϱL hsep hcp
          hcK hbg hμ hδ hθ hlamK hrB hcount1 hp hJ hB ha w x ν).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hv])
            (inv_nonneg.2 (Real.sqrt_nonneg _))) (sum_nonneg fun z _ ↦ by positivity)))
      hθμ hcount2 hc hf hM z ν) x ν).trans (hfin _ _ _ ?_ ?_)
  · have := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hμ])
    (layerDist_nonneg (Nat.cast_nonneg L) _ _)))

end Geometry

/-! ### The scalar pointwise bound (27.1) at every `L` -/

section Scalar

variable (ι) in
/-- **The first two bounds of (3.42) at `U = 1`, for every sequence of domains** (T. Bałaban,
CMP 99 (1985) (3.42), first and second bounds, at the trivial gauge field; in units of the fine
spacing): for `L ≥ 2` and `a > 0` there are `B`, `δ > 0` and a separation `ϱ₀` such that for every
torus `(ℤ/n)^ι`, every multiscale geometry separated by `ϱ₀`, every `f` supported on the cell of a
corner `c` with `|f| ≤ m₀` and every site `x` of scale `ℓ(x) = L^{j(x)}`,

  `|(B⁻¹ f)(x)| ≤ B ℓ(x)² e^{-δ ρ(x)} m₀`,
  `|(B⁻¹ f)(x + e_μ) - (B⁻¹ f)(x)| ≤ B ℓ(x) e^{-δ ρ(x)} m₀`,

`B` the flat multiscale operator and `ρ` the layer distance to the cell, at every site, including
those whose neighbourhoods cross layers. The case `U = 1`, `g = 1`, one colour, `M` the axial
transports (`δ = 0`, `isAveragingKernel_layerTransport`) of CMP 99 Corollaries 3.5–3.6
(`exists_norm_inv_multiscaleOperator_cellKernel_le_of_global`); at `U = 1` the multiscale
operator of the axial cell sums is the flat one (`multiscaleOperator_one_eq`). -/
theorem exists_abs_inv_flatMultiscaleOperator_mulVec_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ ϱ₀ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) → ℝ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y = c) → (∀ y, |f y| ≤ m₀) → ∀ x : ι → ZMod n,
      |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) x| ≤ B * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ ∧
      ∀ μ : ι, |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) (x + Pi.single μ 1) -
          ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) x| ≤ B * layerScale L k Ω x *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  classical
  obtain ⟨B, δ, ϱ₀, α₀, hB, hδ, hα₀, h⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_global ι Unit hL ha
      (cellBound_one_pos (ι := ι) ha)
  refine ⟨B, δ, ϱ₀, hB, hδ, fun n _ k Ω hgeom hsep c hc f m₀ hfc hf x ↦ ?_⟩
  set e := siteUnitChart (ι → ZMod n)
  set o := (univ : Finset ι).toList
  have hv : (multiscaleOperator (κ := Unit) L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *ᵥ
      (fun j ↦ (f (e.symm j) : ℂ)) =
        fun j ↦ (((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) (e.symm j) : ℂ) := by
    rw [multiscaleOperator_one_eq,
      ← chartMatrix_inv _ _ (isUnit_det_flatMultiscaleOperator hgeom ha)]
    funext j
    simp only [mulVec, dotProduct, chartMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hM := isAveragingKernel_layerTransport (o := o) (L := L) (k := k) (Ω := Ω)
    (U := (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))
  have hQ : IsCellAverage L k Ω 1 (layerCellSumMatrix (κ := Unit) o L k Ω 1) a
      (cellBound (Fintype.card ι) (1 / 2) a 0) := isCellAverage_layerCellSumMatrix_one hgeom ha.le
  have H := h n k Ω hgeom hsep o (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) 1 _ 0 hM
    le_rfl hQ 0 le_rfl (by rw [add_zero]; exact hα₀.le) (fun _ _ _ ↦ by simp)
    (fun _ z _ ↦ by simp [linkDivergence_apply]) c hc (fun j ↦ (f (e.symm j) : ℂ)) m₀
    (fun y hy ↦ hfc _ (by exact_mod_cast hy))
    (fun y ↦ by rw [norm_euclideanField_unit, Complex.norm_real, Real.norm_eq_abs]; exact hf y) x
  rw [cellKernelMatrix_layerTransport, hv] at H
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h1 := H.1
    rwa [norm_euclideanField_unit, Complex.norm_real, Real.norm_eq_abs] at h1
  · have h2 := H.2 μ
    rwa [euclideanField_torusDiffMatrix_one_mulVec, norm_euclideanField_sub_unit,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2

variable (ι) in
/-- **rs17 (27.1)**: the first two bounds of T. Bałaban, CMP 99
(1985) (3.42) at the trivial gauge field (`exists_abs_inv_flatMultiscaleOperator_mulVec_le`) for
vector-valued sources and between corners. For `L ≥ 2` and `a > 0` there are `c_p ≥ 1`,
`δ > 0` and a separation `ϱ₀` such that for every torus, every multiscale geometry separated by
`ϱ₀`, every real normed space `E`, every `f` with values in `E` supported on the cell of a corner
`c` with `‖f‖ ≤ M`, and every site `x` of corner `y` and scale `ℓ(x)`,

  `‖(G_s f)(x)‖ ≤ c_p ℓ(x)² e^{-δ D(y, c)} M`,
  `‖(G_s f)(x + e_μ) - (G_s f)(x)‖ ≤ c_p ℓ(x) e^{-δ D(y, c)} M`,

`G_s = B⁻¹` the inverse of the flat multiscale operator acting on each coordinate of `f`
(`(G_s f)(x) = ∑_z G_s(x, z) f(z)`) and `D` the layer distance. `c_p` includes the factor
`e^{2 d δ}` of the corner conversion (`exp_neg_mul_infLayerDist_cellSites_le`); no constant depends
on `E` (the sign field of `exists_norm_sum_smul_le_dotProduct_mul` reduces to a scalar source). -/
theorem exists_norm_sum_inv_flatMultiscaleOperator_smul_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c_p δ ϱ₀ : ℝ, 1 ≤ c_p ∧ 0 < δ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ι → ZMod n),
      layerCorner L k Ω c = c → ∀ (f : (ι → ZMod n) → E) (M : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y = c) → (∀ y, ‖f y‖ ≤ M) → ∀ x : ι → ZMod n,
      ‖∑ z, (flatMultiscaleOperator L k Ω a)⁻¹ x z • f z‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M ∧
      ∀ μ : ι, ‖∑ z, ((flatMultiscaleOperator L k Ω a)⁻¹ (x + Pi.single μ 1) z -
          (flatMultiscaleOperator L k Ω a)⁻¹ x z) • f z‖ ≤ c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  obtain ⟨B, δ, ϱ₀, hB, hδ, h⟩ := exists_abs_inv_flatMultiscaleOperator_mulVec_le ι hL ha
  refine ⟨max 1 (B * Real.exp (2 * Fintype.card ι * δ)), δ, ϱ₀, le_max_left _ _, hδ,
    fun n _ k Ω hgeom hsep E _ _ c hc f M hfc hM x ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hexp := exp_neg_mul_infLayerDist_cellSites_le hgeom hc hδ.le x
  have hcp : B * Real.exp (2 * Fintype.card ι * δ) ≤
      max 1 (B * Real.exp (2 * Fintype.card ι * δ)) := le_max_right _ _
  have hℓ := (layerScale_pos (n := n) (k := k) (Ω := Ω) (NeZero.pos L) x).le
  -- one row against the sign field
  have key : ∀ (K : (ι → ZMod n) → ℝ) (P : ℝ), 0 ≤ P →
      (∀ g : (ι → ZMod n) → ℝ, (∀ y, g y ≠ 0 → layerCorner L k Ω y = c) → (∀ y, |g y| ≤ 1) →
        |K ⬝ᵥ g| ≤ B * P * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) * 1) →
      ‖∑ z, K z • f z‖ ≤ max 1 (B * Real.exp (2 * Fintype.card ι * δ)) * P *
        Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
    intro K P hP hK
    obtain ⟨g, hgc, hg1, hKg⟩ := exists_norm_sum_smul_le_dotProduct_mul K
      (fun y ↦ layerCorner L k Ω y = c) f hfc hM
    refine hKg.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hK g hgc hg1).trans
      ?_)) hM0)
    have h' : B * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
        x)) ≤ max 1 (B * Real.exp (2 * Fintype.card ι * δ)) * Real.exp (-(δ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
      refine (mul_le_mul_of_nonneg_left hexp hB).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcp (Real.exp_pos _).le
    calc B * P * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
          x)) * 1
        = P * (B * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x))) := by ring
      _ ≤ P * (max 1 (B * Real.exp (2 * Fintype.card ι * δ)) * Real.exp (-(δ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) := mul_le_mul_of_nonneg_left h' hP
      _ = _ := by ring
  constructor
  · exact key _ _ (by positivity) fun g hgc hg1 ↦
      (h n k Ω hgeom hsep c hc g 1 hgc hg1 x).1
  · intro μ
    refine key _ _ hℓ fun g hgc hg1 ↦ ?_
    refine le_of_eq_of_le ?_ ((h n k Ω hgeom hsep c hc g 1 hgc hg1 x).2 μ)
    congr 1
    simp only [mulVec, dotProduct, ← sum_sub_distrib, sub_mul]

end Scalar

/-! ### The uniform output endpoints (rs17 (27.9)) -/

section Uniform

universe u

open scoped ComplexOrder

variable (ι) in
open scoped Kronecker in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **rs17 (27.5)**: the pointwise row-to-cell bound of the nonlocal
term `V' = P - M + M_s` of the flat `1`-form operator `T = Δ₁ - P + M` (rs17 (25.10)), uniformly in
the volume, the depth, the domains and the colour type. For `L ≥ 2` there are the scalar
pointwise constants `c_p, δ_p` of (27.1) and the constants `c_g, c_K, λ, λ_K` of (25.1) and a
separation `ϱ₀` such that, for `0 < ν`, `4 ν ≤ λ, λ_K` (25.2), `0 < μ`, `4 μ ≤ ν`, `8 μ ≤ δ_p` and
`(d/2 + 2) θ ≤ δ_p / 2` (rs17 §27.1), `θ = log L / (ϱ - 1) ≤ ν`, the counting condition at `μ` and
`4 d L ≤ ϱ ≥ ϱ₀`, for every torus, multiscale geometry separated by `ϱ`, colour type `κ`,
line-mass coupling `a ≥ 0`, `1`-form `w` and bond `(x, ν')`:
`‖(S V' S w)(x, ν')‖ ≤ v_∞ ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `v_∞ = p_∞ + m_∞ + 1`,
`p_∞ = c_p L^{(d+4)/2} c_K (c_g L) κ_μ²`, `m_∞ = 8 d a e^{2 μ R_Q}`, `R_Q = 4 d L + 4`,
`P = d₀ (I - R) d₀*` with the Landau projection `R` of the cell sums (at coupling `1`; it equals the
one at every coupling with the same kernel, `multiscaleLandauProjection_eq_of_ker`), `M` the line
mass at coupling `a` and `M_s` the componentwise scalar cell mass at coupling `1` (rs17 §25.1).
**Constants are colour-free** (rs17): they are those of the one-colour instance (`κ = Unit`,
`norm_euclideanField_scale_nonlocal_mulVec_le` at the one-colour bounds (27.1), (25.1)); at `U = 1`
the matrix `S V' S` is `X ⊗ₖ 1_κ` with the one-colour `X` (the Kronecker pairs of the differences,
the Landau projection, the line sums and the cell sums of `MultiscaleColourFree`), and a row of
`X ⊗ₖ 1_κ` is at most the one-colour row at a source with the same colour-vector norms
(`exists_norm_toLp_mulVec_le_of_kronecker`). -/
theorem exists_norm_euclideanField_scale_nonlocal_mulVec_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
    ∀ (a : ℝ), 0 ≤ a → ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            Subtype.val *
          (1 - multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ -
          (levelLineSumMatrix univ o L k Ω 1)ᴴ *
            diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1 +
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
              diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
              layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
              (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
          layerSumConst (Fintype.card ι) L μ ^ 2 +
        8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL1 : 1 ≤ L := by omega
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 < min (2 / (Fintype.card ι : ℝ)) 1 := by
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos
  obtain ⟨c_p, δ_p, ϱ_p, hcp, hδp, H1⟩ :=
    exists_norm_sum_inv_flatMultiscaleOperator_smul_le ι hL (a := 1) one_pos
  obtain ⟨c_K, lamK, ϱJ, hcK, hlamK, hϱJ, HJ⟩ :=
    exists_blockNorm_scaled_inv_cornerGreenSq_le ι Unit hL1 one_pos le_rfl hsmall
  have hγ := cellBound_half_pos hsmall
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card Unit) 1
    (cellBound (Fintype.card ι) (1 / 2) 1 0)
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card Unit) 1
    (cellBound (Fintype.card ι) (1 / 2) 1 0) ε := by linarith
  refine ⟨c_p, δ_p, Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card Unit ^ 2 * ε ^ 2 /
      cellBound (Fintype.card ι) (1 / 2) 1 0)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card Unit) 1
        (cellBound (Fintype.card ι) (1 / 2) 1 0) ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / Real.sqrt (cellBound (Fintype.card ι) (1 / 2) 1 0),
    c_K, ε, lamK, max (max ϱ_p ϱJ) 2, (zero_le_one.trans hcp), hδp, by positivity, hcK, hε,
    hlamK, lt_max_of_lt_right one_lt_two,
    fun ν μ ϱ hν hνl hνK hμ hμν hμδ hϱ hθν hθδ hcond hϱL n _ k Ω o hgeom ho ho' hsep κ _ _ a ha w x
      ν' ↦ ?_⟩
  have hϱ1 : 1 < ϱ := (lt_max_of_lt_right one_lt_two).trans_le hϱ
  have hsep' : ∀ r : ℝ, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) := fun r hr j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hp : ∀ c, layerCorner L k Ω c = c → ∀ (x' : ι → ZMod n) (ν'' : ι),
      |((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) (x' + Pi.single ν'' 1) -
        ((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) x'| ≤
        c_p * layerScale L k Ω x' * Real.exp (-(δ_p * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x') c)) := fun c hc x' ν'' ↦ by
    have h := ((H1 n k Ω hgeom (hsep' ϱ_p ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ)))
      (E := ℝ) c hc (fun z ↦ if layerCorner L k Ω z = c then 1 else 0) 1
      (fun z hz ↦ by by_contra h; simp [h] at hz) (fun z ↦ by split_ifs <;> simp) x').2 ν'')
    rw [mul_one] at h
    refine le_of_eq_of_le ?_ h
    rw [Real.norm_eq_abs]
    congr 1
    simp only [mulVec, dotProduct, smul_eq_mul, ← sum_sub_distrib, sub_mul]
  have hQ := isCellAverage_layerCellSumMatrix (U := (1 : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) hgeom ho ho' le_rfl
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) zero_le_one
  have hB := fun y c (hy : layerCorner L k Ω y = y) (hc : layerCorner L k Ω c = c) ↦
    blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le hgeom o zero_le_one hγ hQ
      univ hε.le hε1 hs hϱ1 hsep hy hc
  have hJ := HJ n k Ω 1 o hgeom ho ho'
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (hsep' ϱJ ((le_max_right _ _).trans ((le_max_left _ _).trans hϱ))) univ
    (fun _ _ ↦ mem_univ _)
  -- rs17 (27.5) at one colour
  have HU := fun w₀ : ((ι → ZMod n) × ι) × Unit → ℂ ↦
    norm_euclideanField_scale_nonlocal_mulVec_le o hgeom hϱ1 hϱL hsep (zero_le_one.trans hcp)
      hcK (by positivity) hμ hμδ hθδ (by linarith) (by linarith) hcond hp hJ hB ha w₀ x ν'
  -- `S V' S` at `U = 1` is `X ⊗ₖ 1`, the same `X` at `κ` and at one colour
  have hS := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (((ι → ZMod n) × ι) × κ)) (eβ' := Equiv.refl (((ι → ZMod n) × ι) × Unit))
    (d := fun b ↦ (layerScale L k Ω b.1.1 : ℂ)) (d' := fun b ↦ (layerScale L k Ω b.1.1 : ℂ))
    (w := fun y ↦ (layerScale L k Ω y.1 : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hD := exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))
  have hDv := exists_kronecker_one_submatrix_submatrix hD (f := id) (g := Subtype.val)
    (f' := id) (g' := Subtype.val) (f₀ := id) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hR := exists_multiscaleLandauProjection_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
    (κ' := Unit) univ o 1
  have h1R := exists_kronecker_one_submatrix_sub (exists_kronecker_one_submatrix_one (R := ℂ)
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := (· ∈ (univ : Finset (ι → ZMod n)))))
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit)
      (p := (· ∈ (univ : Finset (ι → ZMod n)))))) hR
  have hP := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hDv h1R)
    (exists_kronecker_one_submatrix_conjTranspose hDv)
  have hQl := exists_kronecker_one_of_eq
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) univ o)
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := Unit)
      univ o)
  have hW := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ))
    (eβ' := Equiv.refl (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit))
    (d := fun b ↦ ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
    (d' := fun b ↦ ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
    (w := fun r ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1 a : ℝ) : ℂ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hM := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_conjTranspose hQl) hW) hQl
  have hK := exists_kronecker_one_of_eq
    (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (n := n)
      (κ := κ) o)
    (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (n := n)
      (κ := Unit) o)
  have hCw := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl ((ι → ZMod n) × κ)) (eβ' := Equiv.refl ((ι → ZMod n) × Unit))
    (d := fun r ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ))
    (d' := fun r ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ))
    (w := fun y ↦ ((cellWeight L k Ω 1 y : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨Y, hY, hY'⟩ := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_conjTranspose hK) hCw) hK
  have hMs : ∃ Z : Matrix ((ι → ZMod n) × ι) ((ι → ZMod n) × ι) ℂ,
      (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
          layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
          (b.1.1, b.2) (b'.1.1, b'.2) else 0).submatrix (Equiv.refl _).symm
          (Equiv.refl _).symm = Z ⊗ₖ 1 ∧
      (of fun b b' : ((ι → ZMod n) × ι) × Unit ↦ if b.1.2 = b'.1.2 then
        ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          diagonal (fun r : (ι → ZMod n) × Unit ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
          layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × Unit) ((ι → ZMod n) × Unit) ℂ)
          (b.1.1, b.2) (b'.1.1, b'.2) else 0).submatrix (Equiv.refl _).symm
          (Equiv.refl _).symm = Z ⊗ₖ 1 := by
    refine ⟨of fun b b' ↦ if b.2 = b'.2 then Y b.1 b'.1 else 0,
      submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_,
      submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_⟩
    · have h := apply_eq_of_submatrix_eq_kronecker_one hY x.1 i y.1 j
      simp only [Equiv.refl_symm, Equiv.refl_apply] at h ⊢
      simp only [of_apply, h]
      split_ifs <;> rfl
    · have h := apply_eq_of_submatrix_eq_kronecker_one hY' x.1 i y.1 j
      simp only [Equiv.refl_symm, Equiv.refl_apply] at h ⊢
      simp only [of_apply, h]
      split_ifs <;> rfl
  have hN := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hS
    (exists_kronecker_one_submatrix_add (exists_kronecker_one_submatrix_sub hP hM) hMs)) hS
  -- the columns read on the `1`-forms of the torus
  have hMv := exists_kronecker_one_submatrix_submatrix hN (f := id) (g := Subtype.val)
    (f' := id) (g' := Subtype.val) (f₀ := id) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := Unit)
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_le_of_kronecker hMv
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ w i.1) (x, ν')
  have hsq : ∀ z, ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × Unit ↦
      layerCorner L k Ω b.1.1 = z), ‖f₀ ⟨b.1, Or.inl (mem_univ _)⟩‖ ^ 2 =
      ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2 := fun z ↦ by
    simp only [sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h : layerCorner L k Ω y = z
    · simp only [h, ite_true, Fintype.sum_unique]
      rw [hf₀ ⟨(y, ν), Or.inl (mem_univ _)⟩, EuclideanSpace.norm_sq_eq]
      simp [euclideanField]
    · simp [h]
  have hκ : ∀ (A : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) r,
      (A *ᵥ w) r = (A.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ
        fun i ↦ w i.1) r := fun A r ↦ by
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun _ ↦ rfl).symm
  have hU : ∀ (A : Matrix (((ι → ZMod n) × ι) × Unit) (((ι → ZMod n) × ι) × Unit) ℂ) r,
      (A.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ
        fun b ↦ f₀ ⟨b.1.1, b.2⟩) r = (A *ᵥ fun b ↦ f₀ ⟨b.1, Or.inl (mem_univ _)⟩) r :=
    fun A r ↦ by
      simp only [mulVec, dotProduct, submatrix_apply, id]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × Unit ↦
        (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun _ ↦ rfl
  simp only [Equiv.refl_symm, Equiv.refl_apply, hU] at hle
  refine le_trans ?_ ((HU fun b ↦ f₀ ⟨b.1, Or.inl (mem_univ _)⟩).trans_eq ?_)
  · rw [norm_euclideanField_unit]
    refine le_of_eq_of_le ?_ hle
    congr 1
    ext i
    simp only [euclideanField, hκ]
  · simp only [hsq]


variable (ι) in
/-- **rs17 (27.9) and (27.10)**: the pointwise value,
first-difference and Laplacian endpoints of the flat `1`-form Green operator `G = T⁻¹`,
`T = Δ₁ - P + M` (rs17 (25.10)), uniformly in the volume, the depth and the domains. For
`L ≥ 2` and `a > 0` there are `γ > 0` ((19.4)), the scalar pointwise constants `c_p ≥ 1`,
`δ_p > 0` of (27.1), the constants `c_g, c_K, λ, λ_K` of (25.1) and a separation `ϱ₀` such that,
for rates `0 < ν`, `4 ν ≤ λ, λ_K`, `0 < μ`, `4 μ ≤ ν`, `8 μ ≤ δ_p`, `μ ≤ t` with `t` as in (25.17)
(rs17 §27.1 takes `μ ≤ min(ν/4, t₀/8, δ_p/8)`), `θ = log L / (ϱ - 1) ≤ ν`,
`(d/2 + 2) θ ≤ δ_p/2`, `(d/2 + 1) θ ≤ μ/4` (27.6), the counting conditions at `ν` and at `μ/8`
and `4 d L ≤ ϱ ≥ ϱ₀`: for every nonzero torus side `n`, multiscale geometry separated by `ϱ`,
averaging `Q'` of the cells at the coupling `a` with the kernel of the axial cell sums, source
`f` supported on the bonds based in the cell of a corner `c` with colour vectors of norm at most
`M`, bond `(x, ν')` (`y` the corner of `x`) and direction `μ'`,

  `‖(G f)(x, ν')‖ ≤ C_G ℓ(x)² e^{-δ_G D(y, c)} M`,
  `‖(G f)(x + e_{μ'}, ν') - (G f)(x, ν')‖ ≤ C_G ℓ(x) e^{-δ_G D(y, c)} M`,
  `‖(Δ₁ G f)(x, ν')‖ ≤ F₀ e^{-δ_G D(y, c)} M` (rs17 (27.10)),

`Δ₁ = ½ C* C + D D*`, `δ_G = μ/8`, `C_G = c_p F₀ κ_{μ/8}`,
`F₀ = 1 + √d A₀ v_∞ κ_{μ/2} L^{(d+2)/2}` (27.6), `A₀ = 2 e^{2 d t} / γ`,
`v_∞ = c_p L^{(d+4)/2} c_K (c_g L) κ_μ² + 8 d a e^{2 μ R_Q} + 1` (27.5), `R_Q = 4 d L + 4`.
Proof: (27.8) (`inv_multiscaleOneFormOperator_mulVec_eq`), (27.7)
(`norm_euclideanField_mulVec_inv_cell_le`, from (27.5) and the first estimate of (25.17)) and
(27.1) with values in the colour space summed over the cells
(`norm_euclideanField_componentwise_mulVec_add_le`); (27.10) from `Δ₁ u = f + (P - M) u`
(`laplacian_mulVec_inv_multiscaleOneFormOperator_eq`) and (27.7) for `P - M`
(`norm_euclideanField_scale_landau_sub_lineMass_mulVec_le`).
**Constants are colour-free** (rs17): they are those of the one-colour instance (`κ = Unit`)
at the cell sums, and hold for every colour type `κ` and every averaging `Q'` with the kernel of
the cell sums: `T` reads `Q'` only through that kernel (`multiscaleOneFormOperator_eq_of_ker`),
`T` of the cell sums is `T₀ ⊗ₖ 1_κ` (`exists_multiscaleOneFormOperator_one_kronecker`), and a
combination of colour vectors of rows of `G` and of `Δ₁ G` is bounded by the one-colour kernel on
the norms of the colour vectors of `f` (`exists_norm_toLp_mulVec_le_of_kronecker`). -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 1 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      μ ≤ t → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
    ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
    ∀ M : ℝ, (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) →
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8) * layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M ∧
      (∀ μ' : ι, ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8) * layerScale L k Ω x *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hL1 : 1 ≤ L := by omega
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
      min (2 / (Fintype.card ι : ℝ)) 1 := by
    have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos
  obtain ⟨c_p, δ_p, ϱ_p, hcp, hδp, H1⟩ :=
    exists_norm_sum_inv_flatMultiscaleOperator_smul_le ι hL (a := 1) one_pos
  obtain ⟨c_K, lamK, ϱJ, hcK, hlamK, hϱJ, HJ⟩ :=
    exists_blockNorm_scaled_inv_cornerGreenSq_le ι Unit hL1 one_pos le_rfl hsmall
  have hγ := cellBound_half_pos hsmall
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card Unit) 1
    (cellBound (Fintype.card ι) (1 / 2) 1 0)
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card Unit) 1
    (cellBound (Fintype.card ι) (1 / 2) 1 0) ε := by linarith
  obtain ⟨γ, c_g', c_K', lam', lamK', ϱE, hγE, hcg', hcK', hlam', hlamK', HE⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_endpoint_le ι hL1 ha
  obtain ⟨Kc, ϱ₁, hKc, Hcoer⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι Unit hL1 ha
  set c_g := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card Unit ^ 2 * ε ^ 2 /
      cellBound (Fintype.card ι) (1 / 2) 1 0)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card Unit) 1
        (cellBound (Fintype.card ι) (1 / 2) 1 0) ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / Real.sqrt (cellBound (Fintype.card ι) (1 / 2) 1 0)
    with hcgdef
  have hcg : 0 ≤ c_g := by positivity
  refine ⟨γ, c_p, δ_p, max c_g c_g', max c_K c_K', min ε lam', min lamK lamK',
    max (max (max ϱ_p ϱJ) 2) (max ϱE ϱ₁), hγE, hcp, hδp, le_max_of_le_left hcg,
    le_max_of_le_left hcK, lt_min hε hlam', lt_min hlamK hlamK',
    lt_max_of_lt_left (lt_max_of_lt_right one_lt_two),
    fun ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν ht2 ht3
      n _ k Ω o hgeom ho ho' hsep κ _ _ Q' γ' hγ' hQ hKQ hker c hc f hf M hM x ν' ↦ ?_⟩
  have hϱp : ϱ_p ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hϱ)
  have hϱJ' : ϱJ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hϱ)
  have hϱ2 : 2 ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱE : ϱE ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ1 : 1 < ϱ := by linarith
  have hsep' : ∀ r : ℝ, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) := fun r hr j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  -- (27.1) at coupling `1`, with values in the one-colour space
  have hK1 := fun c' hc' (g : (ι → ZMod n) → EuclideanSpace ℂ Unit) M' hg hgM x' ↦
    H1 n k Ω hgeom (hsep' ϱ_p hϱp) (E := EuclideanSpace ℂ Unit) c' hc' g M' hg hgM x'
  -- the block bounds of (25.1) at coupling `1`
  have hQc := isCellAverage_layerCellSumMatrix (U := (1 : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) hgeom ho ho' le_rfl
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) zero_le_one
  have hB := fun y c (hy : layerCorner L k Ω y = y) (hc : layerCorner L k Ω c = c) ↦
    blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le hgeom o zero_le_one hγ hQc
      univ hε.le hε1 hs hϱ1 hsep hy hc
  have hJ := HJ n k Ω 1 o hgeom ho ho'
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (hsep' ϱJ hϱJ') univ (fun _ _ ↦ mem_univ _)
  -- the one-colour instance: the cell sums at the coupling `a`
  have hγU : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQU : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBU := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ
  have hKU := isUnit_cornerGreenSq_layerCellSumMatrix univ hBU
  -- `R` of the cell sums at the coupling `a` is `R` of the cell sums at coupling `1`
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hB₀ := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ
  have hR := multiscaleLandauProjection_eq_of_ker hgeom hQU.supp hQ₀.supp univ
    (fun x _ ↦ mem_univ _) hBU hKU hB₀ (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀)
    (fun _ ↦ Iff.rfl)
  -- `T` is invertible, and the first estimate of (25.17)
  have hT := (posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hKc
    (Hcoer n k Ω o hgeom ho ho' ϱ hϱ₁ hsep) hγU hQU hKU (fun _ ↦ Iff.rfl)).isUnit
  have hTdet := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have ht2' : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + ((c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K' * layerSumConst (Fintype.card ι) L ν) +
        a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) := by
    refine ht2.trans (div_le_div_of_nonneg_left hγE.le (by positivity) ?_)
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _
  have HE' := HE ν ϱ hν (hνl.trans (min_le_right _ _)) (hνK.trans (min_le_right _ _)) hϱE hθν
    hcountν hϱL n k Ω o hgeom ho ho' hsep Unit _ _ hγU hQU hKU (fun _ ↦ Iff.rfl) t
    (hμ.le.trans hμt) ht1 htν ht2' ht3
  have hcp0 : 0 ≤ c_p := zero_le_one.trans hcp
  have hνε : 4 * ν ≤ ε := hνl.trans (min_le_left _ _)
  have hνK' : 4 * ν ≤ lamK := hνK.trans (min_le_left _ _)
  -- (27.9)–(27.10) at one colour
  have HU := fun (f₀ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ)
      (hf₀ : ∀ i, f₀ i ≠ 0 → layerCorner L k Ω i.1.1.1 = c)
      (hM₀ : ∀ p, ‖euclideanField (fun b ↦ f₀ ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) ↦
    norm_euclideanField_inv_multiscaleOneFormOperator_le_of_bounds o hgeom hϱ1 hϱL hsep hcp0
      hcK (by positivity) (by positivity) hμ hμδ hμt hθδ hθμ (by linarith only [hμ, hμν, hνK'])
      (by linarith only [hμ, hμν, hνε, hθν]) hcountμ hK1 hJ hB ha.le hR hTdet
      (fun F hF D₀ ↦ (HE' F hF D₀).1)
      (v := c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * max c_K c_K' * (max c_g c_g' * L) *
        layerSumConst (Fintype.card ι) L μ ^ 2 +
        8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1)
      (by gcongr <;> exact le_max_left _ _) hc hf₀ hM₀ x ν'
  -- `T` of `Q'` is `T` of the cell sums, which is `T₀ ⊗ₖ 1_κ`
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := Unit) univ o o a)
  refine ⟨?_, fun μ' ↦ ?_, ?_⟩
  · obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_le_of_kronecker hG f
      ⟨(x, ν'), Or.inl (mem_univ _)⟩
    obtain ⟨hs₀, hM₀⟩ := layerCorner_eq_and_norm_euclideanField_le_of_norm_eq hf hM hf₀
    exact hle.trans ((norm_euclideanField_unit _ (x, ν')).symm.trans_le
      (HU (fun b ↦ f₀ ⟨b.1.1, b.2⟩) hs₀ hM₀).1)
  · obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_sub_le_of_kronecker hG f
      ⟨(x + Pi.single μ' 1, ν'), Or.inl (mem_univ _)⟩ ⟨(x, ν'), Or.inl (mem_univ _)⟩
    obtain ⟨hs₀, hM₀⟩ := layerCorner_eq_and_norm_euclideanField_le_of_norm_eq hf hM hf₀
    exact hle.trans ((norm_euclideanField_sub_unit _ _ _).symm.trans_le
      ((HU (fun b ↦ f₀ ⟨b.1.1, b.2⟩) hs₀ hM₀).2.1 μ'))
  · have hC := exists_kronecker_one_of_eq
      (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
      (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))
    have hD := exists_kronecker_one_of_eq
      (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
      (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))
    have hG' := exists_kronecker_one_submatrix_submatrix hG
      (f := fun b : ((ι → ZMod n) × ι) × κ ↦
        (⟨b, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)) (g := id)
      (f' := fun b : ((ι → ZMod n) × ι) × Unit ↦
        (⟨b, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) Unit)) (g' := id)
      (f₀ := fun y : (ι → ZMod n) × ι ↦ ⟨y, Or.inl (mem_univ _)⟩) (g₀ := id)
      (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hΔG := exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_add
      (exists_kronecker_one_submatrix_smul (((1 / 2 : ℝ) : ℂ)) (exists_kronecker_one_submatrix_mul
        (exists_kronecker_one_submatrix_conjTranspose hC) hC))
      (exists_kronecker_one_submatrix_mul hD (exists_kronecker_one_submatrix_conjTranspose hD)))
      hG'
    obtain ⟨f₀, hf₀, hle⟩ := exists_norm_toLp_mulVec_le_of_kronecker hΔG f (x, ν')
    obtain ⟨hs₀, hM₀⟩ := layerCorner_eq_and_norm_euclideanField_le_of_norm_eq hf hM hf₀
    have hb := (HU (fun b ↦ f₀ ⟨b.1.1, b.2⟩) hs₀ hM₀).2.2
    rw [mulVec_mulVec_comp] at hb ⊢
    exact hle.trans ((norm_euclideanField_unit _ (x, ν')).symm.trans_le hb)
end Uniform

end LatticeGauge.Multiscale
