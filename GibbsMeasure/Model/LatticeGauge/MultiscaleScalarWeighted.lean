/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarPerturbation
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchField

/-!
# Weighted scalar defects on all site and link reads

The supremum norm uses the existing fields and their flat differences on every
link. Cellwise weights yield a volume-independent scalar perturbation bound.
The scalar inverse bootstrap is in `MultiscaleScalarInverse`. REG-X still owes
the original source common-read instance and the physical projection assembly.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- A weighted supremum defect for the actual scalar operator. The input norm reads
values at every site and flat differences at every link. Thus zero extension retains
incoming boundary links. The weights may be any positive cellwise constant family;
`J` controls their change across an incoming edge. This is an analytic input to the
rs60 bootstrap, not its source specialization or the comparison (9.1).
The divergence coefficient and both gradient contributions remain separate. -/
theorem norm_weight_multiscaleOperator_sub_flat_le_separate
    (hgeom : IsMultiscaleGeometry L k Ω) {H J ε β : ℝ} (hH : 0 < H)
    (hJ : 1 ≤ J) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hscale : ∀ x, layerScale L k Ω x ≤ H)
    (w : (ι → ZMod n) → ℝ) (hw : ∀ x, 0 < w x)
    (hwcell : ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → w x = w y)
    (hwin : ∀ x μ, w x ≤ J * w (x - Pi.single μ 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε / H)
    (hdiv : ∀ x, ‖divergence (Pi.single · 1)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ β / H ^ 2)
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (hM : ∀ c y, ‖M c y‖ ≤ 1)
    (hnear : ∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
      ‖M (layerCorner L k Ω x) y - 1‖ ≤ ε)
    (v : (ι → ZMod n) × κ → ℂ) :
    let P := max
      ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
      ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
    ‖fun x ↦ w x • euclideanField
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) 1 -
        multiscaleOperator L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1) *ᵥ v) x‖ ≤
      (β + Fintype.card ι * (ε + ε * J + ε ^ 2) + 2 * ε) * P := by
  dsimp only
  let P := max
    ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
    ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
      euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
  have hP : 0 ≤ P := (norm_nonneg _).trans (le_max_left _ _)
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hv (y : ι → ZMod n) :
      ‖euclideanField v y‖ ≤ layerScale L k Ω y ^ 2 / w y * P := by
    have hh : ‖(w y / layerScale L k Ω y ^ 2) • euclideanField v y‖ ≤ P :=
      (norm_le_pi_norm
      (fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x) y).trans
      (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hw y) (sq_pos_of_pos (hℓ y)))]
      at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (hℓ y))] at hh
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (hw y)).2 (by nlinarith only [hh])
  have hDv (y : ι → ZMod n) (μ : ι) :
      ‖euclideanField v (y + Pi.single μ 1) - euclideanField v y‖ ≤
        layerScale L k Ω y / w y * P := by
    have hh : ‖(w y / layerScale L k Ω y) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) (y, μ)‖ ≤ P :=
      (norm_le_pi_norm
      (fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) b) (y, μ)).trans (le_max_right _ _)
    have heq : euclideanField (torusDiffMatrix 1 *ᵥ v) (y, μ) =
        euclideanField v (y + Pi.single μ 1) - euclideanField v y := by
      ext i
      simp [euclideanField, covariantDiffMatrix_mulVec]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hw y) (hℓ y)), heq] at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ (hℓ y)] at hh
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (hw y)).2 (by nlinarith only [hh])
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) hP)).2
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw x)]
  have hratio (μ : ι) : (w (x - Pi.single μ 1))⁻¹ ≤ J / w x := by
    apply (le_div_iff₀ (hw x)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (hw _)).2 (hwin x μ)
  have hvalue : ‖euclideanField v x‖ ≤ H ^ 2 / w x * P := by
    refine (hv x).trans ?_
    apply mul_le_mul_of_nonneg_right _ hP
    apply div_le_div_of_nonneg_right _ (hw x).le
    exact (sq_le_sq₀ (hℓ x).le hH.le).2 (hscale x)
  have hgrad (μ : ι) :
      ‖euclideanField v (x + Pi.single μ 1) - euclideanField v x‖ ≤
        H / w x * P ∧
      ‖euclideanField v (x - Pi.single μ 1) - euclideanField v x‖ ≤
        H * J / w x * P := by
    constructor
    · refine (hDv x μ).trans ?_
      apply mul_le_mul_of_nonneg_right _ hP
      apply div_le_div_of_nonneg_right _ (hw x).le
      exact hscale x
    · have hh := hDv (x - Pi.single μ 1) μ
      rw [sub_add_cancel, norm_sub_rev] at hh
      refine hh.trans ?_
      calc
        _ ≤ H * (w (x - Pi.single μ 1))⁻¹ * P := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hscale _) (inv_nonneg.2 (hw _).le)) hP
        _ ≤ H * (J / w x) * P := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hratio μ) hH.le) hP
        _ = _ := by ring
  have hcell (y : ι → ZMod n)
      (hy : layerCorner L k Ω y = layerCorner L k Ω x) :
      layerScale L k Ω y = layerScale L k Ω x := by
    have heq := congrArg (layer k Ω) hy
    rw [layer_layerCorner hgeom.one_le hgeom.nested hgeom.block,
      layer_layerCorner hgeom.one_le hgeom.nested hgeom.block] at heq
    exact congrArg (fun j ↦ (L : ℝ) ^ j) heq
  have hs : (∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
      ‖euclideanField v y‖) ≤
      (univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x)).card *
        (layerScale L k Ω x ^ 2 / w x * P) := by
    calc
      _ ≤ ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          (layerScale L k Ω x ^ 2 / w x * P) := by
        refine sum_le_sum fun y hy ↦ ?_
        exact (hv y).trans_eq (by rw [hcell y (mem_filter.1 hy).2,
          hwcell y x (mem_filter.1 hy).2])
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hmass : |cellWeight L k Ω 1 (layerCorner L k Ω x)| *
      (univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x)).card *
        layerScale L k Ω x ^ 2 = 1 := by
    have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
    rw [card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hc]
    have hlc : layerScale L k Ω (layerCorner L k Ω x) = layerScale L k Ω x := by
      exact congrArg (fun j ↦ (L : ℝ) ^ j)
        (layer_layerCorner hgeom.one_le hgeom.nested hgeom.block x)
    rw [cellWeight, hlc, abs_of_pos (div_pos one_pos (pow_pos (hℓ x) _)), pow_add]
    field_simp [(hℓ x).ne']
  have hflat : euclideanField (((torusDiffMatrix
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        torusDiffMatrix 1) *ᵥ v) x =
      LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 (euclideanField v) x := by
    have h := euclideanField_covariantLaplacian_sub_eq (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) v x
    apply sub_eq_zero.1
    simpa [divergence_apply] using h
  have hΔ := norm_euclideanField_covariantLaplacian_sub_le_separate
    (Pi.single · 1) U v x (div_nonneg hε hH.le) (fun μ ↦ ⟨hU _, hU _⟩)
    (hdiv x) hvalue (fun μ ↦ (hgrad μ).1) (fun μ ↦ (hgrad μ).2)
  rw [← hflat] at hΔ
  have hmdef := norm_euclideanField_cellKernelMatrix_mass_sub_le hM
    (P := fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))
    (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp)
    (cellWeight L k Ω 1) v x hε (hnear x)
  have hadd (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
      euclideanField (multiscaleOperator L k Ω V Q 1 *ᵥ v) x =
        euclideanField (((torusDiffMatrix V)ᴴ * torusDiffMatrix V) *ᵥ v) x +
          euclideanField ((Qᴴ * diagonal (fun b ↦ (cellWeight L k Ω 1 b.1 : ℂ)) * Q) *ᵥ v) x :=
    by
      ext i
      simp only [multiscaleOperator, multiscaleOperatorW, add_mulVec,
        euclideanField, Pi.add_apply, PiLp.add_apply]
  have hread : euclideanField
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) 1 -
        multiscaleOperator L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1) *ᵥ v) x =
      euclideanField (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) 1 *ᵥ v) x -
        euclideanField (multiscaleOperator L k Ω 1
          (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1 *ᵥ v) x := by
    ext i
    simp only [Matrix.sub_mulVec, euclideanField, Pi.sub_apply, PiLp.sub_apply]
  have hh := (norm_add_le _ _).trans (add_le_add hΔ hmdef)
  rw [hread, hadd, hadd, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left hh (hw x).le).trans ?_
  have hm : 2 * ε * |cellWeight L k Ω 1 (layerCorner L k Ω x)| *
      (∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
        ‖euclideanField v y‖) ≤ 2 * ε / w x * P := by
    calc
      _ ≤ 2 * ε * |cellWeight L k Ω 1 (layerCorner L k Ω x)| *
          ((univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x)).card *
            (layerScale L k Ω x ^ 2 / w x * P)) :=
        mul_le_mul_of_nonneg_left hs
          (mul_nonneg (mul_nonneg (by norm_num) hε) (abs_nonneg _))
      _ = 2 * ε * (|cellWeight L k Ω 1 (layerCorner L k Ω x)| *
          (univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x)).card *
            layerScale L k Ω x ^ 2) / w x * P := by ring
      _ = _ := by rw [hmass]; ring
  have hsum := add_le_add (le_refl
    (β / H ^ 2 * (H ^ 2 / w x * P) +
      Fintype.card ι * ((ε / H) * (H / w x * P) +
        (ε / H) * (H * J / w x * P) + (ε / H) ^ 2 * (H ^ 2 / w x * P)))) hm
  refine (mul_le_mul_of_nonneg_left hsum (hw x).le).trans_eq ?_
  field_simp [hH.ne', (hw x).ne']

/-- A weighted supremum defect for the actual scalar operator. The input norm reads
values at every site and flat differences at every link. Thus zero extension retains
incoming boundary links. The weights may be any positive cellwise constant family;
`J` controls their change across an incoming edge. This is an analytic input to the
rs60 bootstrap, not its source specialization or the comparison (9.1).
This is the inherited weaker constant, NOT rs60 (3.6). -/
theorem norm_weight_multiscaleOperator_sub_flat_le
    (hgeom : IsMultiscaleGeometry L k Ω) {H J ε : ℝ} (hH : 0 < H)
    (hJ : 1 ≤ J) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hscale : ∀ x, layerScale L k Ω x ≤ H)
    (w : (ι → ZMod n) → ℝ) (hw : ∀ x, 0 < w x)
    (hwcell : ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → w x = w y)
    (hwin : ∀ x μ, w x ≤ J * w (x - Pi.single μ 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε / H)
    (hdiv : ∀ x, ‖divergence (Pi.single · 1)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ ε / H ^ 2)
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (hM : ∀ c y, ‖M c y‖ ≤ 1)
    (hnear : ∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
      ‖M (layerCorner L k Ω x) y - 1‖ ≤ ε)
    (v : (ι → ZMod n) × κ → ℂ) :
    let P := max
      ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
      ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
    ‖fun x ↦ w x • euclideanField
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) 1 -
        multiscaleOperator L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1) *ᵥ v) x‖ ≤
      (J * (1 + 3 * Fintype.card ι) + 2) * ε * P := by
  dsimp only
  have Hdef := norm_weight_multiscaleOperator_sub_flat_le_separate hgeom hH hJ hε hε
    hscale w hw hwcell hwin U hU hdiv M hM hnear v
  refine Hdef.trans (mul_le_mul_of_nonneg_right ?_
    ((norm_nonneg _).trans (le_max_left _ _)))
  have hsε : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
  calc
    _ ≤ ε + Fintype.card ι * (ε + ε * J + ε) + 2 * ε := by gcongr
    _ ≤ _ := by
      have hh := mul_nonneg (mul_nonneg (sub_nonneg.2 hJ) hε)
        (show 0 ≤ 1 + 2 * (Fintype.card ι : ℝ) by positivity)
      nlinarith only [hh]

/-- The sharper weighted scalar defect with coefficient `d * (3 + J) + 2`.
The divergence has the dimension-scaled bound, the forward gradient has no incoming
weight loss, and the quadratic term is read at `x`. This matches the coefficient
calculation of rs60 (3.6); the original-boundary source instance remains owed in REG-X. -/
theorem norm_weight_multiscaleOperator_sub_flat_le_sharp
    (hgeom : IsMultiscaleGeometry L k Ω) {H J ε : ℝ} (hH : 0 < H)
    (hJ : 1 ≤ J) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hscale : ∀ x, layerScale L k Ω x ≤ H)
    (w : (ι → ZMod n) → ℝ) (hw : ∀ x, 0 < w x)
    (hwcell : ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → w x = w y)
    (hwin : ∀ x μ, w x ≤ J * w (x - Pi.single μ 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε / H)
    (hdiv : ∀ x, ‖divergence (Pi.single · 1)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) x‖ ≤ Fintype.card ι * ε / H ^ 2)
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (hM : ∀ c y, ‖M c y‖ ≤ 1)
    (hnear : ∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
      ‖M (layerCorner L k Ω x) y - 1‖ ≤ ε)
    (v : (ι → ZMod n) × κ → ℂ) :
    let P := max
      ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
      ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
    ‖fun x ↦ w x • euclideanField
      ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) 1 -
        multiscaleOperator L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1) *ᵥ v) x‖ ≤
      (Fintype.card ι * (3 + J) + 2) * ε * P := by
  dsimp only
  have hh := norm_weight_multiscaleOperator_sub_flat_le_separate hgeom hH hJ hε
    (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hε)
    hscale w hw hwcell hwin U hU hdiv M hM hnear v
  refine hh.trans (mul_le_mul_of_nonneg_right ?_
    ((norm_nonneg _).trans (le_max_left _ _)))
  have hsε : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
  calc
    _ ≤ Fintype.card ι * ε + Fintype.card ι * (ε + ε * J + ε) + 2 * ε := by gcongr
    _ = _ := by ring

/-- Replacing a site by its cell corner costs one exponential dimension factor in
either direction. The exponent may have either sign, so this also compares decays. -/
theorem exp_layerDist_layerCorner_le_mul
    (hgeom : IsMultiscaleGeometry L k Ω) (τ : ℝ) (c x : ι → ZMod n) :
    let D := layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω
    Real.exp (τ * D (layerCorner L k Ω x) c) ≤
        Real.exp (|τ| * Fintype.card ι) * Real.exp (τ * D x c) ∧
      Real.exp (τ * D x c) ≤
        Real.exp (|τ| * Fintype.card ι) * Real.exp (τ * D (layerCorner L k Ω x) c) := by
  let D := layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω
  have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) (layerCorner L k Ω x) x c
  have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) x (layerCorner L k Ω x) c
  have hx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have hy := hx
  rw [layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω x)] at hy
  have habs : |D (layerCorner L k Ω x) c - D x c| ≤ Fintype.card ι := by
    apply abs_le.2
    change D _ _ ≤ D _ _ + D _ _ at h₁ h₂
    change D _ _ ≤ _ at hx hy
    constructor <;> linarith only [h₁, h₂, hx, hy]
  have hh : |τ * (D (layerCorner L k Ω x) c - D x c)| ≤
      |τ| * Fintype.card ι := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg τ)
  dsimp only
  rw [← Real.exp_add, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.2
  · have := (abs_le.1 hh).2
    linarith only [this]
  · have := (abs_le.1 hh).1
    linarith only [this]

/-- Exponential corner-distance weights change by at most a dimension-dependent factor
across every incoming edge, including an edge crossing a Dirichlet boundary. -/
theorem exp_layerDist_layerCorner_le_mul_of_sub_single
    (hgeom : IsMultiscaleGeometry L k Ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (c x : ι → ZMod n) (μ : ι) :
    Real.exp (τ * layerDist
      (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω x) c) ≤
    Real.exp (τ * (2 * Fintype.card ι + 1)) *
      Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω (x - Pi.single μ 1)) c) := by
  let D := layerDist
    (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
    (L : ℝ) k Ω
  have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) (layerCorner L k Ω x) x c
  have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) x (x - Pi.single μ 1) c
  have h₃ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) (x - Pi.single μ 1)
    (layerCorner L k Ω (x - Pi.single μ 1)) c
  have hx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have hy := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block
    (x - Pi.single μ 1)
  rw [layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω (x - Pi.single μ 1))] at hy
  have he : D x (x - Pi.single μ 1) ≤ 1 := by
    rw [show D x (x - Pi.single μ 1) = D (x - Pi.single μ 1) x from
      layerDist_comm (Nat.cast_nonneg L) _ _]
    have h := (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le
      (x - Pi.single μ 1) μ).1
    rw [sub_add_cancel] at h
    exact h.trans (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _))
  have hD : D (layerCorner L k Ω x) c ≤
      (2 * Fintype.card ι + 1) + D (layerCorner L k Ω (x - Pi.single μ 1)) c := by
    change D _ _ ≤ D _ _ + D _ _ at h₁ h₂ h₃
    change D _ _ ≤ _ at hx hy
    linarith only [h₁, h₂, h₃, hx, hy, he]
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hτ)

/-- Corner-distance weights compare across outgoing edges as well as incoming edges.
The comparison uses the ambient geometry, so it also holds on entering boundary links. -/
theorem exp_layerDist_layerCorner_le_mul_of_add_single
    (hgeom : IsMultiscaleGeometry L k Ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (c x : ι → ZMod n) (μ : ι) :
    Real.exp (τ * layerDist
      (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω x) c) ≤
    Real.exp (τ * (2 * Fintype.card ι + 1)) *
      Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω (x + Pi.single μ 1)) c) := by
  let D := layerDist
    (SimpleGraph.addCayley (Set.range fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod n)))
    (L : ℝ) k Ω
  have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) (layerCorner L k Ω x) x c
  have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) x (x + Pi.single μ 1) c
  have h₃ := layerDist_triangle (k := k) (Ω := Ω) torus_connected
    (Nat.cast_nonneg L) (x + Pi.single μ 1)
    (layerCorner L k Ω (x + Pi.single μ 1)) c
  have hx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have hy := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block
    (x + Pi.single μ 1)
  rw [layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω (x + Pi.single μ 1))] at hy
  have he : D x (x + Pi.single μ 1) ≤ 1 :=
    (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le x μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _))
  have hD : D (layerCorner L k Ω x) c ≤
      (2 * Fintype.card ι + 1) + D (layerCorner L k Ω (x + Pi.single μ 1)) c := by
    change D _ _ ≤ D _ _ + D _ _ at h₁ h₂ h₃
    change D _ _ ≤ _ at hx hy
    linarith only [h₁, h₂, h₃, hx, hy, he]
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hτ)

/-- The covariant output defect reads the far endpoint of every ambient link. Adjacent
scales are derived from separation; no collar or restriction to interior links is used.
The weight can be any positive family satisfying the displayed edge comparison. -/
theorem norm_weight_torusDiffMatrix_sub_one_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ H J ε : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (hH : 0 < H) (hJ : 0 ≤ J) (hε : 0 ≤ ε)
    (hscale : ∀ x, layerScale L k Ω x ≤ H)
    (w : (ι → ZMod n) → ℝ) (hw : ∀ x, 0 < w x)
    (hwnext : ∀ x μ, w x ≤ J * w (x + Pi.single μ 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε / H)
    (v : (ι → ZMod n) × κ → ℂ) :
    ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
      (euclideanField (torusDiffMatrix U *ᵥ v) b -
        euclideanField (torusDiffMatrix 1 *ᵥ v) b)‖ ≤
      ε * (L : ℝ) ^ 2 * J *
        ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖ := by
  let V := ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
  have hV : 0 ≤ V := norm_nonneg _
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hv (y : ι → ZMod n) :
      ‖euclideanField v y‖ ≤ layerScale L k Ω y ^ 2 / w y * V := by
    have hh := norm_le_pi_norm
      (fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x) y
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (hw y) (sq_pos_of_pos (hℓ y)))] at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (hℓ y))] at hh
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (hw y)).2 (by nlinarith only [hh])
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε * (L : ℝ) ^ 2 * J * V)).2
  rintro ⟨x, μ⟩
  have heq : euclideanField (torusDiffMatrix U *ᵥ v) (x, μ) -
      euclideanField (torusDiffMatrix 1 *ᵥ v) (x, μ) =
      ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (x + Pi.single μ 1)) := by
    ext i
    simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true, Pi.one_apply,
      Submonoid.coe_one, one_apply_eq_self, PiLp.sub_apply, _root_.sub_apply]
    abel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hw x) (hℓ x)), heq]
  have hs : layerScale L k Ω (x + Pi.single μ 1) ≤ L * layerScale L k Ω x :=
    layerScale_le_mul hgeom.one_le (layer_add_single_le hgeom hsep hϱ x μ)
  have hs₂ : layerScale L k Ω (x + Pi.single μ 1) ^ 2 ≤
      (L : ℝ) ^ 2 * layerScale L k Ω x ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hℓ _).le hs 2
  have hr : (w (x + Pi.single μ 1))⁻¹ ≤ J / w x := by
    apply (le_div_iff₀ (hw x)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (hw _)).2 (hwnext x μ)
  calc
    _ ≤ w x / layerScale L k Ω x * (ε / H *
        (layerScale L k Ω (x + Pi.single μ 1) ^ 2 / w (x + Pi.single μ 1) * V)) := by
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hU ⟨x, μ⟩) (hv _) (norm_nonneg _) (div_nonneg hε hH.le)))
        (div_pos (hw x) (hℓ x)).le
    _ ≤ w x / layerScale L k Ω x * (ε / H *
        ((L : ℝ) ^ 2 * layerScale L k Ω x ^ 2 * (J / w x) * V)) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos (hw x) (hℓ x)).le
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hε hH.le)
      apply mul_le_mul_of_nonneg_right _ hV
      simpa only [div_eq_mul_inv] using
        mul_le_mul hs₂ hr (inv_nonneg.2 (hw _).le) (by positivity)
    _ = ε * (L : ℝ) ^ 2 * J * V * (layerScale L k Ω x / H) := by
      field_simp [(hw x).ne', (hℓ x).ne', hH.ne']
    _ ≤ ε * (L : ℝ) ^ 2 * J * V := by
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hH).2 (hscale x))

end LatticeGauge.Multiscale
