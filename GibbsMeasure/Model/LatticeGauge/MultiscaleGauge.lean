/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant

/-!
# Gauge covariance and (3.42) under the regularity condition (3.35)

A gauge transformation `g` acts on colour fields by `(g v)(x) = g(x) v(x)` (`gaugeField`), on
gauge fields by `U^g(x, μ) = g(x) U(x, μ) g(x + e_μ)⁻¹` (`gaugeLink`) and on averaging kernels by
`M^g(c, y) = g(c) M(c, y) g(y)⁻¹` (`gaugeKernel`). The covariant difference, the kernel averaging
and the multiscale operator are covariant (`torusDiffMatrix_gaugeTransform_mulVec`,
`cellKernelMatrix_gaugeKernel_mulVec`, `multiscaleOperator_gaugeTransform_mulVec`; T. Bałaban,
CMP 99 (1985) (3.31)–(3.33)), the pairings and the pointwise norms are invariant
(`star_gaugeField_dotProduct`, `norm_euclideanField_gaugeField`, `localNorm_gaugeTransform`), the
axial transports are conjugated by the frames at the corner and at the site
(`layerTransport_gaugeTransform`), and an averaging kernel within `δ` of the axial cell sum stays
one (`IsAveragingKernel.gaugeKernel`).

**(3.42) under (3.35)** (`exists_norm_inv_multiscaleOperator_cellKernel_le`; CMP 99
Corollaries 3.5–3.6): if near every site `x`, in some gauge `g_x`, the links are within
`α ℓ(x)⁻¹` of `1` and the divergence within `α ℓ(x)⁻²` of `0`, the first two bounds of (3.42)
hold for `G'(U)`, by the bootstrap of `LatticeGauge.Multiscale.MultiscaleCovariant` with the step
at `x` taken in the gauge `g_x`; `exists_norm_inv_multiscaleOperator_cellKernel_le_of_global` is
the case `g_x = 1` (Corollary 3.5).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Colour fields -/

section Field

variable {X : Type*} {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The gauge action on a colour field**: `(g v)(x) = g(x) v(x)`. -/
noncomputable def gaugeField (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) : X × κ → ℂ :=
  fun p ↦ ((g p.1 : 𝔼 →L[ℂ] 𝔼) (euclideanField v p.1)) p.2

theorem euclideanField_gaugeField (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (x : X) :
    euclideanField (gaugeField g v) x = (g x : 𝔼 →L[ℂ] 𝔼) (euclideanField v x) := by
  ext i
  rfl

omit [Fintype κ] in
theorem eq_of_euclideanField_eq {v w : X × κ → ℂ}
    (h : ∀ x, euclideanField v x = euclideanField w x) : v = w := by
  funext p
  have := congrArg (fun φ : 𝔼 ↦ φ p.2) (h p.1)
  exact this

theorem gaugeField_inv_gaugeField (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) :
    gaugeField g⁻¹ (gaugeField g v) = v := by
  refine eq_of_euclideanField_eq fun x ↦ ?_
  rw [euclideanField_gaugeField, euclideanField_gaugeField, Pi.inv_apply,
    coe_unitary_inv_apply_apply]

theorem gaugeField_gaugeField_inv (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) :
    gaugeField g (gaugeField g⁻¹ v) = v := by
  refine eq_of_euclideanField_eq fun x ↦ ?_
  rw [euclideanField_gaugeField, euclideanField_gaugeField, Pi.inv_apply,
    coe_unitary_apply_inv_apply]

theorem norm_euclideanField_gaugeField (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (x : X) : ‖euclideanField (gaugeField g v) x‖ = ‖euclideanField v x‖ := by
  rw [euclideanField_gaugeField, Unitary.norm_map]

theorem exists_ne_zero_of_gaugeField_ne_zero (g : X → unitary (𝔼 →L[ℂ] 𝔼)) {v : X × κ → ℂ}
    {p : X × κ} (h : gaugeField g v p ≠ 0) : ∃ j, v (p.1, j) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  have : euclideanField v p.1 = 0 := by
    ext j
    exact hall j
  simp only [gaugeField, this, map_zero, PiLp.zero_apply]

variable [Fintype X]

/-- **The weighted pairings are gauge invariant.** -/
theorem sum_weight_star_gaugeField_mul (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (w : X → ℂ)
    (u v : X × κ → ℂ) :
    ∑ p, w p.1 * (star (gaugeField g u p) * gaugeField g v p) =
      ∑ p, w p.1 * (star (u p) * v p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only
  rw [← mul_sum, ← mul_sum]
  congr 1
  have h1 : ∀ φ ψ : 𝔼, ∑ i, star (φ i) * ψ i = inner ℂ φ ψ := fun φ ψ ↦ by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, RCLike.star_def]; ring
  have e1 := h1 (euclideanField (gaugeField g u) x) (euclideanField (gaugeField g v) x)
  have e2 := h1 (euclideanField u x) (euclideanField v x)
  simp only [euclideanField] at e1 e2
  rw [e1, e2, ← euclideanField, ← euclideanField, euclideanField_gaugeField,
    euclideanField_gaugeField, Unitary.inner_map_map]
  rfl

theorem star_gaugeField_dotProduct (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (u v : X × κ → ℂ) :
    star (gaugeField g u) ⬝ᵥ gaugeField g v = star u ⬝ᵥ v := by
  have := sum_weight_star_gaugeField_mul g (fun _ ↦ 1) u v
  simp only [one_mul] at this
  simpa [dotProduct] using this

theorem star_dotProduct_gaugeField (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (w v : X × κ → ℂ) :
    star w ⬝ᵥ gaugeField g v = star (gaugeField g⁻¹ w) ⬝ᵥ v := by
  conv_lhs => rw [← gaugeField_gaugeField_inv g w]
  exact star_gaugeField_dotProduct g _ v

theorem sum_norm_gaugeField_sq_mul (g : X → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (w : X → ℝ) : ∑ p, ‖gaugeField g v p‖ ^ 2 * w p.1 = ∑ p, ‖v p‖ ^ 2 * w p.1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only
  rw [← sum_mul, ← sum_mul]
  congr 1
  have h := norm_euclideanField_gaugeField g v x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at h
  exact h

/-- Vectors with the same pairings are equal. -/
theorem eq_of_forall_star_dotProduct_eq {Z : Type*} [Fintype Z] [DecidableEq Z] {x y : Z → ℂ}
    (h : ∀ w, star w ⬝ᵥ x = star w ⬝ᵥ y) : x = y := by
  funext p
  have := h (Pi.single p 1)
  simpa [single_dotProduct] using this

end Field

/-! ### The lattice operators -/

section Lattice

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The gauge transformation of a gauge field, `U^g(x, μ) = g(x) U(x, μ) g(x + e_μ)⁻¹`. -/
noncomputable abbrev gaugeLink (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼) :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U

/-- The gauge transformation of an averaging kernel, `M^g(c, y) = g(c) M(c, y) g(y)⁻¹`. -/
noncomputable def gaugeKernel (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) :
    (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼 :=
  fun c y ↦ (g c : 𝔼 →L[ℂ] 𝔼) * M c y * ((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼))

/-- **Covariance of the covariant difference.** -/
theorem torusDiffMatrix_gaugeTransform_mulVec (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) × κ → ℂ) :
    torusDiffMatrix (gaugeLink g U) *ᵥ gaugeField g v =
      gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) (torusDiffMatrix U *ᵥ v) := by
  refine eq_of_euclideanField_eq fun b ↦ ?_
  obtain ⟨x, μ⟩ := b
  rw [euclideanField_gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1),
    euclideanField_torusDiffMatrix_mulVec, euclideanField_torusDiffMatrix_mulVec,
    euclideanField_gaugeField, euclideanField_gaugeField]
  simp only [gaugeLink, gaugeTransform_apply, LatticeLink.target_mk, coe_unitary_mul_apply,
    coe_unitary_inv_apply_apply, map_sub]

/-- **Covariance of the kernel averaging.** -/
theorem cellKernelMatrix_gaugeKernel_mulVec (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (v : (ι → ZMod n) × κ → ℂ) :
    cellKernelMatrix L k Ω (gaugeKernel g M) *ᵥ gaugeField g v =
      gaugeField g (cellKernelMatrix L k Ω M *ᵥ v) := by
  refine eq_of_euclideanField_eq fun c ↦ ?_
  rw [euclideanField_cellKernelMatrix_mulVec, euclideanField_gaugeField,
    euclideanField_cellKernelMatrix_mulVec, map_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [euclideanField_gaugeField]
  simp only [gaugeKernel, mul_apply_eq_comp, coe_unitary_inv_apply_apply]

/-- **Covariance of the multiscale operator** (T. Bałaban, CMP 99 (1985) (3.31)–(3.33)):
`B_{U^g, M^g} (g v) = g (B_{U, M} v)`. -/
theorem multiscaleOperator_gaugeTransform_mulVec (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (a : ℝ) (v : (ι → ZMod n) × κ → ℂ) :
    multiscaleOperator L k Ω (gaugeLink g U) (cellKernelMatrix L k Ω (gaugeKernel g M)) a *ᵥ
        gaugeField g v =
      gaugeField g (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ v) := by
  refine eq_of_forall_star_dotProduct_eq fun w ↦ ?_
  set w₀ := gaugeField g⁻¹ w
  have hw : w = gaugeField g w₀ := (gaugeField_gaugeField_inv g w).symm
  calc star w ⬝ᵥ (multiscaleOperator L k Ω (gaugeLink g U)
        (cellKernelMatrix L k Ω (gaugeKernel g M)) a *ᵥ gaugeField g v)
      = star (gaugeField g w₀) ⬝ᵥ (multiscaleOperator L k Ω (gaugeLink g U)
        (cellKernelMatrix L k Ω (gaugeKernel g M)) a *ᵥ gaugeField g v) := by rw [← hw]
    _ = star w₀ ⬝ᵥ (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ v) := by
        rw [star_dotProduct_multiscaleOperator_mulVec, star_dotProduct_multiscaleOperator_mulVec,
          torusDiffMatrix_gaugeTransform_mulVec, torusDiffMatrix_gaugeTransform_mulVec,
          star_gaugeField_dotProduct, cellKernelMatrix_gaugeKernel_mulVec,
          cellKernelMatrix_gaugeKernel_mulVec,
          sum_weight_star_gaugeField_mul g (fun c ↦ (cellWeight L k Ω a c : ℂ))]
    _ = _ := by rw [star_dotProduct_gaugeField]

omit [DecidableEq κ] in
/-- **The axial transports are conjugated by the frames at the corner and at the site.** -/
theorem layerTransport_gaugeTransform {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (x : ι → ZMod n) :
    layerTransport o L k Ω (gaugeLink g U) x =
      g (layerCorner L k Ω x) * layerTransport o L k Ω U x * (g x)⁻¹ := by
  rw [layerTransport, pathHolonomy_gaugeTransform, ← layerTransport]
  congr 3
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  funext μ
  simp

omit [DecidableEq κ] in
/-- **An averaging kernel stays one under gauge transformations.** -/
theorem IsAveragingKernel.gaugeKernel {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) :
    IsAveragingKernel o L k Ω (gaugeLink g U) (gaugeKernel g M) δ where
  norm_le c y := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [Multiscale.gaugeKernel, mul_apply_eq_comp, Unitary.norm_map, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hM.norm_le c y) (norm_nonneg _)).trans
        (by rw [one_mul, Unitary.norm_map]))
  near c hc := by
    obtain ⟨W, hW⟩ := hM.near c hc
    refine ⟨g c * W * (g c)⁻¹, fun y hy ↦ ?_⟩
    have e : Multiscale.gaugeKernel g M c y - ((g c * W * (g c)⁻¹ : unitary _) :
        𝔼 →L[ℂ] 𝔼) * ((layerTransport o L k Ω (gaugeLink g U) y : unitary _) : 𝔼 →L[ℂ] 𝔼) =
        (g c : 𝔼 →L[ℂ] 𝔼) * (M c y - (W : 𝔼 →L[ℂ] 𝔼) *
          ((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼)) *
            (((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) := by
      rw [layerTransport_gaugeTransform ho ho', hy]
      have hgc : (((g c)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) * (g c : 𝔼 →L[ℂ] 𝔼) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
      simp only [Multiscale.gaugeKernel, Submonoid.coe_mul, mul_sub, sub_mul, mul_assoc]
      congr 1
      rw [← mul_assoc ((((g c)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)), hgc, one_mul]
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    have h1 : ‖(g c : 𝔼 →L[ℂ] 𝔼)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [Unitary.norm_map, one_mul]
    have h2 : ‖(((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [Unitary.norm_map, one_mul]
    calc ‖(g c : 𝔼 →L[ℂ] 𝔼)‖ * ‖M c y - (W : 𝔼 →L[ℂ] 𝔼) *
          ((layerTransport o L k Ω U y : unitary _) : 𝔼 →L[ℂ] 𝔼)‖ *
          ‖(((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤ 1 * δ * 1 :=
          mul_le_mul (mul_le_mul h1 (hW y hy) (norm_nonneg _) zero_le_one) h2 (norm_nonneg _)
            (by have := (norm_nonneg _).trans (hW y hy); positivity)
      _ = δ := by ring

/-- **The weighted local norm is gauge invariant.** -/
theorem localNorm_gaugeTransform (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ρ : (ι → ZMod n) → ℝ) (δ : ℝ)
    (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
    localNorm L k Ω (gaugeLink g U) ρ δ (gaugeField g u) x = localNorm L k Ω U ρ δ u x := by
  simp only [localNorm, torusDiffMatrix_gaugeTransform_mulVec, norm_euclideanField_gaugeField]

end Lattice

/-! ### The bootstrap step in a local gauge -/

section GaugeStep

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The bootstrap step at one site in a local gauge**: `localNorm_le_of_comparison` for the field,
the source, the gauge field and the kernel transformed by a gauge `g` in which the field is regular
near the site. -/
theorem localNorm_le_of_comparison_gauge (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (3 * comparisonRadius (Fintype.card ι) L) * L ≤ ϱ) (hϱ1 : 1 < ϱ) (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1)) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n)
    (hu : ∀ z, comparisonCutoff L x (layer k Ω x) z ≠ 0 → ∀ i,
      (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) (z, i) = f (z, i))
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    {K₂ γ₂ K₁ γ₁ A : ℝ} (hb₂ : ∀ m, IsScaleBounded ι a K₂ γ₂ L (L ^ m) m) (hK₂ : 0 ≤ K₂)
    (hγ₂ : 0 < γ₂) (hb₁ : ∀ m, IsScaleDiffBounded ι a K₁ γ₁ L (L ^ m) m) (hK₁ : 0 ≤ K₁)
    (hγ₁ : 0 < γ₁) (hA : 0 ≤ A)
    (hA₁ : 2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ Fintype.card ι ≤ A)
    (hA₂ : 2 * K₂ * (Fintype.card ι).factorial / γ₂ ^ Fintype.card ι ≤ A)
    (hA₃ : 2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ Fintype.card ι ≤ A)
    (hA₄ : 2 * K₁ * (Fintype.card ι).factorial / γ₁ ^ Fintype.card ι ≤ A)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (hgreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖(gaugeLink g U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω x)
    (hgdiv : ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L *
      (L : ℝ) ^ layer k Ω x → ‖linkDivergence (gaugeLink g U) z‖ ≤
        α / ((L : ℝ) ^ layer k Ω x) ^ 2)
    {N : ℝ} (hN : ∀ y, localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c)
      (cellSites_nonempty hc)) (ε / 2) u y ≤ N) :
    localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) (ε / 2)
        u x ≤
      (1 + Fintype.card ι) * Fintype.card κ * (A * sourceConst (Fintype.card ι) L a ε C) * m₀ +
        ((1 + Fintype.card ι) * Fintype.card κ * perturbConst (Fintype.card ι) L a * A +
          Fintype.card ι) * (α + δ) *
          (Real.exp (ε / 2 * (3 * comparisonRadius (Fintype.card ι) L * L)) * (L : ℝ) ^ 2) *
            N := by
  set F := cellSites L k Ω c
  set hF := cellSites_nonempty hc
  set ρ := infLayerDist L k Ω F hF
  set U' := gaugeLink g U
  have hM' := hM.gaugeKernel ho ho' g
  have hfc' : ∀ p, gaugeField g f p ≠ 0 → layerCorner L k Ω p.1 = c := fun p hp ↦ by
    obtain ⟨j, hj⟩ := exists_ne_zero_of_gaugeField_ne_zero g hp
    exact hfc (p.1, j) hj
  have hm' : ∀ z, ‖euclideanField (gaugeField g f) z‖ ≤ m₀ := fun z ↦ by
    rw [norm_euclideanField_gaugeField]; exact hm z
  have hu' : ∀ z, comparisonCutoff L x (layer k Ω x) z ≠ 0 → ∀ i,
      (multiscaleOperator L k Ω U' (cellKernelMatrix L k Ω (gaugeKernel g M)) a *ᵥ
        gaugeField g u) (z, i) = gaugeField g f (z, i) := fun z hz i ↦ by
    rw [multiscaleOperator_gaugeTransform_mulVec]
    have : euclideanField (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) z =
        euclideanField f z := by
      ext j; exact hu z hz j
    simp only [gaugeField, this]
  have hfs : ∑ p, ‖gaugeField g f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 =
      ∑ p, ‖f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 :=
    sum_norm_gaugeField_sq_mul g f fun z ↦ layerScale L k Ω z ^ 2
  have hR1' : ∀ (D₀ : ℝ) (w : (ι → ZMod n) × κ → ℂ),
      (∀ p, w p ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF p.1) →
      ‖star w ⬝ᵥ gaugeField g u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ p, ‖w p‖ ^ 2 * layerScale L k Ω p.1 ^ 2) *
          Real.sqrt (∑ p, ‖gaugeField g f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2)) :=
    fun D₀ w hw ↦ by
      rw [star_dotProduct_gaugeField, hfs]
      refine (hR1 D₀ (gaugeField g⁻¹ w) fun p hp ↦ ?_).trans (le_of_eq ?_)
      · obtain ⟨j, hj⟩ := exists_ne_zero_of_gaugeField_ne_zero g⁻¹ hp
        exact hw (p.1, j) hj
      · rw [sum_norm_gaugeField_sq_mul g⁻¹ w fun z ↦ layerScale L k Ω z ^ 2]
  have hR2' : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U' *ᵥ gaugeField g u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) *
          Real.sqrt (∑ p, ‖gaugeField g f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2)) :=
    fun D₀ h hh ↦ by
      rw [torusDiffMatrix_gaugeTransform_mulVec, star_dotProduct_gaugeField, hfs]
      refine (hR2 D₀ _ fun b hb ↦ ?_).trans (le_of_eq ?_)
      · obtain ⟨j, hj⟩ := exists_ne_zero_of_gaugeField_ne_zero _ hb
        exact hh (b.1, j) hj
      · have e := sum_norm_gaugeField_sq_mul (fun b : (ι → ZMod n) × ι ↦ g b.1)⁻¹ h
          fun _ ↦ (1 : ℝ)
        simp only [mul_one] at e
        rw [e]
  have hN' : ∀ z, localNorm L k Ω U' ρ (ε / 2) (gaugeField g u) z ≤ N := fun z ↦ by
    rw [localNorm_gaugeTransform]; exact hN z
  have h := localNorm_le_of_comparison hgeom hsep hϱ hϱ1 hL ha hε hC hϱε ho U'
    hM' hδ hc hfc' hm' x hu' hR1' hR2' hb₂ hK₂ hγ₂ hb₁ hK₁ hγ₁ hA hA₁ hA₂ hA₃ hA₄
    hα hα1 hgreg hgdiv hN'
  rwa [localNorm_gaugeTransform] at h

end GaugeStep

/-! ### (3.42) near the trivial field -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The first two bounds of (3.42) under the regularity condition (3.35)** (T. Bałaban,
CMP 99 (1985) (3.42) and Corollaries 3.5–3.6; in units of the fine spacing). For odd `L ≥ 3`,
`a > 0` and a lower bound `γ > 0` of the cell averages there are `B`, `δ' > 0`, a separation `ϱ₀`
and `α₀ > 0` such that: on every torus `(ℤ/n)^ι` and multiscale geometry separated by `ϱ₀`, for
every averaging kernel `M` within `δ` of the axial cell sum whose averaging has lower bound `γ`,
and every gauge field which near each site `x`, in some gauge `g_x` (`gaugeLink`), has its links
within `3 R₀ ℓ(x)` within `α ℓ(x)⁻¹` of `1` and its divergence there within `α ℓ(x)⁻²` of `0`,
`α + δ ≤ α₀`, the multiscale
covariant Green function `G'(U) = B_U⁻¹` satisfies, for `f` supported on the cell of a corner `c`
with `‖f‖ ≤ m₀`,

  `‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀`,  `‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`,

`ρ` the layer distance to the cell; at every site, including those whose neighbourhoods cross
layers. -/
theorem exists_norm_inv_multiscaleOperator_cellKernel_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B δ' ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  classical
  obtain ⟨ε, C, hε, hε1, hC, hdec⟩ :=
    exists_norm_star_dotProduct_inv_multiscaleOperator_le ι κ a ha.le hγ
  obtain ⟨K₂, γ₂, hK₂, hγ₂, hb₂⟩ := exists_isScaleBounded ι hL hLo ha
  obtain ⟨K₁, γ₁, hK₁, hγ₁, hb₁⟩ := exists_isScaleDiffBounded ι hL hLo ha
  set d := Fintype.card ι
  set κc := Fintype.card κ
  set R := comparisonRadius d L
  set A := max (max (2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ d) (2 * K₂ * d.factorial / γ₂ ^ d))
    (max (2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ d) (2 * K₁ * d.factorial / γ₁ ^ d))
  have hA : 0 ≤ A := le_max_of_le_left (le_max_of_le_left (by positivity))
  set s := sourceConst d L a ε C
  have hs : 0 ≤ s := sourceConst_nonneg d L a ε C hC
  set P := perturbConst d L a
  have hP : 0 ≤ P := by simp only [P, perturbConst]; positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hR := comparisonRadius_pos d L
  set ϱ₀ := 2 * (3 * R) * L + 2 * ((d + 2) * Real.log L) / ε + 2
  set Θ := ((1 + d) * κc * P * A + d) *
    (Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2)
  have hΘ : 0 ≤ Θ := by positivity
  set α₀ := min 1 (1 / (2 * (Θ + 1)))
  have hα₀ : 0 < α₀ := lt_min one_pos (by positivity)
  set B := 2 * ((1 + d) * κc * (A * s))
  refine ⟨B, ε / 2, ϱ₀, α₀, by positivity, half_pos hε, hα₀,
    fun n _ k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ hloc c hc f m₀ hfc hm x ↦ ?_⟩
  have hϱ : 2 * (3 * R) * L ≤ ϱ₀ := by
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    simp only [ϱ₀]; linarith
  have hϱ1 : 1 < ϱ₀ := by
    have : 0 ≤ 2 * (3 * R) * L := by positivity
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    simp only [ϱ₀]; linarith
  have hϱε : ((d : ℝ) + 2) * Real.log L ≤ ε / 2 * (ϱ₀ - 1) := by
    have h1 : ε / 2 * (2 * ((d + 2) * Real.log L) / ε) = (d + 2) * Real.log L := by
      field_simp
    have h2 : 0 ≤ ε / 2 * (2 * (3 * R) * L + 1) := by positivity
    have : ε / 2 * (ϱ₀ - 1) = ε / 2 * (2 * ((d + 2) * Real.log L) / ε) +
        ε / 2 * (2 * (3 * R) * L + 1) := by simp only [ϱ₀]; ring
    rw [this, h1]
    linarith
  have hα1 : α ≤ 1 := by linarith [min_le_left 1 (1 / (2 * (Θ + 1)))]
  have hαδΘ : (α + δ) * Θ ≤ 1 / 2 := by
    have h1 : α + δ ≤ 1 / (2 * (Θ + 1)) := hαδ.trans (min_le_right _ _)
    have h2 : (α + δ) * Θ ≤ 1 / (2 * (Θ + 1)) * Θ :=
      mul_le_mul_of_nonneg_right h1 hΘ
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  -- the solution
  set F := cellSites L k Ω c
  have hF := cellSites_nonempty hc
  have hfF : ∀ y, f y ≠ 0 → y.1 ∈ F := fun y hy ↦ mem_filter.2 ⟨mem_univ _, hfc y hy⟩
  set Bm := multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a
  have hunit : IsUnit Bm := by
    have hL0 : 0 < L := hgeom.one_le
    exact isUnit_of_sum_mul_norm_sq_le
      (Γ := fun b ↦ γ / layerScale L k Ω b.1 ^ 2)
      (fun b ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 b.1; positivity)
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hgeom.nested
        hgeom.block ha.le hQ.cell)
  set u := Bm⁻¹ *ᵥ f
  have hu : Bm *ᵥ u = f := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hunit),
      one_mulVec]
  have hR1 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ F hF f hfF D₀).1
  have hR2 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ F hF f hfF D₀).2
  -- the bootstrap
  set ρ := infLayerDist L k Ω F hF
  set c₁ := (1 + d) * κc * (A * s)
  set θ := ((1 + d) * κc * P * A + d) * (α + δ) * (Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2)
  have hθ : θ ≤ 1 / 2 := by
    have : θ = (α + δ) * Θ := by simp only [θ, Θ]; ring
    rw [this]; exact hαδΘ
  have hstep : ∀ N, (∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ N) →
      ∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ c₁ * m₀ + θ * N := fun N hN y ↦ by
    obtain ⟨g, hgreg, hgdiv⟩ := hloc y
    have h := localNorm_le_of_comparison_gauge hgeom hsep hϱ hϱ1 hL ha hε.le hC hϱε ho ho' U
      hM hδ hc hfc hm y (fun z _ i ↦ congrFun hu (z, i)) hR1 hR2 (fun m ↦ hb₂ m) hK₂ hγ₂
      (fun m ↦ hb₁ m) hK₁ hγ₁ hA
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      hα hα1 g hgreg hgdiv hN
    calc localNorm L k Ω U ρ (ε / 2) u y ≤ _ := h
      _ = c₁ * m₀ + θ * N := by simp only [c₁, θ]; ring
  obtain ⟨h1, h2⟩ := bounds_of_localNorm_step hgeom.one_le U ρ (ε / 2) u hθ hstep x
  refine ⟨h1.trans (le_of_eq ?_), fun μ ↦ (h2 μ).trans (le_of_eq ?_)⟩ <;> simp only [B, c₁] <;> ring

/-- **The first two bounds of (3.42) near the trivial field in the gauge of the field**
(T. Bałaban, CMP 99 (1985) Corollary 3.5): the case `g_x = 1` of
`exists_norm_inv_multiscaleOperator_cellKernel_le`. -/
theorem exists_norm_inv_multiscaleOperator_cellKernel_le_of_global [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B δ' ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ (x : ι → ZMod n) (l : LatticeLink (ι → ZMod n) ι), torusDist x l.site ≤
        3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖(U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          α / (L : ℝ) ^ layer k Ω x) →
      (∀ x z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
        ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, h⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL hLo ha hγ
  refine ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, fun n _ k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ
    hUreg hUdiv ↦ h n k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ fun x ↦ ⟨1, ?_, ?_⟩⟩
  · simpa [gaugeLink, gaugeTransform_one] using hUreg x
  · simpa [gaugeLink, gaugeTransform_one] using hUdiv x

end Main

end LatticeGauge.Multiscale
