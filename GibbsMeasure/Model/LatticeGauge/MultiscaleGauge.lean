/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeInterior
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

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

**Scalar value and covariant-gradient bounds under (3.35)**
(`exists_norm_inv_multiscaleOperator_cellKernel_le`; CMP 99 Corollaries 3.5–3.6):
if near every site `x`, in some gauge `g_x`, the links are within
`α ℓ(x)⁻¹` of `1` and the divergence within `α ℓ(x)⁻²` of `0`, the first two bounds of (3.42)
hold for `G'(U)` for every `L ≥ 2`, by local heat estimates and weighted absorption
with the step at `x` taken in the gauge `g_x`.
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_global` is the case `g_x = 1`.
The local step is `localNorm_le_of_torusCutoff`; its patch energies and mass decay come from
`MultiscaleGaugeHeat`. The mixed Landau endpoint remains owed
in lgt `docs/ym/Divergences.md`, row REG-X.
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

/-- The gauge action in adjoint colour coordinates is the original conjugation action. -/
theorem gaugeField_adjointColour [DecidableEq κ] {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (g : X → unitary A) (Y : X → selfAdjoint A) :
    gaugeField (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) =
      fun p ↦ (b.repr (selfAdjoint.unitaryConjLinear (g p.1) (Y p.1)) p.2 : ℂ) := by
  refine eq_of_euclideanField_eq fun x ↦ ?_
  rw [euclideanField_gaugeField]
  exact selfAdjoint.adjointColour_toLp b hτ hb (g x) (Y x)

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
theorem eq_of_forall_star_dotProduct_eq {Z : Type*} [Fintype Z] {x y : Z → ℂ}
    (h : ∀ w, star w ⬝ᵥ x = star w ⬝ᵥ y) : x = y := by
  classical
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

/-- Gauge covariance of the source divergence. The source is transformed at its initial
site, so the mixed scalar equation can be read in each local gauge without estimating
its divergence or cutting the source into cells. -/
theorem conjTranspose_torusDiffMatrix_gaugeTransform_mulVec
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (h : ((ι → ZMod n) × ι) × κ → ℂ) :
    (torusDiffMatrix (gaugeLink g U))ᴴ *ᵥ gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) h =
      gaugeField g ((torusDiffMatrix U)ᴴ *ᵥ h) := by
  refine eq_of_forall_star_dotProduct_eq fun w ↦ ?_
  let w₀ := gaugeField g⁻¹ w
  have hw : gaugeField g w₀ = w := gaugeField_gaugeField_inv g w
  calc
    _ = star (torusDiffMatrix (gaugeLink g U) *ᵥ gaugeField g w₀) ⬝ᵥ
        gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) h := by
      rw [hw, star_dotProduct_conjTranspose_mulVec]
    _ = star (torusDiffMatrix U *ᵥ w₀) ⬝ᵥ h := by
      rw [torusDiffMatrix_gaugeTransform_mulVec, star_gaugeField_dotProduct]
    _ = star w₀ ⬝ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h) := by
      rw [star_dotProduct_conjTranspose_mulVec]
    _ = star w ⬝ᵥ gaugeField g ((torusDiffMatrix U)ᴴ *ᵥ h) := by
      rw [← hw, star_gaugeField_dotProduct]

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

/-- The actual averaging term is gauge covariant for every scalar cell weight. -/
theorem cellKernelMatrix_mass_gaugeTransform_mulVec
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (W : (ι → ZMod n) → ℝ) (v : (ι → ZMod n) × κ → ℂ) :
    let Q := cellKernelMatrix L k Ω M
    let Qg := cellKernelMatrix L k Ω (gaugeKernel g M)
    (Qgᴴ * diagonal (fun z ↦ (W z.1 : ℂ)) * Qg) *ᵥ gaugeField g v =
      gaugeField g ((Qᴴ * diagonal (fun z ↦ (W z.1 : ℂ)) * Q) *ᵥ v) := by
  have hform (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (w v : (ι → ZMod n) × κ → ℂ) :
      star w ⬝ᵥ ((Qᴴ * diagonal (fun z ↦ (W z.1 : ℂ)) * Q) *ᵥ v) =
        ∑ z, (W z.1 : ℂ) * (star ((Q *ᵥ w) z) * (Q *ᵥ v) z) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    exact sum_congr rfl fun z _ ↦ by ring
  dsimp only
  refine eq_of_forall_star_dotProduct_eq fun w ↦ ?_
  let w₀ := gaugeField g⁻¹ w
  have hw : w = gaugeField g w₀ := (gaugeField_gaugeField_inv g w).symm
  calc
    _ = star (gaugeField g w₀) ⬝ᵥ
        ((cellKernelMatrix L k Ω (gaugeKernel g M))ᴴ *
          diagonal (fun z ↦ (W z.1 : ℂ)) * cellKernelMatrix L k Ω (gaugeKernel g M)) *ᵥ
            gaugeField g v := by rw [← hw]
    _ = star w₀ ⬝ᵥ
        ((cellKernelMatrix L k Ω M)ᴴ * diagonal (fun z ↦ (W z.1 : ℂ)) *
          cellKernelMatrix L k Ω M) *ᵥ v := by
      rw [hform, hform, cellKernelMatrix_gaugeKernel_mulVec,
        cellKernelMatrix_gaugeKernel_mulVec]
      exact sum_weight_star_gaugeField_mul g (fun z ↦ (W z : ℂ)) _ _
    _ = _ := by rw [star_dotProduct_gaugeField]

/-- Gauge covariance of the scalar operator for arbitrary cell weights. -/
theorem multiscaleOperatorW_gaugeTransform_mulVec
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (W : (ι → ZMod n) → ℝ)
    (v : (ι → ZMod n) × κ → ℂ) :
    multiscaleOperatorW (gaugeLink g U) (cellKernelMatrix L k Ω (gaugeKernel g M)) W *ᵥ
        gaugeField g v =
      gaugeField g (multiscaleOperatorW U (cellKernelMatrix L k Ω M) W *ᵥ v) := by
  rw [multiscaleOperatorW, multiscaleOperatorW, add_mulVec, add_mulVec]
  rw [← mulVec_mulVec, torusDiffMatrix_gaugeTransform_mulVec,
    conjTranspose_torusDiffMatrix_gaugeTransform_mulVec,
    cellKernelMatrix_mass_gaugeTransform_mulVec]
  simp only [← mulVec_mulVec]
  exact funext fun p ↦ (congrArg (fun z : 𝔼 ↦ z p.2)
    ((g p.1 : 𝔼 →L[ℂ] 𝔼).map_add _ _)).symm

/-- **Covariance of the multiscale operator** (T. Bałaban, CMP 99 (1985) (3.31)–(3.33)):
`B_{U^g, M^g} (g v) = g (B_{U, M} v)`. -/
theorem multiscaleOperator_gaugeTransform_mulVec (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (a : ℝ) (v : (ι → ZMod n) × κ → ℂ) :
    multiscaleOperator L k Ω (gaugeLink g U) (cellKernelMatrix L k Ω (gaugeKernel g M)) a *ᵥ
        gaugeField g v =
      gaugeField g (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ v) :=
  multiscaleOperatorW_gaugeTransform_mulVec g U M (cellWeight L k Ω a) v

/-- The full mixed scalar equation in the original gauge and its induced adjoint colour gauge. -/
theorem multiscaleOperatorW_gaugeTransform_eq_conjTranspose_adjointColour
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (g : (ι → ZMod n) → unitary A) (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A) :
    let R := selfAdjoint.adjointColour b τ hτ hb
    let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
    multiscaleOperatorW (R ∘ U) (cellKernelMatrix L k Ω M) W *ᵥ u =
        (torusDiffMatrix (R ∘ U))ᴴ *ᵥ (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) →
      multiscaleOperatorW (R ∘ Ug)
          (cellKernelMatrix L k Ω (gaugeKernel (R ∘ g) M)) W *ᵥ gaugeField (R ∘ g) u =
        (torusDiffMatrix (R ∘ Ug))ᴴ *ᵥ
          (fun p ↦ (b.repr (selfAdjoint.unitaryConjLinear (g p.1.1) (Y p.1)) p.2 : ℂ)) := by
  let R := selfAdjoint.adjointColour b τ hτ hb
  let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
  change multiscaleOperatorW (R ∘ U) (cellKernelMatrix L k Ω M) W *ᵥ u = _ → _
  intro hu
  have hconn : R ∘ Ug = gaugeLink (R ∘ g) (R ∘ U) :=
    map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) R g U
  rw [hconn, multiscaleOperatorW_gaugeTransform_mulVec, hu]
  have hcoords := gaugeField_adjointColour b τ hτ hb
    (fun z : (ι → ZMod n) × ι ↦ g z.1) Y
  have hdiv := conjTranspose_torusDiffMatrix_gaugeTransform_mulVec (R ∘ g) (R ∘ U)
    (fun p ↦ (b.repr (Y p.1) p.2 : ℂ))
  rw [show (fun z : (ι → ZMod n) × ι ↦ (R ∘ g) z.1) =
      R ∘ (fun z : (ι → ZMod n) × ι ↦ g z.1) from rfl, hcoords] at hdiv
  exact hdiv.symm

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

omit [DecidableEq κ] in
/-- The energy of each individual cell is gauge invariant. -/
theorem cellEnergy_gaugeTransform (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) :
    cellEnergy L k Ω (gaugeLink g U) c (euclideanField (gaugeField g v)) =
      cellEnergy L k Ω U c (euclideanField v) := by
  classical
  unfold cellEnergy
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun μ _ ↦ ?_
  split_ifs
  · rw [← euclideanField_torusDiffMatrix_mulVec,
      torusDiffMatrix_gaugeTransform_mulVec, norm_euclideanField_gaugeField,
      euclideanField_torusDiffMatrix_mulVec]
  · rfl

/-- Cell coercivity is preserved by a gauge transformation of a contracting kernel. -/
theorem IsCellAverage.gaugeKernel
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {a γ : ℝ}
    (hQ : IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ)
    (hM : ∀ c x, ‖M c x‖ ≤ 1) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) :
    IsCellAverage L k Ω (gaugeLink g U)
      (cellKernelMatrix L k Ω (Multiscale.gaugeKernel g M)) a γ := by
  refine ⟨fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h,
    norm_cellKernelMatrix_apply_le (fun c y v ↦ ?_), fun v c hc ↦ ?_⟩
  · simp only [Multiscale.gaugeKernel, mul_apply_eq_comp, Unitary.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (hM c y) (norm_nonneg _)).trans_eq
        (by rw [one_mul, Unitary.norm_map]))
  · let w := gaugeField g⁻¹ v
    have hw : gaugeField g w = v := gaugeField_gaugeField_inv g v
    have hn (z : ι → ZMod n) : ‖euclideanField w z‖ = ‖euclideanField v z‖ :=
      norm_euclideanField_gaugeField g⁻¹ v z
    have henergy : cellEnergy L k Ω U c (euclideanField w) =
        cellEnergy L k Ω (gaugeLink g U) c (euclideanField v) := by
      rw [← hw, cellEnergy_gaugeTransform]
    have hrow : ∑ i, ‖(cellKernelMatrix L k Ω M *ᵥ w) (c, i)‖ ^ 2 =
        ∑ i, ‖(cellKernelMatrix L k Ω (Multiscale.gaugeKernel g M) *ᵥ v) (c, i)‖ ^ 2 := by
      have he := congrArg (fun t : ℝ ↦ t ^ 2)
        (norm_euclideanField_gaugeField g (cellKernelMatrix L k Ω M *ᵥ w) c)
      rw [← cellKernelMatrix_gaugeKernel_mulVec, hw] at he
      symm
      simpa only [EuclideanSpace.norm_sq_eq, euclideanField] using he
    simpa only [hn, henergy, hrow] using hQ.cell w c hc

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

/-- The weighted bootstrap step from the actual equation, patch energies and mass decay.
This is the reduction of rs17 (51.18c) to the parity-free Hilbert estimates, with the
cell-volume factor already cancelled by the local heat theorem. -/
theorem localNorm_le_of_torusCutoff
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (3 * comparisonRadius (Fintype.card ι) L) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    {u f : (ι → ZMod n) × κ → ℂ}
    (hu : multiscaleOperator L k Ω U Q a *ᵥ u = f) {m₀ : ℝ}
    (hfc : ∀ z, f z ≠ 0 → layerCorner L k Ω z.1 = c)
    (hm : ∀ z, ‖euclideanField f z‖ ≤ m₀) (y : ι → ZMod n)
    {b b₁ b₂ K C α N : ℝ} (hb : 0 < b) (hbb₁ : b ≤ b₁) (hbb₂ : b ≤ b₂)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist y l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω y →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω y)
    (hdiv : ∀ z, torusDist y z ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω y →
      ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω y) ^ 2)
    (hpatch :
      let m := layerScale L k Ω y
      let P := univ.filter (fun z : ι → ZMod n ↦
        torusDist y z ≤ (4 * Fintype.card ι + 4) * m)
      let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y
      Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P), ‖u z‖ ^ 2) ≤
          K * m₀ * m ^ 2 * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b₂ * ρ)) ∧
        Real.sqrt (∑ z ∈ univ.filter (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) ≤
          K * m₀ * m * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b₂ * ρ)))
    (hmass : ∀ z, ‖euclideanField
      ((Qᴴ * diagonal (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Q) *ᵥ u) z‖ ≤
      C * m₀ * Real.exp (-(b₁ * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) z)))
    (hN : ∀ z, localNorm L k Ω U
      (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) b u z ≤ N) :
    let d := Fintype.card ι
    let E := Real.exp (b * (3 * comparisonRadius d L * L)) * (L : ℝ) ^ 2
    let H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
    let H₁ := Real.sqrt (15 * 20 ^ d) +
      6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
    localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) b u y ≤
      (K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + C) * E)) * m₀ +
        (((1 + 2 * d) * (1 + 5 * d) + d) * E) * α * N := by
  classical
  let d := Fintype.card ι
  let R := comparisonRadius d L
  let E := Real.exp (b * (3 * R * L)) * (L : ℝ) ^ 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
  let H₁ := Real.sqrt (15 * 20 ^ d) +
    6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
  let c₁ := K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + C) * E)
  let Θ := ((1 + 2 * d) * (1 + 5 * d) + d) * E
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm y)
  have hN0 : 0 ≤ N := (localNorm_nonneg U ρ b u hgeom.one_le y).trans (hN y)
  have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hRpatch : (4 * d + 4 : ℝ) ≤ 3 * R := by
    dsimp only [R, comparisonRadius]
    have hd : (0 : ℝ) ≤ d := by positivity
    have hdL : (0 : ℝ) ≤ d * L := by positivity
    linarith only [hd, hdL]
  let m := L ^ layer k Ω y
  have hmpos : 0 < m := pow_pos hgeom.one_le _
  have hscale : (m : ℝ) = layerScale L k Ω y := by simp only [m, layerScale, Nat.cast_pow]
  have hmn : m ≤ n := Nat.le_of_dvd (NeZero.pos n)
    ((pow_dvd_pow L (layer_le k Ω y)).trans hgeom.pow_dvd)
  let e := Real.exp (-(b * ρ y))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hnear (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      torusDist y z ≤ 3 * R * (L : ℝ) ^ layer k Ω y := by
    rw [← layerScale, ← hscale]
    exact hz.trans (mul_le_mul_of_nonneg_right hRpatch (by positivity))
  have hweight (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      Real.exp (-(b * ρ z)) ≤ E * e := by
    have hdist := (local_layers_radius hgeom.one_le hgeom.nested hsep
      (by have := comparisonRadius_pos d L; positivity) hϱ (hnear z hz)).2.2
    have hρ := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      (cellSites_nonempty hc) y z
    have hexp : Real.exp (-(b * ρ z)) ≤ Real.exp (b * (3 * R * L)) * e := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := le_abs_self (ρ y - ρ z)
      have hgap : ρ y - ρ z ≤ 3 * R * L := this.trans (hρ.trans hdist)
      linarith only [mul_le_mul_of_nonneg_left hgap hb.le]
    exact hexp.trans (by dsimp only [E]; gcongr; nlinarith [sq_nonneg (L - 1 : ℝ)])
  have hrate (t : ℝ) (hbt : b ≤ t) (z) :
      Real.exp (-(t * ρ z)) ≤ Real.exp (-(b * ρ z)) := by
    apply Real.exp_le_exp.2
    have := infLayerDist_nonneg (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) z
    dsimp only [ρ]
    nlinarith
  have hlocal := local_bounds_of_localNorm_le hgeom hsep hϱ U u
    (abs_infLayerDist_sub_infLayerDist_le (cellSites_nonempty hc)) hb.le hN y
  have hsums {X : Type _} [Fintype X] [DecidableEq X] (P : Finset X) (v : X × κ → ℂ) :
      ∑ z ∈ univ.filter (fun z : X × κ ↦ z.1 ∈ P), ‖v z‖ ^ 2 =
        ∑ z ∈ P, ‖euclideanField v z‖ ^ 2 := by
    calc
      _ = ∑ z, if z ∈ P then ∑ i, ‖v (z, i)‖ ^ 2 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ P <;> simp [hz]
      _ = ∑ z ∈ P, ∑ i, ‖v (z, i)‖ ^ 2 := by rw [← sum_filter]; simp
      _ = _ := by
        refine sum_congr rfl fun z _ ↦ ?_
        exact (EuclideanSpace.norm_sq_eq (euclideanField v z)).symm
  let P := univ.filter (fun z ↦ torusDist y z ≤ (4 * d + 4) * (m : ℝ))
  have hE₀ : Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2) ≤
      (K * m₀ * e) * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) ^ d) := by
    have hp := hpatch.1
    rw [← hscale] at hp
    change Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P),
      ‖u z‖ ^ 2) ≤ _ at hp
    rw [hsums] at hp
    refine hp.trans ?_
    calc
      _ ≤ K * m₀ * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) ^ d) * e := by
        gcongr
        exact hrate b₂ (hbb₂) y
      _ = _ := by ring
  have hE₁ : Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2) ≤
      (K * m₀ * e) * m * Real.sqrt ((m : ℝ) ^ d) := by
    have hp := hpatch.2
    rw [← hscale] at hp
    change Real.sqrt (∑ z ∈ univ.filter
      (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
      ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) ≤ _ at hp
    have heq : (∑ z ∈ univ.filter
        (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
        ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) =
        ∑ μ, ∑ z ∈ P, ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2 := by
      calc
        _ = ∑ z ∈ univ.filter (fun z : ((ι → ZMod n) × ι) × κ ↦
            z.1 ∈ univ.filter (fun z : (ι → ZMod n) × ι ↦ z.1 ∈ P)),
            ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2 := by simp only [mem_filter, mem_univ, true_and]
        _ = ∑ z ∈ univ.filter (fun z : (ι → ZMod n) × ι ↦ z.1 ∈ P),
            ‖euclideanField (torusDiffMatrix U *ᵥ u) z‖ ^ 2 := hsums _ _
        _ = _ := by
          rw [sum_filter, Fintype.sum_prod_type, sum_comm]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [← sum_filter]
          simp
    rw [heq] at hp
    refine hp.trans ?_
    calc
      _ ≤ K * m₀ * m * Real.sqrt ((m : ℝ) ^ d) * e := by
        gcongr
        exact hrate b₂ (hbb₂) y
      _ = _ := by ring
  have hfpatch (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField f z‖ ≤ E * m₀ * e := by
    by_cases hz0 : euclideanField f z = 0
    · rw [hz0, norm_zero]
      positivity
    · have hzmem : z ∈ cellSites L k Ω c := by
        by_contra hn
        apply hz0
        ext i
        have hzi : f (z, i) = 0 := by
          by_contra hi
          exact hn (mem_filter.2 ⟨mem_univ _, hfc (z, i) hi⟩)
        exact hzi
      have hw := hweight z hz
      rw [show ρ z = 0 from infLayerDist_eq_zero (cellSites_nonempty hc) hzmem,
        mul_zero, neg_zero, Real.exp_zero] at hw
      calc
        _ ≤ m₀ := hm z
        _ ≤ m₀ * (E * e) := by nlinarith only [mul_le_mul_of_nonneg_left hw hm₀]
        _ = _ := by ring
  have hmpatch (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField ((Qᴴ * diagonal
        (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ C * E * m₀ * e := by
    have hh := hmass z
    refine hh.trans ?_
    calc
      _ ≤ C * m₀ * Real.exp (-(b * ρ z)) :=
        mul_le_mul_of_nonneg_left (hrate b₁ hbb₁ z) (mul_nonneg hC hm₀)
      _ ≤ C * m₀ * (E * e) := by gcongr; exact hweight z hz
      _ = _ := by ring
  obtain ⟨h₀, h₁⟩ := norm_and_norm_torusDiffMatrix_le_of_scaled_torusCutoff hmpos hmn
    U Q (cellWeight L k Ω a) hu y hα hα1
    (show 0 ≤ N * E * e by positivity) (show 0 ≤ E * m₀ * e by positivity)
    (show 0 ≤ C * E * m₀ * e by positivity) (show 0 ≤ K * m₀ * e by positivity)
    (fun z hz μ ↦ by simpa only [hscale, layerScale] using hreg ⟨z, μ⟩ (hnear z hz))
    (fun z hz ↦ by simpa only [hscale, layerScale, linkDivergence] using hdiv z (hnear z hz))
    (fun z hz ↦ by
      have hh := hlocal.1 z (hnear z hz)
      rw [← layerScale, ← hscale] at hh
      exact hh.trans_eq (by dsimp only [E, e, R]; ring))
    (fun z hz μ ↦ by
      have hh := hlocal.2 z μ (hnear z hz)
      rw [← layerScale, ← hscale] at hh
      exact hh.trans_eq (by dsimp only [E, e, R]; ring))
    hfpatch hmpatch hE₀ hE₁
  let S := E * m₀ * e + C * E * m₀ * e + (1 + 5 * d) * α * (N * E * e)
  change ‖euclideanField u y‖ ≤ (m : ℝ) ^ 2 * (H₀ * (K * m₀ * e) + S) at h₀
  change ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤
    m * (H₁ * (K * m₀ * e) + 2 * S + α * (N * E * e)) at h₁
  have hsum := sum_le_sum fun μ (_ : μ ∈ univ) ↦ h₁ μ
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  change localNorm L k Ω U ρ b u y ≤ c₁ * m₀ + Θ * α * N
  rw [localNorm, ← hscale]
  calc
    _ ≤ Real.exp (b * ρ y) * ((H₀ * (K * m₀ * e) + S) +
        d * (H₁ * (K * m₀ * e) + 2 * S + α * (N * E * e))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add
      · apply (div_le_iff₀ (by positivity)).2
        simpa only [mul_comm] using h₀
      · apply (div_le_iff₀ (by exact_mod_cast hmpos)).2
        exact hsum.trans_eq (by ring)
    _ = Real.exp (b * ρ y) * ((c₁ * m₀ + Θ * α * N) * e) := by
      congr 1
      dsimp only [c₁, Θ, S]
      ring
    _ = c₁ * m₀ + Θ * α * N := by
      have hcancel : Real.exp (b * ρ y) * e = 1 := by
        dsimp only [e]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_left_comm, mul_assoc, hcancel, mul_one]

end GaugeStep

/-! ### (3.42) near the trivial field -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The scalar value and covariant-gradient bounds in (3.42)** under the regularity condition
(3.35) (T. Bałaban, CMP 99 (1985), Corollaries 3.5–3.6; in units of the fine spacing).
For every `L ≥ 2`,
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
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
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
  let d := Fintype.card ι
  let R := comparisonRadius d L
  obtain ⟨b₂, K, ϱ₂, hb₂, hK, henergy⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperator_le_of_cell ι κ hL a ha.le hγ
      (4 * d + 4) (by positivity)
  obtain ⟨b₁, C, ϱ₁, hb₁, hC, hmass⟩ :=
    exists_norm_cellKernelMatrix_mass_inv_multiscaleOperator_le_of_cell ι κ hL a ha.le hγ
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  let E := Real.exp (b * (3 * R * L)) * (L : ℝ) ^ 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
  let H₁ := Real.sqrt (15 * 20 ^ d) +
    6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
  let c₁ := K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + C) * E)
  let Θ := ((1 + 2 * d) * (1 + 5 * d) + d) * E
  have hΘ : 0 ≤ Θ := by dsimp only [Θ]; positivity
  let α₀ := min 1 (1 / (2 * (Θ + 1)))
  have hα₀ : 0 < α₀ := lt_min one_pos (by positivity)
  let ϱ₀ := max (max ϱ₁ ϱ₂) (2 * (3 * R) * L + 2)
  refine ⟨2 * c₁, b, ϱ₀, α₀, by dsimp only [c₁, H₀, H₁]; positivity, hb, hα₀,
    fun n _ k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ hloc c hc f m₀ hfc hm x ↦ ?_⟩
  have hsep₁ := fun j hj hjk z hz y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left ϱ₁ ϱ₂).trans (le_max_left _ _)) (by positivity))
      (hsep j hj hjk z hz y hy)
  have hsep₂ := fun j hj hjk z hz y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right ϱ₁ ϱ₂).trans (le_max_left _ _)) (by positivity))
      (hsep j hj hjk z hz y hy)
  have hϱ : 2 * (3 * R) * L ≤ ϱ₀ := by
    exact (by linarith : 2 * (3 * R) * L ≤ 2 * (3 * R) * L + 2).trans
      (le_max_right _ _)
  have hα1 : α ≤ 1 := by linarith [min_le_left 1 (1 / (2 * (Θ + 1)))]
  have hθ : Θ * α ≤ 1 / 2 := by
    have h1 : α ≤ 1 / (2 * (Θ + 1)) := by linarith [min_le_right 1 (1 / (2 * (Θ + 1)))]
    have h2 := mul_le_mul_of_nonneg_left h1 hΘ
    refine h2.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let u := (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f
  have hunit {V : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ]
      EuclideanSpace ℂ κ)} {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
      (hQ : IsCellAverage L k Ω V Q a γ) : IsUnit (multiscaleOperator L k Ω V Q a) :=
    isUnit_of_sum_mul_norm_sq_le (Γ := fun z ↦ γ / layerScale L k Ω z.1 ^ 2)
      (fun z ↦ by have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z.1; positivity)
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hgeom.one_le hgeom.nested
        hgeom.block ha.le hQ.cell)
  have hu : multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u = f := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hunit hQ)),
      one_mulVec]
  have hstep : ∀ N, (∀ y, localNorm L k Ω U ρ b u y ≤ N) →
      ∀ y, localNorm L k Ω U ρ b u y ≤ c₁ * m₀ + Θ * α * N := by
    intro N hN y
    obtain ⟨g, hgreg, hgdiv⟩ := hloc y
    let Ug : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := gaugeLink g U
    let Mg : (ι → ZMod n) → (ι → ZMod n) →
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ := gaugeKernel g M
    let Qg : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
      cellKernelMatrix L k Ω Mg
    let fg := gaugeField g f
    let ug := gaugeField g u
    have hQg : IsCellAverage L k Ω Ug Qg a γ := hQ.gaugeKernel hM.norm_le g
    have hfg (z) (hz : fg z ≠ 0) : layerCorner L k Ω z.1 = c := by
      obtain ⟨i, hi⟩ := exists_ne_zero_of_gaugeField_ne_zero g hz
      exact hfc (z.1, i) hi
    have hfgbound (z) : ‖euclideanField fg z‖ ≤ m₀ := by
      rw [norm_euclideanField_gaugeField]
      exact hm z
    have hug : multiscaleOperator L k Ω Ug Qg a *ᵥ ug = fg := by
      dsimp only [Ug, Qg, Mg, ug, fg]
      rw [multiscaleOperator_gaugeTransform_mulVec, hu]
    have huginv : (multiscaleOperator L k Ω Ug Qg a)⁻¹ *ᵥ fg = ug := by
      apply (mulVec_injective_iff_isUnit.2 (hunit hQg))
      rw [hug, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hunit hQg)),
        one_mulVec]
    have hpatch := henergy n k Ω Ug Qg hgeom hQg hsep₂ c hc fg m₀ hfg hfgbound y
    rw [huginv] at hpatch
    have hmassg := hmass n k Ω U M hgeom hM.norm_le hQ hsep₁ c hc f m₀ hfc hm
    have hlocalmass (z) : ‖euclideanField ((Qgᴴ * diagonal
        (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Qg) *ᵥ ug) z‖ ≤
        C * m₀ * Real.exp (-(b₁ * ρ z)) := by
      rw [cellKernelMatrix_mass_gaugeTransform_mulVec, norm_euclideanField_gaugeField]
      exact hmassg z
    rw [← localNorm_gaugeTransform g U ρ b u y]
    exact localNorm_le_of_torusCutoff hgeom hsep hϱ Ug Qg a hc hug hfg hfgbound y hb
      (min_le_left _ _) (min_le_right _ _) hK hC hα hα1 hgreg hgdiv hpatch hlocalmass
      (fun z ↦ by rw [localNorm_gaugeTransform]; exact hN z)
  obtain ⟨h₁, h₂⟩ := bounds_of_localNorm_step hgeom.one_le U ρ b u hθ hstep x
  exact ⟨h₁.trans_eq (by ring), fun μ ↦ (h₂ μ).trans_eq (by ring)⟩

/-- **The first two bounds of (3.42) near the trivial field in the gauge of the field**
(T. Bałaban, CMP 99 (1985) Corollary 3.5): the case `g_x = 1` of
`exists_norm_inv_multiscaleOperator_cellKernel_le`. -/
theorem exists_norm_inv_multiscaleOperator_cellKernel_le_of_global [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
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
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL ha hγ
  refine ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, fun n _ k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ
    hUreg hUdiv ↦ h n k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ fun x ↦ ⟨1, ?_, ?_⟩⟩
  · simpa [gaugeLink, gaugeTransform_one] using hUreg x
  · simpa [gaugeLink, gaugeTransform_one] using hUdiv x

end Main

end LatticeGauge.Multiscale
