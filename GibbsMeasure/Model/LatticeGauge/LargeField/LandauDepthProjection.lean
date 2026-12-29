/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage

/-!
# Transport of the kernel of the Landau projection

The equation on the full torus says that the Laplacian is an adjoint
cell average. This characterisation transports the equation along a
colour intertwiner without identifying the two Green operators.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {n L k : ℕ} [NeZero n] {a : ℝ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "X" => ι → ZMod n
local notation "E" => EuclideanSpace ℂ κ
local notation "E'" => EuclideanSpace ℂ κ'

/-- The kernel of the projection consists of fields whose covariant Laplacian
is a single adjoint transport of a common vector on each cell. The witness is
unrestricted off the corners. -/
theorem multiscaleLandauProjection_mulVec_eq_zero_iff_exists_cell
    (hg : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink X ι → unitary (E →L[ℂ] E)) (M : X → X → E →L[ℂ] E)
    (f : X × κ → ℂ) :
    let Q := cellKernelMatrix L k Ω M
    IsUnit (multiscaleOperatorOn univ L k Ω U Q a) →
    IsUnit (cornerGreenSq univ L k Ω U Q a) →
    (multiscaleLandauProjection univ L k Ω U Q a *ᵥ (fun z ↦ f z.1) = 0 ↔
      ∃ w : X → E, ∀ x, euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ f) x =
        star (M (layerCorner L k Ω x) x) (w (layerCorner L k Ω x))) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b :=
    Subsingleton.elim _ _
  intro Q hB hK
  let S : Finset X := univ
  let B := multiscaleOperatorOn S L k Ω U Q a
  let T := averageOn S L k Ω Q
  let v : {x : X × κ // x.1 ∈ S} → ℂ := fun z ↦ f z.1
  have hs : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1 :=
    fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h
  have hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S := fun _ _ ↦ mem_univ _
  have hev : Function.extend Subtype.val v 0 = f := by
    funext x
    exact (@Subtype.val_injective _ (fun x : X × κ ↦ x.1 ∈ S)).extend_apply v
      (0 : X × κ → ℂ) ⟨x, mem_univ _⟩
  have hread (μ : CornerIndex L k Ω S κ → ℂ) :
      Tᴴ *ᵥ μ = laplacianOn S U *ᵥ v ↔
        Qᴴ *ᵥ Function.extend Subtype.val μ 0 =
          ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ f := by
    unfold T averageOn laplacianOn
    rw [conjTranspose_submatrix, submatrix_mulVec_eq_mulVec_extend Subtype.val_injective,
      submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, hev]
    exact ⟨fun h ↦ funext fun x ↦ congrFun h ⟨x, mem_univ _⟩,
      fun h ↦ funext fun x ↦ congrFun h x.1⟩
  constructor
  · intro h
    let m := (cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ ((T * B⁻¹) *ᵥ v)
    have hv : v = B⁻¹ *ᵥ (Tᴴ *ᵥ m) := by
      rw [multiscaleLandauProjection, sub_mulVec, one_mulVec, sub_eq_zero] at h
      simpa only [m, B, T, S, v, mulVec_mulVec, Matrix.mul_assoc] using h
    have hBv : B *ᵥ v = Tᴴ *ᵥ m := by
      conv_lhs => rw [hv, mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB),
        one_mulVec]
    let μ := m - cornerWeight S L k Ω a *ᵥ (T *ᵥ v)
    have hμ : Tᴴ *ᵥ μ = laplacianOn S U *ᵥ v := by
      unfold B at hBv
      rw [multiscaleOperatorOn_eq_add hg hs S hS, add_mulVec] at hBv
      unfold μ
      rw [mulVec_sub, ← hBv]
      simp only [T, mulVec_mulVec, Matrix.mul_assoc, add_sub_cancel_right]
    refine ⟨euclideanField (Function.extend Subtype.val μ 0), fun x ↦ ?_⟩
    rw [← (hread μ).mp hμ]
    exact euclideanField_conjTranspose_cellKernelMatrix_mulVec _ _
  · rintro ⟨w, hw⟩
    let μ : CornerIndex L k Ω S κ → ℂ := fun z ↦ w z.1.1 z.1.2
    refine multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq
      hg hs S hS hB hK ((hread μ).mpr ?_)
    have he (x : X) : euclideanField (Function.extend Subtype.val μ 0) (layerCorner L k Ω x) =
        w (layerCorner L k Ω x) := by
      ext i
      exact (@Subtype.val_injective _ (fun z : X × κ ↦
        layerCorner L k Ω z.1 = z.1 ∧ z.1 ∈ S)).extend_apply μ (0 : X × κ → ℂ)
        ⟨(layerCorner L k Ω x, i), layerCorner_layerCorner hg.one_le hg.nested hg.block x,
          mem_univ _⟩
    funext z
    have hh := euclideanField_conjTranspose_cellKernelMatrix_mulVec (M := M) (L := L)
      (k := k) (Ω := Ω) (Function.extend Subtype.val μ 0) z.1
    rw [he, ← hw] at hh
    exact congrArg (fun y : E ↦ y z.2) hh

/-- Transport the projected equation between two colour spaces. The kernel
only reads the action of the *adjoints* of the averaging kernels on the cells. -/
theorem multiscaleLandauProjection_mulVec_eq_zero_of_intertwines
    (hg : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink X ι → unitary (E →L[ℂ] E)) (M : X → X → E →L[ℂ] E)
    (V : LatticeLink X ι → unitary (E' →L[ℂ] E')) (P : X → X → E' →L[ℂ] E')
    (R : E →ₗ[ℂ] E')
    (hU : ∀ l v, R ((U l : E →L[ℂ] E) v) = (V l : E' →L[ℂ] E') (R v))
    (hM : ∀ x v, R (star (M (layerCorner L k Ω x) x) v) =
      star (P (layerCorner L k Ω x) x) (R v))
    (f : X × κ → ℂ) (g : X × κ' → ℂ)
    (hf : ∀ x, R (euclideanField f x) = euclideanField g x) :
    let Q := cellKernelMatrix L k Ω M
    let Q' := cellKernelMatrix L k Ω P
    IsUnit (multiscaleOperatorOn univ L k Ω U Q a) →
    IsUnit (cornerGreenSq univ L k Ω U Q a) →
    IsUnit (multiscaleOperatorOn univ L k Ω V Q' a) →
    IsUnit (cornerGreenSq univ L k Ω V Q' a) →
    multiscaleLandauProjection univ L k Ω U Q a *ᵥ (fun z ↦ f z.1) = 0 →
    multiscaleLandauProjection univ L k Ω V Q' a *ᵥ (fun z ↦ g z.1) = 0 := by
  intro Q Q' hB hK hB' hK' h
  have hs (l) (v : E) :
      R (star (U l : E →L[ℂ] E) v) = star (V l : E' →L[ℂ] E') (R v) := by
    have hh := hU l (star (U l : E →L[ℂ] E) v)
    rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem (U l).2, one_apply_eq_self] at hh
    conv_rhs => rw [hh, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (V l).2,
      one_apply_eq_self]
  obtain ⟨w, hw⟩ :=
    (multiscaleLandauProjection_mulVec_eq_zero_iff_exists_cell hg U M f hB hK).mp h
  refine (multiscaleLandauProjection_mulVec_eq_zero_iff_exists_cell hg V P g hB' hK').mpr
    ⟨R ∘ w, fun x ↦ ?_⟩
  rw [Function.comp_apply, ← hM, ← hw]
  simp only [torusDiffMatrix, euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
    map_sum, map_sub, map_nsmul, hs, hU, hf]

end LatticeGauge.Multiscale
