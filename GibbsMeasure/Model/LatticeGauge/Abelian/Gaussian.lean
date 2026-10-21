/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Fiber

/-!
# The abelian gauge Gaussian under block renormalization in axial gauge

T. Bałaban, CMP 95 (1984), §1 A–B: the renormalization transformation of the abelian lattice
gauge field with the Gaussian weight `exp (-(1/2) ‖curl A‖²)` (the Maxwell action, CMP 95 (1.5)),
on the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`.

**Axial gauge.** For an ordering `o` of the directions, the axial trees of the blocks
(`torusAxialLink`) have the links `treeLinks L N o`; a field in axial gauge vanishes on them and
is the extension `axialExtend` of its values on the other links (`AxialLink L N o`). The block
average restricted to these fields, as a matrix, is `axialBlockAverage L N o`. It has independent
rows (`injective_vecMul_axialBlockAverage`, with the right inverse `axialFace`, the face field),
and a form `‖D A‖²` vanishing only on closed fields is positive definite on each of its fibres
(`axial_nondegenerate`, from `eq_zero_of_curl_eq_zero`).

**One step** (CMP 95 (1.12)–(1.15)). `blockTransform L N o f B` is the integral of `f` over the
fields in axial gauge with block average `B`, against the Haar measure `fiberMeasure` of the fibre
directions: `∫ dA δ(B - Q A) δ_{Ax}(A) f(A)`. For a form `D` vanishing only on closed fields
(`hD`):

* `blockTransform_exp_neg_half`: `T (exp (-(1/2) ‖D ·‖²)) = Z exp (-(1/2) ‖(blockForm D) ·‖²)`
  with `Z = gaussianMass D > 0` (`gaussianMass_pos`); `‖blockForm D B‖²` is the effective form
  `⟨B, effectiveForm (D E) Q B⟩` (`dotProduct_mulVec_effectiveForm_eq`).
* `isLeast_blockForm`: `‖blockForm D B‖²` is the least value of `‖D A‖²` over the fields in axial
  gauge with block average `B`; if also `D ∘ ∇ = 0`, over all fields with block average `B`
  (`isLeast_blockForm_of_gradient`: the flat quadratic form; it does not depend on `o`).
* The step preserves the hypotheses: `blockForm D` vanishes only on closed fields
  (`curl_eq_zero_of_blockForm_mulVec_eq_zero`) and, if `D ∘ ∇ = 0`, on gradients
  (`blockForm_mulVec_gradient`, the gauge invariance (1.15)).

**`k` steps** (CMP 95 (1.17)–(1.19)). On the tori `(ℤ/L^k N)^ι` (`torusSize`),
`iterBlockTransform k` is `blockTransform` iterated and `iterBlockForm k` is `blockForm` iterated:

* `iterBlockTransform_exp_neg_half`: `T^k (exp (-(1/2) ‖D ·‖²)) = Z_k exp (-(1/2) ‖𝒜_k^{1/2} ·‖²)`,
  `Z_k > 0`, with `𝒜_k^{1/2} = iterBlockForm k D`;
* `iterBlockForm_mulVec_gradient`: `𝒜_k` is gauge invariant;
* `isLeast_iterBlockForm`: `‖iterBlockForm k D B‖²` is the least value of `‖D A‖²` over the fine
  fields whose `k`-fold block average `iterBlockAverage k A` is `B`.

**The Maxwell action** (`curlMatrix`): `blockTransform_gaussian_eq`,
`effectiveForm_mulVec_gradient`, `iterBlockTransform_gaussian_eq`.

## Conventions

The block average is the double-contour average of CMP 109 (0.4), linearised, with the sum along
the coarse link and no rescaling of the coarse field; CMP 95 (1.8) averages over one staircase
contour and divides by `L`, which rescales the effective form by `L²`. The `k`-step block average
is the composite `iterBlockAverage k`; the identity `Q_k = Q` with `L → L^k` of CMP 95 (1.16)
holds for the single-contour average in axial gauge and is not used. The `δ`-functions are
normalised by the Haar measure `addHaar` of each fibre, which changes `Z` and `Z_k` only.
-/

@[expose] public section

open Finset Matrix MeasureTheory

namespace LatticeGauge.Abelian

variable {ι π : Type*} [Fintype ι] [LinearOrder ι] [Fintype π] {L N : ℕ} [NeZero L] [NeZero N]
  {o : List ι}

/-! ### Fields in axial gauge -/

section Axial

variable (L N o) in
/-- The links of the axial trees of the blocks of `(ℤ/LN)^ι` for the ordering `o`. -/
noncomputable def treeLinks : Finset (LatticeLink (ι → ZMod (L * N)) ι) :=
  Finset.univ.biUnion fun x ↦ (torusAxialLink o x).toFinset

theorem mem_treeLinks {l : LatticeLink (ι → ZMod (L * N)) ι} :
    l ∈ treeLinks L N o ↔ ∃ x, torusAxialLink o x = some l := by
  simp [treeLinks]

variable (L N o) in
/-- The links off the axial trees: the coordinates of a field in axial gauge. -/
abbrev AxialLink : Type _ := {l : LatticeLink (ι → ZMod (L * N)) ι // l ∉ treeLinks L N o}

variable (L N o) in
/-- **The field in axial gauge** with the given values off the axial trees, `0` on them. -/
noncomputable def axialExtend :
    (AxialLink L N o → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (L * N)) ι → ℝ where
  toFun y l := if h : l ∈ treeLinks L N o then 0 else y ⟨l, h⟩
  map_add' y y' := by ext l; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := by
    ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem axialExtend_apply_val (y : AxialLink L N o → ℝ) (l : AxialLink L N o) :
    axialExtend L N o y l = y l := by
  simp [axialExtend, l.2]

theorem axialExtend_of_torusAxialLink (y : AxialLink L N o → ℝ) {x : ι → ZMod (L * N)}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : torusAxialLink o x = some l) :
    axialExtend L N o y l = 0 :=
  dite_eq_left (mem_treeLinks.2 ⟨x, hl⟩)

/-- A field vanishing on the axial trees is the extension of its values off the trees. -/
theorem axialExtend_restrict {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hA : ∀ x l, torusAxialLink o x = some l → A l = 0) :
    axialExtend L N o (fun l ↦ A l) = A := by
  ext l
  by_cases hl : l ∈ treeLinks L N o
  · obtain ⟨x, hx⟩ := mem_treeLinks.1 hl
    rw [axialExtend_of_torusAxialLink _ hx, hA x l hx]
  · exact axialExtend_apply_val _ ⟨l, hl⟩

theorem axialExtend_injective : Function.Injective (axialExtend L N o) := fun y y' h ↦
  funext fun l ↦ by
    have := congrFun h l
    rwa [axialExtend_apply_val, axialExtend_apply_val] at this

variable (L N o) in
/-- The coordinates off the trees of the face field: a field in axial gauge with block
average `B` (`axialExtend_axialFace`). -/
noncomputable def axialFace :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] AxialLink L N o → ℝ :=
  (LinearMap.funLeft ℝ ℝ Subtype.val).comp (faceField L N)

theorem axialExtend_axialFace (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    axialExtend L N o (axialFace L N o B) = faceField L N B :=
  axialExtend_restrict fun _ _ hl ↦ faceField_eq_zero B (torusBlockOffset_site_add_one_lt hl)

omit [Fintype ι] in
/-- **The axial trees join sites of the same block**: a function of the block index has zero
gradient on every tree link. -/
theorem gradient_comp_torusBlockIndex_of_torusAxialLink (ho : o.Nodup)
    (χ : (ι → ZMod N) → ℝ) {x : ι → ZMod (L * N)} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusAxialLink o x = some l) :
    gradient (Pi.single · 1) (χ ∘ torusBlockIndex L N) l = 0 := by
  obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 hl
  have hpar := (torusBlockIndex_torusBlockOffset_torusAxialParent (N := N) hs).1
  rw [gradient_apply]
  rcases (torusAxialLink_spec ho x l hl).1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [h₁, h₂, hpar]

/-! ### The block average in axial gauge, as a matrix -/

variable (L N o) in
/-- The block average of the fields in axial gauge, on the coordinates off the trees. -/
noncomputable def axialBlockAverage :
    Matrix (LatticeLink (ι → ZMod N) ι) (AxialLink L N o) ℝ :=
  LinearMap.toMatrix' ((torusBlockAverage L N).comp (axialExtend L N o))

theorem axialBlockAverage_mulVec (y : AxialLink L N o → ℝ) :
    axialBlockAverage L N o *ᵥ y = torusBlockAverage L N (axialExtend L N o y) :=
  LinearMap.toMatrix'_mulVec _ y

variable (L N o) in
/-- The extension from the coordinates off the trees, as a matrix. -/
noncomputable def axialExtendMatrix :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (AxialLink L N o) ℝ :=
  LinearMap.toMatrix' (axialExtend L N o)

omit [Fintype π] in
theorem mul_axialExtendMatrix_mulVec (D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ)
    (y : AxialLink L N o → ℝ) :
    (D * axialExtendMatrix L N o) *ᵥ y = D *ᵥ axialExtend L N o y := by
  rw [← mulVec_mulVec, axialExtendMatrix, LinearMap.toMatrix'_mulVec]

/-- The face coordinates are a right inverse of the block average in axial gauge. -/
theorem axialBlockAverage_mul_axialFace :
    axialBlockAverage L N o * LinearMap.toMatrix' (axialFace L N o) = 1 := by
  rw [axialBlockAverage, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun B ↦ ?_
  simp only [LinearMap.comp_apply, axialExtend_axialFace, torusBlockAverage_faceField,
    LinearMap.id_apply]

/-- **The block average is onto in axial gauge**: its rows are independent. -/
theorem injective_vecMul_axialBlockAverage :
    Function.Injective (axialBlockAverage L N o).vecMul := fun v w h ↦ by
  have := congrArg (· ᵥ* LinearMap.toMatrix' (axialFace L N o)) h
  simpa [vecMul_vecMul, axialBlockAverage_mul_axialFace] using this

omit [Fintype π] in
/-- **Nondegeneracy of the axial gauge.** If the form `‖D A‖²` vanishes only on closed fields, it
is positive definite on every fibre of the block average in axial gauge. -/
theorem axial_nondegenerate (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) (y : AxialLink L N o → ℝ)
    (h₁ : (D * axialExtendMatrix L N o) *ᵥ y = 0) (h₂ : axialBlockAverage L N o *ᵥ y = 0) :
    y = 0 := by
  rw [mul_axialExtendMatrix_mulVec] at h₁
  rw [axialBlockAverage_mulVec] at h₂
  have h := eq_zero_of_curl_eq_zero ho ho' (hD _ h₁)
    (fun _ _ hl ↦ axialExtend_of_torusAxialLink y hl) h₂
  exact axialExtend_injective (by rw [h, map_zero])

end Axial

/-! ### One renormalization step -/

section Step

variable (L N o) in
/-- The minimiser in axial gauge: `axialMinimizer D B` are the coordinates off the trees of the
field in axial gauge with block average `B` minimising `‖D A‖²`. -/
noncomputable def axialMinimizer (D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ) :
    Matrix (AxialLink L N o) (LatticeLink (ι → ZMod N) ι) ℝ :=
  constrainedMinimizer ((D * axialExtendMatrix L N o)ᵀ * (D * axialExtendMatrix L N o) +
    (axialBlockAverage L N o)ᵀ * axialBlockAverage L N o)⁻¹ (axialBlockAverage L N o)

variable (L N o) in
/-- **The effective form after one step**: `‖blockForm D B‖²` is the least value of `‖D A‖²`
over the fields `A` in axial gauge with block average `B` (`isLeast_blockForm`). -/
noncomputable def blockForm (D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ) :
    Matrix π (LatticeLink (ι → ZMod N) ι) ℝ :=
  D * axialExtendMatrix L N o * axialMinimizer L N o D

variable (L N o) in
/-- The Haar measure `addHaar` of the directions `ker Q` of the fibres of the block average in
axial gauge. -/
noncomputable def fiberMeasure :
    Measure (LinearMap.ker (Matrix.toLin' (axialBlockAverage L N o))) :=
  Measure.addHaar

instance : (fiberMeasure L N o).IsAddHaarMeasure := by
  have : LocallyCompactSpace (LinearMap.ker (Matrix.toLin' (axialBlockAverage L N o))) :=
    locallyCompact_of_proper
  unfold fiberMeasure
  infer_instance

variable (L N o) in
/-- **The renormalization transformation in axial gauge** (CMP 95 (1.12)). A function `f` of the
fine field goes to `B ↦ ∫ f`, the integral over the fields in axial gauge with block average
`B`: the fibre over `B` of the block average on the coordinates off the trees, parametrised by
`axialFace B + z`, `z ∈ ker Q`, with the Haar measure `fiberMeasure` of `ker Q`. This is
`∫ dA δ(B - Q A) δ_{Ax}(A) f(A)`. -/
noncomputable def blockTransform (f : (LatticeLink (ι → ZMod (L * N)) ι → ℝ) → ℝ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) : ℝ :=
  ∫ z, f (axialExtend L N o (axialFace L N o B + z)) ∂fiberMeasure L N o

theorem blockTransform_const_mul (c : ℝ) (f : (LatticeLink (ι → ZMod (L * N)) ι → ℝ) → ℝ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    blockTransform L N o (fun A ↦ c * f A) B = c * blockTransform L N o f B :=
  integral_const_mul c _

variable (L N o) in
/-- The Gaussian mass `∫ exp (-(1/2) ‖D A‖²)` of the fields in axial gauge with block
average `0`. -/
noncomputable def gaussianMass (D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ) : ℝ :=
  ∫ z, Real.exp (-(1 / 2) * (((D * axialExtendMatrix L N o) *ᵥ (z : AxialLink L N o → ℝ)) ⬝ᵥ
      ((D * axialExtendMatrix L N o) *ᵥ (z : AxialLink L N o → ℝ)))) ∂fiberMeasure L N o

theorem gaussianMass_pos (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) : 0 < gaussianMass L N o D :=
  integral_exp_neg_half_dotProduct_mulVec_ker_pos (axial_nondegenerate ho ho' hD) _

/-- The effective form is the square of `blockForm`. -/
theorem dotProduct_mulVec_effectiveForm_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    B ⬝ᵥ effectiveForm (D * axialExtendMatrix L N o) (axialBlockAverage L N o) *ᵥ B =
      (blockForm L N o D *ᵥ B) ⬝ᵥ (blockForm L N o D *ᵥ B) := by
  rw [dotProduct_mulVec_effectiveForm injective_vecMul_axialBlockAverage
    (axial_nondegenerate ho ho' hD)]
  conv_rhs => rw [blockForm, ← mulVec_mulVec]
  rfl

/-- **The abelian Gaussian under one renormalization step** (CMP 95 (1.12)–(1.14)). If the form
`‖D A‖²` vanishes only on closed fields, the transformation of the Gaussian weight
`exp (-(1/2) ‖D A‖²)` is the Gaussian weight of the effective form,
`T (exp (-(1/2) ‖D ·‖²)) (B) = Z exp (-(1/2) ‖(blockForm D) B‖²)`, `Z = gaussianMass D > 0`. -/
theorem blockTransform_exp_neg_half (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    blockTransform L N o (fun A ↦ Real.exp (-(1 / 2) * ((D *ᵥ A) ⬝ᵥ (D *ᵥ A)))) B =
      gaussianMass L N o D *
        Real.exp (-(1 / 2) * ((blockForm L N o D *ᵥ B) ⬝ᵥ (blockForm L N o D *ᵥ B))) := by
  have hx₀ : axialBlockAverage L N o *ᵥ axialFace L N o B = B := by
    rw [axialBlockAverage_mulVec, axialExtend_axialFace, torusBlockAverage_faceField]
  have h := integral_fiber_exp_neg_half_smul (D := D * axialExtendMatrix L N o)
    (T := axialBlockAverage L N o) injective_vecMul_axialBlockAverage
    (axial_nondegenerate ho ho' hD) (fiberMeasure L N o) hx₀ (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [dotProduct_mulVec_effectiveForm_eq ho ho' hD] at h
  unfold blockTransform
  simp_rw [← mul_axialExtendMatrix_mulVec]
  rw [h, mul_comm]
  rfl

/-- **The step preserves nondegeneracy**: if `‖D A‖²` vanishes only on closed fields, then the
effective form vanishes only on closed coarse fields. -/
theorem curl_eq_zero_of_blockForm_mulVec_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) {B : LatticeLink (ι → ZMod N) ι → ℝ}
    (hB : blockForm L N o D *ᵥ B = 0) : curl (Pi.single · 1) B = 0 := by
  have hM := posDef_transpose_mul_add_transpose_mul (axial_nondegenerate ho ho' hD)
  have hTH : axialBlockAverage L N o *ᵥ (axialMinimizer L N o D *ᵥ B) = B :=
    mulVec_constrainedMinimizer_mulVec
      (hM.isUnit_det_mul_inv_mul_transpose injective_vecMul_axialBlockAverage) B
  rw [blockForm, ← mulVec_mulVec, mul_axialExtendMatrix_mulVec] at hB
  rw [axialBlockAverage_mulVec] at hTH
  rw [← hTH]
  exact curl_torusBlockAverage_of_curl_eq_zero (hD _ hB)

/-- **The variational meaning of the effective form**: `‖blockForm D B‖²` is the least value of
`‖D A‖²` over the fields in axial gauge with block average `B`. -/
theorem isLeast_blockForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ (D *ᵥ A) ⬝ᵥ (D *ᵥ A)) ''
      {A | (∀ x l, torusAxialLink o x = some l → A l = 0) ∧ torusBlockAverage L N A = B})
      ((blockForm L N o D *ᵥ B) ⬝ᵥ (blockForm L N o D *ᵥ B)) := by
  have h := isLeast_dotProduct_mulVec_effectiveForm injective_vecMul_axialBlockAverage
    (axial_nondegenerate ho ho' hD) B
  rw [dotProduct_mulVec_effectiveForm_eq ho ho' hD] at h
  convert h using 1
  ext v
  constructor
  · rintro ⟨A, ⟨hA, hQ⟩, rfl⟩
    refine ⟨fun l ↦ A l, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [axialBlockAverage_mulVec, axialExtend_restrict hA, hQ]
    · dsimp only
      rw [mul_axialExtendMatrix_mulVec, axialExtend_restrict hA]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨axialExtend L N o y, ⟨fun _ _ hl ↦ axialExtend_of_torusAxialLink y hl, ?_⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hy
      rwa [axialBlockAverage_mulVec] at hy
    · dsimp only
      rw [mul_axialExtendMatrix_mulVec]

/-- **Gauge-fixing independence** ([CA] 8.2, the flat quadratic form). If moreover `D` vanishes
on gradients, `‖blockForm D B‖²` is the least value of `‖D A‖²` over all fields with block
average `B`: every field is gauge equivalent to one in axial gauge with the same block
average (`exists_axialGauge`). In particular the effective form does not depend on `o`. -/
theorem isLeast_blockForm_of_gradient (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0)
    (hD₂ : ∀ χ, D *ᵥ gradient (Pi.single · 1) χ = 0) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ (D *ᵥ A) ⬝ᵥ (D *ᵥ A)) '' {A | torusBlockAverage L N A = B})
      ((blockForm L N o D *ᵥ B) ⬝ᵥ (blockForm L N o D *ᵥ B)) := by
  have h := isLeast_blockForm ho ho' hD B
  refine ⟨Set.image_mono (fun A hA ↦ hA.2) h.1, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨φ, hφ, hτ⟩ := exists_axialGauge (L := L) (N := N) ho ho' A
  have hQ : torusBlockAverage L N (A - gradient (Pi.single · 1) φ) = B := by
    have h0 : φ ∘ torusBlockCenter L N = 0 := funext hφ
    rw [map_sub, torusBlockAverage_gradient, h0, map_zero, sub_zero]
    exact hA
  have hDA : D *ᵥ (A - gradient (Pi.single · 1) φ) = D *ᵥ A := by
    rw [mulVec_sub, hD₂, sub_zero]
  have := h.2 ⟨_, ⟨hτ, hQ⟩, rfl⟩
  simpa only [hDA] using this

/-- **Gauge invariance of the effective form** (CMP 95 (1.15)): if `D` vanishes on gradients, so
does `blockForm D`; hence `‖blockForm D (B + ∇λ)‖² = ‖blockForm D B‖²`. -/
theorem blockForm_mulVec_gradient (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {D : Matrix π (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0)
    (hD₂ : ∀ χ, D *ᵥ gradient (Pi.single · 1) χ = 0) (χ : (ι → ZMod N) → ℝ) :
    blockForm L N o D *ᵥ gradient (Pi.single · 1) χ = 0 := by
  have h := (isLeast_blockForm ho ho' hD (gradient (Pi.single · 1) χ)).2
    ⟨gradient (Pi.single · 1) (χ ∘ torusBlockIndex L N),
      ⟨fun _ _ hl ↦ gradient_comp_torusBlockIndex_of_torusAxialLink ho χ hl, ?_⟩, rfl⟩
  · simp only [hD₂, dotProduct_zero] at h
    have hnn := dotProduct_star_self_nonneg (blockForm L N o D *ᵥ gradient (Pi.single · 1) χ)
    simp only [star_trivial] at hnn
    exact dotProduct_self_eq_zero.1 (le_antisymm h hnn)
  · rw [torusBlockAverage_gradient]
    congr 1
    funext z
    simp [torusBlockIndex_torusBlockCenter]

end Step

/-! ### `k` renormalization steps -/

section Iterate

variable (L N) in
/-- The side `L ^ k N` of the torus `k` blockings above `(ℤ/N)^ι`, as `L * (L * ⋯ N)`. -/
def torusSize : ℕ → ℕ
  | 0 => N
  | k + 1 => L * torusSize k

theorem torusSize_pos (k : ℕ) : 0 < torusSize L N k := by
  induction k with
  | zero => exact NeZero.pos N
  | succ k ih => exact Nat.mul_pos (NeZero.pos L) ih

instance (k : ℕ) : NeZero (torusSize L N k) := ⟨(torusSize_pos k).ne'⟩

variable (L N o) in
/-- **`k` renormalization transformations** from `(ℤ/L^k N)^ι` to `(ℤ/N)^ι` (CMP 95 (1.17)). -/
noncomputable def iterBlockTransform : (k : ℕ) →
    ((LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) → ℝ) →
      (LatticeLink (ι → ZMod N) ι → ℝ) → ℝ
  | 0, f => f
  | k + 1, f => iterBlockTransform k (blockTransform L (torusSize L N k) o f)

variable (L N o) in
/-- The effective form after `k` steps, `blockForm` iterated. -/
noncomputable def iterBlockForm : (k : ℕ) →
    Matrix π (LatticeLink (ι → ZMod (torusSize L N k)) ι) ℝ →
      Matrix π (LatticeLink (ι → ZMod N) ι) ℝ
  | 0, D => D
  | k + 1, D => iterBlockForm k (blockForm L (torusSize L N k) o D)

variable (L N) in
/-- The block average after `k` steps, `torusBlockAverage` composed `k` times. -/
noncomputable def iterBlockAverage : (k : ℕ) →
    (LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod N) ι → ℝ
  | 0 => LinearMap.id
  | k + 1 => (iterBlockAverage k).comp (torusBlockAverage L (torusSize L N k))

theorem iterBlockTransform_const_mul (k : ℕ) (c : ℝ)
    (f : (LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) → ℝ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    iterBlockTransform L N o k (fun A ↦ c * f A) B = c * iterBlockTransform L N o k f B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterBlockTransform L N o k (blockTransform L (torusSize L N k) o fun A ↦ c * f A) B =
      c * iterBlockTransform L N o k (blockTransform L (torusSize L N k) o f) B
    rw [← ih]
    congr 1
    funext B'
    exact blockTransform_const_mul c f B'

/-- **The abelian Gaussian under `k` renormalization steps** (CMP 95 (1.17)–(1.19)): if `‖D A‖²`
vanishes only on closed fields,
`T^k (exp (-(1/2) ‖D ·‖²)) (B) = Z_k exp (-(1/2) ‖(iterBlockForm k D) B‖²)` with `Z_k > 0`. -/
theorem iterBlockTransform_exp_neg_half (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ)
    {D : Matrix π (LatticeLink (ι → ZMod (torusSize L N k)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ B, iterBlockTransform L N o k
      (fun A ↦ Real.exp (-(1 / 2) * ((D *ᵥ A) ⬝ᵥ (D *ᵥ A)))) B =
        Z * Real.exp (-(1 / 2) *
          ((iterBlockForm L N o k D *ᵥ B) ⬝ᵥ (iterBlockForm L N o k D *ᵥ B))) := by
  induction k with
  | zero => exact ⟨1, one_pos, fun B ↦ by rw [one_mul]; rfl⟩
  | succ k ih =>
    obtain ⟨Z, hZ, hk⟩ := ih (D := blockForm L (torusSize L N k) o D)
      (fun B hB ↦ curl_eq_zero_of_blockForm_mulVec_eq_zero ho ho' hD hB)
    refine ⟨gaussianMass L (torusSize L N k) o D * Z,
      mul_pos (gaussianMass_pos ho ho' hD) hZ, fun B ↦ ?_⟩
    change iterBlockTransform L N o k (blockTransform L (torusSize L N k) o
      (fun A : LatticeLink (ι → ZMod (L * torusSize L N k)) ι → ℝ ↦
        Real.exp (-(1 / 2) * ((D *ᵥ A) ⬝ᵥ (D *ᵥ A))))) B = _
    have hstep : blockTransform L (torusSize L N k) o
        (fun A ↦ Real.exp (-(1 / 2) * ((D *ᵥ A) ⬝ᵥ (D *ᵥ A)))) = fun B' ↦
          gaussianMass L (torusSize L N k) o D * Real.exp (-(1 / 2) *
            ((blockForm L (torusSize L N k) o D *ᵥ B') ⬝ᵥ
              (blockForm L (torusSize L N k) o D *ᵥ B'))) :=
      funext fun B' ↦ blockTransform_exp_neg_half ho ho' hD B'
    rw [hstep, iterBlockTransform_const_mul, hk, mul_assoc]
    rfl

/-- **Gauge invariance after `k` steps** (CMP 95, the gauge invariance of `𝒜_k`). -/
theorem iterBlockForm_mulVec_gradient (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ)
    {D : Matrix π (LatticeLink (ι → ZMod (torusSize L N k)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0)
    (hD₂ : ∀ χ, D *ᵥ gradient (Pi.single · 1) χ = 0) (χ : (ι → ZMod N) → ℝ) :
    iterBlockForm L N o k D *ᵥ gradient (Pi.single · 1) χ = 0 := by
  induction k with
  | zero => exact hD₂ χ
  | succ k ih =>
    exact ih (fun B hB ↦ curl_eq_zero_of_blockForm_mulVec_eq_zero ho ho' hD hB)
      (blockForm_mulVec_gradient ho ho' hD hD₂)

/-- **The effective form after `k` steps is the flat form of the composite block average**:
`‖(iterBlockForm k D) B‖²` is the least value of `‖D A‖²` over the fine fields `A` whose `k`-fold
block average is `B`, when `D` vanishes on gradients and only on closed fields. -/
theorem isLeast_iterBlockForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ)
    {D : Matrix π (LatticeLink (ι → ZMod (torusSize L N k)) ι) ℝ}
    (hD : ∀ A, D *ᵥ A = 0 → curl (Pi.single · 1) A = 0)
    (hD₂ : ∀ χ, D *ᵥ gradient (Pi.single · 1) χ = 0) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ (D *ᵥ A) ⬝ᵥ (D *ᵥ A)) '' {A | iterBlockAverage L N k A = B})
      ((iterBlockForm L N o k D *ᵥ B) ⬝ᵥ (iterBlockForm L N o k D *ᵥ B)) := by
  induction k generalizing B with
  | zero => exact ⟨⟨B, rfl, rfl⟩, by rintro _ ⟨A, rfl, rfl⟩; exact le_rfl⟩
  | succ k ih =>
    set D' := blockForm L (torusSize L N k) o D
    have hD' : ∀ B, D' *ᵥ B = 0 → curl (Pi.single · 1) B = 0 :=
      fun B hB ↦ curl_eq_zero_of_blockForm_mulVec_eq_zero ho ho' hD hB
    have hD'₂ := blockForm_mulVec_gradient (L := L) (N := torusSize L N k) ho ho' hD hD₂
    have hk := ih hD' hD'₂ B
    have hstep := isLeast_blockForm_of_gradient (L := L) (N := torusSize L N k) ho ho' hD hD₂
    constructor
    · obtain ⟨B', hB', hval⟩ := hk.1
      obtain ⟨A, hA, hAval⟩ := (hstep B').1
      refine ⟨A, ?_, ?_⟩
      · change iterBlockAverage L N k (torusBlockAverage L (torusSize L N k) A) = B
        rw [show torusBlockAverage L (torusSize L N k) A = B' from hA]
        exact hB'
      · exact hAval.trans hval
    · rintro _ ⟨A, hA, rfl⟩
      have hA' : iterBlockAverage L N k (torusBlockAverage L (torusSize L N k) A) = B := hA
      calc (iterBlockForm L N o (k + 1) D *ᵥ B) ⬝ᵥ (iterBlockForm L N o (k + 1) D *ᵥ B)
          ≤ (D' *ᵥ torusBlockAverage L (torusSize L N k) A) ⬝ᵥ
            (D' *ᵥ torusBlockAverage L (torusSize L N k) A) := hk.2 ⟨_, hA', rfl⟩
        _ ≤ (D *ᵥ A) ⬝ᵥ (D *ᵥ A) := (hstep _).2 ⟨A, rfl, rfl⟩

end Iterate

/-! ### The Maxwell action -/

section Maxwell

variable (ι) in
/-- The curl of the torus `(ℤ/M)^ι`, as a matrix: `S(A) = (1/2) ‖curlMatrix A‖²` is the Maxwell
action, `(1/2) ∑_p F(p)²` (CMP 95 (1.5)). -/
noncomputable def curlMatrix (M : ℕ) [NeZero M] :
    Matrix (LatticePlaquette (ι → ZMod M) ι) (LatticeLink (ι → ZMod M) ι) ℝ :=
  LinearMap.toMatrix' (curl (Pi.single · 1))

theorem curlMatrix_mulVec {M : ℕ} [NeZero M] (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    curlMatrix ι M *ᵥ A = curl (Pi.single · 1) A :=
  LinearMap.toMatrix'_mulVec _ A

theorem curl_eq_zero_of_curlMatrix_mulVec_eq_zero {M : ℕ} [NeZero M]
    (A : LatticeLink (ι → ZMod M) ι → ℝ) (hA : curlMatrix ι M *ᵥ A = 0) :
    curl (Pi.single · 1) A = 0 := by
  rwa [curlMatrix_mulVec] at hA

theorem curlMatrix_mulVec_gradient {M : ℕ} [NeZero M] (χ : (ι → ZMod M) → ℝ) :
    curlMatrix ι M *ᵥ gradient (Pi.single · 1) χ = 0 := by
  rw [curlMatrix_mulVec, curl_gradient]

/-- **The Maxwell Gaussian under one renormalization step** (CMP 95 (1.12)–(1.15)). For the
action `S(A) = (1/2) ∑_p F(p)²`, `F = curl A`, the transformation in axial gauge is
`T e^{-S} (B) = Z⁽⁰⁾ exp (-(1/2) ⟨B, 𝒜₁ B⟩)` with `Z⁽⁰⁾ > 0` and the effective form
`𝒜₁ = effectiveForm`; `𝒜₁` is gauge invariant, `𝒜₁ (∇λ) = 0`, and `⟨B, 𝒜₁ B⟩` is the least
value of `‖curl A‖²` over all fields with block average `B` (`isLeast_blockForm_of_gradient`). -/
theorem blockTransform_gaussian_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ B : LatticeLink (ι → ZMod N) ι → ℝ,
      blockTransform L N o (fun A ↦ Real.exp (-(1 / 2) *
        (curl (Pi.single · 1) A ⬝ᵥ curl (Pi.single · 1) A))) B =
        Z * Real.exp (-(1 / 2) * (B ⬝ᵥ effectiveForm (curlMatrix ι (L * N) *
          axialExtendMatrix L N o) (axialBlockAverage L N o) *ᵥ B)) := by
  refine ⟨_, gaussianMass_pos ho ho' (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N)),
    fun B ↦ ?_⟩
  rw [dotProduct_mulVec_effectiveForm_eq ho ho' (curl_eq_zero_of_curlMatrix_mulVec_eq_zero
    (M := L * N)), ← blockTransform_exp_neg_half ho ho'
      (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N))]
  simp only [curlMatrix_mulVec]

/-- **The effective form of the Maxwell action is gauge invariant** (CMP 95 (1.15)):
`𝒜₁ (∇λ) = 0`, so `⟨B + ∇λ, 𝒜₁ (B + ∇λ)⟩ = ⟨B, 𝒜₁ B⟩`. -/
theorem effectiveForm_mulVec_gradient (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (χ : (ι → ZMod N) → ℝ) :
    effectiveForm (curlMatrix ι (L * N) * axialExtendMatrix L N o) (axialBlockAverage L N o) *ᵥ
      gradient (Pi.single · 1) χ = 0 := by
  have hD := curl_eq_zero_of_curlMatrix_mulVec_eq_zero (ι := ι) (M := L * N)
  set E := effectiveForm (curlMatrix ι (L * N) * axialExtendMatrix L N o)
    (axialBlockAverage L N o)
  have hsym : E.IsSymm := isSymm_effectiveForm
  have hb := blockForm_mulVec_gradient (L := L) (N := N) ho ho' hD
    (curlMatrix_mulVec_gradient (M := L * N)) χ
  have hEF : E = (blockForm L N o (curlMatrix ι (L * N)))ᵀ * blockForm L N o (curlMatrix ι (L * N))
    := IsSymm.ext_of_dotProduct_mulVec hsym (by
      rw [IsSymm, transpose_mul, transpose_transpose]) fun B ↦ by
        rw [dotProduct_mulVec_effectiveForm_eq ho ho' hD, ← mulVec_mulVec, mulVec_transpose,
          dotProduct_comm B, dotProduct_mulVec]
  rw [hEF, ← mulVec_mulVec, hb, mulVec_zero]

/-- **The Maxwell Gaussian under `k` renormalization steps** (CMP 95 (1.17)–(1.19)):
`T^k e^{-S} (B) = Z_k exp (-(1/2) ‖(iterBlockForm k curl) B‖²)`, `Z_k > 0`; the effective form
after `k` steps is gauge invariant (`iterBlockForm_mulVec_gradient`) and is the flat form of the
`k`-fold block average (`isLeast_iterBlockForm`). -/
theorem iterBlockTransform_gaussian_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ B : LatticeLink (ι → ZMod N) ι → ℝ,
      iterBlockTransform L N o k (fun A ↦ Real.exp (-(1 / 2) *
        (curl (Pi.single · 1) A ⬝ᵥ curl (Pi.single · 1) A))) B =
        Z * Real.exp (-(1 / 2) *
          ((iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B) ⬝ᵥ
            (iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B))) := by
  obtain ⟨Z, hZ, h⟩ := iterBlockTransform_exp_neg_half ho ho' k
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := torusSize L N k))
  refine ⟨Z, hZ, fun B ↦ ?_⟩
  rw [← h]
  simp only [curlMatrix_mulVec]

end Maxwell

end LatticeGauge.Abelian
