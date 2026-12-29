/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AveragedComplex
public import GibbsMeasure.Model.LatticeGauge.Abelian.Gaussian

/-!
# The abelian gauge Gaussian in Landau gauge

T. Bałaban, CMP 95 (1984), §1 C–E, on the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`, with the
linearised double-contour block average `Q` (`blockAverageMatrix`), for which
`Q (∇λ) = ∇(Q' λ)` with `Q'` the restriction to the block centres (`torusBlockAverage_gradient`).

* **The Landau projection of the centre restriction** `R`: the orthogonal projection onto
  `Δ N(Q')`, `Δ` the scalar Laplacian and `N(Q')` the potentials vanishing at the block centres
  (`landauProjection`, symmetric, idempotent, `R K = K` for the columns `K = landauBasis` of
  `Δ N(Q')`, which are independent: `eq_zero_of_landauBasis_mulVec_eq_zero`). It is the Landau
  projection `Matrix.landauProjectionOf ∂ Q'` of the averaged complex of the double-contour
  average with `Q'` the centre restriction (`Abelian.landauProjection_eq_landauProjectionOf`):
  the gauge transformations it fixes are those equal to `1` at the block centres, the hard
  constraint of T. Bałaban, CMP 99 (1985), 75, (1.14). Bałaban's Landau gauge (CMP 99, 75, (1.27),
  (1.38); CMP 99, 389, (3.18)–(3.21)) projects instead onto `Δ N(Q′)` with `Q′` the block mean,
  the linear part of the averaged constraint (1.29): `Matrix.landauProjectionOf ∂ Q′` with
  `Q′ = Abelian.iterSiteAverage` (`GibbsMeasure.Model.LatticeGauge.LandauTrick`).
* **The Landau-gauge form** `𝒜_a = ∂*∂ + ∂R∂* + aQ*Q` (CMP 95 (1.69), `landauForm`) is positive
  definite for `a > 0` (`posDef_landauForm`): a field killed by `curl`, `Q` and `R ∂*` is a
  gradient `∇λ`, `λ ∈ N(Q')` (`exists_eq_gradient_of_curl_eq_zero`), with `Δ λ = 0`.
* Every value of `R ∂*` is attained by a gauge transformation preserving `Q`
  (`exists_gauge_landauGauge`), so the gauge-fixed algebra of
  `GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer` applies, with `G = 𝒜_a⁻¹`:
  `R ∂* G Q* = 0` (CMP 95 (1.95), `landauGauge_mul_inv_landauForm_mul_transpose`); the minimiser
  `H B = G Q* (Q G Q*)⁻¹ B` (CMP 95 (1.103)) is in Landau gauge
  (`landauGauge_mulVec_minimizer`) and attains the least value `⟨B, ((Q G Q*)⁻¹ - a) B⟩` of
  `‖curl A‖²` over the fields with `Q A = B` (`isLeast_landau`); `A ↦ A - G ∂R∂* A - H Q A` is
  the `𝒜_a`-orthogonal projection onto `{Q A₀ = 0, R ∂* A₀ = 0}` (CMP 95 (1.104)–(1.107),
  `landau_projection`).
* **The effective form does not depend on the gauge**: `(Q G Q*)⁻¹ - a` is the axial-gauge
  effective form of `GibbsMeasure.Model.LatticeGauge.Abelian.Gaussian`, for every ordering of the
  directions (`inv_sub_smul_eq_effectiveForm`).
* **The bounds** `Q (Δ_v + aQ*Q)⁻¹ Q* ≤ Q G Q* ≤ a⁻¹` (CMP 95 (1.100), `landau_bounds`), with the
  vector Laplacian `Δ_v = ∂*∂ + ∂∂*` (`laplacianForm`).

* **One Landau object**: the block average with the centre restriction `Q'`
  (`centreRestriction`) is an averaged complex (`isAveragedComplex_blockAverageMatrix`), the
  Landau condition `R ∂* A = 0` is its gauge condition (`landauGauge_mulVec_eq_zero_iff`), and the
  minimiser `G Q* (Q G Q*)⁻¹` is its `Matrix.landauMinimizer` for every `a > 0`
  (`constrainedMinimizer_landauForm_eq_landauMinimizer`).

With `Δ` invertible, `R = I - Δ⁻¹Q'*(Q'Δ⁻²Q'*)⁻¹Q'Δ⁻¹` (the form of CMP 99, 389, (3.25), there
for the block mean); on the torus `Δ` and `Δ_v` kill the constants, so `R` is built from
`Δ N(Q')` directly and the lower bound is stated with `(Δ_v + aQ*Q)⁻¹`; its `φ` form for invertible
`Δ_v` is `Matrix.mul_inv_add_smul_mul_transpose_eq_smul`. The Fourier symbols of CMP 95
(1.29)–(1.37), (1.61)–(1.67) and the `k`-uniform bounds (Proposition 1.1) are not here.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### Potentials vanishing at the block centres -/

section Sites

variable (ι L N) in
/-- The block centres of the torus `(ℤ/LN)^ι`. -/
noncomputable def centres : Finset (ι → ZMod (L * N)) :=
  Finset.univ.image (torusBlockCenter L N)

variable (ι L N) in
/-- The sites that are not block centres. -/
abbrev NonCentre : Type _ := {x : ι → ZMod (L * N) // x ∉ centres ι L N}

variable (ι L N) in
/-- The potential vanishing at the block centres with the given values elsewhere: the kernel
`N(Q')` of the restriction `Q'` to the block centres. -/
noncomputable def siteExtend : (NonCentre ι L N → ℝ) →ₗ[ℝ] (ι → ZMod (L * N)) → ℝ where
  toFun w x := if h : x ∈ centres ι L N then 0 else w ⟨x, h⟩
  map_add' w w' := by ext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c w := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [NeZero L] in
theorem siteExtend_torusBlockCenter (w : NonCentre ι L N → ℝ) (z : ι → ZMod N) :
    siteExtend ι L N w (torusBlockCenter L N z) = 0 :=
  dite_eq_left (Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩)

omit [NeZero L] in
/-- A potential vanishing at the block centres is the extension of its other values. -/
theorem siteExtend_restrict {χ : (ι → ZMod (L * N)) → ℝ}
    (hχ : ∀ z, χ (torusBlockCenter L N z) = 0) : siteExtend ι L N (fun x ↦ χ x) = χ := by
  ext x
  by_cases hx : x ∈ centres ι L N
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
    rw [siteExtend_torusBlockCenter, hχ]
  · simp [siteExtend, hx]

end Sites

/-! ### The Landau projection -/

section Projection

variable (ι L N) in
/-- The lattice gradient of the torus `(ℤ/LN)^ι`, as a matrix; its transpose is the divergence
`∂*`. -/
noncomputable def gradientMatrix :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (ι → ZMod (L * N)) ℝ :=
  LinearMap.toMatrix' (gradient (Pi.single · 1))

theorem gradientMatrix_mulVec (χ : (ι → ZMod (L * N)) → ℝ) :
    gradientMatrix ι L N *ᵥ χ = gradient (Pi.single · 1) χ :=
  LinearMap.toMatrix'_mulVec _ χ

variable (ι L N) in
/-- The columns `Δ λ`, `λ ∈ N(Q')`, spanning the range `Δ N(Q')` of the Landau projection; `Δ` is
the scalar Laplacian `∂* ∂`. -/
noncomputable def landauBasis : Matrix (ι → ZMod (L * N)) (NonCentre ι L N) ℝ :=
  (gradientMatrix ι L N)ᵀ * gradientMatrix ι L N * LinearMap.toMatrix' (siteExtend ι L N)

theorem landauBasis_mulVec (w : NonCentre ι L N → ℝ) :
    landauBasis ι L N *ᵥ w =
      (gradientMatrix ι L N)ᵀ *ᵥ gradient (Pi.single · 1) (siteExtend ι L N w) := by
  rw [landauBasis, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← mulVec_mulVec,
    gradientMatrix_mulVec]

/-- **`Δ` is injective on `N(Q')`**: `Δ λ = 0` and `λ = 0` at the block centres force `λ = 0`. -/
theorem eq_zero_of_landauBasis_mulVec_eq_zero {w : NonCentre ι L N → ℝ}
    (hw : landauBasis ι L N *ᵥ w = 0) : w = 0 := by
  rw [landauBasis_mulVec] at hw
  have h0 : gradient (Pi.single · 1) (siteExtend ι L N w) = 0 := by
    have := congrArg (siteExtend ι L N w ⬝ᵥ ·) hw
    simp only [dotProduct_zero] at this
    rw [dotProduct_mulVec, vecMul_transpose, gradientMatrix_mulVec] at this
    exact dotProduct_self_eq_zero.1 this
  have h1 := eq_zero_of_gradient_eq_zero h0 (siteExtend_torusBlockCenter w)
  funext x
  have := congrFun h1 x
  simpa [siteExtend, x.2] using this

/-- The columns of `landauBasis` are independent. -/
theorem injective_landauBasis_mulVec : Function.Injective (landauBasis ι L N).mulVec :=
  fun w w' h ↦ sub_eq_zero.1 (eq_zero_of_landauBasis_mulVec_eq_zero (by
    rw [mulVec_sub, h, sub_self]))

variable (ι L N) in
/-- **The Landau projection of the centre restriction** `R`: the orthogonal projection onto
`Δ N(Q')`, `Q'` the restriction to the block centres, `R = K (Kᵀ K)⁻¹ Kᵀ` with `K = landauBasis`
(the gauge of the hard constraint CMP 99 (1985), 75, (1.14); Bałaban's Landau gauge uses the
block mean, see the module docstring). With `Δ` invertible it is
`I - Δ⁻¹ Q'* (Q' Δ⁻² Q'*)⁻¹ Q' Δ⁻¹`; on the torus `Δ` kills the constants and `K` is used. -/
noncomputable def landauProjection : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ :=
  landauBasis ι L N * ((landauBasis ι L N)ᵀ * landauBasis ι L N)⁻¹ * (landauBasis ι L N)ᵀ

theorem posDef_transpose_mul_landauBasis :
    ((landauBasis ι L N)ᵀ * landauBasis ι L N).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self _ (injective_landauBasis_mulVec (ι := ι) (L := L) (N := N))

theorem landauProjection_mul_landauBasis :
    landauProjection ι L N * landauBasis ι L N = landauBasis ι L N := by
  rw [landauProjection, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _
    posDef_transpose_mul_landauBasis.det_pos.ne'.isUnit, Matrix.mul_one]

theorem isSymm_landauProjection : (landauProjection ι L N).IsSymm := by
  rw [IsSymm, landauProjection, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem landauProjection_mul_self :
    landauProjection ι L N * landauProjection ι L N = landauProjection ι L N := by
  nth_rewrite 2 [landauProjection]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, landauProjection_mul_landauBasis]
  rfl

/-- `R v = K w`: the Landau projection takes values in `Δ N(Q')`. -/
theorem landauProjection_mulVec (v : (ι → ZMod (L * N)) → ℝ) :
    landauProjection ι L N *ᵥ v = landauBasis ι L N *ᵥ
      (((landauBasis ι L N)ᵀ * landauBasis ι L N)⁻¹ *ᵥ ((landauBasis ι L N)ᵀ *ᵥ v)) := by
  rw [landauProjection, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end Projection

/-! ### The Landau-gauge form -/

section Form

variable (ι L N) in
/-- The block average of the torus as a matrix. -/
noncomputable def blockAverageMatrix :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  LinearMap.toMatrix' (torusBlockAverage L N)

theorem blockAverageMatrix_mulVec (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    blockAverageMatrix ι L N *ᵥ A = torusBlockAverage L N A :=
  LinearMap.toMatrix'_mulVec _ A

/-- The block average is onto: its rows are independent. -/
theorem injective_vecMul_blockAverageMatrix :
    Function.Injective (blockAverageMatrix ι L N).vecMul := fun v w h ↦ by
  have hR : blockAverageMatrix ι L N * LinearMap.toMatrix' (faceField (ι := ι) L N) = 1 := by
    rw [blockAverageMatrix, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun B ↦ torusBlockAverage_faceField B
  have := congrArg (· ᵥ* LinearMap.toMatrix' (faceField (ι := ι) L N)) h
  simpa [vecMul_vecMul, hR] using this

variable (ι L N) in
/-- **The Landau gauge-fixing map** `R ∂*`: the divergence projected onto `Δ N(Q')`. -/
noncomputable def landauGauge :
    Matrix (ι → ZMod (L * N)) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  landauProjection ι L N * (gradientMatrix ι L N)ᵀ

/-- **Every value of the Landau gauge-fixing map is reached by a gauge transformation preserving
the block average**: `R ∂* A = R ∂* (∇λ)` with `λ ∈ N(Q')`. -/
theorem exists_gauge_landauGauge (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∃ v, curlMatrix ι (L * N) *ᵥ v = 0 ∧ blockAverageMatrix ι L N *ᵥ v = 0 ∧
      landauGauge ι L N *ᵥ v = landauGauge ι L N *ᵥ A := by
  set w := ((landauBasis ι L N)ᵀ * landauBasis ι L N)⁻¹ *ᵥ
    ((landauBasis ι L N)ᵀ *ᵥ ((gradientMatrix ι L N)ᵀ *ᵥ A))
  refine ⟨gradient (Pi.single · 1) (siteExtend ι L N w), ?_, ?_, ?_⟩
  · rw [curlMatrix_mulVec, curl_gradient]
  · have h0 : siteExtend ι L N w ∘ torusBlockCenter L N = 0 :=
      funext fun z ↦ siteExtend_torusBlockCenter w z
    rw [blockAverageMatrix_mulVec, torusBlockAverage_gradient, h0, map_zero]
  · rw [landauGauge, ← mulVec_mulVec, ← mulVec_mulVec, ← landauBasis_mulVec,
      mulVec_mulVec, landauProjection_mul_landauBasis, landauProjection_mulVec]

variable (ι L N) in
/-- **The Landau-gauge form** `𝒜_a = ∂* ∂ + ∂ R ∂* + a Q* Q` (CMP 95 (1.69)), written
`curlᵀ curl + (R ∂*)ᵀ (R ∂*) + a Qᵀ Q`. -/
noncomputable def landauForm (a : ℝ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  (curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N) + (landauGauge ι L N)ᵀ * landauGauge ι L N +
    a • ((blockAverageMatrix ι L N)ᵀ * blockAverageMatrix ι L N)

/-- `(R ∂*)ᵀ (R ∂*) = ∂ R ∂*`. -/
theorem transpose_landauGauge_mul_self :
    (landauGauge ι L N)ᵀ * landauGauge ι L N =
      gradientMatrix ι L N * landauProjection ι L N * (gradientMatrix ι L N)ᵀ := by
  rw [landauGauge, transpose_mul, transpose_transpose, isSymm_landauProjection.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (landauProjection ι L N), landauProjection_mul_self,
    Matrix.mul_assoc]

/-- **The Landau-gauge form is positive definite** for `a > 0` (CMP 95 (1.72)–(1.74)): a field
with `curl A = 0`, `Q A = 0` and `R ∂* A = 0` is `∇λ` with `λ ∈ N(Q')` and `Δ λ = 0`, so `0`. -/
theorem posDef_landauForm {a : ℝ} (ha : 0 < a) : (landauForm ι L N a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun A hA ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, landauForm, transpose_add,
      transpose_add, transpose_smul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, transpose_transpose]
  simp only [landauForm, ← conjTranspose_eq_transpose_of_trivial]
  rw [dotProduct_gaugeFixed_mulVec]
  simp only [star_trivial]
  have h₁ : 0 ≤ (curlMatrix ι (L * N) *ᵥ A) ⬝ᵥ (curlMatrix ι (L * N) *ᵥ A) := by
    simpa using dotProduct_star_self_nonneg (curlMatrix ι (L * N) *ᵥ A)
  have h₂ : 0 ≤ (landauGauge ι L N *ᵥ A) ⬝ᵥ (landauGauge ι L N *ᵥ A) := by
    simpa using dotProduct_star_self_nonneg (landauGauge ι L N *ᵥ A)
  have h₃ : 0 ≤ (blockAverageMatrix ι L N *ᵥ A) ⬝ᵥ (blockAverageMatrix ι L N *ᵥ A) := by
    simpa using dotProduct_star_self_nonneg (blockAverageMatrix ι L N *ᵥ A)
  by_contra hle
  have hc : curlMatrix ι (L * N) *ᵥ A = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hF : landauGauge ι L N *ᵥ A = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hQ : blockAverageMatrix ι L N *ᵥ A = 0 :=
    dotProduct_self_eq_zero.1 (by nlinarith [mul_nonneg ha.le h₃])
  rw [curlMatrix_mulVec] at hc
  rw [blockAverageMatrix_mulVec] at hQ
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_gradient_of_curl_eq_zero hc hQ
  apply hA
  -- `R ∂* ∇φ = R Δ φ = Δ φ`, since `φ ∈ N(Q')`
  have hΔ : landauGauge ι L N *ᵥ gradient (Pi.single · 1) φ =
      (gradientMatrix ι L N)ᵀ *ᵥ gradient (Pi.single · 1) φ := by
    have hK := landauBasis_mulVec (ι := ι) (L := L) (N := N) (fun x ↦ φ x)
    rw [siteExtend_restrict hφ] at hK
    rw [landauGauge, ← mulVec_mulVec, ← hK, mulVec_mulVec, landauProjection_mul_landauBasis]
  rw [hΔ] at hF
  have := congrArg (φ ⬝ᵥ ·) hF
  simp only [dotProduct_zero] at this
  rw [dotProduct_mulVec, vecMul_transpose, gradientMatrix_mulVec] at this
  exact dotProduct_self_eq_zero.1 this

end Form

/-! ### Minimiser, effective form and projection in Landau gauge -/

section Minimizer

/-- **The propagator does not leave the Landau gauge** (CMP 95 (1.95)): `R ∂* G Q* = 0`,
`G = 𝒜_a⁻¹`. -/
theorem landauGauge_mul_inv_landauForm_mul_transpose {a : ℝ} (ha : 0 < a) :
    landauGauge ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ = 0 :=
  mul_inv_mul_transpose_eq_zero (posDef_landauForm (ι := ι) (L := L) (N := N) ha)
    exists_gauge_landauGauge

/-- **The minimiser operator in Landau gauge** (CMP 95 (1.47), (1.103)):
`H B = G Q* (Q G Q*)⁻¹ B` satisfies the Landau condition `R ∂* H B = 0`, and the least value of
`‖curl A‖²` over the fields with block average `B` is `⟨B, ((Q G Q*)⁻¹ - a) B⟩`. -/
theorem isLeast_landau {a : ℝ} (ha : 0 < a) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ curl (Pi.single · 1) A ⬝ᵥ curl (Pi.single · 1) A) ''
      {A | torusBlockAverage L N A = B})
      (B ⬝ᵥ ((blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ)⁻¹ -
        a • 1) *ᵥ B) := by
  have h := isLeast_dotProduct_mulVec_gaugeFixed (D := curlMatrix ι (L * N))
    (F := landauGauge ι L N) (Q := blockAverageMatrix ι L N)
    (posDef_landauForm (ι := ι) (L := L) (N := N) ha) injective_vecMul_blockAverageMatrix
    exists_gauge_landauGauge B
  simp only [curlMatrix_mulVec, blockAverageMatrix_mulVec] at h
  exact h

theorem landauGauge_mulVec_minimizer {a : ℝ} (ha : 0 < a) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    landauGauge ι L N *ᵥ (constrainedMinimizer (landauForm ι L N a)⁻¹ (blockAverageMatrix ι L N) *ᵥ
      B) = 0 := by
  have h := mul_constrainedMinimizer_gaugeFixed (D := curlMatrix ι (L * N))
    (F := landauGauge ι L N) (Q := blockAverageMatrix ι L N)
    (posDef_landauForm (ι := ι) (L := L) (N := N) ha) exists_gauge_landauGauge
  rw [mulVec_mulVec, show landauGauge ι L N * constrainedMinimizer (landauForm ι L N a)⁻¹
    (blockAverageMatrix ι L N) = 0 from h, zero_mulVec]

/-- **The effective form does not depend on the gauge** (CMP 95 (1.65)): the Landau-gauge
effective form `(Q G Q*)⁻¹ - a` equals the axial-gauge effective form of `blockForm`, for every
ordering `o` of the directions. Both are the flat quadratic form. -/
theorem inv_sub_smul_eq_effectiveForm {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ}
    (ha : 0 < a) :
    (blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ)⁻¹ - a • 1 =
      effectiveForm (curlMatrix ι (L * N) * axialExtendMatrix L N o) (axialBlockAverage L N o) := by
  have hM := posDef_landauForm (ι := ι) (L := L) (N := N) ha
  refine IsSymm.ext_of_dotProduct_mulVec ?_ isSymm_effectiveForm fun B ↦ ?_
  · have hG : (landauForm ι L N a)⁻¹.IsSymm := hM.isSymm_inv
    rw [IsSymm, transpose_sub, transpose_nonsing_inv, transpose_mul, transpose_mul,
      transpose_transpose, hG.eq, ← Matrix.mul_assoc, transpose_smul, transpose_one]
  have h₁ := isLeast_landau (ι := ι) (L := L) (N := N) ha B
  have h₂ := isLeast_blockForm_of_gradient (ι := ι) (L := L) (N := N) ho ho'
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N))
    (curlMatrix_mulVec_gradient (M := L * N)) B
  rw [← dotProduct_mulVec_effectiveForm_eq ho ho'
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N))] at h₂
  simp only [curlMatrix_mulVec] at h₂
  exact h₁.unique h₂

variable (ι L N) in
/-- `Δ_v + a Q* Q`, with the vector Laplacian `Δ_v = ∂* ∂ + ∂ ∂*` (`curlᵀ curl + ∇ ∇ᵀ`). -/
noncomputable def laplacianForm (a : ℝ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  (curlMatrix ι (L * N))ᵀ * curlMatrix ι (L * N) + gradientMatrix ι L N * (gradientMatrix ι L N)ᵀ +
    a • ((blockAverageMatrix ι L N)ᵀ * blockAverageMatrix ι L N)

/-- **The bounds on the gauge-fixed propagator** (CMP 95 (1.100)):
`Q (Δ_v + a Q*Q)⁻¹ Q* ≤ Q G Q* ≤ a⁻¹`, with the vector Laplacian `Δ_v = ∂* ∂ + ∂ ∂*` in place of
`𝒜_a`'s `∂* ∂ + ∂ R ∂*`; `Δ_v + a Q*Q` is positive definite. With `Δ_v` invertible,
`Q (Δ_v + a Q*Q)⁻¹ Q* = a⁻¹ (1 - φ⁻¹)`, `φ = 1 + a Q Δ_v⁻¹ Q*`
(`Matrix.mul_inv_add_smul_mul_transpose_eq_smul`); on the torus `Δ_v` kills the constant
fields. -/
theorem landau_bounds {a : ℝ} (ha : 0 < a) :
    (a⁻¹ • (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ) -
      blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ).PosSemidef ∧
    (laplacianForm ι L N a).PosDef ∧
    (blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ -
      blockAverageMatrix ι L N * (laplacianForm ι L N a)⁻¹ *
        (blockAverageMatrix ι L N)ᵀ).PosSemidef := by
  have hM := posDef_landauForm (ι := ι) (L := L) (N := N) ha
  set P := 1 - landauProjection ι L N
  have hPsymm : Pᵀ = P := by rw [transpose_sub, transpose_one, isSymm_landauProjection.eq]
  have hPP : P * P = P := by
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      landauProjection_mul_self]
    abel
  have hdiff : laplacianForm ι L N a - landauForm ι L N a =
      (gradientMatrix ι L N * P) * (gradientMatrix ι L N * P)ᵀ := by
    rw [transpose_mul, hPsymm, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, laplacianForm,
      landauForm, transpose_landauGauge_mul_self]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hpsd : (laplacianForm ι L N a - landauForm ι L N a).PosSemidef := by
    rw [hdiff]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (gradientMatrix ι L N * P)
  have hM₀ : (laplacianForm ι L N a).PosDef := by
    simpa using hM.add_posSemidef hpsd
  exact ⟨posSemidef_inv_smul_one_sub_gaugeFixed hM ha, hM₀,
    hM.posSemidef_mul_inv_mul_transpose_sub hM₀ hpsd _⟩

/-- **The orthogonal projection onto the Landau-gauge fields with zero block average** (CMP 95
(1.104)–(1.107)): `A₀ = A - G ∂ R ∂* A - G Q* (Q G Q*)⁻¹ Q A` has `Q A₀ = 0`, `R ∂* A₀ = 0`, and
`A - A₀` is `𝒜_a`-orthogonal to every such field. -/
theorem landau_projection {a : ℝ} (ha : 0 < a) (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    blockAverageMatrix ι L N *ᵥ (A - (landauForm ι L N a)⁻¹ *ᵥ ((landauGauge ι L N)ᵀ *ᵥ
        (landauGauge ι L N *ᵥ A)) - constrainedMinimizer (landauForm ι L N a)⁻¹
          (blockAverageMatrix ι L N) *ᵥ (blockAverageMatrix ι L N *ᵥ A)) = 0 ∧
      landauGauge ι L N *ᵥ (A - (landauForm ι L N a)⁻¹ *ᵥ ((landauGauge ι L N)ᵀ *ᵥ
        (landauGauge ι L N *ᵥ A)) - constrainedMinimizer (landauForm ι L N a)⁻¹
          (blockAverageMatrix ι L N) *ᵥ (blockAverageMatrix ι L N *ᵥ A)) = 0 ∧
      ∀ A', blockAverageMatrix ι L N *ᵥ A' = 0 → landauGauge ι L N *ᵥ A' = 0 →
        A' ⬝ᵥ landauForm ι L N a *ᵥ ((landauForm ι L N a)⁻¹ *ᵥ ((landauGauge ι L N)ᵀ *ᵥ
          (landauGauge ι L N *ᵥ A)) + constrainedMinimizer (landauForm ι L N a)⁻¹
            (blockAverageMatrix ι L N) *ᵥ (blockAverageMatrix ι L N *ᵥ A)) = 0 :=
  gaugeFixed_projection (posDef_landauForm (ι := ι) (L := L) (N := N) ha)
    injective_vecMul_blockAverageMatrix
    exists_gauge_landauGauge A

end Minimizer

/-! ### One Landau object: the averaged complex of the block average -/

section AveragedComplex

theorem eq_zero_of_forall_mulVec_eq_zero {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  classical
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

omit [NeZero L] [NeZero N] in
theorem curlMatrix_mul_toMatrix'_gradient {M : ℕ} [NeZero M] :
    curlMatrix ι M * LinearMap.toMatrix' (gradient (X := ι → ZMod M) (Pi.single · 1)) = 0 := by
  rw [curlMatrix, ← LinearMap.toMatrix'_comp]
  exact (congrArg LinearMap.toMatrix' (LinearMap.ext fun χ ↦ curl_gradient χ)).trans (map_zero _)

theorem curlMatrix_mul_gradientMatrix : curlMatrix ι (L * N) * gradientMatrix ι L N = 0 :=
  curlMatrix_mul_toMatrix'_gradient

variable (ι L N) in
/-- The restriction `Q'` of the potentials to the block centres, as a matrix. -/
noncomputable def centreRestriction : Matrix (ι → ZMod N) (ι → ZMod (L * N)) ℝ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℝ ℝ (torusBlockCenter L N))

theorem centreRestriction_mulVec (χ : (ι → ZMod (L * N)) → ℝ) :
    centreRestriction ι L N *ᵥ χ = χ ∘ torusBlockCenter L N :=
  LinearMap.toMatrix'_mulVec _ χ

/-- **The block average is an averaged complex** with the gradient, the curl and the restriction
to the block centres (`Matrix.IsAveragedComplex`). -/
theorem isAveragedComplex_blockAverageMatrix :
    IsAveragedComplex (curlMatrix ι (L * N)) (gradientMatrix ι L N) (blockAverageMatrix ι L N)
      (centreRestriction ι L N) where
  mul_eq_zero := curlMatrix_mul_gradientMatrix
  mulVec_mulVec_eq_zero χ hχ := by
    rw [centreRestriction_mulVec] at hχ
    rw [gradientMatrix_mulVec, blockAverageMatrix_mulVec, torusBlockAverage_gradient, hχ,
      map_zero]
  exists_eq A hA hQ := by
    rw [curlMatrix_mulVec] at hA
    rw [blockAverageMatrix_mulVec] at hQ
    obtain ⟨φ, hφ, rfl⟩ := exists_eq_gradient_of_curl_eq_zero hA hQ
    exact ⟨φ, by rw [centreRestriction_mulVec]; exact funext hφ, gradientMatrix_mulVec φ⟩
  eq_zero χ hG hQ := by
    rw [gradientMatrix_mulVec] at hG
    rw [centreRestriction_mulVec] at hQ
    exact eq_zero_of_gradient_eq_zero hG (congrFun hQ)
  injective_vecMul := injective_vecMul_blockAverageMatrix

/-- **The Landau condition** `R ∂* A = 0` is the gauge condition of the averaged complex:
`∂* A ⊥ Δ λ` for every `λ` vanishing at the block centres. -/
theorem landauGauge_mulVec_eq_zero_iff {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} :
    landauGauge ι L N *ᵥ A = 0 ↔ ∀ χ, centreRestriction ι L N *ᵥ χ = 0 →
      ((gradientMatrix ι L N)ᵀ *ᵥ A) ⬝ᵥ
        ((gradientMatrix ι L N)ᵀ *ᵥ (gradientMatrix ι L N *ᵥ χ)) = 0 := by
  set K := landauBasis ι L N
  set v := (gradientMatrix ι L N)ᵀ *ᵥ A
  have hCu : IsUnit ((Kᵀ * K)).det := posDef_transpose_mul_landauBasis.det_pos.ne'.isUnit
  have hRv : landauGauge ι L N *ᵥ A = K *ᵥ ((Kᵀ * K)⁻¹ *ᵥ (Kᵀ *ᵥ v)) := by
    rw [landauGauge, ← mulVec_mulVec, landauProjection_mulVec]
  have hdot : ∀ w, v ⬝ᵥ (K *ᵥ w) = (Kᵀ *ᵥ v) ⬝ᵥ w := fun w ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hKw : ∀ w, K *ᵥ w = (gradientMatrix ι L N)ᵀ *ᵥ
      (gradientMatrix ι L N *ᵥ siteExtend ι L N w) := fun w ↦ by
    rw [landauBasis_mulVec, gradientMatrix_mulVec]
  constructor
  · intro h χ hχ
    rw [centreRestriction_mulVec] at hχ
    have hK : Kᵀ *ᵥ v = 0 := by
      rw [hRv] at h
      have h1 := injective_landauBasis_mulVec (ι := ι) (L := L) (N := N)
        (h.trans (mulVec_zero K).symm)
      have := congrArg ((Kᵀ * K) *ᵥ ·) h1
      simp only [mulVec_mulVec, mulVec_zero] at this
      rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hCu, Matrix.one_mul] at this
    have hχ' : siteExtend ι L N (fun x ↦ χ x) = χ := siteExtend_restrict (congrFun hχ)
    rw [← hχ', ← hKw, hdot, hK, zero_dotProduct]
  · intro h
    have hK : Kᵀ *ᵥ v = 0 := by
      have h0 := h (siteExtend ι L N (Kᵀ *ᵥ v)) (by
        rw [centreRestriction_mulVec]
        exact funext fun z ↦ siteExtend_torusBlockCenter _ z)
      rw [← hKw, hdot] at h0
      exact dotProduct_self_eq_zero.1 h0
    rw [hRv, hK, mulVec_zero, mulVec_zero]

/-- **The Landau minimiser of CMP 95 is the Landau minimiser of the averaged complex**, for every
coupling `a > 0`: `G Q* (Q G Q*)⁻¹ = landauMinimizer`, `G = 𝒜_a⁻¹`. -/
theorem constrainedMinimizer_landauForm_eq_landauMinimizer {a : ℝ} (ha : 0 < a) :
    constrainedMinimizer (landauForm ι L N a)⁻¹ (blockAverageMatrix ι L N) =
      landauMinimizer (curlMatrix ι (L * N)) (gradientMatrix ι L N) (blockAverageMatrix ι L N)
        (centreRestriction ι L N) := by
  have h := isAveragedComplex_blockAverageMatrix (ι := ι) (L := L) (N := N)
  have hM := posDef_landauForm (ι := ι) (L := L) (N := N) ha
  set M := landauForm ι L N a
  set Q := blockAverageMatrix ι L N
  set H := constrainedMinimizer M⁻¹ Q
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  refine sub_eq_zero.1 (eq_zero_of_forall_mulVec_eq_zero fun b ↦ ?_)
  rw [sub_mulVec, sub_eq_zero]
  refine (h.eq_landauMinimizer_iff_forall b (H *ᵥ b)).2 ⟨?_, fun y hy ↦ ?_, ?_⟩
  · exact mulVec_constrainedMinimizer_mulVec
      (hM.isUnit_det_mul_inv_mul_transpose injective_vecMul_blockAverageMatrix) b
  · have hF : landauGauge ι L N *ᵥ (H *ᵥ b) = 0 := landauGauge_mulVec_minimizer ha b
    have hMH : M *ᵥ (H *ᵥ b) = Qᵀ *ᵥ ((Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b) := by
      simp only [H, constrainedMinimizer_eq_transpose, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hMu, Matrix.one_mul]
    have h1 : y ⬝ᵥ (M *ᵥ (H *ᵥ b)) = (curlMatrix ι (L * N) *ᵥ y) ⬝ᵥ
        (curlMatrix ι (L * N) *ᵥ (H *ᵥ b)) + (landauGauge ι L N *ᵥ y) ⬝ᵥ
          (landauGauge ι L N *ᵥ (H *ᵥ b)) + a * ((Q *ᵥ y) ⬝ᵥ (Q *ᵥ (H *ᵥ b))) :=
      dotProduct_gaugeFixed_mulVec (D := curlMatrix ι (L * N)) (F := landauGauge ι L N) (Q := Q)
        (a := a) y (H *ᵥ b)
    have h2 : y ⬝ᵥ (M *ᵥ (H *ᵥ b)) = 0 := by
      rw [hMH, dotProduct_mulVec, vecMul_transpose, hy, zero_dotProduct]
    rw [h2, hF, hy, dotProduct_zero, zero_dotProduct, mul_zero, add_zero, add_zero] at h1
    rw [dotProduct_comm]
    exact h1.symm
  · exact landauGauge_mulVec_eq_zero_iff.1 (landauGauge_mulVec_minimizer ha b)

end AveragedComplex

end LatticeGauge.Abelian
