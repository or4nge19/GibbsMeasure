/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Lebesgue measure along a frame: the Gram determinant

* `Pi.basisFun_addHaar`: Lebesgue measure of `ℝ^ι` is the Haar measure of the standard basis;
* **the volume of a parallelepiped is the square root of its Gram determinant**
  (`MeasureTheory.volume_parallelepiped_eq_ofReal_sqrt_det`), for a basis of `ℝ^ι` indexed by
  any type;
* **Lebesgue measure along a frame and an orthogonal Euclidean complement**
  (`MeasureTheory.volume_eq_sqrt_det_gram_smul_map`,
  `MeasureTheory.measurePreserving_sqrt_det_gram_smul_prod`): if
  `L (s, y) = ∑ᵢ sᵢ vᵢ + f y : ℝ^κ × F ≃ ℝ^ι` with `f` a linear isometry from a Euclidean space
  onto a complement orthogonal to the `vᵢ`, then Lebesgue measure of `ℝ^ι` is
  `√(det (vᵢ ⬝ᵥ vⱼ))` times the image of Lebesgue measure under `L`;
* **the Jacobian of the fibre chart**
  (`MeasureTheory.volume_eq_inv_sqrt_det_mul_transpose_smul_map`, rs19 (R4-15)): for `Q H = 1`
  and an isometry `f` onto `ker Q`, Lebesgue measure of `ℝ^ι` is `det (Q Qᵀ)^{-1/2}` times the
  image of Lebesgue measure under `(b, y) ↦ H b + f y`; the chart
  exists for every `Q` with a right inverse (`MeasureTheory.exists_linearEquiv_mulVec_add_ker`).

## Searches

Mathlib `d13f23b7`: `Module.Basis.addHaar`, `Module.Basis.map_addHaar`,
`Module.Basis.prod_addHaar`, `MeasureTheory.Measure.addHaar_parallelepiped`,
`MeasureTheory.addHaarMeasure_eq_volume_pi` and `OrthonormalBasis.addHaar_eq_volume` are consumed;
there is no Gram-determinant formula for the volume of a parallelepiped (`grep -i gram` in
`MeasureTheory`: `L2Space` only; `GramMatrix.lean`: linear independence only) and no
`Pi.basisFun` Haar lemma.
-/

@[expose] public section

open MeasureTheory Set

open Module Matrix in
/-- **Lebesgue measure of `ℝ^ι` is the Haar measure of the standard basis.** -/
theorem Pi.basisFun_addHaar (ι : Type*) [Fintype ι] :
    (Pi.basisFun ℝ ι).addHaar = volume := by
  rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

namespace MeasureTheory

open Module Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The volume of a parallelepiped is the square root of its Gram determinant**: for a basis
`w` of `ℝ^ι` (indexed by any type), `vol (parallelepiped w) = √(det (w i ⬝ᵥ w j))`. -/
theorem volume_parallelepiped_eq_ofReal_sqrt_det (w : Basis κ ℝ (ι → ℝ)) :
    volume (parallelepiped w) = ENNReal.ofReal √(Matrix.of fun i j ↦ w i ⬝ᵥ w j).det := by
  classical
  set σ := (Pi.basisFun ℝ ι).indexEquiv w
  set M := (Pi.basisFun ℝ ι).toMatrix (w ∘ σ)
  have hM : Mᵀ * M = (Matrix.of fun i j ↦ w i ⬝ᵥ w j).submatrix σ σ := by
    ext a b
    simp [M, Matrix.mul_apply, Basis.toMatrix_apply, dotProduct]
  have hdet : (Matrix.of fun i j ↦ w i ⬝ᵥ w j).det = M.det ^ 2 := by
    rw [← det_submatrix_equiv_self σ, ← hM, det_mul, det_transpose, sq]
  rw [← parallelepiped_comp_equiv w σ, ← Pi.basisFun_addHaar, Measure.addHaar_parallelepiped,
    Basis.det_apply, hdet, Real.sqrt_sq_eq_abs]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Lebesgue measure along a frame and an orthogonal Euclidean complement**: let
`L (s, y) = ∑ᵢ sᵢ vᵢ + f y` be a linear equivalence `ℝ^κ × F ≃ ℝ^ι`, where `f` is a linear isometry
from a Euclidean space `F` into `ℝ^ι` with the Euclidean norm whose range is orthogonal to every
`vᵢ`. Then Lebesgue measure of `ℝ^ι` is `√(det (vᵢ ⬝ᵥ vⱼ))` times the image of Lebesgue measure
under `L`. -/
theorem volume_eq_sqrt_det_gram_smul_map (v : κ → ι → ℝ) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ)) (hL : ∀ p, L p = ∑ i, p.1 i • v i + (f p.2).ofLp)
    (hvf : ∀ i y, v i ⬝ᵥ (f y).ofLp = 0) :
    (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal √(Matrix.of fun i j ↦ v i ⬝ᵥ v j).det •
        (volume.prod volume).map L := by
  classical
  set o := stdOrthonormalBasis ℝ F
  set B := (Pi.basisFun ℝ κ).prod o.toBasis
  have hB : B.addHaar = (volume : Measure (κ → ℝ)).prod (volume : Measure F) := by
    rw [Basis.prod_addHaar, Pi.basisFun_addHaar, o.addHaar_eq_volume]
  set ω := B.map L
  have hmap : (volume.prod volume).map L = ω.addHaar := by
    rw [← hB]
    exact B.map_addHaar L.toContinuousLinearEquiv
  have hω : ∀ i, ω i = Sum.elim v (fun j ↦ (f (o j)).ofLp) i := by
    rintro (i | j)
    · simp [ω, B, hL, Pi.single_apply]
    · simp [ω, B, hL]
  have hgram : (Matrix.of fun i j ↦ ω i ⬝ᵥ ω j) =
      Matrix.fromBlocks (Matrix.of fun i j ↦ v i ⬝ᵥ v j) 0 0 1 := by
    ext (i | i) (j | j)
    · simp [hω]
    · simp [hω, hvf]
    · simp [hω, dotProduct_comm _ (v j), hvf]
    · simp only [hω, Sum.elim_inr, of_apply, fromBlocks_apply₂₂]
      have h := EuclideanSpace.inner_eq_star_dotProduct (f (o j)) (f (o i))
      rw [star_trivial, LinearIsometry.inner_map_map, orthonormal_iff_ite.1 o.orthonormal] at h
      rw [← h, Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
  have hvol : (volume : Measure (ι → ℝ)) = volume (parallelepiped ω) • ω.addHaar := by
    rw [ω.addHaar_def, ← ω.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume ω.parallelepiped
  rw [hvol, volume_parallelepiped_eq_ofReal_sqrt_det, hgram, det_fromBlocks_zero₂₁, det_one,
    mul_one, hmap]

/-- `volume_eq_sqrt_det_gram_smul_map` as a measure-preserving map. -/
theorem measurePreserving_sqrt_det_gram_smul_prod (v : κ → ι → ℝ) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ)) (hL : ∀ p, L p = ∑ i, p.1 i • v i + (f p.2).ofLp)
    (hvf : ∀ i y, v i ⬝ᵥ (f y).ofLp = 0) :
    MeasurePreserving L
      (ENNReal.ofReal √(Matrix.of fun i j ↦ v i ⬝ᵥ v j).det • volume.prod volume) volume := by
  have hmeas := L.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  rw [Measure.map_smul, ← volume_eq_sqrt_det_gram_smul_map v f L hL hvf]
  all_goals exact hmeas.aemeasurable

/-- **The Jacobian `J_Q` of the fibre chart** (rs19 (R4-15)): let `Q` have a right inverse `H`,
and let `f` be a linear isometry from a Euclidean space `F` into `ℝ^ι` with range in `ker Q`,
such that `L (b, y) = H b + f y` is a linear equivalence `ℝ^κ × F ≃ ℝ^ι` (so `f` is onto
`ker Q`). Then Lebesgue measure of `ℝ^ι` is `det (Q Qᵀ)^{-1/2}` times the image of Lebesgue
measure under `L`: `∫ φ = J_Q ∫_b ∫_y φ (H b + f y)`, `J_Q = det (Q Qᵀ)^{-1/2}`, independent of
the right inverse `H`. Proof: the shear `(b, y) ↦ (b, y - g b)`, `f (g b) = (H - H⊥) b`, moves `H`
to `H⊥ = Qᵀ (Q Qᵀ)⁻¹`, whose columns are orthogonal to `ker Q` with Gram matrix `(Q Qᵀ)⁻¹`
(`volume_eq_sqrt_det_gram_smul_map`). -/
theorem volume_eq_inv_sqrt_det_mul_transpose_smul_map (Q : Matrix κ ι ℝ) (H : Matrix ι κ ℝ)
    (hQH : Q * H = 1) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (hf : ∀ y, Q *ᵥ (f y).ofLp = 0)
    (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ)) (hL : ∀ p, L p = H *ᵥ p.1 + (f p.2).ofLp) :
    (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal (√(Q * Qᵀ).det)⁻¹ • (volume.prod volume).map L := by
  classical
  set G := Q * Qᵀ with hG
  have hinj : Function.Injective Q.vecMul := fun v w hvw ↦ by
    have := congrArg (fun u ↦ u ᵥ* H) hvw
    simpa [vecMul_vecMul, hQH] using this
  have hpos : 0 < G.det := by
    have := Matrix.PosDef.mul_conjTranspose_self Q hinj
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.det_pos
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hpos.ne'
  have hGT : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
  set H₀ := Qᵀ * G⁻¹ with hH₀
  have hQH₀ : Q * H₀ = 1 := by rw [hH₀, ← Matrix.mul_assoc, ← hG, mul_nonsing_inv G hGu]
  set v : κ → ι → ℝ := fun j i ↦ H₀ i j with hv
  have hgram : (Matrix.of fun i j ↦ v i ⬝ᵥ v j) = G⁻¹ := by
    have e : (Matrix.of fun i j ↦ v i ⬝ᵥ v j) = H₀ᵀ * H₀ := by
      ext i j
      simp [hv, Matrix.mul_apply, dotProduct]
    rw [e, hH₀, transpose_mul, transpose_nonsing_inv, hGT, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, ← hG, mul_nonsing_inv G hGu, Matrix.mul_one]
  have hvf : ∀ j y, v j ⬝ᵥ (f y).ofLp = 0 := fun j y ↦ by
    have e : v j ⬝ᵥ (f y).ofLp = (H₀ᵀ *ᵥ (f y).ofLp) j := by
      simp [hv, mulVec, dotProduct]
    rw [e, hH₀, transpose_mul, ← mulVec_mulVec, transpose_transpose, hf, mulVec_zero,
      Pi.zero_apply]
  -- the shear moving `H` to `H₀`
  set g : (κ → ℝ) →ₗ[ℝ] F :=
    LinearMap.snd ℝ (κ → ℝ) F ∘ₗ L.symm.toLinearMap ∘ₗ Matrix.toLin' (H - H₀) with hg
  have hfg : ∀ b, (f (g b)).ofLp = (H - H₀) *ᵥ b := fun b ↦ by
    set p := L.symm ((H - H₀) *ᵥ b) with hp
    have hLp : H *ᵥ p.1 + (f p.2).ofLp = (H - H₀) *ᵥ b := by rw [← hL, hp, L.apply_symm_apply]
    have h1 : p.1 = 0 := by
      have := congrArg (Q *ᵥ ·) hLp
      simpa [mulVec_add, mulVec_mulVec, hQH, hf, Matrix.mul_sub, hQH₀] using this
    rw [h1, mulVec_zero, zero_add] at hLp
    have e : g b = p.2 := by
      simp only [hg, hp, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Matrix.toLin'_apply, LinearMap.snd_apply]
    rw [e]
    exact hLp
  set S : ((κ → ℝ) × F) ≃ₗ[ℝ] ((κ → ℝ) × F) :=
    (LinearEquiv.refl ℝ (κ → ℝ)).skewProd (LinearEquiv.refl ℝ F) (-g) with hS
  set L₀ := S.trans L with hL₀
  have hL₀p : ∀ p, L₀ p = ∑ i, p.1 i • v i + (f p.2).ofLp := fun p ↦ by
    have e : ∑ i, p.1 i • v i = H₀ *ᵥ p.1 := by
      ext a
      simp [hv, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e, hL₀, LinearEquiv.trans_apply, hS, LinearEquiv.skewProd_apply, hL]
    simp only [LinearEquiv.refl_apply, LinearMap.neg_apply, map_add, map_neg,
      WithLp.ofLp_add, WithLp.ofLp_neg, hfg, sub_mulVec]
    abel
  have hSm : MeasurePreserving S (volume.prod volume) (volume.prod volume) := by
    have := (MeasurePreserving.id (volume : Measure (κ → ℝ))).skew_product
      (g := fun b y ↦ y + (-g) b) (μc := (volume : Measure F)) (μd := volume)
      (by fun_prop) (Filter.Eventually.of_forall fun b ↦ map_add_right_eq_self _ _)
    convert this using 1
    funext p
    simp [hS]
  have hmap : (volume.prod volume).map L₀ = (volume.prod volume).map L := by
    have e : ⇑L₀ = L ∘ S := rfl
    have hLm : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
    rw [e, ← Measure.map_map hLm hSm.measurable, hSm.map_eq]
  rw [volume_eq_sqrt_det_gram_smul_map v f L₀ hL₀p hvf, hgram, det_nonsing_inv,
    Ring.inverse_eq_inv', Real.sqrt_inv, hmap]

/-- **The fibre chart exists** (a witness of the hypotheses of
`volume_eq_inv_sqrt_det_mul_transpose_smul_map`): for `Q` with a right inverse `H`, the kernel
`K = {v | Q v = 0}` of `Q` in `EuclideanSpace ℝ ι`, with its subspace isometry, satisfies
`Q (y : ℝ^ι) = 0`, and `(b, y) ↦ H b + y` is a linear equivalence `ℝ^κ × K ≃ ℝ^ι`. -/
theorem exists_linearEquiv_mulVec_add_ker (Q : Matrix κ ι ℝ) (H : Matrix ι κ ℝ)
    (hQH : Q * H = 1) :
    let K := LinearMap.ker (Matrix.mulVecLin Q ∘ₗ (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)
    (∀ y : K, Q *ᵥ (K.subtypeₗᵢ y).ofLp = 0) ∧
      ∃ L : ((κ → ℝ) × K) ≃ₗ[ℝ] (ι → ℝ), ∀ p, L p = H *ᵥ p.1 + (K.subtypeₗᵢ p.2).ofLp := by
  intro K
  have hK : ∀ v : EuclideanSpace ℝ ι, v ∈ K ↔ Q *ᵥ v.ofLp = 0 := fun v ↦ by
    simp [K, LinearMap.mem_ker]
  refine ⟨fun y ↦ (hK y).1 y.2, ?_⟩
  refine ⟨{ toFun := fun p ↦ H *ᵥ p.1 + (p.2 : EuclideanSpace ℝ ι).ofLp
            map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, mulVec_add,
              Submodule.coe_add, WithLp.ofLp_add]; abel
            map_smul' := fun c p ↦ by simp [mulVec_smul, smul_add]
            invFun := fun x ↦ (Q *ᵥ x, ⟨WithLp.toLp 2 (x - H *ᵥ (Q *ᵥ x)), (hK _).2 (by
              simp [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQH])⟩)
            left_inv := fun p ↦ by
              have hz : Q *ᵥ (p.2 : EuclideanSpace ℝ ι).ofLp = 0 := (hK _).1 p.2.2
              ext
              · simp [mulVec_add, mulVec_mulVec, hQH, hz]
              · simp [mulVec_add, mulVec_mulVec, hQH, hz]
            right_inv := fun x ↦ by simp }, fun p ↦ rfl⟩

end MeasureTheory
