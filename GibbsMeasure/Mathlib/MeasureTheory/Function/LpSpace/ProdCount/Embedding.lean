/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount.Composition
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Compression

/-!
# Inclusions of finite families of L² fibres

An embedding of finite indices includes the corresponding product L² spaces by zero
extension. The adjoint restricts fibres, and their two compositions are the identity
and the diagonal support projection. These use the existing scalar product L² spaces.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α I J 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [RCLike 𝕜]

/-- Zero extension along an embedding of finite fibre indices. -/
def fibreEmbedding (e : J ↪ I) :
    Lp 𝕜 2 (μ.prod (Measure.count : Measure J)) →L[𝕜]
      Lp 𝕜 2 (μ.prod (Measure.count : Measure I)) :=
  ∑ j, ofFibre 𝕜 (e j) ∘L fibre 𝕜 j

/-- Restriction to an included fibre recovers that fibre of the original function. -/
theorem fibre_fibreEmbedding (e : J ↪ I) (j : J)
    (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure J))) :
    fibre 𝕜 (e j) (fibreEmbedding e f) = fibre 𝕜 j f := by
  classical
  simp only [fibreEmbedding, FunLike.coe_sum, Finset.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, fibre_ofFibre, e.injective.eq_iff]
  simp

/-- Zero extension vanishes on every fibre outside the embedding's range. -/
theorem fibre_fibreEmbedding_eq_zero (e : J ↪ I) (i : I) (hi : i ∉ Set.range e)
    (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure J))) :
    fibre 𝕜 i (fibreEmbedding e f) = 0 := by
  classical
  have h (j : J) : i ≠ e j := fun hji ↦ hi ⟨j, hji.symm⟩
  simp only [fibreEmbedding, FunLike.coe_sum, Finset.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, fibre_ofFibre]
  simp [h]

/-- An included elementary fibre is the same elementary fibre at its new index. -/
theorem fibreEmbedding_ofFibre (e : J ↪ I) (j : J) (g : Lp 𝕜 2 μ) :
    fibreEmbedding e (ofFibre 𝕜 j g) = ofFibre 𝕜 (e j) g := by
  classical
  simp only [fibreEmbedding, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, fibre_ofFibre, apply_ite, map_zero]
  simp

/-- The adjoint of zero extension restricts each included fibre. -/
theorem fibre_adjoint_fibreEmbedding (e : J ↪ I) (j : J)
    (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure I))) :
    fibre 𝕜 j (ContinuousLinearMap.adjoint (fibreEmbedding e) f) = fibre 𝕜 (e j) f := by
  apply ext_inner_left 𝕜
  intro g
  rw [← inner_ofFibre_left, ContinuousLinearMap.adjoint_inner_right,
    fibreEmbedding_ofFibre, inner_ofFibre_left]

/-- Restriction after zero extension is the identity on the smaller product L² space. -/
theorem adjoint_fibreEmbedding_comp (e : J ↪ I) :
    ContinuousLinearMap.adjoint (fibreEmbedding (μ := μ) (𝕜 := 𝕜) e) ∘L
      fibreEmbedding e = ContinuousLinearMap.id 𝕜 _ := by
  ext1 f
  apply ext_fibre (𝕜 := 𝕜)
  intro j
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    fibre_adjoint_fibreEmbedding, fibre_fibreEmbedding]

open Classical in
/-- Zero extension after restriction is the diagonal projection onto the included fibres. -/
theorem fibreEmbedding_comp_adjoint (e : J ↪ I) :
    fibreEmbedding (μ := μ) (𝕜 := 𝕜) e ∘L
      ContinuousLinearMap.adjoint (fibreEmbedding e) =
        fibreMatrix (E := 𝕜) (μ := μ) (diagonal fun i ↦
          if i ∈ Set.range e then (1 : 𝕜) else 0) := by
  classical
  ext1 f
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  rw [ContinuousLinearMap.comp_apply, fibre_fibreMatrix]
  simp only [diagonal_apply, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [fibre_fibreEmbedding, fibre_adjoint_fibreEmbedding, ite_eq_left ⟨j, rfl⟩]
  · rw [fibre_fibreEmbedding_eq_zero e i hi, ite_eq_right hi]

/-- Zero extension preserves the L² norm, including empty index families. -/
theorem norm_fibreEmbedding (e : J ↪ I)
    (f : Lp 𝕜 2 (μ.prod (Measure.count : Measure J))) :
    ‖fibreEmbedding e f‖ = ‖f‖ :=
  (fibreEmbedding e).norm_map_iff_adjoint_comp_self.mpr
    (adjoint_fibreEmbedding_comp e) f

/-- A matrix field applied to an elementary fibre gives its corresponding column. -/
theorem fibre_fibreMatrixMul_ofFibre (m : α → Matrix I J 𝕜)
    (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) (i : I) (j : J) (g : Lp 𝕜 2 μ) :
    fibre 𝕜 i (fibreMatrixMul μ m hm (ofFibre 𝕜 j g)) =
      mulOfMemLpTop 2 μ (fun x ↦ m x i j) (hm i j) g := by
  classical
  simp only [fibre_fibreMatrixMul, fibre_ofFibre, apply_ite, map_zero]
  simp

variable {K L : Type*}
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]

/-- Compression of a rectangular matrix field is its pointwise boundary submatrix. -/
theorem adjoint_fibreEmbedding_comp_fibreMatrixMul_comp (e : K ↪ I) (f : L ↪ J)
    (m : α → Matrix I J 𝕜) (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ) :
    ContinuousLinearMap.adjoint (fibreEmbedding e) ∘L
      fibreMatrixMul μ m hm ∘L fibreEmbedding f =
        fibreMatrixMul μ (fun x ↦ (m x).submatrix e f) (fun i j ↦ hm (e i) (f j)) := by
  ext1 g
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fibre_adjoint_fibreEmbedding]
  refine Eq.trans ?_ (fibre_fibreMatrixMul (fun x ↦ (m x).submatrix e f)
    (fun i j ↦ hm (e i) (f j)) i g).symm
  simp only [fibreEmbedding, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum, fibre_fibreMatrixMul_ofFibre,
    submatrix_apply]

/-- Extending a compressed matrix field recovers the original operator when its rows
and columns vanish outside the included indices. The support conditions hold almost
everywhere and do not change the underlying measure. -/
theorem fibreEmbedding_comp_fibreMatrixMul_comp_adjoint (e : K ↪ I) (f : L ↪ J)
    (m : α → Matrix I J 𝕜) (hm : ∀ i j, MemLp (fun x ↦ m x i j) ∞ μ)
    (he : ∀ i j, ∀ᵐ x ∂μ, i ∉ Set.range e → m x i j = 0)
    (hf : ∀ i j, ∀ᵐ x ∂μ, j ∉ Set.range f → m x i j = 0) :
    fibreEmbedding e ∘L
      fibreMatrixMul μ (fun x ↦ (m x).submatrix e f) (fun i j ↦ hm (e i) (f j)) ∘L
        ContinuousLinearMap.adjoint (fibreEmbedding f) = fibreMatrixMul μ m hm := by
  classical
  let p : Matrix I I 𝕜 := diagonal fun i ↦ if i ∈ Set.range e then 1 else 0
  let q : Matrix J J 𝕜 := diagonal fun j ↦ if j ∈ Set.range f then 1 else 0
  have hp : ∀ i j, MemLp (fun _ : α ↦ p i j) ∞ μ := fun _ _ ↦ memLp_top_const _
  have hq : ∀ i j, MemLp (fun _ : α ↦ q i j) ∞ μ := fun _ _ ↦ memLp_top_const _
  have hpm := memLp_matrix_mul (fun _ : α ↦ p) m hp hm
  have hpmq := memLp_matrix_mul (fun x ↦ p * m x) (fun _ ↦ q) hpm hq
  rw [← adjoint_fibreEmbedding_comp_fibreMatrixMul_comp e f m hm]
  calc
    _ = (fibreEmbedding e ∘L ContinuousLinearMap.adjoint (fibreEmbedding e)) ∘L
        fibreMatrixMul μ m hm ∘L
          (fibreEmbedding f ∘L ContinuousLinearMap.adjoint (fibreEmbedding f)) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = fibreMatrix (E := 𝕜) (μ := μ) p ∘L fibreMatrixMul μ m hm ∘L
        fibreMatrix (E := 𝕜) (μ := μ) q := by
      rw [fibreEmbedding_comp_adjoint, fibreEmbedding_comp_adjoint]
    _ = fibreMatrixMul μ (fun x ↦ p * m x * q) hpmq := by
      rw [fibreMatrixMul_mul (fun x ↦ p * m x) (fun _ ↦ q) hpm hq,
        fibreMatrixMul_mul (fun _ ↦ p) m hp hm, fibreMatrixMul_const,
        fibreMatrixMul_const, ContinuousLinearMap.comp_assoc]
    _ = fibreMatrixMul μ m hm := by
      apply fibreMatrixMul_congr
      intro i j
      filter_upwards [he i j, hf i j] with x hei hfj
      simp only [p, q, diagonal_mul, mul_diagonal]
      by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range f
      · simp only [ite_eq_left hi, ite_eq_left hj, one_mul, mul_one]
      · simp only [ite_eq_right hj, mul_zero, hfj hj]
      · simp only [ite_eq_right hi, zero_mul, hei hi]
      · simp only [ite_eq_right hi, zero_mul, hei hi]

/-- Diagonal fibre operators restrict to the included diagonal without changing it. -/
theorem fibreMatrix_diagonal_comp_fibreEmbedding [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (w : I → 𝕜) :
    fibreMatrix (E := 𝕜) (μ := μ) (diagonal w) ∘L fibreEmbedding e =
      fibreEmbedding e ∘L fibreMatrix (E := 𝕜) (μ := μ) (diagonal (w ∘ e)) := by
  classical
  ext1 g
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  simp only [ContinuousLinearMap.comp_apply, fibre_fibreMatrix, diagonal_apply,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [fibre_fibreEmbedding, fibre_fibreEmbedding]
    simp only [fibre_fibreMatrix, diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  · rw [fibre_fibreEmbedding_eq_zero e i hi, fibre_fibreEmbedding_eq_zero e i hi,
      smul_zero]

omit [SFinite μ] [Fintype I] in
/-- Multiplication by a base function restricts to the same multiplication on each fibre. -/
theorem fibre_mulOfMemLpTop_comp_fst [Finite I] (m : α → 𝕜) (hm : MemLp m ∞ μ)
    (i : I) (g : Lp 𝕜 2 (μ.prod (Measure.count : Measure I))) :
    fibre 𝕜 i (mulOfMemLpTop 2 (μ.prod Measure.count) (fun p : α × I ↦ m p.1)
      (hm.comp_fst Measure.count) g) = mulOfMemLpTop 2 μ m hm (fibre 𝕜 i g) := by
  apply Lp.ext
  filter_upwards [coeFn_fibre (𝕜 := 𝕜) i (mulOfMemLpTop 2 (μ.prod Measure.count)
      (fun p : α × I ↦ m p.1) (hm.comp_fst Measure.count) g),
    ae_prod_count_iff.1 (coeFn_mulOfMemLpTop (fun p : α × I ↦ m p.1)
      (hm.comp_fst Measure.count) g) i,
    coeFn_mulOfMemLpTop m hm (fibre 𝕜 i g), coeFn_fibre (𝕜 := 𝕜) i g] with x h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans (congrArg (m x * ·) h4)).symm)

/-- Scalar multiplication on the base commutes with zero extension of finite fibres. -/
theorem mulOfMemLpTop_comp_fst_comp_fibreEmbedding (e : J ↪ I)
    (m : α → 𝕜) (hm : MemLp m ∞ μ) :
    mulOfMemLpTop 2 (μ.prod Measure.count) (fun p : α × I ↦ m p.1)
      (hm.comp_fst Measure.count) ∘L fibreEmbedding e =
        fibreEmbedding e ∘L mulOfMemLpTop 2 (μ.prod Measure.count)
          (fun p : α × J ↦ m p.1) (hm.comp_fst Measure.count) := by
  ext1 g
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fibre_mulOfMemLpTop_comp_fst m hm]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [fibre_fibreEmbedding, fibre_fibreEmbedding, fibre_mulOfMemLpTop_comp_fst m hm]
  · rw [fibre_fibreEmbedding_eq_zero e i hi, fibre_fibreEmbedding_eq_zero e i hi, map_zero]

/-- A constant fibre matrix sends an elementary fibre to its corresponding column. -/
theorem fibre_fibreMatrix_ofFibre (M : Matrix I I 𝕜) (i j : I) (g : Lp 𝕜 2 μ) :
    fibre 𝕜 i (fibreMatrix (E := 𝕜) (μ := μ) M (ofFibre 𝕜 j g)) = M i j • g := by
  classical
  rw [fibre_fibreMatrix]
  simp only [fibre_ofFibre, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- A matrix preserving an included finite family of fibres intertwines its zero
extension with the compressed matrix. Only columns of included indices need support. -/
theorem fibreMatrix_comp_fibreEmbedding (e : J ↪ I) (M : Matrix I I 𝕜)
    (hM : ∀ i j, i ∉ Set.range e → M i (e j) = 0) :
    fibreMatrix (E := 𝕜) (μ := μ) M ∘L fibreEmbedding e =
      fibreEmbedding (𝕜 := 𝕜) (μ := μ) e ∘L
        fibreMatrix (E := 𝕜) (μ := μ) (M.submatrix e e) := by
  classical
  ext1 g
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  have hleft : fibre 𝕜 i (fibreMatrix M (fibreEmbedding e g)) =
      ∑ j, M i (e j) • fibre 𝕜 j g := by
    simp only [fibreEmbedding, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, map_sum, fibre_fibreMatrix_ofFibre]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hleft]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [fibre_fibreEmbedding, fibre_fibreMatrix]
    rfl
  · rw [fibre_fibreEmbedding_eq_zero e i hi]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hM i j hi, zero_smul]


/-- Zero extension of finite L² fibres preserves the trace of a product of two
Hilbert–Schmidt maps. The intermediate Hilbert space and bases may differ. -/
theorem tsum_inner_fibreEmbedding_comp_comp_adjoint
    {G η θ ξ : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (e : J ↪ I) (b : HilbertBasis η 𝕜 (Lp 𝕜 2 (μ.prod (Measure.count : Measure J))))
    (c : HilbertBasis θ 𝕜 (Lp 𝕜 2 (μ.prod (Measure.count : Measure I))))
    (d : HilbertBasis ξ 𝕜 G)
    (X : G →L[𝕜] Lp 𝕜 2 (μ.prod (Measure.count : Measure J)))
    (Y : Lp 𝕜 2 (μ.prod (Measure.count : Measure J)) →L[𝕜] G)
    (hX : ∑' i, ‖X (d i)‖ₑ ^ 2 ≠ ∞) (hY : ∑' i, ‖Y (b i)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ⟪c i, (fibreEmbedding e ∘L X ∘L Y ∘L
      ContinuousLinearMap.adjoint (fibreEmbedding e)) (c i)⟫_𝕜 =
        ∑' i, ⟪b i, (X ∘L Y) (b i)⟫_𝕜 := by
  let j : Lp 𝕜 2 (μ.prod (Measure.count : Measure J)) →ₗᵢ[𝕜]
      Lp 𝕜 2 (μ.prod (Measure.count : Measure I)) :=
    { toLinearMap := (fibreEmbedding e).toLinearMap, norm_map' := norm_fibreEmbedding e }
  exact ContinuousLinearMap.tsum_inner_isometry_comp_comp_adjoint b c d j X Y hX hY

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]

omit [SFinite ν] [Fintype I] in
/-- Restricting a fibre commutes with measure-preserving changes of the base variable. -/
theorem fibre_compMeasurePreserving [Finite I] {φ : α → β}
    (hφ : MeasurePreserving φ μ ν)
    (j : I) (g : Lp 𝕜 2 (ν.prod (Measure.count : Measure I))) :
    fibre 𝕜 j (compMeasurePreserving (fun p : α × I ↦ (φ p.1, p.2))
      (hφ.prod (MeasurePreserving.id Measure.count)) g) =
        compMeasurePreserving φ hφ (fibre 𝕜 j g) := by
  apply Lp.ext
  filter_upwards [coeFn_fibre (𝕜 := 𝕜) j (compMeasurePreserving
      (fun p : α × I ↦ (φ p.1, p.2)) (hφ.prod (MeasurePreserving.id Measure.count)) g),
    ae_prod_count_iff.1 (coeFn_compMeasurePreserving g
      (hφ.prod (MeasurePreserving.id Measure.count))) j,
    coeFn_compMeasurePreserving (fibre 𝕜 j g) hφ,
    hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_fibre (𝕜 := 𝕜) j g)] with x h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans h4).symm)

/-- Zero extension of finite fibres commutes with measure-preserving base pullback. -/
theorem compMeasurePreserving_comp_fibreEmbedding {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) (e : J ↪ I) :
    (compMeasurePreservingₗᵢ 𝕜 (fun p : α × I ↦ (φ p.1, p.2))
      (hφ.prod (MeasurePreserving.id Measure.count))).toContinuousLinearMap ∘L
        fibreEmbedding e =
      fibreEmbedding e ∘L (compMeasurePreservingₗᵢ 𝕜
        (fun p : α × J ↦ (φ p.1, p.2))
          (hφ.prod (MeasurePreserving.id Measure.count))).toContinuousLinearMap := by
  ext1 g
  apply ext_fibre (𝕜 := 𝕜)
  intro i
  change fibre 𝕜 i (compMeasurePreserving _ _ (fibreEmbedding e g)) =
    fibre 𝕜 i (fibreEmbedding e (compMeasurePreserving _ _ g))
  rw [fibre_compMeasurePreserving hφ]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [fibre_fibreEmbedding, fibre_fibreEmbedding, fibre_compMeasurePreserving hφ]
  · rw [fibre_fibreEmbedding_eq_zero e i hi, fibre_fibreEmbedding_eq_zero e i hi]
    exact (compMeasurePreservingₗᵢ 𝕜 φ hφ).map_zero

end MeasureTheory.Lp
