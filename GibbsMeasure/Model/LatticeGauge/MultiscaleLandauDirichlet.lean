/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.LandauGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive

/-!
# Dirichlet restriction of the native Landau projection

Research reconstruction rs58 §3. Zero-step scalar averages are identities, so
their kernel is supported in the positive-layer domain. Zero extension identifies
the covariant scalar kernels on complete cells. The flat scalar and squared-Gram
inverses are proved on every support; local flat Landau gauge fixing preserves
all retained line sums. Flat projection and Landau-term compression use the
original outer separation; the corrected nonflat source identification and
mixed propagator endpoints remain owed in REG-X.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A domain containing the positive layers is a union of complete native cells. -/
theorem mem_iff_layerCorner_mem_of_subset (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) (x : ι → ZMod n) : x ∈ S ↔ layerCorner L k Ω x ∈ S := by
  by_cases hx : layer k Ω x = 0
  · have hc : layerCorner L k Ω x = x := by
      ext μ
      simp [layerCorner, blockCorner, hx]
    rw [hc]
  · have hp : 1 ≤ layer k Ω x := by omega
    exact iff_of_true (hS (mem_of_le_layer hgeom.nested le_rfl hp))
      (hS (mem_of_le_layer hgeom.nested le_rfl (by
        rwa [layer_layerCorner hgeom.one_le hgeom.nested hgeom.block])))

/-- Every flat scalar Dirichlet operator of the axial cell sum is invertible
at positive coupling, including empty supports and small periodic volumes. -/
theorem isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) (S : Finset (ι → ZMod n))
    {a : ℝ} (ha : 0 < a) :
    IsUnit (multiscaleOperatorOn S L k Ω 1 (layerCellSumMatrix o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have horder : layerCellSumMatrix o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
      layerCellSumMatrix (univ : Finset ι).toList L k Ω 1 := by
    ext b y
    simp only [layerCellSumMatrix, of_apply, layerTransport_one]
  rw [horder]
  exact isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_one_pos (ι := ι) ha)
    (isCellAverage_layerCellSumMatrix hgeom (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le) S

/-- At a zero-step site the actual covariant scalar average is the identity. -/
theorem averageOn_layerCellSumMatrix_mulVec_of_layer_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    {x : ι → ZMod n} (hx : layer k Ω x = 0) (hxS : x ∈ S) (i : κ) :
    (averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l)
        ⟨(x, i), (by ext μ; simp [layerCorner, blockCorner, hx]), hxS⟩ = l ⟨(x, i), hxS⟩ := by
  have hc : layerCorner L k Ω x = x := by
    ext μ
    simp [layerCorner, blockCorner, hx]
  have hf (y : ι → ZMod n) : layerCorner L k Ω y = x ↔ y = x := by
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc, hx]
    have hz (z : ι → ZMod n) : blockCorner L 0 z = z := by
      ext μ
      simp [blockCorner]
    rw [hz, hz]
  simp only [averageOn, mulVec, dotProduct, submatrix_apply]
  rw [Fintype.sum_eq_single ⟨(x, i), hxS⟩]
  · simp [layerCellSumMatrix, hc, layerTransport_of_layerCorner_eq U hc]
  · intro y hy
    by_cases hxy : y.1.1 = x
    · have hiy : i ≠ y.1.2 := fun hi ↦ hy (Subtype.ext (Prod.ext hxy hi.symm))
      simp [layerCellSumMatrix, hxy, hc, layerTransport_of_layerCorner_eq U hc, hiy]
    · simp [layerCellSumMatrix, hf, hxy]

/-- Scalar zero extension identifies the actual covariant averaging kernels
on complete cells. No inverse or boundary extension theorem is assumed. -/
theorem averageOn_layerCellSumMatrix_extend_eq_zero_iff
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) :
    averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ
        (fun x ↦ Function.extend Subtype.val l 0 x.1) = 0 ↔
      averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0 := by
  have hread := submatrix_mulVec_eq_mulVec_extend Subtype.val_injective
    (Subtype.val : CornerIndex L k Ω S κ → (ι → ZMod n) × κ)
    (layerCellSumMatrix o L k Ω U) l
  constructor
  · intro h
    funext c
    have hc := congrFun h ⟨c.1, c.2.1, mem_univ c.1.1⟩
    rw [averageOn_univ_mulVec] at hc
    change (averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l) c = 0
    exact (congrFun hread c).trans hc
  · intro h
    funext c
    rw [averageOn_univ_mulVec]
    by_cases hc : c.1.1 ∈ S
    · exact (congrFun hread ⟨c.1, c.2.1, hc⟩).symm.trans (congrFun h ⟨c.1, c.2.1, hc⟩)
    · change ∑ y, layerCellSumMatrix o L k Ω U c.1 y *
        Function.extend Subtype.val l 0 y = 0
      apply sum_eq_zero
      intro y _
      by_cases hy : y.1 ∈ S
      · have hz : layerCellSumMatrix o L k Ω U c.1 y = 0 := by
          by_contra hn
          exact hc ((layerCellSumMatrix_apply_ne_zero hn) ▸
            (mem_iff_layerCorner_mem_of_subset hgeom hS y.1).1 hy)
        rw [hz, zero_mul]
      · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)]
        exact mul_zero _

/-- A periodic scalar kernel element vanishes at every zero-layer site,
for the actual covariant average at any background. -/
theorem apply_eq_zero_of_averageOn_univ_layerCellSumMatrix_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl : averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0)
    {x : ι → ZMod n} (hx : layer k Ω x = 0) (i : κ) : l ⟨(x, i), mem_univ x⟩ = 0 := by
  rw [← averageOn_layerCellSumMatrix_mulVec_of_layer_zero hgeom o U l hx (mem_univ x) i, hl]
  rfl

/-- Every periodic kernel element is the zero extension of a Dirichlet kernel
element. Together with the preceding equivalence this is rs58 (3.1) for the
actual covariant axial cell sum. -/
theorem exists_averageOn_layerCellSumMatrix_kernel_extension
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl : averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0) :
    ∃ lS : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ lS = 0 ∧
      (fun x ↦ l ⟨x, mem_univ x.1⟩) = Function.extend Subtype.val lS 0 := by
  let lS : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ :=
    fun x ↦ l ⟨x.1, mem_univ x.1.1⟩
  have he : (fun x ↦ l ⟨x, mem_univ x.1⟩) = Function.extend Subtype.val lS 0 := by
    funext x
    by_cases hx : x.1 ∈ S
    · exact (Subtype.val_injective.extend_apply lS 0 ⟨x, hx⟩).symm
    · rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)]
      have hx0 : layer k Ω x.1 = 0 := by
        by_contra hn
        exact hx (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
      exact apply_eq_zero_of_averageOn_univ_layerCellSumMatrix_eq_zero hgeom o U l hl hx0 x.2
  refine ⟨lS, ?_, he⟩
  apply (averageOn_layerCellSumMatrix_extend_eq_zero_iff hgeom hS o U lS).1
  have he' : (fun x ↦ Function.extend Subtype.val lS 0 x.1) = l := by
    funext x
    exact (congrFun he x.1).symm
  rw [he', hl]

/-- The gradient of a zero-extended scalar field vanishes on every omitted
bond, including incoming bonds and bonds crossing the periodic seam. -/
theorem euclideanField_torusDiffMatrix_submatrix_mulVec_eq_zero_of_not_mem
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    {x : ι → ZMod n} {μ : ι} (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) :
    euclideanField ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ l) (x, μ) = 0 := by
  have hz (y : ι → ZMod n) (hy : y ∉ S) :
      euclideanField (Function.extend Subtype.val l 0) y = 0 := by
    ext i
    exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (by
      have hzS := z.2
      rw [hz] at hzS
      exact hzS)
  rw [submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
  ext i
  simp only [euclideanField, torusDiffMatrix, covariantDiffMatrix_mulVec, ite_true]
  change ((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (euclideanField (Function.extend Subtype.val l 0) (x + Pi.single μ 1))) i -
      euclideanField (Function.extend Subtype.val l 0) x i = 0
  rw [hz _ ht, hz _ hx, map_zero]
  simp

/-- Flat local Landau gauge fixing preserves every retained line sum. The
local scalar kernel is extended using complete cells, rather than assumed
to be the periodic kernel. -/
theorem levelLineSumMatrix_one_mulVec_sub_multiscaleLandauGauge [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    levelLineSumMatrix S o L k Ω 1 *ᵥ
        (v - (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *ᵥ
          (multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *ᵥ v)) =
      levelLineSumMatrix S o L k Ω 1 *ᵥ v := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos (κ := κ) hgeom o S ha
  have hl := (multiscaleLandauGauge_mulVec_spec hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) S
    (fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).1 hx) hB
    (isUnit_cornerGreenSq_layerCellSumMatrix S hB) v).1
  have he := (averageOn_layerCellSumMatrix_extend_eq_zero_iff hgeom hS o 1 _).2 hl
  have hD := levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec hgeom S o
    ((averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o _).1 he)
  have hread : (fun x ↦ Function.extend Subtype.val
      (multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *ᵥ v) 0
        (⟨x, mem_univ x.1⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ univ}).1) =
      Function.extend Subtype.val
        (multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *ᵥ v) 0 := rfl
  rw [hread] at hD
  rw [mulVec_sub, submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective, hD, sub_zero]

/-- The covariant Laplacian commutes with scalar zero extension on the axial
cell-sum kernel, under one-step outer separation. This is the axial analogue
of the kernel-restricted extension step of research reconstruction rs58 §3.
It does not identify a nonflat contour average or compress a Green function. -/
theorem laplacianOn_extend_eq_of_averageOn_layerCellSumMatrix_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (o : List ι) (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hl : averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0) :
    Function.extend Subtype.val (laplacianOn S U *ᵥ l) 0 =
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ Function.extend Subtype.val l 0 := by
  have he := (averageOn_layerCellSumMatrix_extend_eq_zero_iff hgeom hS o U l).2 hl
  have hz (y : ι → ZMod n) (hy : y ∉ Ω 1) :
      euclideanField (Function.extend Subtype.val l 0) y = 0 := by
    have hy0 : layer k Ω y = 0 := by
      by_contra hn
      exact hy (mem_of_le_layer hgeom.nested le_rfl (by omega))
    ext i
    exact apply_eq_zero_of_averageOn_univ_layerCellSumMatrix_eq_zero hgeom o U _ he hy0 i
  funext x
  by_cases hx : x.1 ∈ S
  · rw [Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
    exact congrFun (submatrix_mulVec_eq_mulVec_extend Subtype.val_injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) l) ⟨x, hx⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)]
    have hp (μ : ι) : x.1 + Pi.single μ 1 ∉ Ω 1 := fun hy ↦
      (Nat.not_lt_of_ge (dist_add_single_le_one x.1 μ)) (hsep x.1 hx _ hy)
    have hm (μ : ι) : x.1 - Pi.single μ 1 ∉ Ω 1 := by
      intro hy
      have hd : (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
          x.1 (x.1 - Pi.single μ 1) ≤ 1 := by
        have hd := dist_add_single_le_one (x.1 - Pi.single μ 1) μ
        have he : x.1 - (Pi.single μ 1 : ι → ZMod n) + Pi.single μ 1 = x.1 :=
          sub_add_cancel _ _
        rw [he] at hd
        rw [SimpleGraph.dist_comm]
        exact hd
      exact (Nat.not_lt_of_ge hd) (hsep x.1 hx _ hy)
    have hΔ : euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        Function.extend Subtype.val l 0) x.1 = 0 := by
      change euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
          Function.extend Subtype.val l 0) x.1 = 0
      rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec]
      refine sum_eq_zero fun μ _ ↦ ?_
      rw [hz _ (fun hy ↦ hx (hS hy)), hz _ (hp μ), hz _ (hm μ), smul_zero,
        map_zero, map_zero, sub_zero, sub_zero]
    exact (congrArg (fun v : EuclideanSpace ℂ κ ↦ v x.2) hΔ).symm

/-- Reduction of axial Landau compression to scalar invertibility. The range
is transported by zero extension, using the original one-step outer separation.
The following flat corollary discharges both inverse premises. -/
theorem multiscaleLandauProjection_layerCellSumMatrix_eq_extend_of_isUnit
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (o : List ι) (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    (hBS : IsUnit (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a))
    (hBT : IsUnit (multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a)) :
    let J : Matrix
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
        Subtype.val Subtype.val
    multiscaleLandauProjection (κ := κ) univ L k Ω U (layerCellSumMatrix o L k Ω U) a =
      J * multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a * Jᴴ := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
  let A := {x : (ι → ZMod n) × κ // x.1 ∈ S}
  let J : Matrix T A ℂ := (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
    Subtype.val Subtype.val
  let e : T ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hJ : Jᴴ * J = 1 := by
    change ((1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
      e (Subtype.val : A → _))ᴴ *
        (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
          e (Subtype.val : A → _) = 1
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul]
    ext x y
    simp [Matrix.one_apply, Subtype.ext_iff]
  have hJe (v : A → ℂ) : J *ᵥ v =
      fun x ↦ Function.extend Subtype.val v 0 x.1 := by
    rw [show J = (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
      Subtype.val Subtype.val from rfl,
      submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, one_mulVec]
  have hΔ (v : A → ℂ)
      (hv : averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ v = 0) :
      laplacianOn univ U *ᵥ (J *ᵥ v) = J *ᵥ (laplacianOn S U *ᵥ v) := by
    rw [hJe, hJe]
    have he : Function.extend (Subtype.val : T → _) (fun x : T ↦
        Function.extend (Subtype.val : A → _) v 0 x.1) 0 =
          Function.extend (Subtype.val : A → _) v 0 := by
      funext x
      exact Subtype.val_injective.extend_apply _ _ ⟨x, mem_univ x.1⟩
    rw [laplacianOn, submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, he]
    have hd := laplacianOn_extend_eq_of_averageOn_layerCellSumMatrix_eq_zero
      hgeom hS hsep o U v hv
    exact congrArg (fun f ↦ fun x : T ↦ f x.1) hd.symm
  have hKS := isUnit_cornerGreenSq_layerCellSumMatrix S hBS
  have hKT := isUnit_cornerGreenSq_layerCellSumMatrix univ hBT
  have hsupp : ∀ b y : (ι → ZMod n) × κ,
      layerCellSumMatrix o L k Ω U b y ≠ 0 → layerCorner L k Ω y.1 = b.1 :=
    fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h
  have hfixS := multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S
    (fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).1 hx) hBS hKS
  have hfixT := multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hBT hKT
  apply eq_mul_mul_conjTranspose_of_isStarProjection
    (isStarProjection_multiscaleLandauProjection univ hKT)
    (isStarProjection_multiscaleLandauProjection S hKS) hJ
  intro f
  constructor
  · intro hf
    obtain ⟨l, hl, hlf⟩ := (hfixT f).1 hf
    obtain ⟨lS, hlS, he⟩ := exists_averageOn_layerCellSumMatrix_kernel_extension
      hgeom hS o U l hl
    have hel : J *ᵥ lS = l := by
      rw [hJe]
      funext x
      exact (congrFun he x.1).symm
    refine ⟨laplacianOn S U *ᵥ lS, (hfixS _).2 ⟨lS, hlS, rfl⟩, ?_⟩
    rw [← hΔ lS hlS, hel, hlf]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨lS, hlS, rfl⟩ := (hfixS w).1 hw
    apply (hfixT _).2
    refine ⟨J *ᵥ lS, ?_, hΔ lS hlS⟩
    rw [hJe]
    exact (averageOn_layerCellSumMatrix_extend_eq_zero_iff hgeom hS o U lS).2 hlS

/-- Research reconstruction rs58 (3.3) at the flat field: the actual native
Landau projection is scalar zero extension of its Dirichlet projection.
Scalar and squared-Gram invertibility are proved, on every periodic volume. -/
theorem multiscaleLandauProjection_layerCellSumMatrix_one_eq_extend [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (o : List ι) {a : ℝ} (ha : 0 < a) :
    let J : Matrix
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
        {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix
        Subtype.val Subtype.val
    multiscaleLandauProjection (κ := κ) univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a =
      J * multiscaleLandauProjection S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a * Jᴴ :=
  multiscaleLandauProjection_layerCellSumMatrix_eq_extend_of_isUnit hgeom hS hsep o 1 a
    (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos hgeom o S ha)
    (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos hgeom o univ ha)

/-- Research reconstruction rs58 §3: the actual flat Landau contribution to
one-form energy agrees before and after Dirichlet restriction. -/
theorem torusDiffMatrix_mul_multiscaleLandauProjection_one_eq [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (o : List ι) {a : ℝ} (ha : 0 < a) :
    (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
        multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *
        ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ =
      (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
        multiscaleLandauProjection S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *
        ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ := by
  let T := {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
  let e : T ≃ (ι → ZMod n) × κ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, mem_univ x.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let J : Matrix T {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
    (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix Subtype.val Subtype.val
  have hD : (torusDiffMatrix (κ := κ) 1).submatrix id (Subtype.val : T → _) * J =
      (torusDiffMatrix (κ := κ) 1).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) := by
    change (torusDiffMatrix (κ := κ) 1).submatrix id e *
      (1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ).submatrix e Subtype.val = _
    rw [submatrix_mul_equiv, Matrix.mul_one]
  rw [multiscaleLandauProjection_layerCellSumMatrix_one_eq_extend hgeom hS hsep o ha]
  change _ * (J * _ * Jᴴ) * _ = _
  have hDH := congrArg Matrix.conjTranspose hD
  rw [conjTranspose_mul] at hDH
  calc
    _ = ((torusDiffMatrix (κ := κ) 1).submatrix id (Subtype.val : T → _) * J) *
        multiscaleLandauProjection S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *
        (Jᴴ * ((torusDiffMatrix (κ := κ) 1).submatrix id (Subtype.val : T → _))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD, hDH]

end LatticeGauge.Multiscale
