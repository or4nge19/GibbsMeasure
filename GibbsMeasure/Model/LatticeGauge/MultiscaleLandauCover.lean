/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve

/-!
# Finite-cover descent of the native Landau projection

The constrained range is `Δ ker Q′`. Both the scalar operators and their adjoints
intertwine periodic pullback, so the orthogonal projection onto this range does too.
The scalar averaging matrix retains its native cell rows, including wrapped cells.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- Reading a cell-supported averaging only on its native corner rows does not
change its kernel. The site fields here are read on the whole torus. -/
theorem averageOn_univ_mulVec_eq_zero_iff
    (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (v : (ι → ZMod n) × κ → ℂ) :
    averageOn univ L k Ω Q *ᵥ (fun x ↦ v x.1) = 0 ↔ Q *ᵥ v = 0 := by
  classical
  have hav (c : CornerIndex L k Ω univ κ) :
      (averageOn univ L k Ω Q *ᵥ fun x ↦ v x.1) c = (Q *ᵥ v) c.1 := by
    simp only [averageOn, mulVec, dotProduct, submatrix_apply]
    exact Fintype.sum_equiv
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ (fun _ ↦ rfl)
  constructor
  · intro hv
    funext b
    by_cases hb : layerCorner L k Ω b.1 = b.1
    · exact (hav ⟨b, hb, mem_univ _⟩).symm.trans (congrFun hv _)
    · apply Finset.sum_eq_zero
      intro y _
      have hQ : Q b y = 0 := by
        by_contra hy
        have h := hsupp b y hy
        exact hb (h ▸ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block y.1)
      exact mul_eq_zero_of_left hQ _
  · intro hv
    funext c
    exact (hav c).trans (congrFun hv c.1)

/-- The native Landau range on whole-torus site fields. This is a reindexing of
`multiscaleLandauProjection_mulVec_eq_self_iff`, retaining the actual averaging. -/
theorem multiscaleLandauProjection_univ_mulVec_eq_self_iff
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q a))
    (f : (ι → ZMod n) × κ → ℂ) :
    (multiscaleLandauProjection univ L k Ω U Q a).submatrix
        (fun x ↦ ⟨x, mem_univ x.1⟩) (fun x ↦ ⟨x, mem_univ x.1⟩) *ᵥ f = f ↔
      ∃ v, Q *ᵥ v = 0 ∧ ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v = f := by
  let e := (Equiv.subtypeUnivEquiv
    fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm
  have hR := submatrix_mulVec_equiv
    (multiscaleLandauProjection univ L k Ω U Q a) f e e
  have hΔ (v : (ι → ZMod n) × κ → ℂ) :
      laplacianOn univ U *ᵥ (fun x ↦ v x.1) =
        fun x ↦ (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ v) x.1 := by
    change (((torusDiffMatrix U)ᴴ * torusDiffMatrix U).submatrix Subtype.val e.symm) *ᵥ
      (fun x ↦ v x.1) = _
    rw [submatrix_mulVec_equiv]
    rfl
  have hfix := multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB hK (fun x ↦ f x.1)
  constructor
  · intro hf
    have hf' : multiscaleLandauProjection univ L k Ω U Q a *ᵥ (fun x ↦ f x.1) =
        fun x ↦ f x.1 := by
      funext x
      exact congrFun (hR.symm.trans hf) x.1
    obtain ⟨v, hv, hvf⟩ := hfix.1 hf'
    let w : (ι → ZMod n) × κ → ℂ := fun x ↦ v (e x)
    have hw : (fun x ↦ w x.1) = v := rfl
    refine ⟨w, ?_, ?_⟩
    · exact (averageOn_univ_mulVec_eq_zero_iff hgeom hsupp w).1 (hw.symm ▸ hv)
    · have hd := hΔ w
      rw [hw, hvf] at hd
      exact funext fun x ↦ (congrFun hd (e x)).symm
  · rintro ⟨v, hv, hvf⟩
    have hf' := hfix.2 ⟨fun x ↦ v x.1,
      (averageOn_univ_mulVec_eq_zero_iff hgeom hsupp v).2 hv, (hΔ v).trans
        (congrArg (fun w : ((ι → ZMod n) × κ → ℂ) ↦
          fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
            w x.1) hvf)⟩
    exact hR.trans (congrArg (fun w : ({x : (ι → ZMod n) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) ↦ fun x ↦ w (e x)) hf')
 
/-- Finite-cover naturality of the actual Landau projection, reduced only to
invertibility of its native scalar and Gram matrices on the two tori. -/
theorem multiscaleLandauProjection_filter_torusReduce_mulVec
    {m : ℕ} [NeZero m] (h : m ∣ n)
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod m) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M : (ι → ZMod m) → (ι → ZMod m) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : ℝ) :
    let Ω' := fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)
    let U' := fun l : LatticeLink (ι → ZMod n) ι ↦ U ⟨torusReduce ι h l.site, l.dir⟩
    let Q := cellKernelMatrix L k Ω M
    let Q' := cellKernelMatrix L k Ω' (fun c x ↦ M (torusReduce ι h c) (torusReduce ι h x))
    IsUnit (multiscaleOperatorOn univ L k Ω U Q a) →
    IsUnit (cornerGreenSq univ L k Ω U Q a) →
    IsUnit (multiscaleOperatorOn univ L k Ω' U' Q' a) →
    IsUnit (cornerGreenSq univ L k Ω' U' Q' a) →
    ∀ v : {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → ℂ,
      multiscaleLandauProjection univ L k Ω' U' Q' a *ᵥ
          (fun x ↦ v ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩) =
        fun x ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ v)
          ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩ := by
  intro Ω' U' Q Q' hB hK hB' hK' v
  let π : (ι → ZMod n) × κ → (ι → ZMod m) × κ := fun x ↦ (torusReduce ι h x.1, x.2)
  let J : Matrix ((ι → ZMod n) × κ) ((ι → ZMod m) × κ) ℂ :=
    (1 : Matrix ((ι → ZMod m) × κ) _ ℂ).submatrix π id
  have hJ (w : (ι → ZMod m) × κ → ℂ) : J *ᵥ w = fun x ↦ w (π x) := by
    ext x
    change ((1 : Matrix ((ι → ZMod m) × κ) _ ℂ) *ᵥ w) (π x) = w (π x)
    rw [one_mulVec]
  let e := (Equiv.subtypeUnivEquiv
    fun x : (ι → ZMod m) × κ ↦ mem_univ x.1).symm
  let e' := (Equiv.subtypeUnivEquiv
    fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm
  let R := (multiscaleLandauProjection univ L k Ω U Q a).submatrix e e
  let R' := (multiscaleLandauProjection univ L k Ω' U' Q' a).submatrix e' e'
  have hR : IsStarProjection R := by
    have hp := isStarProjection_multiscaleLandauProjection univ hK
    refine ⟨?_, ?_⟩
    · change R * R = R
      dsimp only [R]
      rw [submatrix_mul_equiv]
      exact congrArg (fun A ↦ A.submatrix e e) hp.isIdempotentElem
    · exact (show (multiscaleLandauProjection univ L k Ω U Q a).IsHermitian from
        hp.isSelfAdjoint).submatrix e
  have hR' : IsStarProjection R' := by
    have hp := isStarProjection_multiscaleLandauProjection univ hK'
    refine ⟨?_, ?_⟩
    · change R' * R' = R'
      dsimp only [R']
      rw [submatrix_mul_equiv]
      exact congrArg (fun A ↦ A.submatrix e' e') hp.isIdempotentElem
    · exact (show (multiscaleLandauProjection univ L k Ω' U' Q' a).IsHermitian from
        hp.isSelfAdjoint).submatrix e'
  have hΔ : ((torusDiffMatrix U')ᴴ * torusDiffMatrix U') * J =
      J * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) := by
    apply Matrix.ext_iff_mulVec.2
    intro w
    simp only [← mulVec_mulVec, hJ]
    exact (congrArg (fun z ↦ (torusDiffMatrix U')ᴴ *ᵥ z)
      (covariantDiffMatrix_comp_map_mulVec (torusReduce ι h) (torusReduce_single h) U w)).trans
        (conjTranspose_covariantDiffMatrix_comp_map_mulVec
          (torusReduce ι h) (torusReduce_single h) U (torusDiffMatrix U *ᵥ w))
  have hΔH := congrArg conjTranspose hΔ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at hΔH
  have hQ : Q' * J = J * Q := by
    apply Matrix.ext_iff_mulVec.2
    intro w
    simp only [← mulVec_mulVec, hJ]
    exact cellKernelMatrix_filter_torusReduce_mulVec h hgeom.one_le hgeom.pow_dvd Ω M w
  have hQH : Q * Jᴴ = Jᴴ * Q' := by
    have hq : Q'ᴴ * J = J * Qᴴ := by
      apply Matrix.ext_iff_mulVec.2
      intro w
      simp only [← mulVec_mulVec, hJ]
      exact conjTranspose_cellKernelMatrix_filter_torusReduce_mulVec h hgeom.pow_dvd Ω M w
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      (congrArg conjTranspose hq).symm
  have hnat : R' * J = J * R :=
    mul_eq_of_isStarProjection_of_image_ker hR' hR
      (multiscaleLandauProjection_univ_mulVec_eq_self_iff (hgeom.filter_torusReduce h)
        (fun _ _ ↦ cellKernelMatrix_apply_ne_zero) hB' hK')
      (multiscaleLandauProjection_univ_mulVec_eq_self_iff hgeom
        (fun _ _ ↦ cellKernelMatrix_apply_ne_zero) hB hK)
      hΔ hΔH.symm hQ hQH
  have hn := congrArg (fun A ↦ A *ᵥ fun x ↦ v (e x)) hnat
  simp only [← mulVec_mulVec, hJ, R, R', submatrix_mulVec_equiv] at hn
  exact funext fun x ↦ congrFun hn x.1

/-- The actual flat Landau projection commutes with every finite torus cover.
All scalar and Gram invertibility inputs of the general range argument are discharged. -/
theorem multiscaleLandauProjection_layerCellSumMatrix_one_filter_torusReduce_mulVec
    [Nonempty ι]
    {m : ℕ} [NeZero m] (h : m ∣ n)
    {Ω : ℕ → Finset (ι → ZMod m)} (hgeom : IsMultiscaleGeometry L k Ω)
    (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 < a)
    (v : {x : (ι → ZMod m) × κ // x.1 ∈ (univ : Finset (ι → ZMod m))} → ℂ) :
    multiscaleLandauProjection univ L k
        (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j)) 1
        (layerCellSumMatrix o L k (fun j ↦ univ.filter (torusReduce ι h · ∈ Ω j))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a *ᵥ
          (fun x ↦ v ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩) =
      fun x ↦ (multiscaleLandauProjection univ L k Ω 1
        (layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod m) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) a *ᵥ v)
            ⟨(torusReduce ι h x.1.1, x.1.2), mem_univ _⟩ := by
  let _ := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hq {t : ℕ} [NeZero t] (D : ℕ → Finset (ι → ZMod t)) :
      cellKernelMatrix L k D (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ]
          EuclideanSpace ℂ κ)) = layerCellSumMatrix o L k D 1 := by
    ext b y
    simp [cellKernelMatrix, layerCellSumMatrix, layerTransport_one]
  have hQ {t : ℕ} [NeZero t] {D : ℕ → Finset (ι → ZMod t)}
      (hg : IsMultiscaleGeometry L k D) :
      IsCellAverage L k D (1 : LatticeLink (ι → ZMod t) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k D 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hg ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hB := isUnit_multiscaleOperatorOn hgeom ha.le hγ (hQ hgeom) univ
  have hg' := hgeom.filter_torusReduce h
  have hB' := isUnit_multiscaleOperatorOn hg' ha.le hγ (hQ hg') univ
  have H := multiscaleLandauProjection_filter_torusReduce_mulVec h hgeom
    (1 : LatticeLink (ι → ZMod m) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (fun _ _ ↦ 1) a
  dsimp only at H
  simp only [hq] at H
  exact H hB (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) hB'
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB') v

end LatticeGauge.Multiscale
