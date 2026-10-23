/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection

/-!
# The Landau projection `R(U)` of the multiscale averaging

T. Bałaban, CMP 99 (1985), 389, (3.21)–(3.25): on the fields supported on `S = Ω₀` (Dirichlet
conditions), with the covariant Laplacian `Δ_U = D_U* D_U` (`laplacianOn`), the averaging `Q'`
(`averageOn`) and `G' = (Ω₀ (Δ_U + Q'* a Q') Ω₀)⁻¹` (`multiscaleOperatorOn`), the Landau
projection is

  `R(U) = I - G' Q'* (Q' G'² Q'*)⁻¹ Q' G'` (`multiscaleLandauProjection`).

* **`R(U)` is a star projection** if `Q' G'² Q'*` is invertible
  (`isStarProjection_multiscaleLandauProjection`).
* **Its range is `Δ_U N(Q')`** (CMP 99 (3.21)): if `S` is a union of cells and the averaging reads
  each cell only on its sites, then `Ω₀ (Δ_U + Q'* a Q') Ω₀ = Δ_U + Q'* W Q'` on `S`
  (`multiscaleOperatorOn_eq_add`), and `R f = f` iff `f = Δ_U λ` with `Q' λ = 0`
  (`multiscaleLandauProjection_mulVec_eq_self_iff`).
* **The variational characterisation** (3.22): `‖f - R f‖ ≤ ‖f - Δ_U λ‖` for every `λ` with
  `Q' λ = 0` (`re_star_sub_multiscaleLandauProjection_dotProduct_le`).
* **Invertibility.** `G'` exists for every averaging of the cells
  (`isUnit_multiscaleOperatorOn`), and `Q' G'² Q'*` for the covariant axial cell sum, whose adjoint
  reads a coarse vector back at the corners (`conjTranspose_averageOn_mulVec_corner`,
  `isUnit_cornerGreenSq_layerCellSumMatrix`).

At `U = 1`, with real coordinates and `Q'` the block mean, this is W94's
`Matrix.landauProjectionOf ∂ Q'` (`Matrix.landauProjectionOf_eq_one_sub`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- The covariant Laplacian `Δ_U = D_U* D_U` with Dirichlet conditions outside `S`. -/
noncomputable def laplacianOn (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
  ((torusDiffMatrix U)ᴴ * torusDiffMatrix U).submatrix Subtype.val Subtype.val

/-- The weights `a ℓ(c)^{-2-d}` on the coarse indices. -/
noncomputable def cornerWeight (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) :
    Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ :=
  diagonal fun i ↦ ((cellWeight L k Ω a i.1.1 : ℝ) : ℂ)

/-- **The Landau projection** `R(U) = I - G' Q'* (Q' G'² Q'*)⁻¹ Q' G'` (T. Bałaban, CMP 99 (1985),
389, (3.25)), on the fields supported on `S`. -/
noncomputable def multiscaleLandauProjection (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
  1 - (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
    (cornerGreenSq S L k Ω U Q a)⁻¹ *
      (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹)

variable {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

theorem isHermitian_multiscaleOperatorOn (S : Finset (ι → ZMod n)) :
    (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
  (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L) (k := k)
    (Ω := Ω)).submatrix Subtype.val

/-- `R(U)` in the Gram form `1 - X (Xᴴ X)⁻¹ Xᴴ`, `X = G' Q'*`. -/
theorem multiscaleLandauProjection_eq (S : Finset (ι → ZMod n)) :
    multiscaleLandauProjection S L k Ω U Q a =
      1 - (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
        (((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ *
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ))⁻¹ *
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ := by
  have hG := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L) (k := k)
    (Ω := Ω) S).inv
  have hXH : ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ =
      averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG.eq]
  rw [hXH, multiscaleLandauProjection, cornerGreenSq]
  simp only [Matrix.mul_assoc]

/-- **`R(U)` is a star projection** if `Q' G'² Q'*` is invertible. -/
theorem isStarProjection_multiscaleLandauProjection (S : Finset (ι → ZMod n))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    IsStarProjection (multiscaleLandauProjection S L k Ω U Q a) := by
  rw [multiscaleLandauProjection_eq]
  refine (isStarProjection_mul_inv_mul_conjTranspose ?_).one_sub
  have hG := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L) (k := k)
    (Ω := Ω) S).inv
  have e : ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ *
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ) =
      cornerGreenSq S L k Ω U Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, cornerGreenSq]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact hK

/-- **The multiscale operator on a union of cells**: if the averaging reads each cell only on its
sites and `S` contains the corners of its sites, then `Ω₀ (Δ_U + Q'* W Q') Ω₀ = Δ_U + Q'* W Q'`
with `Q' = averageOn` and the weights of the corners in `S`. -/
theorem multiscaleOperatorOn_eq_add (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) :
    multiscaleOperatorOn S L k Ω U Q a =
      laplacianOn S U + (averageOn S L k Ω Q)ᴴ * cornerWeight S L k Ω a * averageOn S L k Ω Q := by
  have hL0 : 0 < L := hgeom.one_le
  ext x y
  simp only [multiscaleOperatorOn, multiscaleOperator, laplacianOn, submatrix_apply,
    Matrix.add_apply]
  congr 1
  simp only [mul_apply, conjTranspose_apply, cornerWeight, averageOn, submatrix_apply,
    diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  -- both sides are sums over the rows reading the cell of `x`
  set g : (ι → ZMod n) × κ → ℂ := fun b ↦
    star (Q b x.1) * ((cellWeight L k Ω a b.1 : ℝ) : ℂ) * Q b y.1
  have hg : ∀ b, g b ≠ 0 → layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S := fun b hb ↦ by
    have hQ : Q b x.1 ≠ 0 := by
      intro h
      apply hb
      simp only [g, h, star_zero, zero_mul]
    have hc := hsupp b x.1 hQ
    refine ⟨?_, ?_⟩
    · rw [← hc]
      exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block _
    · rw [← hc]
      exact hS _ x.2
  calc ∑ b, star (Q b x.1) * ((cellWeight L k Ω a b.1 : ℝ) : ℂ) * Q b y.1
      = ∑ b, g b := rfl
    _ = ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S),
          g b := (Finset.sum_filter_of_ne fun b _ hb ↦ hg b hb).symm
    _ = ∑ i : CornerIndex L k Ω S κ, g i.1 :=
          Finset.sum_subtype _ (fun b ↦ by simp) g

/-- `G'` exists for every averaging of the cells. -/
theorem isUnit_multiscaleOperatorOn (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) :
    IsUnit (multiscaleOperatorOn S L k Ω U Q a) := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  refine Matrix.isUnit_of_sum_mul_norm_sq_le
    (Γ := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ γ / layerScale L k Ω x.1.1 ^ 2)
    (fun x ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1; positivity)
    (Matrix.sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hΩ hblock ha hQ.cell))

/-- **The range of `R(U)` is `Δ_U N(Q')`** (T. Bałaban, CMP 99 (1985), 389, (3.21)): on a union
of cells, with `G'` and `Q' G'² Q'*` invertible, `R(U) f = f` iff `f = Δ_U λ` for some `λ`
supported on `S` with `Q' λ = 0`. -/
theorem multiscaleLandauProjection_mulVec_eq_self_iff (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a))
    (f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) :
    multiscaleLandauProjection S L k Ω U Q a *ᵥ f = f ↔
      ∃ l, averageOn S L k Ω Q *ᵥ l = 0 ∧ laplacianOn S U *ᵥ l = f := by
  have hH := isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a) (L := L) (k := k)
    (Ω := Ω) S
  have hX : IsUnit (((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ *
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)) := by
    have e : ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)ᴴ *
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ) =
        cornerGreenSq S L k Ω U Q a := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.inv.eq, cornerGreenSq]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hK
  rw [multiscaleLandauProjection_eq]
  have hdec := multiscaleOperatorOn_eq_add (U := U) (a := a) hgeom hsupp S hS
  rw [hdec] at hH hB hX ⊢
  exact one_sub_mul_inv_mul_conjTranspose_mulVec_eq_self_iff hH hB hX f

/-- **The variational characterisation of `R(U)`** (T. Bałaban, CMP 99 (1985), 389, (3.22)):
`R(U) f` is the nearest point of `Δ_U N(Q')` to `f`. -/
theorem re_star_sub_multiscaleLandauProjection_dotProduct_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) (f l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hl : averageOn S L k Ω Q *ᵥ l = 0) :
    RCLike.re (star (f - multiscaleLandauProjection S L k Ω U Q a *ᵥ f) ⬝ᵥ
        (f - multiscaleLandauProjection S L k Ω U Q a *ᵥ f)) ≤
      RCLike.re (star (f - laplacianOn S U *ᵥ l) ⬝ᵥ (f - laplacianOn S U *ᵥ l)) :=
  re_star_sub_dotProduct_sub_le (isStarProjection_multiscaleLandauProjection S hK)
    ((multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK _).2 ⟨l, hl, rfl⟩) f

/-! ### The axial cell sum -/

section Axial

variable {o : List ι}

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- At a corner the axial transport is `1`. -/
theorem layerTransport_of_layerCorner_eq {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod n) ι → G) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    layerTransport o L k Ω U c = 1 := by
  have h0 : (fun μ ↦ (((c μ - layerCorner L k Ω c μ).val : ℕ) : ℤ)) = 0 := by
    funext μ
    simp [hc]
  rw [layerTransport, h0, axialWord_zero, pathHolonomy_nil]

/-- **The adjoint of the axial cell sum reads a coarse vector back at the corners**:
`(Q'* v)(c, i) = v (c, i)` for a corner `c` of `S`. -/
theorem conjTranspose_averageOn_mulVec_corner (S : Finset (ι → ZMod n))
    (v : CornerIndex L k Ω S κ → ℂ) (i : CornerIndex L k Ω S κ) :
    ((averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *ᵥ v) ⟨i.1, i.2.2⟩ = v i := by
  have hc : layerCorner L k Ω i.1.1 = i.1.1 := i.2.1
  have hT := layerTransport_of_layerCorner_eq (o := o) U hc
  simp only [mulVec, dotProduct, conjTranspose_apply, averageOn, submatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp only [layerCellSumMatrix, of_apply, hc, ite_true, hT]
    simp
  · intro b _ hb
    simp only [layerCellSumMatrix, of_apply, hc]
    split_ifs with h
    · have h2 : b.1.2 ≠ i.1.2 := fun h2 ↦ hb (Subtype.ext (Prod.ext h.symm h2))
      simp [hT, h2.symm]
    · simp
  · simp

/-- **`Q' G'² Q'*` is invertible for the covariant axial cell sum** whenever `G'` is. -/
theorem isUnit_cornerGreenSq_layerCellSumMatrix (S : Finset (ι → ZMod n))
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)) :
    IsUnit (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a) := by
  set Q' := averageOn S L k Ω (layerCellSumMatrix o L k Ω U)
  set G' := (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹
  have hH := (isHermitian_multiscaleOperatorOn (U := U) (Q := layerCellSumMatrix o L k Ω U)
    (a := a) (L := L) (k := k) (Ω := Ω) S).inv
  have hG : Function.Injective G'.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det _).1 hB)))
  have hQ : Function.Injective (Q'ᴴ).mulVec := fun v w h ↦ by
    funext i
    have h1 := congrFun h ⟨i.1, i.2.2⟩
    rwa [conjTranspose_averageOn_mulVec_corner, conjTranspose_averageOn_mulVec_corner] at h1
  have hX : Function.Injective (G' * Q'ᴴ).mulVec := fun v w h ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    exact hQ (hG h)
  have e : (G' * Q'ᴴ)ᴴ * (G' * Q'ᴴ) = cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, cornerGreenSq]
    simp only [Matrix.mul_assoc]
    rfl
  rw [← e]
  exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit

end Axial

end LatticeGauge.Multiscale
