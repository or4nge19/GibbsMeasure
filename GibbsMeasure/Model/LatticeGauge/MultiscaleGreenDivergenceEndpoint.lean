/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDual
public import GibbsMeasure.Model.LatticeGauge.CovariantHeatEnergy
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.DotProductNorm

/-!
# The multiscale Green function at cell weights, with a divergence source

T. Bałaban, CMP 99 (1985), 389, (3.24) weights the averaging term of the cells of layer `j` by
couplings `a_j` that vary with `j` (`balabanCoupling`, in `[a (1 - L⁻²), a]`); its operator is
`multiscaleOperatorW U Q W` at `W c = a_j ℓ(c)^{-2-d}`. This file extends the dual weighted `L²`
bounds of `GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDual` (stated there at a constant
coupling) to all cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, and records the equation solved
by `G′ D* J` on `S`:

* `norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le`:
  `‖⟨g, G′ D* h⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} ‖h‖`;
* `norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le`:
  `‖⟨g, D G′ D* h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`,

with `η² = 16 d m² ε² / γ` and `s = multiscaleError d m a₁ γ ε` (`m` the colour dimension), for
`G′ = (Ω₀ B_W Ω₀)⁻¹`, uniformly in `n`, `k`, the domains, `S` and the field (the weighted
Combes–Thomas lemmas `re_dotProduct_multiscaleOperatorW_exp_conj` and
`sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt`);
* `isUnit_submatrix_multiscaleOperatorW_of_isCellAverage`,
  `multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec` and
  `euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq`: the Dirichlet operator at cell
  weights is invertible, and `u = ext (G′ (D P_S)ᴴ J)` solves `Dᴴ D u = Dᴴ J - Qᴴ W Q u` at the
  sites of `S`, the equation of the local estimate
  `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball`.

The bound at the observation scale, for a bond field `J` read only on the bonds whose initial
site lies in one cell:

* `norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`, and its form with
  the constants chosen first
  `exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`:
  `‖(G′ D* J)(x)‖ ≤ B ℓ(x) e^{-(ε / 2) ρ_c(x)} ‖J‖_∞`, uniformly in `n`, `k`, the domains, `S`, the
  field, `Q`, `W`, the cell and `x`, from the local estimate in ball norms
  `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball` at `R = ℓ(x)`; no derivative,
  Hölder norm or curl of `J` enters. This is the rough-divergence bound of the third entry of
  (3.42) of T. Bałaban, CMP 99 (1985), 389 (`G′ ∇*`, scale power `1`), proved for every averaging
  of the cells, every Dirichlet set and all cell weights between two couplings; it is not the
  print's statement, whose hypotheses are (3.35) and `a = 1`;
* its pieces: the geometry at the observation scale
  (`sub_le_infLayerDist_of_forall_layerDist_le`,
  `layerScale_le_and_layerDist_le_of_torusDist_le_layerScale`,
  `sqrt_pow_le_mul_exp_infLayerDist`), the averaging term
  (`norm_euclideanField_averagingTermW_le_sum_cell`,
  `norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le`), restricted norms
  from dual pairings (`sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le`,
  `sqrt_sum_norm_euclideanField_extend_sq_le_of_forall_star_dotProduct_le`,
  `sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le`,
  `sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le`), the source norm
  `sqrt_sum_norm_sq_le_of_layerCorner_eq` and the real assembly
  `le_mul_exp_neg_of_le_local_bound`.

The constants here depend on the colour dimension through `η` and `s`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}

/-- **Weighted `L²` decay of `G′ D*` at cell weights, with Dirichlet conditions**: for cell weights
`cellWeight a₀ ≤ W ≤ cellWeight a₁` (the couplings `a_j` of the cells of layer `j` may vary within
`[a₀, a₁]`), `G′ = (Ω₀ B_W Ω₀)⁻¹`, `g` on the sites of `F` and `h` on the bonds with
`ε ρ_F ≥ D₀` at their initial sites,
`‖⟨g, G′ D* h⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} ‖h‖`, `η² = 16 d m² ε² / γ`,
`s = multiscaleError d m a₁ γ ε` (the bound of
`norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le`, which is the constant
case `W = cellWeight a`). -/
theorem norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} {h : ((ι → ZMod n) × ι) × κ → ℂ}
    (hg : ∀ x, g x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hh : ∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperatorW U Q W) fun v ↦
      sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW hW0 v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperatorW_exp_conj (U := U) hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent
      hγ hF hε)
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ hF hε hε1)
  have hres := Matrix.norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted
    (isHermitian_multiscaleOperatorW.submatrix _) hΓ hA hDm (multiscaleError_nonneg ha₁ hγ) hs
    hconj hcomm (g := g) (fun z hz ↦ by simp only [infLayerDist_eq_zero hF (hg z hz), mul_zero])
    hh
  rwa [Real.sq_sqrt (by positivity)] at hres

/-- **Weighted `L²` decay of `D G′ D*` at cell weights, with Dirichlet conditions**: for cell
weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, `G′ = (Ω₀ B_W Ω₀)⁻¹`, `h` on the bonds with initial
sites in `F` and `g` on the bonds with `ε ρ_F ≥ D₀` at their initial sites,
`‖⟨g, D G′ D* h⟩‖ ≤ (1 + η)² (1 - s)⁻¹ e^{-D₀} ‖g‖ ‖h‖`, `η² = 16 d m² ε² / γ`,
`s = multiscaleError d m a₁ γ ε` (the bound of
`norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le`, which is the
constant case `W = cellWeight a`). -/
theorem norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {g h : ((ι → ZMod n) × ι) × κ → ℂ} (hh : ∀ b, h b ≠ 0 → b.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)))‖ ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) * Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperatorW U Q W) fun v ↦
      sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW hW0 v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperatorW_exp_conj (U := U) hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent
      hγ hF hε)
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ hF hε hε1)
  have hneg := sum_norm_torusDiff_exp_conj_neg_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ
    hF hε hε1
  have hneg' : ∀ v : (ι → ZMod n) × κ → ℂ, ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (-(ε * infLayerDist L k Ω F hF b.1.1)) : ℂ)) * torusDiffMatrix U *
      diagonal (fun x : (ι → ZMod n) × κ ↦
        (Real.exp (-(-(ε * infLayerDist L k Ω F hF x.1))) : ℂ)) - torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 := fun v ↦ by
    simpa only [neg_neg] using hneg v
  have hcomm'' := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hneg'
  exact Matrix.norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted hΓ hA hDm
    (multiscaleError_nonneg ha₁ hγ) hs (Real.sqrt_nonneg _) hconj hcomm
    (fun v ↦ by simpa only [neg_neg] using hcomm'' v)
    (fun b hb ↦ by simp only [infLayerDist_eq_zero hF (hh b hb), mul_zero]) hg

/-- **The Dirichlet operator at cell weights is invertible**: for an averaging of the cells with
lower bound `γ > 0` at `a₀ ≥ 0` and cell weights `W ≥ cellWeight a₀`, the principal submatrix of
`multiscaleOperatorW U Q W` on the sites of `S` is a unit (the weighted lower bound
`sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec` and
`isUnit_of_sum_mul_norm_sq_le`). -/
theorem isUnit_submatrix_multiscaleOperatorW_of_isCellAverage (hgeom : IsMultiscaleGeometry L k Ω)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a₀ γ)
    {W : (ι → ZMod n) → ℝ} (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (S : Finset (ι → ZMod n)) :
    IsUnit ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ) := by
  have hL0 : 0 < L := hgeom.one_le
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  exact isUnit_of_sum_mul_norm_sq_le
    (Γ := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ γ / layerScale L k Ω x.1.1 ^ 2)
    (fun x ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1; positivity)
    (Matrix.sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hgeom.nested
        hgeom.block hW0 (hQ.cell_le hW₀)))

/-- **The Dirichlet solution at cell weights solves the equation on `S`**: if the principal
submatrix `A_S` of `B_W = multiscaleOperatorW U Q W` on the sites of `S` is a unit, the extension
by `0` of `A_S⁻¹ v` satisfies `(B_W ũ)(p) = v(p)` at every `p` over `S`. -/
theorem multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec {W : (ι → ZMod n) → ℝ}
    {S : Finset (ι → ZMod n)}
    (hU : IsUnit ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ))
    (v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) {p : (ι → ZMod n) × κ} (hp : p.1 ∈ S) :
    (multiscaleOperatorW U Q W *ᵥ Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ v) 0) p =
      v ⟨p, hp⟩ := by
  have h := congrFun (submatrix_mulVec_eq_mulVec_extend
    (e := (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))
    Subtype.val_injective Subtype.val (multiscaleOperatorW U Q W)
    (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ v))
    (⟨p, hp⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S})
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec] at h
  exact h.symm

/-- **The rough-divergence equation of `G′ D*` at cell weights**: for a bond field `J` and
`u = ext (A_S⁻¹ (D P_S)ᴴ J)`, `A_S` the (invertible) principal submatrix of
`multiscaleOperatorW U Q W` on `S`, at every site `y ∈ S`,
`(Dᴴ D u)(y) = (Dᴴ J)(y) - (Qᴴ W Q u)(y)` (the form of the equation in the local estimates of
`LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball`). -/
theorem euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq {W : (ι → ZMod n) → ℝ}
    {S : Finset (ι → ZMod n)}
    (hU : IsUnit ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ))
    (J : ((ι → ZMod n) × ι) × κ → ℂ) {y : ι → ZMod n} (hy : y ∈ S) :
    euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) y =
      euclideanField ((torusDiffMatrix U)ᴴ *ᵥ J) y +
        -euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
          Function.extend Subtype.val
            (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
              (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) y := by
  ext i
  have h := multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec hU
    (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J) (p := (y, i)) hy
  have hJ : (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)
      (⟨(y, i), hy⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S}) = ((torusDiffMatrix U)ᴴ *ᵥ J) (y, i) := by
    simp only [mulVec, dotProduct, conjTranspose_apply, submatrix_apply, id]
  have hsplit : ∀ w : (ι → ZMod n) × κ → ℂ, multiscaleOperatorW U Q W *ᵥ w =
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ w +
        (Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ w := fun w ↦ by
    rw [multiscaleOperatorW, add_mulVec]
  rw [hJ, hsplit, Pi.add_apply] at h
  simp only [euclideanField, PiLp.add_apply, PiLp.neg_apply]
  linear_combination h

section ObservationScale

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [NeZero n] in
/-- **Distance from a set read near `x`, to a source set**: if every site of `F` is within layer
distance `r` of `x`, then from every site `b` of `C` the set `F` is at layer distance at least
`ρ_C(x) - r`, `ρ_C` the layer distance to `C`. -/
theorem sub_le_infLayerDist_of_forall_layerDist_le {C F : Finset (ι → ZMod n)} (hC : C.Nonempty)
    (hF : F.Nonempty) {x b : ι → ZMod n} (hb : b ∈ C) {r : ℝ}
    (hr : ∀ z ∈ F, layerDist 𝕋 (L : ℝ) k Ω x z ≤ r) :
    infLayerDist L k Ω C hC x - r ≤ infLayerDist L k Ω F hF b := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine le_inf' hF _ fun z hz ↦ ?_
  have h1 : infLayerDist L k Ω C hC x ≤ layerDist 𝕋 (L : ℝ) k Ω b x :=
    inf'_le (fun w ↦ layerDist 𝕋 (L : ℝ) k Ω w x) hb
  have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 b z x
  have h3 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 b z
  have h4 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 z x
  have h5 := hr z hz
  linarith

/-- **The geometry at the observation scale** (the patch of radius `ℓ(x)`): if `2 L ≤ ϱ`, `y` is
within `ℓ¹` distance `ℓ(x)` of `x` and `z` lies in the cell of `y`, then
`ℓ(x) ≤ L ℓ(z)`, `ℓ(z) ≤ L ℓ(x)` and the layer distance from `x` to `z` is at most `L + 2 d`
(`local_layers_radius` at radius `1`, `layerDist_le_of_layerCorner_eq`). -/
theorem layerScale_le_and_layerDist_le_of_torusDist_le_layerScale
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) {x y z : ι → ZMod n} (hy : torusDist x y ≤ layerScale L k Ω x)
    (hz : layerCorner L k Ω z = layerCorner L k Ω y) :
    layerScale L k Ω x ≤ L * layerScale L k Ω z ∧ layerScale L k Ω z ≤ L * layerScale L k Ω x ∧
      layerDist 𝕋 (L : ℝ) k Ω x z ≤ L + 2 * Fintype.card ι := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := hgeom.one_le
  have hy' : torusDist x y ≤ 1 * (L : ℝ) ^ layer k Ω x := by
    rw [one_mul]
    exact hy
  obtain ⟨h1, h2, h3⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep zero_le_one
    (by linarith) hy'
  have hlz : layer k Ω z = layer k Ω y := by
    have e1 := layer_layerCorner hLpos hgeom.nested hgeom.block z
    have e2 := layer_layerCorner hLpos hgeom.nested hgeom.block y
    rw [hz] at e1
    omega
  have h4 := layerDist_le_of_layerCorner_eq hgeom.one_le hgeom.nested hgeom.block hz.symm
  have h5 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x y z
  refine ⟨?_, ?_, by linarith⟩
  · simp only [layerScale]
    rw [hlz, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  · simp only [layerScale]
    rw [hlz, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)

omit [NeZero n] in
/-- **The scale of a set, seen from `x`**: under the separation of the domains with `ϱ > 1` and
`d log L ≤ ε (ϱ - 1)`, if the scale is `ℓ_C` at every site of a nonempty `C`, then
`√(ℓ_C^d) ≤ √(L^d) √(ℓ(x)^d) e^{(ε / 2) ρ_C(x)}`, `ρ_C` the layer distance to `C`
(`layerScale_le_mul_exp_layerDist` at a nearest site of `C`). -/
theorem sqrt_pow_le_mul_exp_infLayerDist (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ε : ℝ} (hϱε : Fintype.card ι * Real.log L ≤ ε * (ϱ - 1)) {C : Finset (ι → ZMod n)}
    (hC : C.Nonempty) {ℓC : ℝ} (hℓC : ∀ z ∈ C, layerScale L k Ω z = ℓC) (x : ι → ZMod n) :
    Real.sqrt (ℓC ^ Fintype.card ι) ≤ Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
      Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) *
        Real.exp (ε / 2 * infLayerDist L k Ω C hC x) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨z, hz, hρ⟩ := exists_mem_eq_inf' hC fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x
  have hρ' : infLayerDist L k Ω C hC x = layerDist 𝕋 (L : ℝ) k Ω x z := by
    rw [infLayerDist, hρ, layerDist_comm (Nat.cast_nonneg L)]
  have h1 := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep x z
  rw [hℓC z hz, ← hρ'] at h1
  have hρ0 : 0 ≤ infLayerDist L k Ω C hC x := infLayerDist_nonneg hC x
  have hθ : (Fintype.card ι : ℝ) * (Real.log L / (ϱ - 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    exact hϱε
  have hℓC0 : 0 ≤ ℓC := (hℓC z hz) ▸ (layerScale_pos hgeom.one_le z).le
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have h2 : ℓC ^ Fintype.card ι ≤ (L : ℝ) ^ Fintype.card ι *
      layerScale L k Ω x ^ Fintype.card ι * Real.exp (ε * infLayerDist L k Ω C hC x) := by
    calc ℓC ^ Fintype.card ι ≤ ((L : ℝ) * layerScale L k Ω x *
          Real.exp (Real.log L / (ϱ - 1) * infLayerDist L k Ω C hC x)) ^ Fintype.card ι :=
          pow_le_pow_left₀ hℓC0 h1 _
      _ = (L : ℝ) ^ Fintype.card ι * layerScale L k Ω x ^ Fintype.card ι *
          Real.exp (Fintype.card ι * (Real.log L / (ϱ - 1)) * infLayerDist L k Ω C hC x) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := by
          gcongr
  calc Real.sqrt (ℓC ^ Fintype.card ι) ≤ Real.sqrt ((L : ℝ) ^ Fintype.card ι *
        layerScale L k Ω x ^ Fintype.card ι * Real.exp (ε * infLayerDist L k Ω C hC x)) :=
        Real.sqrt_le_sqrt h2
    _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hL0.le _) (pow_nonneg hℓx.le _)),
          Real.sqrt_mul (pow_nonneg hL0.le _), ← Real.exp_half,
          show ε * infLayerDist L k Ω C hC x / 2 = ε / 2 * infLayerDist L k Ω C hC x by ring]

end ObservationScale

section AveragingTerm

/-- **The averaging term at cell weights, by the cell sum**: for an averaging `Q` reading each
cell only on its sites, with entries at most `1`, and any weights `W` with `W(c) ≥ 0` at the
corner `c` of `x`, `‖(Qᴴ W Q u)(x)‖ ≤ m³ W(c) ∑_{y ∈ cell of c} ‖u(y)‖`, `m` the colour dimension.
No geometry enters: only the rows of the cell of `x` meet `x`, and each row reads that cell. -/
theorem norm_euclideanField_averagingTermW_le_sum_cell
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {W : (ι → ZMod n) → ℝ} (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    (hW : 0 ≤ W (layerCorner L k Ω x)) :
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ u) x‖ ≤
      Fintype.card κ ^ 3 * W (layerCorner L k Ω x) *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          ‖euclideanField u y‖ := by
  classical
  set κc := Fintype.card κ
  set c := layerCorner L k Ω x
  set T := ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c), ‖euclideanField u y‖
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp : ∀ y, ‖u y‖ ≤ ‖euclideanField u y.1‖ := fun y ↦ by
    have := PiLp.norm_apply_le (euclideanField u y.1) y.2
    simpa [euclideanField] using this
  have hQu : ∀ i', ‖(Q *ᵥ u) (c, i')‖ ≤ κc * T := fun i' ↦ by
    have h1 : ∀ y, ‖Q (c, i') y * u y‖ ≤
        if layerCorner L k Ω y.1 = c then ‖euclideanField u y.1‖ else 0 := fun y ↦ by
      by_cases hy : Q (c, i') y = 0
      · rw [hy, zero_mul, norm_zero]
        split_ifs <;> simp
      · have hyc := hsupp (c, i') y hy
        rw [ite_eq_left_iff.2 fun h ↦ absurd hyc h, norm_mul]
        calc ‖Q (c, i') y‖ * ‖u y‖ ≤ 1 * ‖euclideanField u y.1‖ :=
              mul_le_mul (hent _ _) (hcomp y) (norm_nonneg _) zero_le_one
          _ = ‖euclideanField u y.1‖ := one_mul _
    have h2 : ∑ y : (ι → ZMod n) × κ,
        (if layerCorner L k Ω y.1 = c then ‖euclideanField u y.1‖ else 0) = κc * T := by
      calc ∑ y : (ι → ZMod n) × κ,
            (if layerCorner L k Ω y.1 = c then ‖euclideanField u y.1‖ else 0)
          = ∑ y₁ : ι → ZMod n, ∑ _j : κ,
              (if layerCorner L k Ω y₁ = c then ‖euclideanField u y₁‖ else 0) :=
            Fintype.sum_prod_type _
        _ = ∑ y₁ : ι → ZMod n, (κc : ℝ) *
              (if layerCorner L k Ω y₁ = c then ‖euclideanField u y₁‖ else 0) :=
            sum_congr rfl fun y₁ _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = κc * ∑ y₁ : ι → ZMod n,
              (if layerCorner L k Ω y₁ = c then ‖euclideanField u y₁‖ else 0) :=
            (mul_sum _ _ _).symm
        _ = κc * T := by rw [← Finset.sum_filter]
    calc ‖(Q *ᵥ u) (c, i')‖ = ‖∑ y, Q (c, i') y * u y‖ := by
          simp only [mulVec, dotProduct]
      _ ≤ ∑ y, ‖Q (c, i') y * u y‖ := norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun y _ ↦ h1 y
      _ = _ := h2
  have hcol : ∀ i, ‖((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ u) (x, i)‖ ≤
      κc ^ 2 * W c * T := fun i ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : ∀ b : (ι → ZMod n) × κ, ‖Qᴴ (x, i) b *
        (diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *ᵥ (Q *ᵥ u)) b‖ ≤
        if b.1 = c then W c * (κc * T) else 0 := fun b ↦ by
      by_cases hb : Q b (x, i) = 0
      · have : Qᴴ (x, i) b = 0 := by simp [conjTranspose_apply, hb]
        rw [this, zero_mul, norm_zero]
        split_ifs <;> positivity
      · have hbc : b.1 = c := (hsupp b (x, i) hb).symm
        rw [ite_eq_left_iff.2 fun h ↦ absurd hbc h, mulVec_diagonal, norm_mul, norm_mul,
          conjTranspose_apply, norm_star, hbc, Complex.norm_real, Real.norm_of_nonneg hW]
        have hb' : b = (c, b.2) := Prod.ext hbc rfl
        rw [hb']
        calc ‖Q (c, b.2) (x, i)‖ * (W c * ‖(Q *ᵥ u) (c, b.2)‖)
            ≤ 1 * (W c * (κc * T)) :=
              mul_le_mul (hent _ _) (mul_le_mul_of_nonneg_left (hQu b.2) hW)
                (by positivity) zero_le_one
          _ = _ := one_mul _
    have h2 : ∑ b : (ι → ZMod n) × κ, (if b.1 = c then W c * (κc * T) else 0) =
        κc ^ 2 * W c * T := by
      calc ∑ b : (ι → ZMod n) × κ, (if b.1 = c then W c * (κc * T) else 0)
          = ∑ y₁ : ι → ZMod n, ∑ _j : κ, (if y₁ = c then W c * (κc * T) else 0) :=
            Fintype.sum_prod_type _
        _ = ∑ y₁ : ι → ZMod n, (κc : ℝ) * (if y₁ = c then W c * (κc * T) else 0) :=
            sum_congr rfl fun y₁ _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (κc : ℝ) * (W c * (κc * T)) := by
            rw [← mul_sum, Finset.sum_ite_eq' univ c]
            simp
        _ = κc ^ 2 * W c * T := by ring
    calc ‖(Qᴴ *ᵥ (diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *ᵥ (Q *ᵥ u))) (x, i)‖
        = ‖∑ b, Qᴴ (x, i) b * (diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *ᵥ (Q *ᵥ u)) b‖ := by
          simp only [mulVec, dotProduct]
      _ ≤ ∑ b, ‖Qᴴ (x, i) b * (diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *ᵥ (Q *ᵥ u)) b‖ :=
          norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun b _ ↦ h1 b
      _ = _ := h2
  have hE : ∀ v : (ι → ZMod n) × κ → ℂ, ‖euclideanField v x‖ ≤ ∑ i, ‖v (x, i)‖ := fun v ↦ by
    refine (norm_le_sum_norm_apply _).trans (le_of_eq ?_)
    simp [euclideanField]
  refine (hE _).trans ((sum_le_sum fun i _ ↦ hcol i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end AveragingTerm

section DualNorm

omit [DecidableEq κ] in
/-- **A restricted colour-field norm from dual pairings**: if `‖⟨g, w⟩‖ ≤ K ‖g‖` for every test `g`
read only over the points of `F`, then `(∑_{z ∈ F} ‖w(z)‖²)^{1/2} ≤ K`, `w(z)` the colour vector
of `w` at `z` (`Matrix.sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le` on the coordinates over
`F`). -/
theorem sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le {X : Type*} [Fintype X]
    (F : Finset X) {w : X × κ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : X × κ → ℂ, (∀ p, g p ≠ 0 → p.1 ∈ F) →
      ‖star g ⬝ᵥ w‖ ≤ K * Real.sqrt (∑ p, ‖g p‖ ^ 2)) :
    Real.sqrt (∑ z ∈ F, ‖euclideanField w z‖ ^ 2) ≤ K := by
  classical
  have hconv : ∑ z ∈ F, ‖euclideanField w z‖ ^ 2 =
      ∑ p ∈ univ.filter (fun p : X × κ ↦ p.1 ∈ F), ‖w p‖ ^ 2 := by
    have hfilt : univ.filter (fun p : X × κ ↦ p.1 ∈ F) = F ×ˢ (univ : Finset κ) := by
      ext p
      simp
    rw [hfilt, Finset.sum_product]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hconv]
  exact Matrix.sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ hK fun g hg ↦
    h g fun p hp ↦ (mem_filter.1 (hg p hp)).2

omit [DecidableEq κ] in
/-- **A restricted norm of a Dirichlet field from weighted dual pairings**: for `v` on the points
of `S` (extended by `0`), if `‖⟨g, v⟩‖ ≤ K (∑ ‖g‖² / Γ)^{1/2}` for every test `g` read only over the
points of `F`, and `0 < Γ`, `Γ⁻¹ ≤ Λ²` on `F`, then `(∑_{z ∈ F} ‖ṽ(z)‖²)^{1/2} ≤ K Λ`, `ṽ` the
extension of `v` by `0` (`sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le`). -/
theorem sqrt_sum_norm_euclideanField_extend_sq_le_of_forall_star_dotProduct_le {X : Type*}
    [Fintype X] [DecidableEq X] (S F : Finset X) {v : {x : X × κ // x.1 ∈ S} → ℂ}
    {Γ : X → ℝ} {Λ K : ℝ} (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hΓ : ∀ z ∈ F, 0 < Γ z ∧ (Γ z)⁻¹ ≤ Λ ^ 2)
    (h : ∀ g : {x : X × κ // x.1 ∈ S} → ℂ, (∀ q, g q ≠ 0 → q.1.1 ∈ F) →
      ‖star g ⬝ᵥ v‖ ≤ K * Real.sqrt (∑ q, ‖g q‖ ^ 2 / Γ q.1.1)) :
    Real.sqrt (∑ z ∈ F, ‖euclideanField (Function.extend Subtype.val v 0) z‖ ^ 2) ≤ K * Λ := by
  refine sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le F (mul_nonneg hK hΛ)
    fun g hg ↦ ?_
  have hpair : star g ⬝ᵥ Function.extend Subtype.val v 0 =
      star (fun q : {x : X × κ // x.1 ∈ S} ↦ g q.1) ⬝ᵥ v := by
    simp only [dotProduct, Pi.star_apply]
    exact Matrix.sum_extend_zero Subtype.val_injective v (fun p w ↦ star (g p) * w)
      fun _ ↦ mul_zero _
  have hg' : ∀ q : {x : X × κ // x.1 ∈ S}, g q.1 ≠ 0 → q.1.1 ∈ F := fun q hq ↦ hg q.1 hq
  have h1 : ∑ q : {x : X × κ // x.1 ∈ S}, ‖g q.1‖ ^ 2 / Γ q.1.1 ≤ Λ ^ 2 * ∑ p, ‖g p‖ ^ 2 := by
    calc ∑ q : {x : X × κ // x.1 ∈ S}, ‖g q.1‖ ^ 2 / Γ q.1.1
        ≤ ∑ q : {x : X × κ // x.1 ∈ S}, Λ ^ 2 * ‖g q.1‖ ^ 2 := sum_le_sum fun q _ ↦ by
          by_cases hq : g q.1 = 0
          · simp [hq]
          · obtain ⟨-, hΓΛ⟩ := hΓ q.1.1 (hg' q hq)
            rw [div_eq_mul_inv, mul_comm]
            exact mul_le_mul_of_nonneg_right hΓΛ (sq_nonneg _)
      _ = Λ ^ 2 * ∑ p ∈ univ.filter (fun p : X × κ ↦ p.1 ∈ S), ‖g p‖ ^ 2 := by
          rw [← mul_sum]
          exact congrArg (Λ ^ 2 * ·) (Finset.sum_subtype (p := fun p : X × κ ↦ p.1 ∈ S)
            (univ.filter fun p : X × κ ↦ p.1 ∈ S) (fun p ↦ by simp) (fun p ↦ ‖g p‖ ^ 2)).symm
      _ ≤ Λ ^ 2 * ∑ p, ‖g p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hw : Real.sqrt (∑ q : {x : X × κ // x.1 ∈ S}, ‖g q.1‖ ^ 2 / Γ q.1.1) ≤
      Λ * Real.sqrt (∑ p, ‖g p‖ ^ 2) := by
    calc _ ≤ Real.sqrt (Λ ^ 2 * ∑ p, ‖g p‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ]
  rw [hpair]
  calc ‖star (fun q : {x : X × κ // x.1 ∈ S} ↦ g q.1) ⬝ᵥ v‖
      ≤ K * Real.sqrt (∑ q : {x : X × κ // x.1 ∈ S}, ‖g q.1‖ ^ 2 / Γ q.1.1) := h _ hg'
    _ ≤ K * (Λ * Real.sqrt (∑ p, ‖g p‖ ^ 2)) := mul_le_mul_of_nonneg_left hw hK
    _ = K * Λ * Real.sqrt (∑ p, ‖g p‖ ^ 2) := by ring

/-- **The `L²` norm of `G′ D* J` on a set, at cell weights**: under the hypotheses of
`norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le`, if `ℓ ≤ Λ` on `F`, the extension
`u` by `0` of `G′ D* J` obeys `(∑_{z ∈ F} ‖u(z)‖²)^{1/2} ≤ K₁ e^{-D₀} ‖J‖₂ Λ / √γ`,
`K₁ = √(2 (1 + η²)) (1 - s)⁻¹`, `η² = 16 d m² ε² / γ`, `s = multiscaleError d m a₁ γ ε`. -/
theorem sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} {D₀ : ℝ}
    (hJ : ∀ b, J b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) {Λ : ℝ}
    (hΛ : ∀ z ∈ F, layerScale L k Ω z ≤ Λ) :
    Real.sqrt (∑ z ∈ F, ‖euclideanField (Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z‖ ^ 2) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        Real.sqrt (∑ b, ‖J b‖ ^ 2) * (Λ / Real.sqrt γ) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε := by linarith
  have hΛ0 : 0 ≤ Λ := by
    obtain ⟨z, hz⟩ := id hF
    exact (layerScale_pos hgeom.one_le z).le.trans (hΛ z hz)
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  refine sqrt_sum_norm_euclideanField_extend_sq_le_of_forall_star_dotProduct_le S F
    (Γ := fun z ↦ γ / layerScale L k Ω z ^ 2) (div_nonneg hΛ0 hsγ.le)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 hs1.le))
      (Real.exp_pos _).le) (Real.sqrt_nonneg _)) (fun z hz ↦ ?_) fun g hg ↦ ?_
  · have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
    refine ⟨by positivity, ?_⟩
    rw [inv_div, div_pow, Real.sq_sqrt hγ.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hℓ.le (hΛ z hz) 2) hγ.le
  · exact (norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le hgeom ha₀ hγ hQ hW₀
      hW₁ S hF hε hε1 hs hg hJ).trans (le_of_eq (by ring))

/-- **The `L²` norm of `D G′ D* J` on a set of bonds, at cell weights**: under the hypotheses of
`norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le`, with `J` read only on
bonds with initial sites in `F` and `ε ρ_F ≥ D₀` at the initial sites of the bonds of `Fb`, the
extension `u` by `0` of `G′ D* J` obeys `(∑_{e ∈ Fb} ‖(D u)(e)‖²)^{1/2} ≤ K₂ e^{-D₀} ‖J‖₂`,
`K₂ = (1 + η)² (1 - s)⁻¹`, `η² = 16 d m² ε² / γ`, `s = multiscaleError d m a₁ γ ε`. -/
theorem sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} (hJ : ∀ b, J b ≠ 0 → b.1.1 ∈ F)
    (Fb : Finset ((ι → ZMod n) × ι)) {D₀ : ℝ}
    (hFb : ∀ e ∈ Fb, D₀ ≤ ε * infLayerDist L k Ω F hF e.1) :
    Real.sqrt (∑ e ∈ Fb, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) e‖ ^ 2) ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        Real.sqrt (∑ b, ‖J b‖ ^ 2) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε := by linarith
  refine sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le Fb
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hs1.le))
      (Real.exp_pos _).le) (Real.sqrt_nonneg _)) fun g hg ↦ ?_
  rw [← submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
  exact (norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le hgeom ha₀ hγ
    hQ hW₀ hW₁ S hF hε hε1 hs hJ fun b hb ↦ hFb b.1 (hg b hb)).trans (le_of_eq (by ring))

omit [DecidableEq κ] in
/-- **A bounded bond field on the tails of one cell**: if `J` is read only on bonds whose initial
site lies in the cell of the corner `c` and `‖J_b‖ ≤ H`, then `‖J‖₂ ≤ √(d ℓ(c)^d) H`
(`card_filter_layerCorner_eq`: the cell has `ℓ(c)^d` sites, each with `d` bonds). -/
theorem sqrt_sum_norm_sq_le_of_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {J : ((ι → ZMod n) × ι) × κ → ℂ}
    (hJc : ∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) {H : ℝ} (hH : 0 ≤ H)
    (hJH : ∀ b, ‖euclideanField J b‖ ≤ H) :
    Real.sqrt (∑ b, ‖J b‖ ^ 2) ≤
      Real.sqrt (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι) * H := by
  have hL0 : 0 < L := hgeom.one_le
  have hsum : ∑ b, ‖J b‖ ^ 2 = ∑ e : (ι → ZMod n) × ι, ‖euclideanField J e‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hpt : ∀ e : (ι → ZMod n) × ι, ‖euclideanField J e‖ ^ 2 ≤
      if layerCorner L k Ω e.1 = c then H ^ 2 else 0 := fun e ↦ by
    split_ifs with he
    · exact pow_le_pow_left₀ (norm_nonneg _) (hJH e) 2
    · have h0 : euclideanField J e = 0 := by
        ext i
        simp only [euclideanField, PiLp.zero_apply]
        by_contra hne
        exact he (hJc (e, i) hne)
      rw [h0]
      simp
  have hcount : ∑ e : (ι → ZMod n) × ι, (if layerCorner L k Ω e.1 = c then H ^ 2 else 0) =
      Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι * H ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ y : ι → ZMod n, ∑ _μ : ι, (if layerCorner L k Ω y = c then H ^ 2 else 0)
        = ∑ y : ι → ZMod n, (Fintype.card ι : ℝ) *
            (if layerCorner L k Ω y = c then H ^ 2 else 0) :=
          sum_congr rfl fun y _ ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Fintype.card ι * ∑ y : ι → ZMod n, (if layerCorner L k Ω y = c then H ^ 2 else 0) :=
          (mul_sum _ _ _).symm
      _ = Fintype.card ι * (((univ.filter fun y ↦ layerCorner L k Ω y = c).card : ℝ) * H ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc]
          ring
  rw [hsum]
  calc Real.sqrt (∑ e : (ι → ZMod n) × ι, ‖euclideanField J e‖ ^ 2)
      ≤ Real.sqrt (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι * H ^ 2) :=
        Real.sqrt_le_sqrt ((sum_le_sum fun e _ ↦ hpt e).trans_eq hcount)
    _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (layerScale_pos hL0 c).le _)), Real.sqrt_sq hH]

end DualNorm

section Endpoint

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- **A source on one set, read near `x`**: if `J` is read only on bonds whose initial site lies
in a nonempty `C`, `‖J_b‖ ≤ H` and `2 L ≤ ϱ`, then on every bond whose initial site is within
`ℓ¹` distance `ℓ(x)` of `x`, `‖J_b‖ ≤ e^{(ε / 2) (L + 2 d)} e^{-(ε / 2) ρ_C(x)} H` for `ε ≥ 0`: a
nonzero `J_b` there puts `C` within layer distance `L + 2 d` of `x`. -/
theorem norm_euclideanField_le_exp_mul_of_torusDist_le_layerScale
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {C : Finset (ι → ZMod n)} (hC : C.Nonempty)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} (hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ C) {H : ℝ} (hH : 0 ≤ H)
    (hJH : ∀ b, ‖euclideanField J b‖ ≤ H) {ε : ℝ} (hε : 0 ≤ ε) {x : ι → ZMod n}
    (b : (ι → ZMod n) × ι) (hb : torusDist x b.1 ≤ layerScale L k Ω x) :
    ‖euclideanField J b‖ ≤ Real.exp (ε / 2 * ((L : ℝ) + 2 * Fintype.card ι)) *
      Real.exp (-(ε / 2 * infLayerDist L k Ω C hC x)) * H := by
  by_cases h0 : euclideanField J b = 0
  · rw [h0, norm_zero]
    positivity
  · obtain ⟨i, hi⟩ : ∃ i, J (b, i) ≠ 0 := by
      by_contra hcon
      apply h0
      ext i
      have hi := not_exists.1 hcon i
      rw [not_not] at hi
      simp only [euclideanField, PiLp.zero_apply]
      exact hi
    have h1 : infLayerDist L k Ω C hC x ≤ layerDist 𝕋 (L : ℝ) k Ω b.1 x :=
      inf'_le (fun w ↦ layerDist 𝕋 (L : ℝ) k Ω w x) (hJC (b, i) hi)
    have h2 := (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep hϱL hb
      (z := b.1) rfl).2.2
    rw [layerDist_comm (Nat.cast_nonneg L)] at h1
    have h3 : 0 ≤ ε / 2 * ((L : ℝ) + 2 * Fintype.card ι) +
        -(ε / 2 * infLayerDist L k Ω C hC x) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : 0 ≤ ε / 2)
      linarith
    calc ‖euclideanField J b‖ ≤ 1 * H := (hJH b).trans_eq (one_mul H).symm
      _ ≤ _ := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.one_le_exp h3) hH

/-- **The averaging term near `x`, from an `L²` bound on the cell**: for an averaging `Q` reading
each cell only on its sites with entries at most `1`, `0 ≤ W(c) ≤ cellWeight a₁ c` at the corner
`c` of `y`, `2 L ≤ ϱ` and `|y - x| ≤ ℓ(x)`, if `(∑_{cell of y} ‖u‖²)^{1/2} ≤ K ℓ(y) / √γ` then
`‖(Qᴴ W Q u)(y)‖ ≤ m³ a₁ K L √(L^d) / (√γ ℓ(x) √(ℓ(x)^d))`
(`norm_euclideanField_averagingTermW_le_sum_cell`, the Cauchy–Schwarz inequality on the `ℓ(y)^d`
sites of the cell, and `ℓ(x) ≤ L ℓ(y)`). -/
theorem norm_euclideanField_averagingTermW_le_of_sqrt_sum_cell_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1) {W : (ι → ZMod n) → ℝ} {a₁ : ℝ} (ha₁ : 0 ≤ a₁)
    {x y : ι → ZMod n} (hy : torusDist x y ≤ layerScale L k Ω x)
    (hW0 : 0 ≤ W (layerCorner L k Ω y))
    (hW1 : W (layerCorner L k Ω y) ≤ cellWeight L k Ω a₁ (layerCorner L k Ω y))
    {u : (ι → ZMod n) × κ → ℂ} {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ)
    (hu : Real.sqrt (∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ ^ 2) ≤ K * (layerScale L k Ω y / Real.sqrt γ)) :
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ u) y‖ ≤
      Fintype.card κ ^ 3 * a₁ * K * ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) /
        (Real.sqrt γ * (layerScale L k Ω x * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hcc := layerCorner_layerCorner hL0 hgeom.nested hgeom.block y
  have hℓcy : layerScale L k Ω (layerCorner L k Ω y) = layerScale L k Ω y := by
    simp only [layerScale]
    rw [layer_layerCorner hL0 hgeom.nested hgeom.block y]
  have hD := norm_euclideanField_averagingTermW_le_sum_cell (Q := Q) hsupp hent u y hW0
  have hcard : ((univ.filter fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y).card : ℝ) =
      layerScale L k Ω y ^ Fintype.card ι :=
    (card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hcc).trans
      (by rw [hℓcy])
  have hS0 : 0 ≤ ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCS : ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      ‖euclideanField u z‖ ≤
        Real.sqrt (layerScale L k Ω y ^ Fintype.card ι) *
          (K * (layerScale L k Ω y / Real.sqrt γ)) := by
    have h1 : ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
        ‖euclideanField u z‖ ≤
          Real.sqrt ((univ.filter fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y).card : ℝ) *
            Real.sqrt (∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
              ‖euclideanField u z‖ ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt sq_sum_le_card_mul_sum_sq)
    rw [hcard] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  have hWc : W (layerCorner L k Ω y) ≤ a₁ / layerScale L k Ω y ^ (2 + Fintype.card ι) := by
    have h := hW1
    rw [cellWeight, hℓcy] at h
    exact h
  have hRt := (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep hϱL hy
    (z := y) rfl).1
  have ht0 : 0 < layerScale L k Ω y := layerScale_pos hL0 y
  have hR0 : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  generalize ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ u) y‖ = X at hD ⊢
  generalize ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
    ‖euclideanField u z‖ = T at hD hCS hS0
  generalize W (layerCorner L k Ω y) = w at hD hWc hW0
  generalize layerScale L k Ω y = t at hCS hWc hRt ht0
  generalize layerScale L k Ω x = R at hRt hR0 ⊢
  have hst : 0 < Real.sqrt (t ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos ht0 _)
  have hsR : 0 < Real.sqrt (R ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hR0 _)
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hm0 : (0 : ℝ) ≤ Fintype.card κ ^ 3 := by positivity
  have hpow : t ^ (2 + Fintype.card ι) = (t * Real.sqrt (t ^ Fintype.card ι)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg ht0.le _), pow_add]
  have hRs : R * Real.sqrt (R ^ Fintype.card ι) ≤
      ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) * (t * Real.sqrt (t ^ Fintype.card ι)) := by
    have h2 : Real.sqrt (R ^ Fintype.card ι) ≤
        Real.sqrt ((L : ℝ) ^ Fintype.card ι) * Real.sqrt (t ^ Fintype.card ι) := by
      rw [← Real.sqrt_mul (pow_nonneg (by linarith) _), ← mul_pow]
      exact Real.sqrt_le_sqrt (pow_le_pow_left₀ hR0.le hRt _)
    calc R * Real.sqrt (R ^ Fintype.card ι)
        ≤ (L * t) * (Real.sqrt ((L : ℝ) ^ Fintype.card ι) * Real.sqrt (t ^ Fintype.card ι)) :=
          mul_le_mul hRt h2 hsR.le (mul_nonneg (by linarith) ht0.le)
      _ = _ := by ring
  calc X ≤ Fintype.card κ ^ 3 * w * T := hD
    _ ≤ Fintype.card κ ^ 3 * (a₁ / t ^ (2 + Fintype.card ι)) *
          (Real.sqrt (t ^ Fintype.card ι) * (K * (t / Real.sqrt γ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWc hm0) hCS hS0
          (mul_nonneg hm0 (div_nonneg ha₁ (pow_nonneg ht0.le _)))
    _ = Fintype.card κ ^ 3 * a₁ * K / (Real.sqrt γ * (t * Real.sqrt (t ^ Fintype.card ι))) := by
        rw [hpow]
        field_simp
    _ ≤ Fintype.card κ ^ 3 * a₁ * K * ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) /
          (Real.sqrt γ * (R * Real.sqrt (R ^ Fintype.card ι))) := by
        rw [div_le_div_iff₀ (mul_pos hsγ (mul_pos ht0 hst)) (mul_pos hsγ (mul_pos hR0 hsR))]
        calc Fintype.card κ ^ 3 * a₁ * K * (Real.sqrt γ * (R * Real.sqrt (R ^ Fintype.card ι)))
            = (Fintype.card κ ^ 3 * a₁ * K * Real.sqrt γ) *
                (R * Real.sqrt (R ^ Fintype.card ι)) := by ring
          _ ≤ (Fintype.card κ ^ 3 * a₁ * K * Real.sqrt γ) *
              (((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) *
                (t * Real.sqrt (t ^ Fintype.card ι))) :=
              mul_le_mul_of_nonneg_left hRs
                (mul_nonneg (mul_nonneg (mul_nonneg hm0 ha₁) hK) hsγ.le)
          _ = _ := by ring

/-- **The averaging term of `G′ D* J` near `x`, at cell weights**: for `J` read only on bonds with
initial sites in a nonempty `C`, `2 L ≤ ϱ` and `|y - x| ≤ ℓ(x)`, the extension `u` by `0` of
`G′ D* J` obeys
`‖(Qᴴ W Q u)(y)‖ ≤ m³ a₁ K₁ e^{-ε (ρ_C(x) - L - 2 d)} ‖J‖₂ L √(L^d) / (√γ ℓ(x) √(ℓ(x)^d))`,
`K₁ = √(2 (1 + η²)) (1 - s)⁻¹` as in
`sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le`: the averaging term reads the
cell of `y` (`norm_euclideanField_averagingTermW_le_of_sqrt_sum_cell_le`), whose sites lie within
layer distance `L + 2 d` of `x` (`layerScale_le_and_layerDist_le_of_torusDist_le_layerScale`),
and the weighted dual bound on that cell gives its `L²` norm. -/
theorem norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {C : Finset (ι → ZMod n)} (hC : C.Nonempty) {J : ((ι → ZMod n) × ι) × κ → ℂ}
    (hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ C) {x y : ι → ZMod n}
    (hy : torusDist x y ≤ layerScale L k Ω x) :
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
      Function.extend Subtype.val
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) y‖ ≤
      Fintype.card κ ^ 3 * a₁ *
        (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
          (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
          Real.exp (-(ε * (infLayerDist L k Ω C hC x - (L + 2 * Fintype.card ι)))) *
          Real.sqrt (∑ b, ‖J b‖ ^ 2)) * ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) /
        (Real.sqrt γ * (layerScale L k Ω x * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε := by linarith
  have ha₁ : 0 ≤ a₁ :=
    ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have hF : (univ.filter fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y).Nonempty :=
    ⟨y, mem_filter.2 ⟨mem_univ y, rfl⟩⟩
  have hℓF : ∀ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = layerCorner L k Ω y),
      layerScale L k Ω z ≤ layerScale L k Ω y := fun z hz ↦ le_of_eq (by
    have hz' := (mem_filter.1 hz).2
    simp only [layerScale]
    rw [← layer_layerCorner hL0 hgeom.nested hgeom.block z, hz',
      layer_layerCorner hL0 hgeom.nested hgeom.block y])
  have hE0 := sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le hgeom ha₀ hγ hQ
    hW₀ hW₁ S hF hε hε1 hs (J := J)
    (D₀ := ε * (infLayerDist L k Ω C hC x - (L + 2 * Fintype.card ι)))
    (fun b hb ↦ mul_le_mul_of_nonneg_left (sub_le_infLayerDist_of_forall_layerDist_le hC hF
      (hJC b hb) fun z hz ↦ (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep
        hϱL hy (mem_filter.1 hz).2).2.2) hε) (Λ := layerScale L k Ω y) hℓF
  exact norm_euclideanField_averagingTermW_le_of_sqrt_sum_cell_le hgeom hsep hϱL hQ.supp
    hQ.norm_apply_le ha₁ hy ((cellWeight_nonneg ha₀ _).trans (hW₀ _)) (hW₁ _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 hs1.le))
      (Real.exp_pos _).le) (Real.sqrt_nonneg _)) hγ hE0

/-- **The value of `G′ D* J` on the observation ball, at cell weights**: for `J` read only on bonds
with initial sites in a nonempty `C` and `2 L ≤ ϱ`, the extension `u` by `0` of `G′ D* J` obeys
`‖u‖_{2, B(x)} ≤ K₁ e^{-ε (ρ_C(x) - L - 2 d)} ‖J‖₂ L ℓ(x) / √γ` on the ball
`B(x) = {y : |y - x| ≤ ℓ(x)}`, `K₁` as in
`sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le`: the ball lies within layer
distance `L + 2 d` of `x` at scales at most `L ℓ(x)`
(`layerScale_le_and_layerDist_le_of_torusDist_le_layerScale`). -/
theorem sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_ball_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {C : Finset (ι → ZMod n)} (hC : C.Nonempty) {J : ((ι → ZMod n) × ι) × κ → ℂ}
    (hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ C) (x : ι → ZMod n) :
    Real.sqrt (∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ layerScale L k Ω x),
      ‖euclideanField (Function.extend Subtype.val
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) y‖ ^ 2) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (-(ε * (infLayerDist L k Ω C hC x - (L + 2 * Fintype.card ι)))) *
        Real.sqrt (∑ b, ‖J b‖ ^ 2) * (L * layerScale L k Ω x / Real.sqrt γ) := by
  have hR0 : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hBne : (univ.filter fun y ↦ torusDist x y ≤ layerScale L k Ω x).Nonempty :=
    ⟨x, mem_filter.2 ⟨mem_univ x, by rw [torusDist_self]; exact hR0.le⟩⟩
  exact sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le hgeom ha₀ hγ hQ
    hW₀ hW₁ S hBne hε hε1 hs (J := J)
    (D₀ := ε * (infLayerDist L k Ω C hC x - (L + 2 * Fintype.card ι)))
    (fun b hb ↦ mul_le_mul_of_nonneg_left (sub_le_infLayerDist_of_forall_layerDist_le hC hBne
      (hJC b hb) fun z hz ↦ (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep
        hϱL (mem_filter.1 hz).2 (z := z) rfl).2.2) hε) (Λ := L * layerScale L k Ω x)
    fun z hz ↦ (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep hϱL
      (mem_filter.1 hz).2 (z := z) rfl).2.1

/-- **The gradient of `G′ D* J` on the observation ball, at cell weights**: for `J` read only on
bonds with initial sites in a nonempty `C` and `2 L ≤ ϱ`, the extension `u` by `0` of `G′ D* J`
obeys `‖D u‖_{2, B(x)} ≤ K₂ e^{-ε (ρ_C(x) - L - 2 d)} ‖J‖₂` on the bonds with initial site within
`ℓ¹` distance `ℓ(x)` of `x`, `K₂` as in
`sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le` (`ρ_C` is
`1`-Lipschitz in the layer distance, `abs_infLayerDist_sub_infLayerDist_le`). -/
theorem sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_ball_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {C : Finset (ι → ZMod n)} (hC : C.Nonempty) {J : ((ι → ZMod n) × ι) × κ → ℂ}
    (hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ C) (x : ι → ZMod n) :
    Real.sqrt (∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ torusDist x b.1 ≤ layerScale L k Ω x),
      ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) b‖ ^ 2) ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (-(ε * (infLayerDist L k Ω C hC x - (L + 2 * Fintype.card ι)))) *
        Real.sqrt (∑ b, ‖J b‖ ^ 2) := by
  refine sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le hgeom ha₀
    hγ hQ hW₀ hW₁ S hC hε hε1 hs hJC _ fun e he ↦ ?_
  have hed := (layerScale_le_and_layerDist_le_of_torusDist_le_layerScale hgeom hsep hϱL
    (mem_filter.1 he).2 (z := e.1) rfl).2.2
  have hlip := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω) hC x e.1
  have habs := le_abs_self (infLayerDist L k Ω C hC x - infLayerDist L k Ω C hC e.1)
  exact mul_le_mul_of_nonneg_left (by linarith) hε

omit [DecidableEq κ] in
/-- **A bounded source on one cell, against the observation scale**: under the separation of the
domains with `ϱ > 1` and `d log L ≤ ε (ϱ - 1)`, if `J` is read only on bonds whose initial site
lies in the cell of `c` and `‖J_b‖ ≤ H`, then
`‖J‖₂ ≤ √d √(L^d) √(ℓ(x)^d) e^{(ε / 2) ρ_c(x)} H` at every site `x`
(`sqrt_sum_norm_sq_le_of_layerCorner_eq`, `sqrt_pow_le_mul_exp_infLayerDist`). -/
theorem sqrt_sum_norm_sq_le_mul_exp_infLayerDist_of_layerCorner_eq
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ε : ℝ} (hϱε : Fintype.card ι * Real.log L ≤ ε * (ϱ - 1)) {c : ι → ZMod n}
    (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} (hJc : ∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c)
    {H : ℝ} (hH : 0 ≤ H) (hJH : ∀ b, ‖euclideanField J b‖ ≤ H) (x : ι → ZMod n) :
    Real.sqrt (∑ b, ‖J b‖ ^ 2) ≤
      (Real.sqrt (Fintype.card ι) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) *
        Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) *
        Real.exp (ε / 2 * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x) *
        H := by
  have hL0 : 0 < L := hgeom.one_le
  have hc : layerCorner L k Ω c = c := by
    obtain ⟨z, hz⟩ := id hC
    have hz' := (mem_filter.1 hz).2
    rw [← hz']
    exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block z
  have hE2 := sqrt_sum_norm_sq_le_of_layerCorner_eq hgeom hc hJc hH hJH
  have hE3 := sqrt_pow_le_mul_exp_infLayerDist hgeom hϱ1 hsep hϱε hC
    (ℓC := layerScale L k Ω c) (fun z hz ↦ by
      have hz' := (mem_filter.1 hz).2
      simp only [layerScale]
      rw [← layer_layerCorner hL0 hgeom.nested hgeom.block z, hz']) x
  calc Real.sqrt (∑ b, ‖J b‖ ^ 2)
      ≤ Real.sqrt (Fintype.card ι * layerScale L k Ω c ^ Fintype.card ι) * H := hE2
    _ = Real.sqrt (Fintype.card ι) * Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) * H := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    _ ≤ Real.sqrt (Fintype.card ι) * (Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
          Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) * Real.exp (ε / 2 *
            infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE3 (Real.sqrt_nonneg _)) hH
    _ = _ := by ring

/-- **Assembly of a local estimate from decaying pieces** (real arithmetic): if
`X ≤ A a / s + B R g / s + C R H_J + R² H'` and the four pieces obey
`a ≤ K₁ E j (Λ R / q)`, `g ≤ K₂ E j`, `H_J ≤ e^{e r₀ / 2} e^{-e ρ / 2} H`,
`H' ≤ M (K₁ E j) P / (q R s)` with `E = e^{-e (ρ - r₀)}`, and `j ≤ λ s e^{e ρ / 2} H`, then
`X ≤ (e^{e r₀} λ (A K₁ Λ / q + B K₂ + M K₁ P / q) + C e^{e r₀ / 2}) R e^{-e ρ / 2} H`: the growth
`e^{e ρ / 2}` of the source norm is paid by half of the decay `e^{-e ρ}`. -/
theorem le_mul_exp_neg_of_le_local_bound {X R s j H a g HJ H' A B C K₁ K₂ M Λ P q lam e r₀ ρ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (hX : X ≤ A * a / s + B * R * g / s + C * R * HJ + R ^ 2 * H')
    (ha : a ≤ K₁ * Real.exp (-(e * (ρ - r₀))) * j * (Λ * R / q))
    (hg : g ≤ K₂ * Real.exp (-(e * (ρ - r₀))) * j)
    (hHJ : HJ ≤ Real.exp (e / 2 * r₀) * Real.exp (-(e / 2 * ρ)) * H)
    (hH' : H' ≤ M * (K₁ * Real.exp (-(e * (ρ - r₀))) * j) * P / (q * (R * s)))
    (hj : j ≤ lam * s * Real.exp (e / 2 * ρ) * H) :
    X ≤ (Real.exp (e * r₀) * lam * (A * K₁ * Λ / q + B * K₂ + M * K₁ * P / q) +
        C * Real.exp (e / 2 * r₀)) * R * Real.exp (-(e / 2 * ρ)) * H := by
  have hE : 0 ≤ Real.exp (-(e * (ρ - r₀))) := (Real.exp_pos _).le
  have hkey : Real.exp (-(e * (ρ - r₀))) * Real.exp (e / 2 * ρ) =
      Real.exp (e * r₀) * Real.exp (-(e / 2 * ρ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hjs : j / s ≤ lam * Real.exp (e / 2 * ρ) * H := by
    rw [div_le_iff₀ hs]
    calc j ≤ lam * s * Real.exp (e / 2 * ρ) * H := hj
      _ = lam * Real.exp (e / 2 * ρ) * H * s := by ring
  have t1 : A * a / s ≤ A * K₁ * Λ / q * lam *
      (Real.exp (-(e * (ρ - r₀))) * Real.exp (e / 2 * ρ)) * R * H := by
    have h1 : a / s ≤ K₁ * Real.exp (-(e * (ρ - r₀))) * (Λ * R / q) *
        (lam * Real.exp (e / 2 * ρ) * H) := by
      calc a / s ≤ K₁ * Real.exp (-(e * (ρ - r₀))) * j * (Λ * R / q) / s :=
            div_le_div_of_nonneg_right ha hs.le
        _ = K₁ * Real.exp (-(e * (ρ - r₀))) * (Λ * R / q) * (j / s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hjs (by positivity)
    calc A * a / s = A * (a / s) := by ring
      _ ≤ A * (K₁ * Real.exp (-(e * (ρ - r₀))) * (Λ * R / q) *
          (lam * Real.exp (e / 2 * ρ) * H)) := mul_le_mul_of_nonneg_left h1 hA
      _ = _ := by ring
  have t2 : B * R * g / s ≤ B * K₂ * lam *
      (Real.exp (-(e * (ρ - r₀))) * Real.exp (e / 2 * ρ)) * R * H := by
    have h1 : g / s ≤ K₂ * Real.exp (-(e * (ρ - r₀))) * (lam * Real.exp (e / 2 * ρ) * H) := by
      calc g / s ≤ K₂ * Real.exp (-(e * (ρ - r₀))) * j / s := div_le_div_of_nonneg_right hg hs.le
        _ = K₂ * Real.exp (-(e * (ρ - r₀))) * (j / s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hjs (by positivity)
    calc B * R * g / s = B * R * (g / s) := by ring
      _ ≤ B * R * (K₂ * Real.exp (-(e * (ρ - r₀))) * (lam * Real.exp (e / 2 * ρ) * H)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have t3 : C * R * HJ ≤ C * Real.exp (e / 2 * r₀) * R * Real.exp (-(e / 2 * ρ)) * H := by
    calc C * R * HJ ≤ C * R * (Real.exp (e / 2 * r₀) * Real.exp (-(e / 2 * ρ)) * H) :=
          mul_le_mul_of_nonneg_left hHJ (by positivity)
      _ = _ := by ring
  have t4 : R ^ 2 * H' ≤ M * K₁ * P / q * lam *
      (Real.exp (-(e * (ρ - r₀))) * Real.exp (e / 2 * ρ)) * R * H := by
    have he : R ^ 2 * (M * (K₁ * Real.exp (-(e * (ρ - r₀))) * j) * P / (q * (R * s))) =
        M * K₁ * Real.exp (-(e * (ρ - r₀))) * P / q * R * (j / s) := by
      field_simp
    calc R ^ 2 * H' ≤ R ^ 2 * (M * (K₁ * Real.exp (-(e * (ρ - r₀))) * j) * P / (q * (R * s))) :=
          mul_le_mul_of_nonneg_left hH' (by positivity)
      _ = M * K₁ * Real.exp (-(e * (ρ - r₀))) * P / q * R * (j / s) := he
      _ ≤ M * K₁ * Real.exp (-(e * (ρ - r₀))) * P / q * R * (lam * Real.exp (e / 2 * ρ) * H) :=
          mul_le_mul_of_nonneg_left hjs (by positivity)
      _ = _ := by ring
  rw [hkey] at t1 t2 t4
  calc X ≤ A * a / s + B * R * g / s + C * R * HJ + R ^ 2 * H' := hX
    _ ≤ A * K₁ * Λ / q * lam * (Real.exp (e * r₀) * Real.exp (-(e / 2 * ρ))) * R * H +
        B * K₂ * lam * (Real.exp (e * r₀) * Real.exp (-(e / 2 * ρ))) * R * H +
        C * Real.exp (e / 2 * r₀) * R * Real.exp (-(e / 2 * ρ)) * H +
        M * K₁ * P / q * lam * (Real.exp (e * r₀) * Real.exp (-(e / 2 * ρ))) * R * H :=
        add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by ring

/-- **The local estimate at the observation scale, from decaying pieces**: on the torus with
`1 ≤ R ≤ n`, if `u` vanishes off `S`, solves `Dᴴ D u = Dᴴ J + f` on `S ∩ B_R(x)`,
`‖J_b‖ ≤ e^{e r₀ / 2} e^{-e ρ / 2} H` on the bonds with initial site in `B_R(x)`,
`‖f‖ ≤ M (K₁ E j) P / (q R √(R^d))` on `B_R(x)`, `‖u‖_{2, B_R} ≤ K₁ E j Λ R / q`,
`‖D u‖_{2, B_R} ≤ K₂ E j` (`E = e^{-e (ρ - r₀)}`) and `j ≤ λ √(R^d) e^{e ρ / 2} H`, then
`‖u(x)‖ ≤ (e^{e r₀} λ (A_d K₁ Λ / q + B_d K₂ + M K₁ P / q) + C_d e^{e r₀ / 2}) R e^{-e ρ / 2} H`
(off `S` the left side is `0`; on `S`,
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball` and
`le_mul_exp_neg_of_le_local_bound`; `A_d`, `B_d`, `C_d` the constants of the former). -/
theorem norm_euclideanField_le_mul_exp_of_ball_bounds
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (S : Finset (ι → ZMod n)) {R : ℝ} (hR : 1 ≤ R) (hRn : R ≤ n) {x : ι → ZMod n}
    (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ)
    (f : (ι → ZMod n) → EuclideanSpace ℂ κ) (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusDist x y ≤ R →
      euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) y =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ J) y + f y)
    {H K₁ K₂ M Λ P q lam e r₀ ρ j : ℝ} (hH : 0 ≤ H) (hq : 0 < q) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (hj0 : 0 ≤ j) (hlam : 0 ≤ lam)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusDist x b.1 ≤ R →
      ‖euclideanField J b‖ ≤ Real.exp (e / 2 * r₀) * Real.exp (-(e / 2 * ρ)) * H)
    (hf : ∀ y, torusDist x y ≤ R →
      ‖f y‖ ≤ M * (K₁ * Real.exp (-(e * (ρ - r₀))) * j) * P /
        (q * (R * Real.sqrt (R ^ Fintype.card ι))))
    (ha : Real.sqrt (∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R), ‖euclideanField u y‖ ^ 2) ≤
      K₁ * Real.exp (-(e * (ρ - r₀))) * j * (Λ * R / q))
    (hg : Real.sqrt (∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ torusDist x b.1 ≤ R),
      ‖euclideanField (torusDiffMatrix U *ᵥ u) b‖ ^ 2) ≤ K₂ * Real.exp (-(e * (ρ - r₀))) * j)
    (hj : j ≤ lam * Real.sqrt (R ^ Fintype.card ι) * Real.exp (e / 2 * ρ) * H) :
    ‖euclideanField u x‖ ≤
      (Real.exp (e * r₀) * lam *
          ((Real.sqrt ((16 * Fintype.card ι) ^ Fintype.card ι) + Real.sqrt (10 ^ Fintype.card ι) +
              16 * Fintype.card ι * Real.sqrt (Fintype.card ι) *
                Real.sqrt (4 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial *
                  (960 * Fintype.card ι) ^ Fintype.card ι)) * K₁ * Λ / q +
            16 * Fintype.card ι * Real.sqrt (Fintype.card ι * ((Fintype.card ι).factorial *
                (960 * Fintype.card ι) ^ Fintype.card ι)) * K₂ +
            M * K₁ * P / q) +
        (2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι + 16 * Fintype.card ι ^ 2) *
          Real.exp (e / 2 * r₀)) * R * Real.exp (-(e / 2 * ρ)) * H := by
  have hR0 : 0 < R := by linarith
  by_cases hx : x ∈ S
  swap
  · have h0 : euclideanField u x = 0 := by
      ext i
      simp only [euclideanField, PiLp.zero_apply]
      exact hu (x, i) hx
    rw [h0, norm_zero]
    positivity
  have hball := norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball U S hR hRn hx u J f
    (H := Real.exp (e / 2 * r₀) * Real.exp (-(e / 2 * ρ)) * H)
    (H' := M * (K₁ * Real.exp (-(e * (ρ - r₀))) * j) * P /
      (q * (R * Real.sqrt (R ^ Fintype.card ι)))) (by positivity) (by positivity) hu heq hJ hf
  exact le_mul_exp_neg_of_le_local_bound hR0 (Real.sqrt_pos.2 (pow_pos hR0 _)) hq (by positivity)
    (by positivity) (by positivity) hK₁ hK₂ hM hΛ hP hball ha hg le_rfl le_rfl hj

/-- **The rough-divergence bound of `G′ D*` at cell weights, at the observation scale**: for the
Dirichlet operator `A_S` of `multiscaleOperatorW U Q W` on the sites of `S`, an averaging `Q` of the
cells with lower bound `γ > 0` at `a₀ ≥ 0`, cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, a
bond field `J` read only on bonds whose initial site lies in the cell of `c` with `‖J_b‖ ≤ H`, and
`ε ∈ [0, 1]` with `s = multiscaleError d m a₁ γ ε < 1`, under the separation of the domains with
`2 L ≤ ϱ` and `d log L ≤ ε (ϱ - 1)`, the extension `u` by `0` of `A_S⁻¹ (D P_S)ᴴ J` obeys at every
site `x`
`‖u(x)‖ ≤ B ℓ(x) e^{-(ε / 2) ρ_c(x)} H`, `ρ_c` the layer distance to the cell of `c`, with
`B = e^{ε r₀} √d √(L^d) (A_d K₁ L / √γ + B_d K₂ + m³ a₁ K₁ L √(L^d) / √γ) + C_d e^{ε r₀ / 2}`,
`r₀ = L + 2 d`, `K₁ = √(2 (1 + η²)) (1 - s)⁻¹`, `K₂ = (1 + η)² (1 - s)⁻¹`, `η² = 16 d m² ε² / γ`,
`d = #ι`, `m = #κ`, and `A_d`, `B_d`, `C_d` the constants of
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball`. The constant depends on `d`, `m`,
`L`, `a₁`, `γ` and `ε` only: uniform in `n`, `k`, the domains, `S`, the field, `Q`, `W`, `c`, `J`
and `x`. No derivative, Hölder norm or curl of `J` enters. Proof: the local estimate in ball
norms at `R = ℓ(x)` with the equation `Dᴴ D u = Dᴴ J - Qᴴ W Q u` on `S`
(`euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq`); its `L²` terms from the weighted
dual bounds on `B_R(x)` and on the cells it meets
(`sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le`,
`sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le`,
`norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le`), whose sites lie within
layer distance `r₀` of `x`; `‖J‖₂ ≤ √(d ℓ_c^d) H` and the scale ratio
`√(ℓ_c^d) ≤ √(L^d) √(ℓ(x)^d) e^{(ε / 2) ρ_c(x)}` (`sqrt_pow_le_mul_exp_infLayerDist`) cost half the
decay (`le_mul_exp_neg_of_le_local_bound`). At the couplings `a_j ∈ [a (1 - L⁻²), a]` of the cells
of layer `j` of T. Bałaban, CMP 99 (1985), 389, (3.24) these are the cell weights of its operator
`Δ'_a`; the bound is the rough-divergence estimate behind the third entry of (3.42) there, at every
averaging of the cells and every Dirichlet set, not a statement of (3.42) itself. -/
theorem norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱL : 2 * (L : ℝ) ≤ ϱ) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    (hϱε : Fintype.card ι * Real.log L ≤ ε * (ϱ - 1)) {c : ι → ZMod n}
    (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
    {J : ((ι → ZMod n) × ι) × κ → ℂ} (hJc : ∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c)
    {H : ℝ} (hH : 0 ≤ H) (hJH : ∀ b, ‖euclideanField J b‖ ≤ H) (x : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
      (Real.exp (ε * ((L : ℝ) + 2 * Fintype.card ι)) *
          (Real.sqrt (Fintype.card ι) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) *
          ((Real.sqrt ((16 * Fintype.card ι) ^ Fintype.card ι) + Real.sqrt (10 ^ Fintype.card ι) +
              16 * Fintype.card ι * Real.sqrt (Fintype.card ι) *
                Real.sqrt (4 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial *
                  (960 * Fintype.card ι) ^ Fintype.card ι)) *
              (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) * L /
                Real.sqrt γ +
            16 * Fintype.card ι * Real.sqrt (Fintype.card ι * ((Fintype.card ι).factorial *
                (960 * Fintype.card ι) ^ Fintype.card ι)) *
              ((1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) +
            Fintype.card κ ^ 3 * a₁ *
              (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) *
              ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) / Real.sqrt γ) +
        (2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι + 16 * Fintype.card ι ^ 2) *
          Real.exp (ε / 2 * ((L : ℝ) + 2 * Fintype.card ι))) *
        layerScale L k Ω x *
        Real.exp (-(ε / 2 *
          infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) * H := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hϱ1 : 1 < ϱ := by linarith
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε := by linarith
  have ha₁ : 0 ≤ a₁ :=
    ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hJC : ∀ b, J b ≠ 0 → b.1.1 ∈ univ.filter (fun z ↦ layerCorner L k Ω z = c) :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, hJc b hb⟩
  have hK₁ : 0 ≤ Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 hs1.le)
  have hK₂ : 0 ≤ (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 hs1.le)
  have hR1 : 1 ≤ layerScale L k Ω x := one_le_layerScale hgeom.one_le x
  have hRn : layerScale L k Ω x ≤ n := by
    have hdvd : L ^ layer k Ω x ∣ n := (pow_dvd_pow L (layer_le k Ω x)).trans hgeom.pow_dvd
    have h := Nat.le_of_dvd (NeZero.pos n) hdvd
    simp only [layerScale]
    exact_mod_cast h
  have hunit := isUnit_submatrix_multiscaleOperatorW_of_isCellAverage hgeom ha₀ hγ hQ hW₀ S
  have ha := sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_ball_le hgeom hsep hϱL
    ha₀ hγ hQ hW₀ hW₁ S hε hε1 hs hC hJC x
  have hg := sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_ball_le hgeom
    hsep hϱL ha₀ hγ hQ hW₀ hW₁ S hε hε1 hs hC hJC x
  have hj := sqrt_sum_norm_sq_le_mul_exp_infLayerDist_of_layerCorner_eq hgeom hϱ1 hsep hϱε hC hJc
    hH hJH x
  have hu0 : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0 z = 0 :=
    fun z hz ↦ Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hz (by
      have hq2 := q.2
      rw [hq] at hq2
      exact hq2)
  have hJ' := fun (b : (ι → ZMod n) × ι) (hb : torusDist x b.1 ≤ layerScale L k Ω x) ↦
    norm_euclideanField_le_exp_mul_of_torusDist_le_layerScale hgeom hsep hϱL hC hJC hH hJH hε b hb
  have hf' := fun (y : ι → ZMod n) (hy : torusDist x y ≤ layerScale L k Ω x) ↦
    (norm_neg _).trans_le
    (norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le hgeom hsep hϱL ha₀ hγ
      hQ hW₀ hW₁ S hε hε1 hs hC hJC hy)
  refine le_trans (norm_euclideanField_le_mul_exp_of_ball_bounds (x := x) (H := H)
    (K₁ := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹)
    (K₂ := (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹)
    (M := (Fintype.card κ : ℝ) ^ 3 * a₁) (Λ := (L : ℝ))
    (P := (L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) (q := Real.sqrt γ)
    (lam := Real.sqrt (Fintype.card ι) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) (e := ε)
    (r₀ := (L : ℝ) + 2 * Fintype.card ι)
    (ρ := infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)
    (j := Real.sqrt (∑ b, ‖J b‖ ^ 2)) U S hR1 hRn
    (Function.extend Subtype.val
      (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) J
    (fun y ↦ -euclideanField ((Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
      Function.extend Subtype.val
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) le_rfl
  · exact hu0
  · exact fun y hy _ ↦ euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq hunit J hy
  · exact hH
  · exact hsγ
  · exact hK₁
  · exact hK₂
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · exact hJ'
  · exact hf'
  · exact ha
  · exact hg
  · exact hj

/-- **The rough-divergence bound of `G′ D*` at cell weights, with constants chosen first**: for
fixed `ι`, colours `κ`, `L`, couplings `0 ≤ a₀ ≤ a₁` and `γ > 0` there are `B ≥ 0`, `δ > 0` and
`ϱ₀` such that on every torus, for every depth, multiscale geometry separated by `ϱ ≥ ϱ₀`, unitary
field `U`, averaging `Q` of the cells with lower bound `γ` at `a₀`, cell weights
`cellWeight a₀ ≤ W ≤ cellWeight a₁`, Dirichlet set `S`, cell of a corner `c` and bond field `J`
read only on bonds whose initial site lies in that cell with `‖J_b‖ ≤ H`, the extension `u` by
`0` of `A_S⁻¹ (D P_S)ᴴ J` obeys `‖u(x)‖ ≤ B ℓ(x) e^{-δ ρ_c(x)} H` at every site `x`
(`norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell` at an `ε` with
`multiscaleError d m a₁ γ ε < 1`, `exists_multiscaleError_lt_one`; `δ = ε / 2`,
`ϱ₀ = max (2 L) (1 + d log L / ε)`). -/
theorem exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : ℕ)
    {a₀ a₁ γ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀₁ : a₀ ≤ a₁) (hγ : 0 < γ) :
    ∃ B δ ϱ₀ : ℝ, 0 ≤ B ∧ 0 < δ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ), IsCellAverage L k Ω U Q a₀ γ →
      ∀ W : (ι → ZMod n) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ (S : Finset (ι → ZMod n)) (c : ι → ZMod n)
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod n,
        ‖euclideanField (Function.extend Subtype.val
          (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
            Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          B * layerScale L k Ω x *
            Real.exp (-(δ *
              infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC x)) * H := by
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a₁ γ
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε := by linarith
  have ha₁ : 0 ≤ a₁ := ha₀.trans ha₀₁
  refine ⟨Real.exp (ε * ((L : ℝ) + 2 * Fintype.card ι)) *
          (Real.sqrt (Fintype.card ι) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) *
          ((Real.sqrt ((16 * Fintype.card ι) ^ Fintype.card ι) + Real.sqrt (10 ^ Fintype.card ι) +
              16 * Fintype.card ι * Real.sqrt (Fintype.card ι) *
                Real.sqrt (4 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial *
                  (960 * Fintype.card ι) ^ Fintype.card ι)) *
              (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) * L /
                Real.sqrt γ +
            16 * Fintype.card ι * Real.sqrt (Fintype.card ι * ((Fintype.card ι).factorial *
                (960 * Fintype.card ι) ^ Fintype.card ι)) *
              ((1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) +
            Fintype.card κ ^ 3 * a₁ *
              (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
                (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹) *
              ((L : ℝ) * Real.sqrt ((L : ℝ) ^ Fintype.card ι)) / Real.sqrt γ) +
        (2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι + 16 * Fintype.card ι ^ 2) *
          Real.exp (ε / 2 * ((L : ℝ) + 2 * Fintype.card ι)), ε / 2,
    max (2 * L) (1 + Fintype.card ι * Real.log L / ε), by positivity, by positivity, ?_⟩
  intro n _ k Ω ϱ hgeom hϱ hsep U Q hQ W hW₀ hW₁ S c hC J H hH hJc hJH x
  have hϱL : 2 * (L : ℝ) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱε : Fintype.card ι * Real.log L ≤ ε * (ϱ - 1) := by
    have h1 : 1 + Fintype.card ι * Real.log L / ε ≤ ϱ := (le_max_right _ _).trans hϱ
    have h2 : Fintype.card ι * Real.log L / ε ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hε] at h2
    linarith
  exact norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell hgeom hsep hϱL
    ha₀ hγ hQ hW₀ hW₁ S hε.le hε1 hs hϱε hC hJc hH hJH x

end Endpoint

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_multiscaleOperatorW_on_conjTranspose_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_on_conjTranspose_le

/-- info:
'LatticeGauge.Multiscale.isUnit_submatrix_multiscaleOperatorW_of_isCellAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_submatrix_multiscaleOperatorW_of_isCellAverage

/-- info:
'LatticeGauge.Multiscale.multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleOperatorW_mulVec_extend_inv_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_conjTranspose_mul_torusDiff_mulVec_extend_eq

/-- info:
'LatticeGauge.Multiscale.sub_le_infLayerDist_of_forall_layerDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sub_le_infLayerDist_of_forall_layerDist_le

/-- info:
'LatticeGauge.Multiscale.layerScale_le_and_layerDist_le_of_torusDist_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerScale_le_and_layerDist_le_of_torusDist_le_layerScale

/-- info:
'LatticeGauge.Multiscale.sqrt_pow_le_mul_exp_infLayerDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_pow_le_mul_exp_infLayerDist

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_sum_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_sum_cell

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_sq_le_of_forall_star_dotProduct_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_sq_le_of_forall_star_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_sq_le_of_forall_star_dotProduct_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_le_of_layerCorner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_le_of_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_exp_mul_of_torusDist_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_exp_mul_of_torusDist_le_layerScale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_of_sqrt_sum_cell_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_le_of_sqrt_sum_cell_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_averagingTermW_extend_inv_multiscaleOperatorW_on_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_ball_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_euclideanField_extend_inv_multiscaleOperatorW_on_ball_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_ball_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_torusDiff_extend_inv_multiscaleOperatorW_on_ball_le

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_le_mul_exp_infLayerDist_of_layerCorner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_le_mul_exp_infLayerDist_of_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.le_mul_exp_neg_of_le_local_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_exp_neg_of_le_local_bound

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_mul_exp_of_ball_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_mul_exp_of_ball_bounds

/-- info:
'LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell

/-- info:
'LatticeGauge.Multiscale.exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell
