/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeSliceShift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive

/-!
# A right inverse of an averaging of the cells, and the shift between two averagings

NO PRINTED COUNTERPART as a statement: internal steps toward the coercivity of the operator
`Δ_a(U)` of T. Bałaban, CMP 99 (1985), 389, (3.26), p. 395, with the print's averages
`Q'_j(U)` of (3.18)–(3.19), p. 393. The right inverse is the gauge-function form of the minimiser
`A = G Q* (Q G Q*)⁻¹ B` of (3.122)–(3.123), p. 420, with `G'²` in the place of `G`.

With Dirichlet conditions outside a union of cells `S`, the multiscale Green function `G'`, an
averaging of the cells `Q'` read on `S` (`averageOn`) and `K = Q' G'² Q'*` (`cornerGreenSq`):

* `averageOn_mulVec_rightInverse_cornerGreenSq`: if `K` is invertible, `T f = G' G' Q'* K⁻¹ f`
  has the prescribed averages, `Q' T f = f`;
* `sum_norm_rightInverse_cornerGreenSq_sq_le`: from the scale bounds of `G'` with one constant
  `C_G` and a weighted bound `C_K` of `K⁻¹`,
  `∑ ℓ⁻⁴ ‖T f‖²` and `∑ ℓ⁻² ‖D T f‖²` are at most `C_G² m² C_K ∑ ‖f‖² / ℓ^{d+4}`;
* `sum_norm_averageOn_mulVec_sq_div_le_of_cell`: on the torus, an averaging whose average on
  every cell is at most `δ ∑_{cell} ‖v‖` has `∑ ‖Q' l‖² / ℓ^{d+4} ≤ δ² ∑ ℓ⁻⁴ ‖l‖²`;
* `exists_sub_mem_ker_averageOn_and_sum_norm_torusDiffMatrix_sq_le`: on the torus, if a second
  averaging `M` is within `δ ∑_{cell} ‖v‖` of a unitary rotation of `Q` on every cell (as the
  print's average is of the covariant cell sum:
  `exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`), every gauge function
  `μ` with `Q' μ = 0` is moved into the kernel of `M'` by `w = T_M (M' μ)` with
  `∑ ℓ⁻² ‖D w‖²` and `∑ ℓ⁻⁴ ‖w‖²` at most `C_G² m² C_K δ² ∑ ℓ⁻⁴ ‖μ‖²`: the hypothesis `hshift`
  of `Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_weak_of_shift`.

Against the print, said first for the statements on the torus: the print's operator is on `Ω₀`
with Dirichlet conditions on its complement; there the first domain is the whole torus.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {a : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **A right inverse of an averaging of the cells** (NO PRINTED COUNTERPART as a statement; the
gauge-function form of the minimiser `A = G Q* (Q G Q*)⁻¹ B` of CMP 99 (1985), 389, (3.123),
p. 420): if `K = Q' G'² Q'*` is invertible, `T f = G' G' Q'* K⁻¹ f` has `Q' T f = f`. -/
theorem averageOn_mulVec_rightInverse_cornerGreenSq (S : Finset (ι → ZMod n))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) (f : CornerIndex L k Ω S κ → ℂ) :
    averageOn S L k Ω Q *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((averageOn S L k Ω Q)ᴴ *ᵥ
        ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f)))) = f := by
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [show averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ =
      cornerGreenSq S L k Ω U Q a from rfl,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK), one_mulVec]

/-- **The right inverse between norms weighted by the scale** (NO PRINTED COUNTERPART as a
statement; the bounds of the minimiser of CMP 99 (1985), 389, (3.123), p. 420, in the form of the
Landau bounds `landauProjection_scale_bounds`): from the scale bounds `hG1`, `hG2`, `hG5` of `G'`
with one constant `C_G` and the weighted bound `C_K` of `K⁻¹`, `T f = G' G' Q'* K⁻¹ f` has
`∑ ℓ⁻⁴ ‖T f‖² ≤ C_G² m² C_K ∑ ‖f‖² / ℓ^{d+4}` and `∑ ℓ⁻² ‖D T f‖² ≤ C_G² m² C_K ∑ ‖f‖² / ℓ^{d+4}`,
`m` the number of colours. -/
theorem sum_norm_rightInverse_cornerGreenSq_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {CG CK : ℝ} (hCG : 0 ≤ CG)
    (hG2 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)) b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG1 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 4 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG5 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hK : ∀ f : CornerIndex L k Ω S κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ x, ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f)))) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤
      CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK *
        ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) ∧
    ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f))))) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤
      CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK *
        ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  have hY := (sum_mul_norm_averageOn_conjTranspose_mulVec_sq_le hgeom hsupp hent S 4
    ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f)).trans
      (mul_le_mul_of_nonneg_left (hK f) (sq_nonneg _))
  have hZ := (hG5 ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f))).trans
    (mul_le_mul_of_nonneg_left hY hCG)
  exact ⟨(hG1 _).trans ((mul_le_mul_of_nonneg_left hZ hCG).trans_eq (by ring)),
    (hG2 _).trans ((mul_le_mul_of_nonneg_left hZ hCG).trans_eq (by ring))⟩

omit [DecidableEq κ] in
/-- **The averages of a gauge function on the torus, from a bound on every cell** (NO PRINTED
COUNTERPART; said first: the print's operator, CMP 99 (1985), 389, (3.26), p. 395, is on `Ω₀`
with Dirichlet conditions, here the first domain is the torus): if the average of
`v = (l x)_x` on the cell of every corner `c` is at most `δ ∑_{x ∈ cell c} ‖v x‖`, then
`∑_i ‖(Q' l)_i‖² / ℓ_i^{d+4} ≤ δ² ∑_x ℓ_x⁻⁴ ‖l x‖²` (Cauchy–Schwarz on the `ℓ^d` sites of the
cell, `card_filter_layerCorner_eq`). -/
theorem sum_norm_averageOn_mulVec_sq_div_le_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    (R : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {δ : ℝ}
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hR : ∀ c, layerCorner L k Ω c = c →
      ‖euclideanField (R *ᵥ fun x ↦ l ⟨x, mem_univ x.1⟩) c‖ ≤
        δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          ‖euclideanField (fun x ↦ l ⟨x, mem_univ x.1⟩) x‖) :
    ∑ i, ‖(averageOn univ L k Ω R *ᵥ l) i‖ ^ 2 /
        layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) ≤
      δ ^ 2 * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖l x‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hℓ : ∀ x, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL0 x
  set v : (ι → ZMod n) × κ → ℂ := fun x ↦ l ⟨x, mem_univ x.1⟩ with hv
  -- the bound on one cell
  have hc1 : ∀ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
      ‖euclideanField (R *ᵥ v) c‖ ^ 2 / layerScale L k Ω c ^ (Fintype.card ι + 4) ≤
        δ ^ 2 * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          (layerScale L k Ω x ^ 4)⁻¹ * ‖euclideanField v x‖ ^ 2 := by
    intro c hc
    have hcc : layerCorner L k Ω c = c := (mem_filter.1 hc).2
    have hcard := card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hcc
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (fun x ↦ layerCorner L k Ω x = c))
      (f := fun x ↦ ‖euclideanField v x‖)
    rw [hcard] at hcs
    have h1 : ‖euclideanField (R *ᵥ v) c‖ ^ 2 ≤ δ ^ 2 * (layerScale L k Ω c ^ Fintype.card ι *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2) := by
      calc ‖euclideanField (R *ᵥ v) c‖ ^ 2
          ≤ (δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
              ‖euclideanField v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR c hcc) 2
        _ = δ ^ 2 * (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
              ‖euclideanField v x‖) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
    have hsc : ∀ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        layerScale L k Ω x = layerScale L k Ω c := fun x hx ↦ by
      rw [← layerScale_layerCorner hgeom x, (mem_filter.1 hx).2]
    have hsum : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        (layerScale L k Ω x ^ 4)⁻¹ * ‖euclideanField v x‖ ^ 2 =
        (layerScale L k Ω c ^ 4)⁻¹ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          ‖euclideanField v x‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx ↦ by rw [hsc x hx]
    have h4 : (layerScale L k Ω c ^ 4)⁻¹ * layerScale L k Ω c ^ 4 = 1 :=
      inv_mul_cancel₀ (pow_ne_zero 4 (hℓ c).ne')
    rw [div_le_iff₀ (pow_pos (hℓ c) _), hsum]
    refine h1.trans (le_of_eq ?_)
    rw [pow_add]
    linear_combination (-(δ ^ 2 * layerScale L k Ω c ^ Fintype.card ι *
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2)) * h4
  calc ∑ i, ‖(averageOn univ L k Ω R *ᵥ l) i‖ ^ 2 /
        layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)
      = ∑ i : CornerIndex L k Ω univ κ, ‖(R *ᵥ v) i.1‖ ^ 2 /
          layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) :=
        sum_congr rfl fun i _ ↦ by rw [averageOn_univ_mulVec]
    _ = ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × κ ↦
          layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ (univ : Finset (ι → ZMod n))),
          ‖(R *ᵥ v) b‖ ^ 2 / layerScale L k Ω b.1 ^ (Fintype.card ι + 4) :=
        (Finset.sum_subtype _ (fun b : (ι → ZMod n) × κ ↦ by simp)
          (fun b : (ι → ZMod n) × κ ↦
            ‖(R *ᵥ v) b‖ ^ 2 / layerScale L k Ω b.1 ^ (Fintype.card ι + 4))).symm
    _ = ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          ‖euclideanField (R *ᵥ v) c‖ ^ 2 / layerScale L k Ω c ^ (Fintype.card ι + 4) := by
        simp only [sum_filter]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun c _ ↦ ?_
        by_cases hc : layerCorner L k Ω c = c
        · rw [ite_eq_left hc, EuclideanSpace.norm_sq_eq, sum_div]
          exact sum_congr rfl fun α _ ↦ ite_eq_left ⟨hc, mem_univ c⟩
        · rw [ite_eq_right hc]
          exact sum_eq_zero fun α _ ↦ ite_eq_right fun h ↦ hc h.1
    _ ≤ ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          δ ^ 2 * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
            (layerScale L k Ω x ^ 4)⁻¹ * ‖euclideanField v x‖ ^ 2 := sum_le_sum hc1
    _ = δ ^ 2 * ∑ x, (layerScale L k Ω x ^ 4)⁻¹ * ‖euclideanField v x‖ ^ 2 := by
        rw [← mul_sum]
        congr 1
        exact sum_fiberwise_of_maps_to (s := univ)
          (t := univ.filter fun c ↦ layerCorner L k Ω c = c) (g := layerCorner L k Ω)
          (fun y _ ↦ mem_filter.2
            ⟨mem_univ _, layerCorner_layerCorner hL0 hgeom.nested hgeom.block y⟩) _
    _ = δ ^ 2 * ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖l x‖ ^ 2 := by
        congr 1
        rw [← sum_mul_norm_sq_eq_sum_euclideanField
          (fun x : ι → ZMod n ↦ (layerScale L k Ω x ^ 4)⁻¹) v]
        exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
          (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n)))
            fun x ↦ mem_univ x.1).symm _ _ fun x ↦ rfl

/-- **The shift from the kernel of one averaging into the kernel of another** (NO PRINTED
COUNTERPART; said first: the print's operator, CMP 99 (1985), 389, (3.26), p. 395, is on `Ω₀`
with Dirichlet conditions, here the first domain is the torus). Let `M` be an averaging of the
cells within `δ ∑_{cell c} ‖v‖` of a unitary rotation `W_c` of `Q` on the cell of every corner `c`
(the print's `Q'_j(U)` of (3.19), p. 393, against the covariant cell sum:
`exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`), with the scale bounds
`hG1`, `hG2`, `hG5` of its `G'` and the weighted bound `hK` of its `K⁻¹`. Every gauge function
`μ` with `Q' μ = 0` has `w` with `M' (μ - w) = 0`, `∑ ℓ⁻² ‖D w‖² ≤ C_G² m² C_K δ² ∑ ℓ⁻⁴ ‖μ‖²`
and `∑ ℓ⁻⁴ ‖w‖² ≤ C_G² m² C_K δ² ∑ ℓ⁻⁴ ‖μ‖²`, namely `w = T_M (M' μ)`, `T_M = G' G' M'* K⁻¹`. -/
theorem exists_sub_mem_ker_averageOn_and_sum_norm_torusDiffMatrix_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    {M Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, M b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖M b y‖ ≤ 1)
    {CG CK δ : ℝ} (hCG : 0 ≤ CG) (hCK : 0 ≤ CK)
    (hKu : IsUnit (cornerGreenSq univ L k Ω U M a))
    (hG2 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U M a)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG1 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M a)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG5 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U M a)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hK : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U M a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    (hMQ : ∀ c, layerCorner L k Ω c = c → ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : (ι → ZMod n) × κ → ℂ,
        ‖euclideanField (M *ᵥ v) c - (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (Q *ᵥ v) c)‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖)
    (μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hμ : averageOn univ L k Ω Q *ᵥ μ = 0) :
    ∃ w : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      averageOn univ L k Ω M *ᵥ (μ - w) = 0 ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
          ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ w) b‖ ^ 2 ≤
        CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2 *
          ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 ∧
      ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 ≤
        CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2 *
          ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := by
  -- the averages of `μ` for `Q` vanish on every cell
  have hQ0 : ∀ c, layerCorner L k Ω c = c →
      euclideanField (Q *ᵥ fun x ↦ μ ⟨x, mem_univ x.1⟩) c = 0 := by
    intro c hc
    ext α
    have h := averageOn_univ_mulVec (L := L) (k := k) (Ω := Ω) Q μ ⟨(c, α), hc, mem_univ c⟩
    rw [hμ] at h
    simpa [euclideanField] using h.symm
  have hcell : ∀ c, layerCorner L k Ω c = c →
      ‖euclideanField (M *ᵥ fun x ↦ μ ⟨x, mem_univ x.1⟩) c‖ ≤
        δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          ‖euclideanField (fun x ↦ μ ⟨x, mem_univ x.1⟩) x‖ := by
    intro c hc
    obtain ⟨W, hW⟩ := hMQ c hc
    have h := hW fun x ↦ μ ⟨x, mem_univ x.1⟩
    rwa [hQ0 c hc, map_zero, sub_zero] at h
  have hcmp := sum_norm_averageOn_mulVec_sq_div_le_of_cell hgeom M μ hcell
  obtain ⟨h1, h2⟩ := sum_norm_rightInverse_cornerGreenSq_sq_le hgeom hsupp hent univ hCG hG2 hG1
    hG5 hK (averageOn univ L k Ω M *ᵥ μ)
  have hm : 0 ≤ CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK := by positivity
  have hfin := mul_le_mul_of_nonneg_left hcmp hm
  refine ⟨(multiscaleOperatorOn univ L k Ω U M a)⁻¹ *ᵥ
      ((multiscaleOperatorOn univ L k Ω U M a)⁻¹ *ᵥ ((averageOn univ L k Ω M)ᴴ *ᵥ
        ((cornerGreenSq univ L k Ω U M a)⁻¹ *ᵥ (averageOn univ L k Ω M *ᵥ μ)))), ?_, ?_, ?_⟩
  · rw [mulVec_sub, averageOn_mulVec_rightInverse_cornerGreenSq univ M hKu, sub_self]
  · exact (sum_congr rfl fun b _ ↦ by rw [inv_mul_eq_div]).trans_le
      (h2.trans (hfin.trans_eq (by ring)))
  · exact (sum_congr rfl fun x _ ↦ by rw [inv_mul_eq_div]).trans_le
      (h1.trans (hfin.trans_eq (by ring)))

end LatticeGauge.Multiscale
