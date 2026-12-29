/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch

/-!
# The operators of the localized sequences agree with the global one near their cubes

T. Bałaban, CMP 99 (1985), 389, pp. 408–409: the propagators `G'_□` of the walk expansion (3.90)
are those constructed for the localized sequence `Ω_n(□)`, and the parametrix identity
`Δ'_a h_□ G'_□ h_□ = h_□² - K(h_□) G'_□ h_□` (p. 409) needs the operator of `Ω_n(□)` to agree
with `Δ'_a` on the rows of the support of `h_□`. The localized sequences are the carrier's
corrected localisation `Ω_n ∩ B_n` (rs57 §2.4–2.5: `isDomainSequence_inter_patchBox`, a domain
sequence whose `n = 0` separation is the outer Dirichlet separation; `layer_inter_patchBox_eq`,
the layers unchanged on the common box).

* `layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq`: two multiscale geometries giving a
  site the same layer give it the same cell, and its corner the same layer;
* `multiscaleOperator_apply_eq_of_layer_eq`: **the row `x` of `Dᴴ D + Qᴴ W Q` reads the geometry
  only through the cell of `x`**: two geometries giving `x` the same layer, with averaging
  kernels agreeing on its cell, give the same row;
* `multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq`: with the gauge average kernels
  (which read the geometry only through the layer of the cell) the layer of `x` alone suffices;
* `multiscaleOperator_inter_patchBox_apply_eq`: **the row agreement of the localized and the
  global operators**: at every site of the common box `W = c + [-4ML^j, 4ML^j)^ι` outside
  `Ω_{j+2}` the rows of the operators of `Ω_n ∩ B_n` and of `Ω` agree.

**The level-uniform walk expansion of `G'`** (CMP 99, Theorem 3.7, (3.87)–(3.90)), from local
operators:

* `layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero`: the entries of
  `Dᴴ D + Qᴴ W Q` join sites of one cell or of one bond;
* `layer_eq_of_layerCorner_eq_of_layer_eq`: agreeing layers spread over a cell;
* `layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero`,
  `weightedRowNorm_cutoffDiagonal_mul_mul_le_of_layer_eq`,
  `weightedRowNorm_lie_cutoffDiagonal_mul_mul_le_of_layer_eq`: if a local geometry has the layers
  of `Ω` on the support of a cutoff and at its bond neighbours, the per-cube bounds in its scales
  are bounds in the scales of `Ω`;
* `layerScale_weights`: the walk weight `(ℓ(x) / ℓ(y))²` is multiplicative, and the first-factor
  weight `ℓ(y)⁻²` satisfies `ℓ(z)⁻² = ℓ(y)⁻² (ℓ(y) / ℓ(z))²`;
* `isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`: `G'` is the walk sum of the local
  propagators under per-cube bounds in the local scales, with
  `∑_y ℓ(y)⁻² |G'(x, y)| ≤ Nₚ c / (1 - Nₜ ε)`;
* `exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local`: **(3.90) level-uniform**: the
  per-cube bounds are the level-uniform (3.42) and (3.89) at the local geometries, so the
  constants depend on `d`, the number of colours, `L`, `a` and `γ` only.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal

namespace LatticeGauge.Multiscale

section RowAgreement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {L : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq ι] in
/-- **Equal layers give equal cells**: if two multiscale geometries give `x` the same layer,
they give it the same cell corner, and that corner the same layer. -/
theorem layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hgeom' : IsMultiscaleGeometry L k Ω') {x : ι → ZMod n} (hx : layer k Ω x = layer k Ω' x) :
    layerCorner L k Ω' x = layerCorner L k Ω x ∧
      layer k Ω' (layerCorner L k Ω x) = layer k Ω (layerCorner L k Ω x) := by
  have hL0 : 0 < L := hgeom.one_le
  have hc' : layerCorner L k Ω' x = layerCorner L k Ω x := by
    rw [layerCorner, layerCorner, hx]
  refine ⟨hc', ?_⟩
  rw [layer_layerCorner hL0 hgeom.nested hgeom.block, ← hc',
    layer_layerCorner hL0 hgeom'.nested hgeom'.block, hx]

/-- **The row `x` of the multiscale operator reads the geometry only through the cell of `x`**
(T. Bałaban, CMP 99 (1985), 389, (3.24)): if two multiscale geometries give `x` the same layer,
and the averaging kernels agree on the cell of `x`, the rows `x` of `Dᴴ D + Qᴴ W Q`,
`Q = cellKernelMatrix`, `W = cellWeight`, agree. -/
theorem multiscaleOperator_apply_eq_of_layer_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hgeom' : IsMultiscaleGeometry L k Ω')
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M M' : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (a : ℝ) {x : (ι → ZMod n) × κ} (hx : layer k Ω x.1 = layer k Ω' x.1)
    (hM : ∀ z, layerCorner L k Ω z = layerCorner L k Ω x.1 →
      M (layerCorner L k Ω x.1) z = M' (layerCorner L k Ω x.1) z)
    (y : (ι → ZMod n) × κ) :
    multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a x y =
      multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a x y := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨hc', hlc⟩ := layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq hgeom hgeom' hx
  have hcc : layerCorner L k Ω (layerCorner L k Ω x.1) = layerCorner L k Ω x.1 :=
    layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1
  have hcc' : layerCorner L k Ω' (layerCorner L k Ω x.1) = layerCorner L k Ω x.1 := by
    have h := layerCorner_layerCorner hL0 hgeom'.nested hgeom'.block x.1
    rwa [hc'] at h
  have hiff : ∀ z, layerCorner L k Ω z = layerCorner L k Ω x.1 ↔
      layerCorner L k Ω' z = layerCorner L k Ω x.1 := fun z ↦ by
    rw [layerCorner_eq_iff hL0 hgeom.nested hgeom.block hcc,
      layerCorner_eq_iff hL0 hgeom'.nested hgeom'.block hcc', hlc]
  have hW : cellWeight L k Ω a (layerCorner L k Ω x.1) =
      cellWeight L k Ω' a (layerCorner L k Ω x.1) := by
    simp only [cellWeight, layerScale, hlc]
  rw [multiscaleOperator, multiscaleOperator, multiscaleOperatorW, multiscaleOperatorW,
    Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [mul_diagonal, conjTranspose_apply, cellKernelMatrix, of_apply, hc']
  by_cases hb : layerCorner L k Ω x.1 = b.1
  · rw [ite_eq_left hb, ite_eq_left hb, ← hb, hW, hM x.1 rfl]
    by_cases hy : layerCorner L k Ω y.1 = layerCorner L k Ω x.1
    · rw [ite_eq_left hy, ite_eq_left ((hiff y.1).1 hy), hM y.1 hy]
    · rw [ite_eq_right hy, ite_eq_right fun h ↦ hy ((hiff y.1).2 h)]
  · rw [ite_eq_right hb, ite_eq_right hb, star_zero, zero_mul, zero_mul, zero_mul, zero_mul]

/-- **The entries of the multiscale operator join sites of one cell or of one bond**: if
`(Dᴴ D + Qᴴ W Q) x y ≠ 0` for an averaging `Q` reading each cell on its sites, then `x` and `y`
lie in one cell, or `y = x ± e_μ`. -/
theorem layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (a : ℝ)
    {x y : (ι → ZMod n) × κ} (h : multiscaleOperator L k Ω U Q a x y ≠ 0) :
    layerCorner L k Ω x.1 = layerCorner L k Ω y.1 ∨
      ∃ μ, x.1 = y.1 + Pi.single μ 1 ∨ y.1 = x.1 + Pi.single μ 1 := by
  rw [multiscaleOperator, multiscaleOperatorW, Matrix.add_apply] at h
  by_cases hD : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y = 0
  · rw [hD, zero_add, Matrix.mul_apply] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_diagonal, conjTranspose_apply] at hb
    have hx : Q b x ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hy : Q b y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    exact Or.inl ((hsupp b x hx).trans (hsupp b y hy).symm)
  · rw [Matrix.mul_apply] at hD
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    rw [conjTranspose_apply] at hb
    have hx : torusDiffMatrix U b x ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hy : torusDiffMatrix U b y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hxs : x.1 = b.1.1 ∨ x.1 = b.1.1 + Pi.single b.1.2 1 := by
      by_contra hc
      push Not at hc
      exact hx (torusDiffMatrix_apply_eq_zero U hc.1 hc.2)
    have hys : y.1 = b.1.1 ∨ y.1 = b.1.1 + Pi.single b.1.2 1 := by
      by_contra hc
      push Not at hc
      exact hy (torusDiffMatrix_apply_eq_zero U hc.1 hc.2)
    rcases hxs with hx' | hx' <;> rcases hys with hy' | hy'
    · exact Or.inl (by rw [hx', hy'])
    · exact Or.inr ⟨b.1.2, Or.inr (by rw [hx', hy'])⟩
    · exact Or.inr ⟨b.1.2, Or.inl (by rw [hx', hy'])⟩
    · exact Or.inl (by rw [hx', hy'])

omit [DecidableEq ι] in
/-- **Agreement of layers spreads over a cell**: if two multiscale geometries give `z` the same
layer, they give the same layer to every site of the cell of `z` in the second geometry. -/
theorem layer_eq_of_layerCorner_eq_of_layer_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hgeom' : IsMultiscaleGeometry L k Ω') {x z : ι → ZMod n}
    (hz : layer k Ω z = layer k Ω' z) (hxz : layerCorner L k Ω' x = layerCorner L k Ω' z) :
    layer k Ω x = layer k Ω' x := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨hc', hlc⟩ := layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq hgeom hgeom' hz
  have hcc : layerCorner L k Ω (layerCorner L k Ω z) = layerCorner L k Ω z :=
    layerCorner_layerCorner hL0 hgeom.nested hgeom.block z
  have hcc' : layerCorner L k Ω' (layerCorner L k Ω z) = layerCorner L k Ω z := by
    have h := layerCorner_layerCorner hL0 hgeom'.nested hgeom'.block z
    rwa [hc'] at h
  have hx' : layerCorner L k Ω' x = layerCorner L k Ω z := hxz.trans hc'
  have hb := (layerCorner_eq_iff hL0 hgeom'.nested hgeom'.block hcc').1 hx'
  rw [hlc] at hb
  have hx : layerCorner L k Ω x = layerCorner L k Ω z :=
    (layerCorner_eq_iff hL0 hgeom.nested hgeom.block hcc).2 hb
  rw [← layer_layerCorner hL0 hgeom.nested hgeom.block x, hx,
    ← layer_layerCorner hL0 hgeom'.nested hgeom'.block x, hx', hlc]

/-- **The defect of a cutoff for a local operator, at the agreeing layers**: if two multiscale
geometries `Ω`, `Ω'` give the same layer to every site of the support of `χ` and to its bond
neighbours, they give the same layer to the row and to the column of every nonzero entry of
`⁅h, Δ'⁆ G h`, `h = diag χ`, `Δ' = Dᴴ D + Qᴴ W Q` the operator of `Ω'` with any cell kernel. -/
theorem layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hgeom' : IsMultiscaleGeometry L k Ω')
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M' : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : ℝ)
    {χ : (ι → ZMod n) → ℝ}
    (hlay : ∀ x, χ x ≠ 0 → layer k Ω' x = layer k Ω x ∧ ∀ μ,
      layer k Ω' (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ω' (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    (G : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {r y : (ι → ZMod n) × κ}
    (h : (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1),
        multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G *
      cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) r y ≠ 0) :
    layer k Ω' r.1 = layer k Ω r.1 ∧ layer k Ω' y.1 = layer k Ω y.1 := by
  rw [cutoffDiagonal, mul_diagonal] at h
  have hy : χ y.1 ≠ 0 := fun h0 ↦ h (by simp [h0])
  have hrz : (⁅diagonal fun x : (ι → ZMod n) × κ ↦ (χ x.1 : ℂ),
      multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G) r y ≠ 0 :=
    fun h0 ↦ h (by simp [h0])
  rw [Matrix.mul_apply] at hrz
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrz
  rw [lie_diagonal_apply] at hz
  have hA : multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a r z ≠ 0 :=
    fun h0 ↦ hz (by simp [h0])
  refine ⟨?_, (hlay y.1 hy).1⟩
  by_cases hr : χ r.1 = 0
  · have hz0 : χ z.1 ≠ 0 := fun h0 ↦ hz (by simp [hr, h0])
    obtain ⟨hzl, hzn⟩ := hlay z.1 hz0
    rcases layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
        (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) a hA with hc | ⟨μ, hμ | hμ⟩
    · exact (layer_eq_of_layerCorner_eq_of_layer_eq hgeom hgeom' hzl.symm hc).symm
    · rw [hμ]
      exact (hzn μ).1
    · rw [eq_sub_of_add_eq hμ.symm]
      exact (hzn μ).2
  · exact (hlay r.1 hr).1

/-- **The piece `h G h` in the weight `ℓ(y)⁻²` of an agreeing geometry**: if `|χ| ≤ 1` and the
layers of `Ω` and `Ω'` agree on the support of `χ`, then
`‖h G h‖ ≤ ‖G‖` for the weights `ℓ(y)⁻²` of `Ω` on the left and of `Ω'` on the right. -/
theorem weightedRowNorm_cutoffDiagonal_mul_mul_le_of_layer_eq {χ : (ι → ZMod n) → ℝ}
    (hχ : ∀ x, |χ x| ≤ 1) (hlay : ∀ x, χ x ≠ 0 → layer k Ω' x = layer k Ω x)
    (G : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    weightedRowNorm (fun _ y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
        (cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1) * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) ≤
      weightedRowNorm (fun _ y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω' y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0)) G := by
  refine weightedRowNorm_mono_of_ne_zero (fun x y hxy ↦ ?_) (fun x y ↦ ?_)
  · rw [cutoffDiagonal, mul_diagonal] at hxy
    have hy : χ y.1 ≠ 0 := fun h0 ↦ hxy (by simp [h0])
    refine le_of_eq (NNReal.eq ?_)
    simp only [layerScale, hlay y.1 hy]
  · rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, cutoffDiagonal, mul_diagonal,
      diagonal_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hχ y.1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hχ x.1))

/-- **The defect in the weight `(ℓ(x) / ℓ(y))²` of an agreeing geometry**: under the hypotheses
of `layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero`, the weighted row norms of
`⁅h, Δ'⁆ G h` for the weights `(ℓ(x) / ℓ(y))²` of `Ω` and of `Ω'` satisfy `‖·‖_Ω ≤ ‖·‖_{Ω'}`. -/
theorem weightedRowNorm_lie_cutoffDiagonal_mul_mul_le_of_layer_eq
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (M' : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (a : ℝ)
    {χ : (ι → ZMod n) → ℝ}
    (hlay : ∀ x, χ x ≠ 0 → layer k Ω' x = layer k Ω x ∧ ∀ μ,
      layer k Ω' (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ω' (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    (G : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1),
            multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) ≤
      weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω' r.1 / layerScale L k Ω' y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1),
            multiscaleOperator L k Ω' U (cellKernelMatrix L k Ω' M') a⁆ * G *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ χ x.1)) := by
  refine weightedRowNorm_mono_of_ne_zero (fun r y hry ↦ ?_) (fun _ _ ↦ le_rfl)
  obtain ⟨h1, h2⟩ :=
    layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero hgeom hgeom' U M' a hlay G hry
  refine le_of_eq (NNReal.eq ?_)
  simp only [layerScale, h1, h2]

omit [DecidableEq ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The weights of the walk expansion**: for `L ≥ 1` the walk weight `(ℓ(x) / ℓ(y))²` is
positive and multiplicative, the first-factor weight `ℓ(y)⁻²` is positive, and
`ℓ(z)⁻² = ℓ(y)⁻² (ℓ(y) / ℓ(z))²`. -/
theorem layerScale_weights (hL : 0 < L) :
    (∀ x y : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0) ∧
    (∀ x y z : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≤
        ⟨(layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ *
          ⟨(layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2, sq_nonneg _⟩) ∧
    (∀ y : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0) ≠ 0) ∧
    (∀ y z : (ι → ZMod n) × κ,
      (⟨(layerScale L k Ω z.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0) ≤
        ⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ *
          ⟨(layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2, sq_nonneg _⟩) := by
  have hℓ : ∀ y : ι → ZMod n, 0 < layerScale L k Ω y := fun y ↦ layerScale_pos hL y
  refine ⟨fun x y h ↦ (pow_pos (div_pos (hℓ x.1) (hℓ y.1)) 2).ne' (congrArg Subtype.val h),
    fun x y z ↦ le_of_eq (NNReal.eq ?_),
    fun y h ↦ (inv_pos.2 (pow_pos (hℓ y.1) 2)).ne' (congrArg Subtype.val h),
    fun y z ↦ le_of_eq (NNReal.eq ?_)⟩
  · change (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 =
      (layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 *
        (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2
    rw [← mul_pow, div_mul_div_cancel₀ (hℓ y.1).ne']
  · change (layerScale L k Ω z.1 ^ 2)⁻¹ =
      (layerScale L k Ω y.1 ^ 2)⁻¹ * (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2
    rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hℓ y.1).ne'), one_div]

end RowAgreement

section GaugeAverage

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N] {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **With the gauge average kernels the layer of the row suffices**: the kernels
`gaugeAverageKernel` read the geometry only through the layer of the cell, so two multiscale
geometries giving `x` the same layer give the same row `x` of `Dᴴ D + Qᴴ W Q`. -/
theorem multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) {x : (ι → ZMod (towerSize L N K)) × κ} (hx : layer k Ω x.1 = layer k Ω' x.1)
    (y : (ι → ZMod (towerSize L N K)) × κ) :
    multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y =
      multiscaleOperator L k Ω' U
        (cellKernelMatrix L k Ω' (gaugeAverageKernel L N K F k Ω' U)) a x y := by
  have hlc := (layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq hgeom hgeom' hx).2
  refine multiscaleOperator_apply_eq_of_layer_eq hgeom hgeom' U _ _ a hx (fun z _ ↦ ?_) y
  simp only [gaugeAverageKernel, hlc]

end GaugeAverage

section Patch

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The row agreement of the localized and the global operators** (T. Bałaban, CMP 99 (1985),
389, pp. 408–409, at the corrected localisation of rs57 §2.4–2.5): for a domain sequence `Ω`
(big blocks of side `M`), a centre `c` on the grid of side `M L^j`, `M₀ ∣ N`, `M₀ L ∣ M`,
`M₀ ∣ A` and the margin `2 r₀ ≤ L^k N`, at every site `x` of the common box
`W = c + [-4ML^j, 4ML^j)^ι` outside `Ω_{j+2}` the rows `x` of the operators `Dᴴ D + Qᴴ W Q` with
the gauge average kernels of the localized sequence `Ω_n ∩ B_n` (`patchRadius`) and of `Ω` agree,
for every field, contour choice and coupling. -/
theorem multiscaleOperator_inter_patchBox_apply_eq (hΩ : IsDomainSequence L N k M ϱ Ω)
    {M₀ A j : ℕ} (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M) (hM₀A : M₀ ∣ A)
    {c : ι → ZMod (towerSize L N k)} (hc : ∀ ν, M * L ^ j ∣ (c ν).val)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) {x : (ι → ZMod (towerSize L N k)) × κ}
    (hx : x.1 ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))))
    (hx' : j + 2 ≤ k → x.1 ∉ Ω (j + 2)) (y : (ι → ZMod (towerSize L N k)) × κ) :
    multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n)) U
      (cellKernelMatrix L k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n))
        (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) U)) a x y =
      multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U)) a x y :=
  multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq
    (isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hc h0).isMultiscaleGeometry
    hΩ.isMultiscaleGeometry F U a (layer_inter_patchBox_eq hΩ h0 hx hx') y

end Patch

section PatchWitness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **Witness of the hypotheses of `multiscaleOperator_inter_patchBox_apply_eq`**, every one
non-vacuous: for `L ≥ 2`, on `(ℤ/8L³)^ι` the nested centred boxes of radii `L³ + 4L² + 4L`,
`L³ + 4L²`, `L³` form a domain sequence `Ω` of depth `2` for big blocks of side `M = L` and
separation `4`; with `M₀ = A = 1` and the cube of level `j = 0` centred at
`c = (L³ + 4L² - L, …)` (on the grid of side `L`), the margin `2 r₀ ≤ 8L³` holds, the centre
lies in the common box `W` and outside `Ω₂` (the hypothesis for `j + 2 ≤ k`), it has layer `1`,
and the localized sequence differs from `Ω` (the origin lies in `Ω₀` but not in `Ω₀ ∩ B₀`). -/
theorem exists_hypotheses_multiscaleOperator_inter_patchBox_apply_eq {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ (N : ℕ) (_ : NeZero N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (c : ι → ZMod (towerSize L N 2)),
      IsDomainSequence L N 2 L 4 Ω ∧ 1 ∣ N ∧ 1 * L ∣ L ∧ 1 ∣ 1 ∧
      (∀ ν, L * L ^ 0 ∣ (c ν).val) ∧ 2 * patchRadius L L 1 0 0 ≤ towerSize L N 2 ∧
      c ∈ torusBox (c - fun _ ↦ ((4 * (L * L ^ 0) : ℕ) : ZMod (towerSize L N 2)))
        (2 * (4 * (L * L ^ 0))) ∧
      c ∉ Ω 2 ∧ layer 2 Ω c = 1 ∧
      ∃ z ∈ Ω 0, z ∉ Ω 0 ∩ torusBox
        (c - fun _ ↦ (patchRadius L L 1 0 0 : ZMod (towerSize L N 2)))
        (2 * patchRadius L L 1 0 0) := by
  have hL0 : 0 < L := by omega
  have hQ : 2 * L ≤ L ^ 2 := by nlinarith
  have hP : 2 * L ^ 2 ≤ L ^ 3 := by
    have h : L ^ 3 = L * L ^ 2 := by ring
    nlinarith
  have hN0 : NeZero (8 * L) := ⟨by omega⟩
  have hn : towerSize L (8 * L) 2 = 8 * L ^ 3 := by rw [towerSize_eq]; ring
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℕ → ℕ, r 0 = L ^ 3 + 4 * L ^ 2 + 4 * L ∧
      r 1 = L ^ 3 + 4 * L ^ 2 ∧ r 2 = L ^ 3 :=
    ⟨fun j ↦ if j = 0 then L ^ 3 + 4 * L ^ 2 + 4 * L else if j = 1 then L ^ 3 + 4 * L ^ 2
      else L ^ 3, by simp, by simp, by simp⟩
  obtain ⟨Ω, hΩj⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L (8 * L) 2)), ∀ j,
      Ω j = torusBox (0 - fun _ ↦ ((r j : ℕ) : ZMod (towerSize L (8 * L) 2))) (2 * r j) :=
    ⟨_, fun _ ↦ rfl⟩
  have hΩ : IsDomainSequence L (8 * L) 2 L 4 Ω := by
    rw [show Ω = _ from funext hΩj]
    refine isDomainSequence_torusBox (fun j hj ↦ ?_) (fun _ _ _ ν ↦ by simp) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) (by rw [hr0, hn]; omega) (fun j hj _ ↦ ?_)
    · rw [towerSize_eq, ← pow_succ']
      exact (pow_dvd_pow L (by omega : j + 1 ≤ 3)).trans ⟨8, by ring⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [hr0, pow_zero, mul_one]
        exact dvd_add (dvd_add (dvd_pow_self L three_ne_zero)
          (Dvd.dvd.mul_left (dvd_pow_self L two_ne_zero) 4)) (dvd_mul_left L 4)
      · rw [hr1, show L * L ^ 1 = L ^ 2 by ring]
        exact dvd_add (pow_dvd_pow L (by norm_num)) (dvd_mul_left _ 4)
      · rw [hr2, show L * L ^ 2 = L ^ 3 by ring]
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr1, hr0]
        omega
      · simp only [Nat.reduceAdd, hr2, hr1]
        omega
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr0, hr1, pow_zero, mul_one]
        rw [show L ^ 3 + 4 * L ^ 2 + 4 * L - (L ^ 3 + 4 * L ^ 2) = 4 * L by omega]
        have : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
        push_cast
        linarith
      · simp only [Nat.reduceAdd, hr1, hr2, pow_one]
        rw [show L ^ 3 + 4 * L ^ 2 - L ^ 3 = 4 * L ^ 2 by omega]
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        push_cast
        nlinarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = L ^ 3 + 4 * L ^ 2 - L := ⟨_, rfl⟩
  have hc₀n : c₀ < towerSize L (8 * L) 2 := by rw [hn]; omega
  have hpr : patchRadius L L 1 0 0 = 5 * L := by simp [patchRadius]
  have hmem : ∀ (j : ℕ) (v : ℕ), v + r j < towerSize L (8 * L) 2 →
      ((fun _ ↦ (v : ZMod (towerSize L (8 * L) 2))) ∈ Ω j ↔ v + r j < 2 * r j) := by
    intro j v hv
    rw [hΩj, mem_torusBox_iff_val]
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add]
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hv]
    exact ⟨fun h ↦ h (Classical.arbitrary ι), fun h _ ↦ h⟩
  have hc1 : (fun _ ↦ (c₀ : ZMod (towerSize L (8 * L) 2))) ∈ Ω 1 :=
    (hmem 1 c₀ (by rw [hn, hr1]; omega)).2 (by rw [hr1]; omega)
  have hc2 : (fun _ ↦ (c₀ : ZMod (towerSize L (8 * L) 2))) ∉ Ω 2 := fun h ↦ by
    have := (hmem 2 c₀ (by rw [hn, hr2]; omega)).1 h
    rw [hr2] at this
    omega
  refine ⟨8 * L, hN0, Ω, fun _ ↦ (c₀ : ZMod (towerSize L (8 * L) 2)), hΩ, one_dvd _,
    by rw [one_mul], one_dvd _, fun _ ↦ ?_, by rw [hpr, hn]; omega, ?_, hc2, ?_, 0, ?_, ?_⟩
  · rw [ZMod.val_natCast_of_lt hc₀n, pow_zero, mul_one, hc₀]
    exact Nat.dvd_sub (dvd_add (dvd_pow_self L three_ne_zero)
      (Dvd.dvd.mul_left (dvd_pow_self L two_ne_zero) 4)) dvd_rfl
  · rw [mem_torusBox_iff_val]
    intro ν
    simp only [Pi.sub_apply, sub_sub_cancel, pow_zero, mul_one]
    rw [ZMod.val_natCast_of_lt (by rw [hn]; omega)]
    omega
  · unfold layer
    refine Nat.findGreatest_eq_iff.2 ⟨by norm_num, fun _ ↦ hc1, fun m hm hm2 ↦ ?_⟩
    rw [show m = 2 by omega]
    exact hc2
  · rw [hΩj, mem_torusBox_iff_val]
    intro ν
    simp only [Pi.sub_apply, sub_sub_cancel]
    rw [ZMod.val_natCast_of_lt (by rw [hn, hr0]; omega), hr0]
    omega
  · intro h
    have h2 := (mem_torusBox_iff_val.1 (mem_inter.1 h).2) (Classical.arbitrary ι)
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, neg_sub, hpr] at h2
    have e : ((5 * L : ℕ) : ZMod (towerSize L (8 * L) 2)) - (c₀ : ZMod (towerSize L (8 * L) 2)) =
        ((towerSize L (8 * L) 2 - (c₀ - 5 * L) : ℕ) : ZMod (towerSize L (8 * L) 2)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
      ring
    rw [e, ZMod.val_natCast_of_lt (by rw [hn]; omega), hn] at h2
    omega

end PatchWitness

section AssemblyFromBounds

open Parametrix PEquiv SimpleGraph

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The walk expansion of `G'` from the bounds of the local propagators** (T. Bałaban, CMP 99
(1985), 389, (3.87)–(3.90)). For a multiscale geometry `Ω` with the gauge average kernels, a
family of cubes `i ∈ I` with local geometries `Ω'ᵢ` and Dirichlet domains `Sᵢ`, invertible
local compressions, and a quadratic partition of unity `∑ᵢ fᵢ² = 1`, `|fᵢ| ≤ 1`, `fᵢ` supported in
`Sᵢ`, whose supports and their bond neighbours have the same layers in `Ω'ᵢ` and in `Ω`: if every
site meets at most `Nₚ` supports, every row of `Δ'_a` meets at most `Nₜ` of them, the local
propagators have `∑_y ℓ'(y)⁻² |G'_□(x, y)| ≤ c` and the defects `K(h) G'_□ h` have row norm at
most `ε` in the weight `(ℓ'(x) / ℓ'(y))²`, both in the scales `ℓ'` of `Ω'ᵢ`, and `Nₜ ε < 1`,
then `Δ'_a` is invertible, `G'` is the absolutely convergent sum of the walk terms, and
`∑_y ℓ(y)⁻² |G'(x, y)| ≤ Nₚ c / (1 - Nₜ ε)` in the scales of `Ω`. -/
theorem isUnit_and_hasSum_walkProd_multiscaleOperator_of_local
    (hgeom : IsMultiscaleGeometry L k Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {I : Type*} [Fintype I] {Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom' : ∀ i, IsMultiscaleGeometry L k (Ω' i))
    (S : I → Finset (ι → ZMod (towerSize L N K)))
    (hinv : ∀ i, IsUnit (multiscaleOperatorOn (S i) L k (Ω' i) U
      (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a))
    (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1)
    (hfS : ∀ i x, f i x ≠ 0 → x ∈ S i) (hf : ∀ i x, |f i x| ≤ 1)
    (hlay : ∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
      layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    {Nₚ Nₜ : ℕ} (hNₚ : ∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0)
    (hNₜ : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
      f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y = 0)
    {c ε : ℝ} (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hc : ∀ i, (weightedRowNorm (fun _ y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
        (chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
            Subtype.val)) : ℝ) ≤ c)
    (hε : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) r.1 / layerScale L k (Ω' i) y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) : ℝ) ≤ ε)
    (hq : Nₜ * ε < 1) :
    IsUnit (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) ∧
      (weightedRowNorm (fun _ y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) : ℝ) ≤
        Nₚ * c / (1 - Nₜ * ε) := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨hw0, hw, hw0', hw'⟩ := layerScale_weights (κ := κ) (k := k) (Ω := Ω) hL0
  have hq' : (Nₜ : ℝ≥0) * ε.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hε0]
    push_cast
    exact hq
  have hrow : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y :=
    fun i x y hx ↦ multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq hgeom (hgeom' i) F
      U a (hlay i x.1 hx).1.symm y
  have hcol : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i y.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y := by
    intro i x y hy
    have hH : (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    have hH' : (multiscaleOperator L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    exact (hH.apply x y).symm.trans ((congrArg star (hrow i y x hy)).trans (hH'.apply x y))
  have hinv' : ∀ i, IsUnit ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
      (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _)
        Subtype.val) := hinv
  have hNP : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₚ ∧
      ∀ i ∉ s, ∀ y, (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₚ x.1
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    rw [cutoffDiagonal, mul_diagonal, diagonal_mul, h0 i hi, Complex.ofReal_zero, zero_mul,
      zero_mul]
  have hNT : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧
      ∀ i ∉ s, ∀ y, (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₜ x
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    obtain ⟨hx, hA0⟩ := h0 i hi
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_eq_zero fun z _ ↦ ?_
    rw [cutoffDiagonal, lie_diagonal_apply, hx, Complex.ofReal_zero, zero_mul, zero_sub]
    by_cases hz : f i z.1 = 0
    · rw [hz, Complex.ofReal_zero, mul_zero, neg_zero, zero_mul]
    · have h0z : multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x z = 0 :=
        (hcol i x z hz).symm.trans (hA0 z hz)
      rw [h0z, zero_mul, neg_zero, zero_mul]
  have hC : ∀ i, weightedRowNorm (fun _ y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
      (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤ c.toNNReal :=
    fun i ↦ (weightedRowNorm_cutoffDiagonal_mul_mul_le_of_layer_eq (hf i)
      (fun x hx ↦ (hlay i x hx).1) _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]
        exact hc i)
  have hE : ∀ i, weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
      (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤
      ε.toNNReal :=
    fun i ↦ (weightedRowNorm_lie_cutoffDiagonal_mul_mul_le_of_layer_eq hgeom (hgeom' i) U _ a
      (hlay i) _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε0]
        exact hε i)
  obtain ⟨h1, h2, h3⟩ :=
    Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul
    (p := fun i (x : (ι → ZMod (towerSize L N K)) × κ) ↦ x.1 ∈ S i) hw0 hw
    (fun _ y ↦ hw0' y) (fun _ y z ↦ hw' y z) _ _ hinv' (fun i x ↦ f i x.1) (fun x ↦ hpart x.1)
    (fun i x hx ↦ hfS i x.1 hx) hrow hcol hNP hNT hC hE hq'
  refine ⟨h1, h2, ?_⟩
  have h4 := NNReal.coe_le_coe.2 h3
  rw [NNReal.coe_div, NNReal.coe_sub hq'.le, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
  push_cast at h4
  exact h4

end AssemblyFromBounds

section Assembly

open Parametrix PEquiv SimpleGraph

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.90) level-uniform, from local operators** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7,
(3.87)–(3.90), with the local propagators `G'_□` of the localized sequences of p. 408). For
`L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a separation
`ϱ₀` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ` only, such that: on
every torus `(ℤ/L^K N)^ι`, for a multiscale geometry `Ω`, a field `U`, a contour choice `F` and a
family of cubes `i ∈ I` with local geometries `Ω'ᵢ`, Dirichlet domains `Sᵢ` and the gauge average
kernels, each meeting the hypotheses of the level-uniform (3.42) and (3.89)
(`exists_weightedRowNorm_chartInverse_multiscaleOperator_le`,
`exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le`) with this `ϱ₀` and `α₀`, and a
quadratic partition of unity `∑ᵢ fᵢ² = 1` with `fᵢ` supported in `Sᵢ` and the cutoff bounds of
(3.89) in the scales of `Ω'ᵢ`, if the layers of `Ω'ᵢ` and `Ω` agree on the support of `fᵢ` and
at its bond neighbours, every site meets at most `Nₚ` of the supports, every row of
`Δ'_a = Dᴴ D + Qᴴ W Q` (the gauge average kernels of `Ω`) meets at most `Nₜ` of them, and
`Nₜ ε < 1` for the bound `ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m` of the defects, then `Δ'_a` is
invertible, `G' = Δ'_a⁻¹` is the absolutely convergent sum of the walk terms
`h G'_□ h K(h) G'_□ h ⋯` (the walks converge in the weight `(ℓ(x) / ℓ(y))²`), and
`∑_y ℓ(y)⁻² |G'(x, y)| ≤ Nₚ B √m / (1 - Nₜ ε)` for every row `x`: the constants are independent
of the volume, the level `k`, the field and the family of cubes. -/
theorem exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (I : Type*) [Fintype I] (Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K)))
        (S : I → Finset (ι → ZMod (towerSize L N K))) (δ α : I → ℝ)
        (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (ε₁ ε₂ ε₃ : ℝ) (Nₚ Nₜ : ℕ),
      (∀ i, IsMultiscaleGeometry L k (Ω' i)) →
      (∀ i j, 1 ≤ j → j < k → ∀ x ∉ Ω' i j, ∀ y ∈ Ω' i (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, ∀ x ∉ S i, ∀ y ∈ Ω' i 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, IsAveragingKernel o L k (Ω' i) U (gaugeAverageKernel L N K F k (Ω' i) U) (δ i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsCellAverage L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a γ) →
      (∀ i, 0 ≤ α i) → (∀ i, α i + δ i ≤ α₀) →
      (∀ i, ∀ x ∈ Ω' i 1, ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α i / (L : ℝ) ^ layer k (Ω' i) x) ∧
        ∀ z, torusDist x z ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α i / ((L : ℝ) ^ layer k (Ω' i) x) ^ 2) →
      (∀ x, ∑ i, f i x ^ 2 = 1) → (∀ i x, f i x ≠ 0 → x ∈ S i) → (∀ i x, |f i x| ≤ 1) →
      (∀ i x μ, |f i (x + Pi.single μ 1) - f i x| ≤ ε₁ / layerScale L k (Ω' i) x) →
      (∀ i x, |∑ μ, (f i (x + Pi.single μ 1) + f i (x - Pi.single μ 1) - 2 * f i x)| ≤
        ε₂ / layerScale L k (Ω' i) x ^ 2) →
      (∀ i x y, layerCorner L k (Ω' i) x = layerCorner L k (Ω' i) y → |f i x - f i y| ≤ ε₃) →
      (∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
        layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
        layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1)) →
      (∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0) →
      (∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
        f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y = 0) →
      Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 →
      IsUnit (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) ∧
      (weightedRowNorm (fun _ y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) : ℝ) ≤
        Nₚ * (B * Real.sqrt (Fintype.card κ)) /
          (1 - Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) := by
  obtain ⟨B₁, ϱ₁, α₁, hB₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, ϱ₂, α₂, hB₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  refine ⟨max B₁ B₂, max ϱ₁ ϱ₂, min α₁ α₂, le_max_of_le_left hB₁, lt_min hα₁ hα₂,
    fun N K _ k Ω hgeom F o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ hgeom' hsep hS hM hδ hQ hα
      hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ hq ↦ ?_⟩
  have hL0 : 0 < L := by omega
  -- the family is not empty, and the cutoff constants are nonnegative
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have h0 := hpart 0
    simp at h0
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (hf₁ i₀ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (layerScale_pos hL0 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (hf₂ i₀ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (layerScale_pos hL0 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (hf₃ i₀ 0 0 rfl)
  have hcoef : 0 ≤ Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂) (mul_nonneg ha.le hε₃)
  have hBm : 0 ≤ max B₁ B₂ * Real.sqrt (Fintype.card κ) :=
    mul_nonneg (le_max_of_le_left hB₁) (Real.sqrt_nonneg _)
  exact isUnit_and_hasSum_walkProd_multiscaleOperator_of_local hgeom F U a hgeom' S
    (fun i ↦ isUnit_multiscaleOperatorOn (hgeom' i) ha.le hγ (hQ i) (S i)) f hpart hfS hf hlay
    hNₚ hNₜ hBm (mul_nonneg hcoef hBm)
    (fun i ↦ (h₁ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_left _ _)) (hloc i)).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun i ↦ (h₂ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_right _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_right _ _)) (hloc i) (f i) ε₁
      ε₂ ε₃ (hf i) (hf₁ i) (hf₂ i) (hf₃ i)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hcoef)) hq

end Assembly

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_apply_eq_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOperator_apply_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_inter_patchBox_apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOperator_inter_patchBox_apply_eq

/-- info:
'LatticeGauge.Multiscale.exists_hypotheses_multiscaleOperator_inter_patchBox_apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_hypotheses_multiscaleOperator_inter_patchBox_apply_eq

/-- info:
'LatticeGauge.Multiscale.layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero

/-- info:
'LatticeGauge.Multiscale.layer_eq_of_layerCorner_eq_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layer_eq_of_layerCorner_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layer_eq_of_lie_cutoffDiagonal_mul_mul_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_cutoffDiagonal_mul_mul_le_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_cutoffDiagonal_mul_mul_le_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_mul_mul_le_of_layer_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_mul_mul_le_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.layerScale_weights' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_weights

/-- info:
'LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local
