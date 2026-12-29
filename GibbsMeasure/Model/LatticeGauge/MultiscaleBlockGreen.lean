/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleWindow
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# Block norms of the multiscale Green functions and of the Landau projection

On the torus `(ℤ/n)^ι` with a multiscale geometry `Ω`, group the field indices
`{x : (ι → ZMod n) × κ // x.1 ∈ S}` into the cells of their sites, the block of `x` being the
corner `layerCorner L k Ω x.1.1`; the bonds by the cells of their base sites; and the coarse
indices `CornerIndex` by their corners (a block = the colours at one corner). For the `ℓ²` operator
norm (scope `Matrix.Norms.L2Operator`) this file proves the block bounds of rs17 §25.1–25.2.

## Main results

* **(25.1)**, at `G' = (multiscaleOperatorOn S L k Ω U Q a)⁻¹`, `s = multiscaleError < 1`,
  `D = layerDist`, any averaging of the cells with lower bound `γ`:
  `blockNorm_inv_multiscaleOperatorOn_le`
  (`|G'|(y, z) ≤ (1 - s)⁻¹ e^{4 d ε} ℓ(y) ℓ(z) γ⁻¹ e^{-ε D(y, z)}`, second inequality),
  `blockNorm_torusDiff_inv_multiscaleOperatorOn_le`
  (`|D G'|(y, z) ≤ √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} ℓ(z) γ^{-1/2} e^{-ε D(y, z)}`,
  first inequality, `ε ≤ 1`), both from the `L²` localization of `G'` read on fields supported in
  two cells (`Matrix.l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le`); and
  `exists_blockNorm_scaled_inv_cornerGreenSq_le` (third inequality,
  `|J|(c, c') ≤ c_K e^{-λ_K D(c, c')}`, `J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`, `K = Q' G'² Q'*`, from
  Theorem 3.2 of Bałaban CMP 99 in `L²`, `exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le`;
  no factor of the number of colours), for the covariant cell sum and plaquettes small on cells.
* **The blocks of the averaging**: `blockNorm_averageOn_eq_zero_of_ne` (`Q'` reads only the cell
  of its corner), `blockNorm_averageOn_cellKernelMatrix_le` (`|Q'|(c, c) ≤ ℓ(c)^{d/2}` for every
  cell kernel of contractions, e.g. an averaging kernel) and its instance
  `blockNorm_averageOn_layerCellSumMatrix_le` at the covariant cell sum (the orthonormal coarse
  coordinates).
* **The normalisation of (25.4) as printed**: `conjTranspose_orthonormal_averageOn_mul_diagonal`
  (`P₀* W⁻¹ = Q'* ℓ^{-(d+4)/2}`, `P₀ = ℓ^{-d/2} Q'`, `W = ℓ²`) and
  `diagonal_mul_inv_orthonormal_mul_diagonal`
  (`J = W (P₀ G'² P₀*)⁻¹ W = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`).
* **(25.5)**: `blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le`
  (`𝒩_ν(B) ≤ c_g L κ_ν`, from the per-block bound
  `blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le`,
  `|B|(y, c) ≤ c_g L e^{-(ε-θ) D}`),
  `blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le`
  (`𝒩_ν(U) ≤ c_g L κ_ν`), `blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le`
  (`𝒩_ν(Z) ≤ c₀ L κ_ν`) at a fixed geometry with the explicit constants of (25.1), and
  `exists_blockSchurNorm_landau_le` (all four, with `𝒩_ν(J) ≤ c_K κ_ν`, constants fixed before `ν`,
  the separation and the volume), `κ_ν = layerSumConst d L ν`; the bounds of `Z` and `B` hold for
  every averaging of the cells whose diagonal blocks are at most `ℓ(c)^{d/2}`
  (`blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le'`,
  `blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'`,
  `blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'`; the covariant
  statements are their instances); the scale ratio
  `layerScale_mul_exp_neg_layerDist_le` and the counting step
  `blockSchurNorm_expWeight_layerDist_le`.
* **(25.6)**: `multiscaleLandauProjection_eq_one_sub_normalised` (`R = I - Z J Z*`) and
  `scale_torusDiff_mul_one_sub_multiscaleLandauProjection` (`S d₀ (I - R) d₀* S = B J B*`).
* **(25.7)**: `blockSchurNorm_landauProjection_le_of_le` (at one geometry, every averaging: the
  bounds of `B`, `Z`, `J` give `𝒩_ν(S P S) ≤ b₀² j₀`, `𝒩_ν(R) ≤ 1 + z₀² j₀`) and
  `exists_blockSchurNorm_landauProjection_le` (the covariant cell sum, uniformly): a proved block
  bound for the actual nonlocal projection term.

## References

* rs17 `solution-r7.md`, §25.1–25.2, (25.1)–(25.7).
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq κ] in
/-- **The scaled square sum of a field supported in a cell**: if `g` vanishes off the cell of
`y`, then `∑ ‖g x‖² / (γ / ℓ(x)²) = ℓ(y)² / γ ∑ ‖g x‖²`. -/
theorem sum_norm_sq_div_layerScale_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod n)) {γ : ℝ} {y : ι → ZMod n}
    {g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hg : ∀ x, g x ≠ 0 → layerCorner L k Ω x.1.1 = y) :
    ∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) =
      layerScale L k Ω y ^ 2 / γ * ∑ x, ‖g x‖ ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : g x = 0
  · simp [hx]
  · have h : layerScale L k Ω x.1.1 = layerScale L k Ω y := by
      rw [← hg x hx, layerScale, layerScale,
        layer_layerCorner (hgeom.one_le.trans_lt' zero_lt_one) hgeom.nested hgeom.block]
    rw [h, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    ring

/-- **The block norms of `G'` decay** (rs17 (25.1), second inequality): between the cells of the
corners `y` and `z`,
`|G'|(y, z) ≤ (1 - s)⁻¹ e^{4 d ε} ℓ(y) ℓ(z) γ⁻¹ e^{-ε D(y, z)}`, `s = multiscaleError < 1`, for
every averaging of the cells with lower bound `γ`. -/
theorem blockNorm_inv_multiscaleOperatorOn_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {y z : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hz : layerCorner L k Ω z = z) :
    blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ y z ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω y * layerScale L k Ω z / γ) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    pow_pos (by exact_mod_cast hgeom.one_le.trans_lt' zero_lt_one) _
  have hc0 : 0 ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω y * layerScale L k Ω z / γ) *
      Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
    have := hℓ y
    have := hℓ z
    positivity
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le hc0 fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have hf' : ∀ x, f x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ mem_filter.2 ⟨mem_univ _, hf x hx⟩
  have hg' : ∀ x, g x ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF x.1.1 := fun x hx ↦
    mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom hy hz (hg x hx) hF) hε
  refine (norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε hs hf'
    hg').trans (le_of_eq ?_)
  rw [sum_norm_sq_div_layerScale_of_cell hgeom S hg,
    sum_norm_sq_div_layerScale_of_cell hgeom S hf, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_div' _ hγ.le, Real.sqrt_div' _ hγ.le,
    Real.sqrt_sq (hℓ y).le, Real.sqrt_sq (hℓ z).le,
    show -(ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι)) =
      4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  field_simp
  rw [Real.sq_sqrt hγ.le]
  ring

/-- **The block norms of `D G'` decay** (rs17 (25.1), first inequality): with the bonds grouped by
the cells of their base sites, between the cells of the corners `y` and `z`,
`|D G'|(y, z) ≤ √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} ℓ(z) γ^{-1/2} e^{-ε D(y, z)}`,
`m` the number of colours, `D` the covariant difference on all bonds of the torus of the field
extended by `0`, `s = multiscaleError < 1`, `ε ≤ 1`. -/
theorem blockNorm_torusDiff_inv_multiscaleOperatorOn_le (hgeom : IsMultiscaleGeometry L k Ω)
    (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {y z : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hz : layerCorner L k Ω z = z) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        ((torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹)
        y z ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω z / Real.sqrt γ) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    pow_pos (by exact_mod_cast hgeom.one_le.trans_lt' zero_lt_one) _
  have hc0 : 0 ≤ Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω z / Real.sqrt γ) *
      Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
    have := hℓ z
    positivity
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le hc0 fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have hf' : ∀ x, f x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ mem_filter.2 ⟨mem_univ _, hf x hx⟩
  have hg' : ∀ b, g b ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF b.1.1 := fun b hb ↦
    mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom hy hz (hg b hb) hF) hε
  rw [← mulVec_mulVec]
  refine (norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε
    hε1 hs hf' hg').trans (le_of_eq ?_)
  rw [sum_norm_sq_div_layerScale_of_cell hgeom S hf,
    Real.sqrt_mul (show 0 ≤ layerScale L k Ω z ^ 2 / γ by positivity),
    Real.sqrt_div' _ hγ.le, Real.sqrt_sq (hℓ z).le,
    show -(ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι)) =
      4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

/-! ### The blocks of the averaging -/

/-- **The averaging reads only the cell of its corner**: the blocks `(c, z)`, `z ≠ c`, of `Q'`
vanish. -/
theorem blockNorm_averageOn_eq_zero_of_ne
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    {c z : ι → ZMod n} (h : z ≠ c) :
    blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω Q) c z = 0 := by
  rw [blockNorm, show blockIndicator (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (averageOn S L k Ω Q) c z = 0 from ?_, norm_zero]
  ext i x
  rw [blockIndicator_apply, Matrix.zero_apply]
  split_ifs with hix
  · by_contra hne
    exact h (hix.2.symm.trans ((hsupp i.1 x.1 hne).trans hix.1))
  · rfl

/-- **The blocks of a cell kernel of contractions** (the orthonormal coarse coordinates of rs17
§25.1 for every kernel whose operators are contractions, as an averaging kernel's are,
`IsAveragingKernel.norm_le`): `|Q'|(c, z) ≤ ℓ(c)^{d/2}` for `Q' = cellKernelMatrix M` with
`‖M c x‖ ≤ 1`, by Cauchy–Schwarz over the `ℓ(c)^d` sites of the cell; no factor of the number of
colours. -/
theorem blockNorm_averageOn_cellKernelMatrix_le (hgeom : IsMultiscaleGeometry L k Ω)
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hM : ∀ c x, ‖M c x‖ ≤ 1) (S : Finset (ι → ZMod n)) (c z : ι → ZMod n) :
    blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω (cellKernelMatrix L k Ω M)) c z ≤
      Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) := by
  have hL0 : 0 < L := hgeom.one_le
  rw [blockNorm]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [Real.sq_sqrt (pow_nonneg (layerScale_pos hL0 c).le _)]
  set Q := cellKernelMatrix L k Ω M
  set v' : (ι → ZMod n) × κ → ℂ := fun y ↦
    if h : y.1 ∈ S then (if layerCorner L k Ω y.1 = z then v ⟨y, h⟩ else 0) else 0 with hv'
  set F : (ι → ZMod n) × κ → ℝ := fun b ↦ if b.1 = c then ‖(Q *ᵥ v') b‖ ^ 2 else 0 with hF
  set C := univ.filter fun x ↦ layerCorner L k Ω x = c
  set X := blockIndicator (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
    (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
    (averageOn S L k Ω Q) c z with hX
  have hrow (i : CornerIndex L k Ω S κ) : ‖(X *ᵥ v) i‖ ^ 2 = F i.1 := by
    by_cases hi : i.1.1 = c
    · have he : (X *ᵥ v) i = (Q *ᵥ v') i.1 := by
        simp only [hX, mulVec, dotProduct, blockIndicator_apply, averageOn, submatrix_apply, hi,
          true_and]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ S)
          (fun y ↦ Q i.1 y * v' y)]
        have h0 : ∑ y : {y : (ι → ZMod n) × κ // ¬ y.1 ∈ S}, Q i.1 y.1 * v' y.1 = 0 :=
          sum_eq_zero fun y _ ↦ by simp [hv', y.2]
        rw [h0, add_zero]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [hv', x.2, dite_true]
        split_ifs <;> simp
      simp only [he, hF, hi, ↓reduceIte]
    · have he : (X *ᵥ v) i = 0 := by
        simp [hX, mulVec, dotProduct, blockIndicator_apply, hi]
      simp [he, hF, hi]
  have hcard : (#C : ℝ) ≤ layerScale L k Ω c ^ Fintype.card ι := by
    by_cases hc : layerCorner L k Ω c = c
    · exact (card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc).le
    · rw [show C = ∅ from filter_eq_empty_iff.2 fun x _ hx ↦ hc (by
        rw [← hx, layerCorner_layerCorner hL0 hgeom.nested hgeom.block])]
      simp only [card_empty, Nat.cast_zero]
      exact pow_nonneg (layerScale_pos hL0 c).le _
  have hv'S : ∑ x, ‖euclideanField v' x‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
    simp only [euclideanField, EuclideanSpace.norm_sq_eq]
    have h0 : ∑ y : {y : (ι → ZMod n) × κ // ¬ y.1 ∈ S}, ‖v' y.1‖ ^ 2 = 0 :=
      sum_eq_zero fun y _ ↦ by simp [hv', y.2]
    rw [← Fintype.sum_prod_type' (fun x j ↦ ‖v' (x, j)‖ ^ 2),
      ← Fintype.sum_subtype_add_sum_subtype (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ S), h0, add_zero]
    refine sum_le_sum fun x _ ↦ ?_
    simp only [hv', x.2, dite_true]
    split_ifs <;> simp
  calc ∑ i, ‖(X *ᵥ v) i‖ ^ 2
      = ∑ i : CornerIndex L k Ω S κ, F i.1 := sum_congr rfl fun i _ ↦ hrow i
    _ ≤ ∑ b, F b := by
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S) F]
        exact le_add_of_nonneg_right (sum_nonneg fun b _ ↦ by
          simp only [hF]; split_ifs <;> positivity)
    _ = ∑ j, ‖(Q *ᵥ v') (c, j)‖ ^ 2 := by
        rw [Fintype.sum_prod_type, sum_eq_single c (fun x _ hx ↦ sum_eq_zero fun j _ ↦ by
          simp only [hF, hx, ↓reduceIte]) fun h ↦ absurd (mem_univ c) h]
        simp only [hF, ↓reduceIte]
    _ = ‖∑ x ∈ C, M c x (euclideanField v' x)‖ ^ 2 := by
        rw [← sqrt_sum_norm_cellKernelMatrix_mulVec_sq v' c,
          Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)]
    _ ≤ (∑ x ∈ C, ‖euclideanField v' x‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ((M c x).le_opNorm _).trans ?_)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM c x) (norm_nonneg _)
    _ ≤ #C * ∑ x ∈ C, ‖euclideanField v' x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ layerScale L k Ω c ^ Fintype.card ι * ∑ x, ‖v x‖ ^ 2 := by
        gcongr
        · exact pow_nonneg (layerScale_pos hL0 c).le _
        · exact (sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ ↦ by positivity).trans
            hv'S

/-- **The blocks of the covariant cell sum** (the orthonormal coarse coordinates of rs17 §25.1):
`|Q'|(c, z) ≤ ℓ(c)^{d/2}`, by Cauchy–Schwarz over the `ℓ(c)^d` sites of the cell, the transports
being unitary; no factor of the number of colours. The instance of
`blockNorm_averageOn_cellKernelMatrix_le` at the transports (`cellKernelMatrix_layerTransport`). -/
theorem blockNorm_averageOn_layerCellSumMatrix_le (hgeom : IsMultiscaleGeometry L k Ω)
    (o : List ι) (S : Finset (ι → ZMod n)) (c z : ι → ZMod n) :
    blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω (layerCellSumMatrix o L k Ω U)) c z ≤
      Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) := by
  rw [← cellKernelMatrix_layerTransport]
  exact blockNorm_averageOn_cellKernelMatrix_le hgeom (fun _ x ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [Unitary.norm_map, one_mul])
    S c z

/-! ### Counting and scale ratios at the rate `ν` -/

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Scales at layer distance `D`** (§3 of rs17): under the separation `ϱ > 1`,
`ℓ(y) e^{-r D(x, y)} ≤ L ℓ(x) e^{-(r - θ) D(x, y)}`, `θ = log L / (ϱ - 1)`. -/
theorem layerScale_mul_exp_neg_layerDist_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (r : ℝ) (x y : ι → ZMod n) :
    layerScale L k Ω y * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω x y)) ≤
      L * layerScale L k Ω x *
        Real.exp (-((r - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y)) := by
  calc layerScale L k Ω y * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω x y))
      ≤ L * layerScale L k Ω x *
          Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω x y)) :=
        mul_le_mul_of_nonneg_right (layerScale_le_mul_exp_layerDist hgeom.one_le hϱ
          hgeom.nested hsep x y) (Real.exp_pos _).le
    _ = L * layerScale L k Ω x *
          Real.exp (-((r - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y)) := by
        rw [mul_assoc ((L : ℝ) * layerScale L k Ω x), ← Real.exp_add]
        congr 2
        ring

omit [Fintype κ] [DecidableEq κ] in
/-- **The counting constant at the rate `ν`** (rs17 (25.2), `κ_ν`): for `r ≥ ν` and the counting
condition `2 d log L ≤ (ν / 2) (ϱ - 1)`, `∑_{corners y} e^{-r D(x, y)} ≤ layerSumConst d L ν`. -/
theorem sum_exp_neg_layerDist_corner_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν r : ℝ} (hν : 0 < ν) (hνr : ν ≤ r)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (x : ι → ZMod n) :
    ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y),
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω x y)) ≤
      layerSumConst (Fintype.card ι) L ν :=
  (sum_le_sum fun y _ ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hνr
    (layerDist_nonneg (Nat.cast_nonneg L) x y)))).trans
    (sum_exp_neg_layerDist_layerCorner_le hgeom.one_le hgeom.pow_dvd hϱ hgeom.nested
      hgeom.block hsep hν hcond x)

omit [Fintype κ] [DecidableEq κ] in
/-- **Decay between corners bounds the block Schur norm at the rate `ν`** (rs17 (25.5), counting
step): if the block maps take corner values and `|A|(y, y') ≤ c e^{-r D(y, y')}` between corners,
`r ≥ 2 ν`, then `𝒩_ν(A) ≤ c κ_ν`, `κ_ν = layerSumConst d L ν`. -/
theorem blockSchurNorm_expWeight_layerDist_le {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] {p : m' → ι → ZMod n} {q : n' → ι → ZMod n} {A : Matrix m' n' ℂ}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν r c : ℝ} (hν : 0 < ν) (hr : 2 * ν ≤ r)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (hc : 0 ≤ c)
    (hp : ∀ i, layerCorner L k Ω (p i) = p i) (hq : ∀ j, layerCorner L k Ω (q j) = q j)
    (hA : ∀ y y', layerCorner L k Ω y = y → layerCorner L k Ω y' = y' →
      blockNorm p q A y y' ≤ c * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω y y'))) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω)) p q A : ℝ) ≤
      c * layerSumConst (Fintype.card ι) L ν := by
  have hsum := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hν (show ν ≤ r - ν by linarith)
    hcond
  refine l2_blockSchurNorm_expWeight_le_of_le hc
    ((sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hsum 0))
    (T := univ.filter fun y ↦ layerCorner L k Ω y = y) (fun i ↦ mem_filter.2 ⟨mem_univ _, hp i⟩)
    (fun j ↦ mem_filter.2 ⟨mem_univ _, hq j⟩)
    (fun y hy y' hy' ↦ hA y y' (mem_filter.1 hy).2 (mem_filter.1 hy').2) (fun y _ ↦ hsum y)
    fun y' _ ↦ (sum_congr rfl fun y _ ↦ by
      rw [layerDist_comm (Nat.cast_nonneg L) y y']).trans_le (hsum y')

/-! ### The normalised operators of rs17 (25.4) -/

omit [DecidableEq ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- `ℓ^{(d+4)/2} = ℓ² ℓ^{d/2}`: the weight `W_c m_c^{d/2}` of the orthonormal coarse coordinates. -/
theorem sqrt_layerScale_pow_add_four (x : ι → ZMod n) :
    Real.sqrt (layerScale L k Ω x ^ (Fintype.card ι + 4)) =
      layerScale L k Ω x ^ 2 * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) := by
  have h0 : 0 ≤ layerScale L k Ω x := pow_nonneg (Nat.cast_nonneg L) _
  rw [pow_add, Real.sqrt_mul (pow_nonneg h0 _), show layerScale L k Ω x ^ 4 =
    (layerScale L k Ω x ^ 2) ^ 2 by ring, Real.sqrt_sq (pow_nonneg h0 _), mul_comm]

/-- **`𝒩_ν(Z)` for every averaging of the cells with blocks `|Q'|(c, c) ≤ ℓ(c)^{d/2}`**
(rs17 (25.5), `z₀ = c₀ L κ_ν`): `Z = G_s P₀* W⁻¹ = G' Q'* diag(ℓ^{-(d+4)/2})`,
`c₀ = (1 - s)⁻¹ e^{4 d ε} γ⁻¹` the constant of the second inequality of (25.1), for
`4 ν ≤ ε`, `θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`; the averaging `Q'` is any
averaging of the cells with lower bound `γ` whose diagonal blocks are at most `ℓ(c)^{d/2}` (the
covariant cell sum, `blockNorm_averageOn_layerCellSumMatrix_le`; every cell kernel of
contractions, `blockNorm_averageOn_cellKernelMatrix_le`). -/
theorem blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le'
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    (hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω Q) c c ≤ Real.sqrt (layerScale L k Ω c ^ Fintype.card ι))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / γ * L * layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c₀ := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) / γ with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  set P := averageOn S L k Ω Q
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set ps := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1
  set pc := fun i : CornerIndex L k Ω S κ ↦ i.1.1
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun x ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1.1) (fun i ↦ i.2.1)
    fun y c hy hc ↦ ?_
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  have hsd : 0 < Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) :=
    Real.sqrt_pos.2 (pow_pos (hℓ c) _)
  have hPc : blockNorm ps pc Pᴴ c c ≤ Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) := by
    rw [l2_blockNorm_conjTranspose]
    exact hP c
  have hGP : blockNorm ps pc (G * Pᴴ) y c ≤
      blockNorm ps ps G y c * Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) := by
    refine (l2_blockNorm_mul_le ps ps pc G Pᴴ y c).trans ?_
    rw [sum_eq_single c (fun z _ hz ↦ by
      rw [l2_blockNorm_conjTranspose, blockNorm_averageOn_eq_zero_of_ne
        (fun _ _ h ↦ hQ.supp _ _ h) S hz, mul_zero])
      fun h ↦ absurd (mem_univ c) h]
    exact mul_le_mul_of_nonneg_left hPc (norm_nonneg _)
  calc blockNorm ps pc (G * Pᴴ * diagonal fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c
      ≤ (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          blockNorm ps pc (G * Pᴴ) y c := by
        refine l2_blockNorm_mul_diagonal_le _ (inv_nonneg.2 (Real.sqrt_nonneg _)) fun i hi ↦ ?_
        rw [show i.1.1 = c from hi, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) *
            (layerScale L k Ω y * layerScale L k Ω c / γ) *
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y c)) *
            Real.sqrt (layerScale L k Ω c ^ Fintype.card ι)) := by
        gcongr
        exact hGP.trans (mul_le_mul_of_nonneg_right
          (blockNorm_inv_multiscaleOperatorOn_le hgeom ha hγ hQ S hε hs hy hc) hsd.le)
    _ = c₀ / layerScale L k Ω c *
          (layerScale L k Ω y * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω c y))) := by
        rw [sqrt_layerScale_pow_add_four, layerDist_comm (Nat.cast_nonneg L) y c, hc₀def]
        have := hℓ c
        field_simp
    _ ≤ c₀ / layerScale L k Ω c * (L * layerScale L k Ω c *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω c y))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε c y)
          (div_nonneg hc₀ (hℓ c).le)
    _ = c₀ * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
        rw [layerDist_comm (Nat.cast_nonneg L) c y]
        have := hℓ c
        field_simp

/-- **`𝒩_ν(Z)`** (rs17 (25.5), `z₀ = c₀ L κ_ν`): `Z = G_s P₀* W⁻¹ = G' Q'* diag(ℓ^{-(d+4)/2})`,
`c₀ = (1 - s)⁻¹ e^{4 d ε} γ⁻¹` the constant of the second inequality of (25.1), for
`4 ν ≤ ε`, `θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`; the instance of
`blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le'` at the covariant cell sum. -/
theorem blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le (hgeom : IsMultiscaleGeometry L k Ω)
    (o : List ι) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ) (S : Finset (ι → ZMod n))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        ((multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
          (averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / γ * L * layerSumConst (Fintype.card ι) L ν :=
  blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le' hgeom ha hγ hQ S
    (fun c ↦ blockNorm_averageOn_layerCellSumMatrix_le hgeom o S c c) hε hs hϱ hsep hν hνε hθ hcond

/-- **The blocks of `B` for every averaging of the cells with blocks `|Q'|(c, c) ≤ ℓ(c)^{d/2}`**
(rs17 (25.5), the per-block bound behind `b₀ = c_g L κ_ν`):
`B = S D G' Q'* diag(ℓ^{-(d+4)/2})` between the cells of the corners `y` and `c` has block norm at
most `c_g L e^{-(ε - θ) D(y, c)}`, `θ = log L / (ϱ - 1)`, `c_g` the constant of the first
inequality of (25.1), from `|B|(y, c) ≤ c_g (ℓ(y) / ℓ(c)) e^{-ε D(y, c)}` and the scale ratio. -/
theorem blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    (hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω Q) c c ≤ Real.sqrt (layerScale L k Ω c ^ Fintype.card ι))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {y c : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hc : layerCorner L k Ω c = c) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U (Q) a)⁻¹ *
          (averageOn S L k Ω (Q))ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c_g := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ with hcg
  have hcg0 : 0 ≤ c_g := by positivity
  set P := averageOn S L k Ω (Q)
  set G := (multiscaleOperatorOn S L k Ω U (Q) a)⁻¹
  set D₀ := (torusDiffMatrix U).submatrix id
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
  set pb := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1
  set ps := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1
  set pc := fun i : CornerIndex L k Ω S κ ↦ i.1.1
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  have hsd : 0 < Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) :=
    Real.sqrt_pos.2 (pow_pos (hℓ c) _)
  have hSD : blockNorm pb ps (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)) * D₀ * G) y c ≤
      layerScale L k Ω y * blockNorm pb ps (D₀ * G) y c := by
    rw [Matrix.mul_assoc]
    refine l2_blockNorm_diagonal_mul_le _ (hℓ y).le fun b hb ↦ ?_
    rw [Complex.norm_of_nonneg (hℓ _).le]
    have hb' : layerCorner L k Ω b.1.1 = y := hb
    rw [← hb', layerScale, layerScale,
      layer_layerCorner hL0 hgeom.nested hgeom.block]
  have hGP : blockNorm pb pc (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)) * D₀ * G * Pᴴ) y c ≤
      layerScale L k Ω y * blockNorm pb ps (D₀ * G) y c *
        Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) := by
    refine (l2_blockNorm_mul_le pb ps pc _ Pᴴ y c).trans ?_
    rw [sum_eq_single c (fun z _ hz ↦ by
      rw [l2_blockNorm_conjTranspose, blockNorm_averageOn_eq_zero_of_ne
        (fun _ _ h ↦ hQ.supp _ _ h) S hz, mul_zero])
      fun h ↦ absurd (mem_univ c) h]
    refine mul_le_mul hSD ?_ (norm_nonneg _) (mul_nonneg (hℓ y).le (norm_nonneg _))
    rw [l2_blockNorm_conjTranspose]
    exact hP c
  calc blockNorm pb pc (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) * D₀ * G * Pᴴ * diagonal fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c
      ≤ (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          blockNorm pb pc (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * D₀ * G * Pᴴ) y c := by
        refine l2_blockNorm_mul_diagonal_le _ (inv_nonneg.2 (Real.sqrt_nonneg _)) fun i hi ↦ ?_
        rw [show i.1.1 = c from hi, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          (layerScale L k Ω y *
            (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
              (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
              Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω c / Real.sqrt γ) *
              Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y c))) *
            Real.sqrt (layerScale L k Ω c ^ Fintype.card ι)) := by
        gcongr
        refine hGP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hℓ y).le)
          hsd.le)
        exact blockNorm_torusDiff_inv_multiscaleOperatorOn_le hgeom ha hγ hQ S hε hε1 hs hy hc
    _ = c_g / layerScale L k Ω c *
          (layerScale L k Ω y * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω c y))) := by
        rw [sqrt_layerScale_pow_add_four, layerDist_comm (Nat.cast_nonneg L) y c, hcg]
        have := hℓ c
        field_simp
    _ ≤ c_g / layerScale L k Ω c * (L * layerScale L k Ω c *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω c y))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε c y)
          (div_nonneg hcg0 (hℓ c).le)
    _ = c_g * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
        rw [layerDist_comm (Nat.cast_nonneg L) c y]
        have := hℓ c
        field_simp

/-- **The blocks of `B`** (rs17 (25.5), the per-block bound behind `b₀ = c_g L κ_ν`):
`B = S D G' Q'* diag(ℓ^{-(d+4)/2})` between the cells of the corners `y` and `c` has block norm at
most `c_g L e^{-(ε - θ) D(y, c)}`, `θ = log L / (ϱ - 1)`, `c_g` the constant of the first
inequality of (25.1), from `|B|(y, c) ≤ c_g (ℓ(y) / ℓ(c)) e^{-ε D(y, c)}` and the scale ratio. The
instance of `blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'` at the
covariant cell sum. -/
theorem blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ) (S : Finset (ι → ZMod n))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {y c : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hc : layerCorner L k Ω c = c) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
          (averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y c)) :=
  blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le' hgeom ha hγ hQ S
    (fun c ↦ blockNorm_averageOn_layerCellSumMatrix_le hgeom o S c c) hε hε1 hs hϱ hsep hy hc

/-- **`𝒩_ν(B)` for every averaging of the cells with blocks `|Q'|(c, c) ≤ ℓ(c)^{d/2}`**
(rs17 (25.5), `b₀ = c_g L κ_ν`): `B = S X = S d₀ G_s P₀* W⁻¹ =
S D G' Q'* diag(ℓ^{-(d+4)/2})`, `S` the scale of the base site of a bond,
`c_g = √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} γ^{-1/2}` the constant of the first inequality
of (25.1), for `ε ≤ 1`, `4 ν ≤ ε`, `θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`. -/
theorem blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    (hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (averageOn S L k Ω Q) c c ≤ Real.sqrt (layerScale L k Ω c ^ Fintype.card ι))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U (Q) a)⁻¹ *
          (averageOn S L k Ω (Q))ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun b ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block b.1.1) (fun i ↦ i.2.1)
    fun y c hy hc ↦ blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'
      hgeom ha hγ hQ S hP hε hε1 hs hϱ hsep hy hc

/-- **`𝒩_ν(B)`** (rs17 (25.5), `b₀ = c_g L κ_ν`): `B = S X = S d₀ G_s P₀* W⁻¹ =
S D G' Q'* diag(ℓ^{-(d+4)/2})`, `S` the scale of the base site of a bond,
`c_g = √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} γ^{-1/2}` the constant of the first inequality
of (25.1), for `ε ≤ 1`, `4 ν ≤ ε`, `θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`. The
instance of `blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'` at
the covariant cell sum. -/
theorem blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ) (S : Finset (ι → ZMod n))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
          (averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        layerSumConst (Fintype.card ι) L ν :=
  blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le' hgeom ha hγ hQ
    S (fun c ↦ blockNorm_averageOn_layerCellSumMatrix_le hgeom o S c c) hε hε1 hs hϱ hsep hν hνε hθ
    hcond

/-- **`𝒩_ν(U)`** (rs17 (25.5), `u₀ = c_g L κ_ν`): `U = S⁻¹ d₀ G_s = S⁻¹ D G'`, `S` the scale of
the base site of a bond, with the input weight checked by the ratio `ℓ(z) ≤ L ℓ(y) e^{θ D}`. -/
theorem blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹) : ℝ) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c_g := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ with hcg
  have hcg0 : 0 ≤ c_g := by positivity
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun b ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block b.1.1)
    (fun x ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1.1) fun y z hy hz ↦ ?_
  calc blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹) y z
      ≤ (layerScale L k Ω y)⁻¹ *
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
            ((torusDiffMatrix U).submatrix id Subtype.val *
              (multiscaleOperatorOn S L k Ω U Q a)⁻¹) y z := by
        rw [Matrix.mul_assoc]
        refine l2_blockNorm_diagonal_mul_le _ (inv_nonneg.2 (hℓ y).le) fun b hb ↦ ?_
        rw [norm_inv, Complex.norm_of_nonneg (hℓ _).le]
        have hb' : layerCorner L k Ω b.1.1 = y := hb
        rw [← hb', layerScale, layerScale,
          layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ (layerScale L k Ω y)⁻¹ *
          (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
            (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω z / Real.sqrt γ) *
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left
          (blockNorm_torusDiff_inv_multiscaleOperatorOn_le hgeom ha hγ hQ S hε hε1 hs hy hz)
          (inv_nonneg.2 (hℓ y).le)
    _ = c_g / layerScale L k Ω y *
          (layerScale L k Ω z * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) := by
        rw [hcg]
        have := hℓ y
        field_simp
    _ ≤ c_g / layerScale L k Ω y * (L * layerScale L k Ω y *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε y z)
          (div_nonneg hcg0 (hℓ y).le)
    _ = c_g * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
        have := hℓ y
        field_simp

/-! ### The projection identity in the normalised coordinates (rs17 (25.6)) -/

/-- **The orthonormal coarse coordinates as printed** (rs17 §25.1, (25.4)): with
`P₀ = ℓ^{-d/2} Q'` and `W = ℓ²`, `P₀* W⁻¹ = Q'* ℓ^{-(d+4)/2}`. -/
theorem conjTranspose_orthonormal_averageOn_mul_diagonal (S : Finset (ι → ZMod n)) :
    (diagonal (fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ Fintype.card ι) : ℂ)⁻¹) * averageOn S L k Ω Q)ᴴ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦ ((layerScale L k Ω i.1.1 : ℂ) ^ 2)⁻¹) =
      (averageOn S L k Ω Q)ᴴ * diagonal fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ := by
  rw [conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext i
  rw [sqrt_layerScale_pow_add_four, Pi.star_apply, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, mul_inv, mul_comm]

/-- **`J` as printed** (rs17 (25.1), §25.1): `J = W K_s⁻¹ W` with `K_s = P₀ G'² P₀*`,
`P₀ = ℓ^{-d/2} Q'` and `W = ℓ²` is `ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`, `K = Q' G'² Q'*`. -/
theorem diagonal_mul_inv_orthonormal_mul_diagonal (hL : 0 < L) (S : Finset (ι → ZMod n)) :
    diagonal (fun i : CornerIndex L k Ω S κ ↦ (layerScale L k Ω i.1.1 : ℂ) ^ 2) *
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ Fintype.card ι) : ℂ)⁻¹) *
          averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ Fintype.card ι) : ℂ)⁻¹) *
            averageOn S L k Ω Q)ᴴ)⁻¹ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦ (layerScale L k Ω i.1.1 : ℂ) ^ 2) =
      diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
        (cornerGreenSq S L k Ω U Q a)⁻¹ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) := by
  set s : CornerIndex L k Ω S κ → ℂ :=
    fun i ↦ (Real.sqrt (layerScale L k Ω i.1.1 ^ Fintype.card ι) : ℂ) with hs
  have hs0 (i : CornerIndex L k Ω S κ) : s i ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos (layerScale_pos hL _) _)).ne'
  have hinv : (diagonal fun i ↦ (s i)⁻¹)⁻¹ = diagonal s := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hs0 i))
  have hstar : (diagonal fun i ↦ (s i)⁻¹)ᴴ = diagonal fun i ↦ (s i)⁻¹ := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by simp [hs])
  have hK : diagonal (fun i ↦ (s i)⁻¹) * averageOn S L k Ω Q *
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      (diagonal (fun i ↦ (s i)⁻¹) * averageOn S L k Ω Q)ᴴ =
      diagonal (fun i ↦ (s i)⁻¹) * cornerGreenSq S L k Ω U Q a *
        diagonal (fun i ↦ (s i)⁻¹) := by
    rw [conjTranspose_mul, hstar, cornerGreenSq]
    simp only [Matrix.mul_assoc]
  rw [hK, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv]
  have hW : diagonal (fun i : CornerIndex L k Ω S κ ↦ (layerScale L k Ω i.1.1 : ℂ) ^ 2) *
      diagonal s = diagonal fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ by
      rw [hs, sqrt_layerScale_pow_add_four, Complex.ofReal_mul, Complex.ofReal_pow])
  have hcomm : diagonal s * diagonal (fun i : CornerIndex L k Ω S κ ↦
      (layerScale L k Ω i.1.1 : ℂ) ^ 2) = diagonal (fun i : CornerIndex L k Ω S κ ↦
      (layerScale L k Ω i.1.1 : ℂ) ^ 2) * diagonal s := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ mul_comm _ _)
  rw [← hW]
  simp only [Matrix.mul_assoc, hcomm]

/-- **The Landau projection in the normalised coordinates** (rs17 (25.6), first identity):
`R = I - Z J Z*`, `Z = G_s P₀* W⁻¹ = G' Q'* ℓ^{-(d+4)/2}`, `J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`. -/
theorem multiscaleLandauProjection_eq_one_sub_normalised (hL : 0 < L) (S : Finset (ι → ZMod n)) :
    multiscaleLandauProjection S L k Ω U Q a = 1 -
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) *
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq S L k Ω U Q a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) *
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹))ᴴ := by
  have h := mul_diagonal_inv_mul_conjTranspose_eq
    ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)
    (cornerGreenSq S L k Ω U Q a)⁻¹ (d := fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))
    (fun i ↦ Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos (layerScale_pos hL i.1.1) _)).ne')
    fun i ↦ Complex.conj_ofReal _
  rw [h, ← one_sub_multiscaleLandauProjection, sub_sub_cancel]

/-- **The nonlocal term in the normalised coordinates** (rs17 (25.6), second identity):
`S d₀ (I - R) d₀* S = B J B*`, `B = S d₀ G_s P₀* W⁻¹ = S D G' Q'* ℓ^{-(d+4)/2}`, `S` the scale of
the base site of a bond. -/
theorem scale_torusDiff_mul_one_sub_multiscaleLandauProjection (hL : 0 < L)
    (S : Finset (ι → ZMod n)) :
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix U).submatrix id Subtype.val *
        (1 - multiscaleLandauProjection S L k Ω U Q a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          (averageOn S L k Ω Q)ᴴ * diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
          Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ) *
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq S L k Ω U Q a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) *
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          (averageOn S L k Ω Q)ᴴ * diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
          Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)ᴴ := by
  have hS : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)))ᴴ =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun b ↦ by simp)
  have h := mul_diagonal_inv_mul_conjTranspose_eq
    (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      (averageOn S L k Ω Q)ᴴ)
    (cornerGreenSq S L k Ω U Q a)⁻¹ (d := fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))
    (fun i ↦ Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos (layerScale_pos hL i.1.1) _)).ne')
    fun i ↦ Complex.conj_ofReal _
  rw [h, ← mul_one_sub_multiscaleLandauProjection_mul_conjTranspose, conjTranspose_mul, hS]
  simp only [Matrix.mul_assoc]

/-- **The nonlocal projection term from the block bounds of rs17 (25.5)** (rs17 (25.7) at one
geometry, for every averaging `Q'`): if `𝒩_ν(B) ≤ b₀`, `𝒩_ν(Z) ≤ z₀` and `𝒩_ν(J) ≤ j₀` for the
normalised operators of (25.4) (`B = S D G' Q'* ℓ^{-(d+4)/2}`, `Z = G' Q'* ℓ^{-(d+4)/2}`,
`J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`), then `𝒩_ν(S P S) ≤ b₀² j₀` for `P = d₀ (I - R) d₀*` and
`𝒩_ν(R) ≤ 1 + z₀² j₀`, `R` the Landau projection of `Q'` and `S` the scale of the base site of a
bond, from the identities (25.6) (`scale_torusDiff_mul_one_sub_multiscaleLandauProjection`,
`multiscaleLandauProjection_eq_one_sub_normalised`) and the triangle inequality of the layer
distance; no locality of `R` is assumed. -/
theorem blockSchurNorm_landauProjection_le_of_le (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod n)) {ν b₀ z₀ j₀ : ℝ} (hν : 0 ≤ ν)
    (hB : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤ b₀)
    (hZ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
          diagonal fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤ z₀)
    (hJ : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq S L k Ω U Q a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤ j₀) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (1 - multiscaleLandauProjection S L k Ω U Q a) *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      b₀ ^ 2 * j₀ ∧
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (multiscaleLandauProjection S L k Ω U Q a) : ℝ) ≤ 1 + z₀ ^ 2 * j₀ := by
  have hL0 : 0 < L := hgeom.one_le
  set D := layerDist 𝕋 (L : ℝ) k Ω with hD
  have hw : ∀ i j k, expWeight ν D i k ≤ expWeight ν D i j * expWeight ν D j k :=
    expWeight_le_mul hν fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z
  have hsymm : ∀ y y', expWeight ν D y y' = expWeight ν D y' y := fun y y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD, layerDist_comm (Nat.cast_nonneg L) y y'])
  have hdiag : ∀ y, expWeight ν D y y ≤ 1 := fun y ↦ le_of_eq (NNReal.coe_inj.1 (by
    rw [coe_expWeight, hD, layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero,
      NNReal.coe_one]))
  constructor
  · rw [scale_torusDiff_mul_one_sub_multiscaleLandauProjection hL0 S]
    refine le_trans (NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_mul_conjTranspose_le
      (q := fun i : CornerIndex L k Ω S κ ↦ i.1.1) hw hsymm _ _ _)) ?_
    push_cast
    exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hB 2) hJ (NNReal.coe_nonneg _)
      (sq_nonneg _)
  · rw [multiscaleLandauProjection_eq_one_sub_normalised hL0 S]
    refine le_trans (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)) ?_
    push_cast
    refine add_le_add (l2_blockSchurNorm_one_le hdiag _) (le_trans (NNReal.coe_le_coe.2
      (l2_blockSchurNorm_mul_mul_conjTranspose_le
        (q := fun i : CornerIndex L k Ω S κ ↦ i.1.1) hw hsymm _ _ _)) ?_)
    push_cast
    exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hZ 2) hJ (NNReal.coe_nonneg _)
      (sq_nonneg _)

/-! ### The coarse inverse in blocks and the bounds of rs17 (25.5), (25.7) -/

section CornerInverse

variable [LinearOrder ι]

variable (ι κ) in
/-- **The block norms of `J = W K_s⁻¹ W` decay** (rs17 (25.1), third inequality; Theorem 3.2 of
T. Bałaban, CMP 99 (1985), 389, in block `ℓ²` norms). Let `L ≥ 1`, `a > 0` and
`2 d³ ε₀² < min (2/d) a`. There are `c_K ≥ 0`, a rate `λ_K > 0` and a separation `ϱ > 1` such
that for every volume, domains separated by `ϱ`, union of cells `S` and field whose plaquettes on
every cell of corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`, with the coarse indices grouped by their
corners (a block = the colours at one corner), `|J|(c, c') ≤ c_K e^{-λ_K D(c, c')}` for
`J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`, `K = Q' G'² Q'*` (`J = W (P₀ G'² P₀*)⁻¹ W` as printed:
`diagonal_mul_inv_orthonormal_mul_diagonal`). The bound is read from the localized `L²` estimate
`exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le` on fields supported on the two corners:
no factor of the number of colours. -/
theorem exists_blockNorm_scaled_inv_cornerGreenSq_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ cK lamK ϱ : ℝ, 0 ≤ cK ∧ 0 < lamK ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ c c' : ι → ZMod n,
        blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
          cK * Real.exp (-(lamK * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c c')) := by
  obtain ⟨ε, ϱ, ε', η, ε'', η'', hε'', hw, hc₂, h⟩ :=
    exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le (κ := κ) hL ha hε₀ hsmall
  set Y := cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η with hYdef
  set C := (1 - cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ε'' η'')⁻¹ with hCdef
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith [hw.sqInvError_lt])
  refine ⟨C * Y, ε'', ϱ, mul_nonneg hC hc₂.le, hε'', hw.one_lt,
    fun n _ k Ω U o hgeom ho ho' hU hsep S hS c c' ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  set w : (ι → ZMod n) → ℝ := fun y ↦ Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4))
    with hwdef
  have hw0 (y : ι → ZMod n) : 0 < w y := Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 y) _)
  set K := (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹
  set pc := fun i : CornerIndex L k Ω S κ ↦ i.1.1
  set D := layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ)
    k Ω c c' with hDdef
  have hsum (u : CornerIndex L k Ω S κ → ℂ) (y : ι → ZMod n) (hu : ∀ i, u i ≠ 0 → i.1.1 = y) :
      ∑ i, ‖u i‖ ^ 2 / (Y⁻¹ * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2) =
        (Real.sqrt Y / w y) ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : u i = 0
    · simp [hi]
    · have h' : i.1.1 = y := hu i hi
      have hpos : 0 < Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) := hw0 y
      rw [h', hwdef, div_pow, Real.sq_sqrt hc₂.le]
      have := hc₂
      field_simp
  have hK : blockNorm pc pc K c c' ≤ C * Y * Real.exp (-(ε'' * D)) / (w c * w c') := by
    have hc0 : 0 ≤ C * Y * Real.exp (-(ε'' * D)) / (w c * w c') := by
      have := hw0 c
      have := hw0 c'
      have := hc₂
      positivity
    refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le hc0 fun g f hg hf ↦ ?_
    have hF : ({c'} : Finset (ι → ZMod n)).Nonempty := singleton_nonempty _
    refine (h n k Ω U o hgeom ho ho' hU hsep S hS {c'} hF f g (ε'' * D)
      (fun i hi ↦ mem_singleton.2 (hf i hi)) fun i hi ↦ ?_).trans (le_of_eq ?_)
    · have h' : i.1.1 = c := hg i hi
      rw [h', infLayerDist, inf'_singleton, hDdef, layerDist_comm (Nat.cast_nonneg L) c c']
    · have hY0 := hc₂
      have hwc := hw0 c
      have hwc' := hw0 c'
      rw [hsum g c hg, hsum f c' hf, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      calc C * Real.exp (-(ε'' * D)) * (Real.sqrt Y / w c * √(∑ a, ‖g a‖ ^ 2) *
            (Real.sqrt Y / w c' * √(∑ b, ‖f b‖ ^ 2)))
          = C * (Real.sqrt Y * Real.sqrt Y) * Real.exp (-(ε'' * D)) / (w c * w c') *
              (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by
            field_simp
        _ = C * Y * Real.exp (-(ε'' * D)) / (w c * w c') *
              (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by
            rw [Real.mul_self_sqrt hc₂.le]
  calc blockNorm pc pc (diagonal (fun i : CornerIndex L k Ω S κ ↦ (w i.1.1 : ℂ)) * K *
        diagonal (fun i : CornerIndex L k Ω S κ ↦ (w i.1.1 : ℂ))) c c'
      ≤ w c * (w c' * blockNorm pc pc K c c') := by
        rw [Matrix.mul_assoc]
        refine (l2_blockNorm_diagonal_mul_le _ (hw0 c).le fun i hi ↦ ?_).trans
          (mul_le_mul_of_nonneg_left (l2_blockNorm_mul_diagonal_le _ (hw0 c').le
            fun i hi ↦ ?_) (hw0 c).le)
        · rw [show i.1.1 = c from hi, Complex.norm_of_nonneg (hw0 c).le]
        · rw [show i.1.1 = c' from hi, Complex.norm_of_nonneg (hw0 c').le]
    _ ≤ w c * (w c' * (C * Y * Real.exp (-(ε'' * D)) / (w c * w c'))) := by gcongr
    _ = C * Y * Real.exp (-(ε'' * D)) := by
        have := hw0 c
        have := hw0 c'
        field_simp

variable (ι κ) in
/-- **The block Schur bounds of rs17 (25.5)** at the concrete carrier objects. Let `L ≥ 1`,
`a > 0` and `2 d³ ε₀² < min (2/d) a`. There are fixed constants `c_g, c₀, c_K ≥ 0`, rates
`λ, λ_K > 0` and a separation `ϱ₀ > 1` (the witnesses of (25.1)) such that for every `ν > 0` with
`4 ν ≤ λ`, `4 ν ≤ λ_K` (rs17 (25.2)), every separation `ϱ ≥ ϱ₀` with `θ = log L / (ϱ - 1) ≤ ν`
and the counting condition at `ν`, every volume, domains separated by `ϱ`, union of cells `S` and
field whose plaquettes on every cell of corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`:
`𝒩_ν(B) ≤ c_g L κ_ν`, `𝒩_ν(U) ≤ c_g L κ_ν`, `𝒩_ν(Z) ≤ c₀ L κ_ν`, `𝒩_ν(J) ≤ c_K κ_ν`,
`κ_ν = layerSumConst d L ν`, for the normalisation of (25.4) as printed
(`conjTranspose_orthonormal_averageOn_mul_diagonal`, `diagonal_mul_inv_orthonormal_mul_diagonal`):
`B = S D G' Q'* ℓ^{-(d+4)/2}`, `U = S⁻¹ D G'`, `Z = G' Q'* ℓ^{-(d+4)/2}`,
`J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}`, `S` the scale of the base site of a bond, `Q'` the covariant
cell sum. -/
theorem exists_blockSchurNorm_landau_le [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 1 ≤ L)
    {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ c_g c₀ c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix U).submatrix id Subtype.val *
            (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
            (averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *
            diagonal fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
        c_g * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
            (torusDiffMatrix U).submatrix id Subtype.val *
            (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹) : ℝ) ≤
        c_g * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          ((multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
            (averageOn S L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *
            diagonal fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) : ℝ) ≤
        c₀ * L * layerSumConst (Fintype.card ι) L ν ∧
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤
        c_K * layerSumConst (Fintype.card ι) L ν := by
  obtain ⟨c_K, lamK, ϱJ, hcK, hlamK, hϱJ, hJ⟩ :=
    exists_blockNorm_scaled_inv_cornerGreenSq_le ι κ hL ha hε₀ hsmall
  have hγ := cellBound_half_pos hsmall
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀)
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε := by linarith
  refine ⟨Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 /
      cellBound (Fintype.card ι) (1 / 2) a ε₀)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
        (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / Real.sqrt (cellBound (Fintype.card ι) (1 / 2) a ε₀),
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
      (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ * Real.exp (4 * Fintype.card ι * ε) /
      cellBound (Fintype.card ι) (1 / 2) a ε₀, c_K, ε, lamK, ϱJ, by positivity, by positivity,
    hcK, hε, hlamK, hϱJ,
    fun ν ϱ hν hνl hνK hϱ hθ hcond n _ k Ω U o hgeom ho ho' hU hsep S hS ↦ ?_⟩
  have hsepJ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱJ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hϱ (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hϱ1 : 1 < ϱ := hϱJ.trans_le hϱ
  have hQ := isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) ha.le
  refine ⟨blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le hgeom o ha.le hγ
      hQ S hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond,
    blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le hgeom ha.le hγ hQ S hε.le hε1
      hs hϱ1 hsep hν hνl hθ hcond,
    blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le hgeom o ha.le hγ hQ S hε.le hs hϱ1 hsep
      hν hνl hθ hcond, ?_⟩
  exact blockSchurNorm_expWeight_layerDist_le hgeom hϱ1 hsep hν (by linarith) hcond hcK
    (fun i ↦ i.2.1) (fun i ↦ i.2.1) fun c c' _ _ ↦ hJ n k Ω U o hgeom ho ho' hU hsepJ S hS c c'

variable (ι κ) in
/-- **The actual nonlocal projection term in block Schur norms** (rs17 (25.7)): there are fixed
constants as in `exists_blockSchurNorm_landau_le` such that, under its hypotheses,
`𝒩_ν(S P S) ≤ p₀ = b₀² j₀` for `P = d₀ (I - R) d₀*` and `𝒩_ν(R) ≤ r₀ = 1 + z₀² j₀`,
`b₀ = c_g L κ_ν`, `z₀ = c₀ L κ_ν`, `j₀ = c_K κ_ν`, `κ_ν = layerSumConst d L ν`, `R` the Landau
projection and `S` the scale of the base site of a bond. This is a proved uniform block bound for
the actual nonlocal term, from the identities (25.6)
(`scale_torusDiff_mul_one_sub_multiscaleLandauProjection`,
`multiscaleLandauProjection_eq_one_sub_normalised`); no locality of `R` is assumed. -/
theorem exists_blockSchurNorm_landauProjection_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ c_g c₀ c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix U).submatrix id Subtype.val *
            (1 - multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a) *
            ((torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) ∧
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a) : ℝ) ≤
        1 + (c₀ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱ₀, h1, h2, h3, h4, h5, h6, h⟩ :=
    exists_blockSchurNorm_landau_le ι κ hL ha hε₀ hsmall
  refine ⟨c_g, c₀, c_K, lam, lamK, ϱ₀, h1, h2, h3, h4, h5, h6,
    fun ν ϱ hν hνl hνK hϱ hθ hcond n _ k Ω U o hgeom ho ho' hU hsep S hS ↦ ?_⟩
  obtain ⟨hB, -, hZ, hJ⟩ := h ν ϱ hν hνl hνK hϱ hθ hcond n k Ω U o hgeom ho ho' hU hsep S hS
  exact blockSchurNorm_landauProjection_le_of_le hgeom S hν.le hB hZ hJ

end CornerInverse

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.blockNorm_averageOn_cellKernelMatrix_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_averageOn_cellKernelMatrix_le

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le'

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le'

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_landauProjection_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_landauProjection_le_of_le
