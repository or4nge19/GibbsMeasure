/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscalePointwise

/-!
# Pointwise row bounds of the flat `1`-form operator (rs17 §27.1)

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, the flat `1`-form
operator is `T = Δ₁ - P + M` (rs17 (25.10)), `P = d₀ (I - R) d₀*` the nonlocal projection term and
`M = Q* W Q` the line mass. This file proves the pointwise **row-to-cell** bounds of rs17 §27.1 for
every `L ≥ 2`, in the action form consumed by (27.7): for a `1`-form `w`, the colour
vector of `S A S w` at the bond `(x, ν)` (`euclideanField`) has norm at most
`c ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `y` the corner of `x`, `w_z` the coordinates of `w` on the
bonds based in the cell of `z` and `S` the scale of the base site.

* **The colour structure at `U = 1`** (`torusDiffMatrix_one_apply`,
  `layerCellSumMatrix_one_apply_colour`, `multiscaleOperator_one_apply`,
  `inv_multiscaleOperatorOn_univ_one_apply`): the scalar multiscale operator with `κ` colours is
  the flat operator on each colour, `B((x, i), (y, j)) = [i = j] B_flat(x, y)`, and so is its
  inverse `G'`; hence the entries of `B = S d₀ G_s P₀* W⁻¹` of (25.4)
  (`scale_torusDiff_inv_averageOn_one_apply`) are differences of `G_s 1_c`.
* **Colour-blind kernels** (`sqrt_sum_norm_sq_sum_ite_colour_le`): no constant depends on the
  number of colours; **block rows** (`Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul`).
* **(27.2)** `norm_euclideanField_scale_torusDiff_inv_averageOn_mulVec_le`: the row of `B` from the
  scalar pointwise bound (27.1) (`exists_norm_sum_inv_flatMultiscaleOperator_smul_le` in
  `MultiscaleOneFormPointwiseGreen`).
* **(27.3)** `norm_euclideanField_scale_landau_mulVec_le`: the row of `S P S = B J B*` (25.6),
  `p_∞ = c_p L^{(d+4)/2} c_K b_g κ_μ²`, `b_g = c_g L`, from (27.2), the blocks of `J` and of `B`
  (`blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le`) and the chain sum
  `sum_sum_sum_exp_chain_le`.
* **(27.4)** `norm_euclideanField_scale_lineMass_scale_mulVec_le`: the row of `S M S`,
  `m_∞ = 8 d a e^{2 μ R_Q}`, `R_Q = 4 d L + 4`, for every unitary field: a fine component is read
  by at most `4 d` rows with entry at most `√a ℓ(x)^{-d/2}` (`blockNorm_lineMass_bond_le`,
  `norm_levelLineSum_le_of_bond`); the componentwise scalar cell mass `M_s`
  (`norm_euclideanField_scale_cellMass_scale_mulVec_le`, `cellMass_one_apply`).
* **(27.5)** `norm_euclideanField_scale_nonlocal_mulVec_le` (reduction, one geometry; the uniform
  colour-free statement is `exists_norm_euclideanField_scale_nonlocal_mulVec_le` in
  `MultiscaleOneFormPointwiseGreen`, after the Kronecker pairs): the row of `S V' S`,
  `V' = P - M + M_s`, `v_∞ = p_∞ + m_∞ + 1`, from the `P - M` row
  (`norm_euclideanField_scale_landau_sub_lineMass_mulVec_le`, constant `p_∞ + m_∞`, the majorant
  of (27.10)) and `M_s`.

**Source strength.** (27.2) and (27.3) are reductions of rs17's statements to the scalar pointwise
bound (27.1) and to the block bounds of (25.1) (hypotheses `hp`, `hJ`, `hB`); their instances are
the carrier theorems named above, for every `L ≥ 2` (through
`exists_abs_inv_flatMultiscaleOperator_mulVec_le`, the case `U = 1` of CMP 99 Corollaries 3.5–3.6,
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_global`). (27.4)
holds at the printed constant, for every `L ≥ 1` (the proof gives `4 d` for `8 d`). The uniform
(27.5) has rs17's colour-free constants (`exists_norm_euclideanField_scale_nonlocal_mulVec_le`).

## References

* rs17 `solution-r7.md`, §27.1, (27.1)–(27.5); §25.2–25.3, (25.4)–(25.9).
-/

@[expose] public section

open Finset Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {Y m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq Y] [RCLike 𝕜] [DecidableEq n]

/-- **A block row of `A v` from the blocks of `v`** (the row step of the block Schur test, rs17
(25.3)): the rows of block `y` of `A v` have `ℓ²` norm at most `∑_{y'} |A|(y, y') ‖v_{y'}‖`,
`v_{y'}` the coordinates of `v` in block `y'`. -/
theorem sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul [Fintype Y] (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) (v : n → 𝕜) (y : Y) :
    √(∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2) ≤
      ∑ y', blockNorm p q A y y' * √(∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2) := by
  set w : Y → EuclideanSpace 𝕜 m := fun y' ↦ WithLp.toLp 2 (blockIndicator p q A y y' *ᵥ v)
    with hw
  have hnorm (y' : Y) : ‖w y'‖ ≤ blockNorm p q A y y' *
      √(∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2) := by
    have h0 : 0 ≤ blockNorm p q A y y' := norm_nonneg _
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sum_norm_sq_blockIndicator_mulVec_le p q A v y y')
  have hsum : ∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2 =
      ∑ a, ‖(∑ y', w y') a‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [hw, WithLp.ofLp_sum, Finset.sum_apply]
    split_ifs with ha
    · rw [mulVec_apply_eq_sum_blockIndicator_mulVec p q A v ha]
    · rw [sum_eq_zero fun y' _ ↦ blockIndicator_mulVec_apply_of_ne p q A v ha, norm_zero, sq,
        zero_mul]
  rw [hsum, ← EuclideanSpace.norm_eq]
  exact (norm_sum_le _ _).trans (sum_le_sum fun y' _ ↦ hnorm y')

end Matrix

namespace LatticeGauge.Multiscale

open Abelian
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The colour structure at `U = 1` -/

section Colour

omit [NeZero n] in
/-- **The flat differences act on each colour**: at `U = 1`,
`D((x, μ), i; y, j) = [i = j] D₁((x, μ); y)`, `D₁` the differences of one colour. -/
theorem torusDiffMatrix_one_apply (b : ((ι → ZMod n) × ι) × κ) (y : (ι → ZMod n) × κ) :
    torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) b y =
      if b.2 = y.2 then torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) (b.1, ()) (y.1, ())
      else 0 := by
  obtain ⟨⟨x, μ⟩, i⟩ := b
  obtain ⟨y, j⟩ := y
  by_cases hij : i = j
  · subst hij
    simp [torusDiffMatrix, covariantDiffMatrix]
  · simp [torusDiffMatrix, covariantDiffMatrix, hij, Ne.symm hij]

omit [NeZero n] in
/-- **The flat cell sums act on each colour**: at `U = 1`,
`Q((c, i), (y, j)) = [i = j] [y ∈ cell c]`. -/
theorem layerCellSumMatrix_one_apply_colour (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (b y : (ι → ZMod n) × κ) :
    layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) b y =
      if b.2 = y.2 then (if layerCorner L k Ω y.1 = b.1 then 1 else 0) else 0 := by
  obtain ⟨c, i⟩ := b
  obtain ⟨y, j⟩ := y
  by_cases hij : i = j
  · subst hij
    simp [layerCellSumMatrix, layerTransport_one]
  · simp [layerCellSumMatrix, layerTransport_one, hij]

/-- **The scalar multiscale operator acts on each colour at `U = 1`**:
`B((x, i), (y, j)) = [i = j] B_flat(x, y)`, `B_flat` the flat multiscale operator. -/
theorem multiscaleOperator_one_apply (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (a : ℝ) (r s : (ι → ZMod n) × κ) :
    multiscaleOperator L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a r s =
      if r.2 = s.2 then (flatMultiscaleOperator L k Ω a r.1 s.1 : ℂ) else 0 := by
  have hU := congrFun (congrFun (multiscaleOperator_one_eq o L k Ω a) (r.1, ())) (s.1, ())
  rw [chartMatrix_apply] at hU
  change _ = ((flatMultiscaleOperator L k Ω a r.1 s.1 : ℝ) : ℂ) at hU
  rw [← hU]
  simp only [multiscaleOperator, multiscaleOperatorW, Matrix.add_apply]
  have hD : ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
      torusDiffMatrix 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) r s =
      if r.2 = s.2 then ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          torusDiffMatrix 1 : Matrix ((ι → ZMod n) × Unit) ((ι → ZMod n) × Unit) ℂ)
          (r.1, ()) (s.1, ()) else 0 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hrs : r.2 = s.2
    · simp [conjTranspose_apply, torusDiffMatrix_one_apply (κ := κ), hrs, Fintype.sum_prod_type]
    · simp [conjTranspose_apply, torusDiffMatrix_one_apply (κ := κ), hrs, Ne.symm hrs]
  have hQ : ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
      diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) *
      layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) r s =
      if r.2 = s.2 then ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          diagonal (fun b : (ι → ZMod n) × Unit ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) *
          layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × Unit) ((ι → ZMod n) × Unit) ℂ)
          (r.1, ()) (s.1, ()) else 0 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [mul_diagonal]
    by_cases hrs : r.2 = s.2
    · simp only [hrs, ↓reduceIte, conjTranspose_apply, layerCellSumMatrix_one_apply_colour (κ := κ),
        layerCellSumMatrix_one_apply]
      by_cases hc : layerCorner L k Ω r.1 = layerCorner L k Ω s.1
      · simp [hc]
      · simp [hc]
    · simp [conjTranspose_apply, layerCellSumMatrix_one_apply_colour (κ := κ), hrs, Ne.symm hrs]
  rw [hD, hQ]
  split_ifs <;> simp

/-- **The inverse of the scalar multiscale operator acts on each colour at `U = 1`**: on the torus,
`G'((x, i), (y, j)) = [i = j] B_flat⁻¹(x, y)`, `G' = (multiscaleOperatorOn univ L k Ω 1 Q' a)⁻¹`
for the cell sums `Q'`, `a > 0`. -/
theorem inv_multiscaleOperatorOn_univ_one_apply [Nonempty ι] (o : List ι) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a)
    (r s : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}) :
    (multiscaleOperatorOn univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a)⁻¹ r s =
      if r.1.2 = s.1.2 then (((flatMultiscaleOperator L k Ω a)⁻¹ r.1.1 s.1.1 : ℝ) : ℂ)
      else 0 := by
  set K : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ :=
    of fun r s ↦ if r.1.2 = s.1.2 then (((flatMultiscaleOperator L k Ω a)⁻¹ r.1.1 s.1.1 : ℝ) : ℂ)
      else 0 with hKdef
  have hinv := mul_nonsing_inv _ (isUnit_det_flatMultiscaleOperator hgeom ha)
  have hK : multiscaleOperatorOn univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1) a * K = 1 := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [multiscaleOperatorOn, submatrix_apply, multiscaleOperator_one_apply, hKdef,
      of_apply]
    rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm,
      Fintype.sum_prod_type]
    have h1 := congrFun (congrFun hinv r.1.1) s.1.1
    rw [Matrix.mul_apply] at h1
    by_cases hrs : r.1.2 = s.1.2
    · have hone : (1 : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) r s =
          (((1 : Matrix (ι → ZMod n) (ι → ZMod n) ℝ) r.1.1 s.1.1 : ℝ) : ℂ) := by
        simp only [Matrix.one_apply, Subtype.ext_iff, Prod.ext_iff, hrs, and_true]
        split_ifs <;> simp
      rw [hone, ← h1]
      simp [hrs]
    · have hone : (1 : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) r s = 0 := by
        simp only [Matrix.one_apply, Subtype.ext_iff, Prod.ext_iff, hrs, and_false, ↓reduceIte]
      rw [hone]
      refine sum_eq_zero fun z _ ↦ sum_eq_zero fun i _ ↦ ?_
      by_cases hi : r.1.2 = i
      · subst hi
        simp [hrs]
      · simp [hi]
  rw [inv_eq_right_inv hK, hKdef, of_apply]

/-- **The entries of `B = S d₀ G_s P₀* W⁻¹` at `U = 1`** (rs17 (25.4), the normalisation
`B = S D G' Q'* ℓ^{-(d+4)/2}` of `exists_blockSchurNorm_landau_le`): for the bond `(x, μ)` of colour
`i` and the corner `c` of colour `j`,
`B((x, μ), i; c, j) = [i = j] ℓ(x) ℓ(c)^{-(d+4)/2} ((G_s 1_c)(x + e_μ) - (G_s 1_c)(x))`,
`G_s` the inverse of the flat multiscale operator and `1_c` the indicator of the cell of `c`. -/
theorem scale_torusDiff_inv_averageOn_one_apply [Nonempty ι] (o : List ι) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a)
    (x : ι → ZMod n) (μ : ι) (i : κ) (c : CornerIndex L k Ω univ κ) :
    (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          Subtype.val *
        (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
        (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ :
        Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) ((x, μ), i) c =
      if i = c.1.2 then ((layerScale L k Ω x *
        (Real.sqrt (layerScale L k Ω c.1.1 ^ (Fintype.card ι + 4)))⁻¹ *
        (((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
            if layerCorner L k Ω z = c.1.1 then 1 else 0) (x + Pi.single μ 1) -
          ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
            if layerCorner L k Ω z = c.1.1 then 1 else 0) x) : ℝ) : ℂ) else 0 := by
  set G := (flatMultiscaleOperator L k Ω a)⁻¹
  set g : (ι → ZMod n) → ℝ := G *ᵥ fun z ↦ if layerCorner L k Ω z = c.1.1 then 1 else 0
  set σ := (Real.sqrt (layerScale L k Ω c.1.1 ^ (Fintype.card ι + 4)))⁻¹
  set e := Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1
  -- the column of `Q'* ℓ^{-(d+4)/2}`
  have hQ : ∀ s : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))},
      ((averageOn univ L k Ω (layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼))))ᴴ * diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) s c =
        if s.1.2 = c.1.2 then (((if layerCorner L k Ω s.1.1 = c.1.1 then 1 else 0) * σ : ℝ) : ℂ)
        else 0 := fun s ↦ by
    rw [mul_diagonal, conjTranspose_apply, averageOn, submatrix_apply,
      layerCellSumMatrix_one_apply_colour]
    by_cases h1 : c.1.2 = s.1.2
    · by_cases h2 : layerCorner L k Ω s.1.1 = c.1.1 <;> simp [h1, h2, σ]
    · simp [h1, Ne.symm h1]
  -- the column of `G' Q'* ℓ^{-(d+4)/2}`
  have hG : ∀ t : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))},
      ((multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
        ((averageOn univ L k Ω (layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼))))ᴴ * diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
        Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          (CornerIndex L k Ω univ κ) ℂ) t c =
        if t.1.2 = c.1.2 then ((g t.1.1 * σ : ℝ) : ℂ) else 0 := fun t ↦ by
    rw [Matrix.mul_apply]
    simp only [hQ, inv_multiscaleOperatorOn_univ_one_apply o hgeom ha]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases ht : t.1.2 = c.1.2
    · simp only [ht, ↓reduceIte, g, mulVec, dotProduct, sum_mul]
      push_cast
      refine sum_congr rfl fun z _ ↦ ?_
      rw [sum_eq_single c.1.2 (fun j _ hj ↦ by simp [e, hj, Ne.symm hj]) (by simp)]
      simp only [e, Equiv.subtypeUnivEquiv_symm_apply, ↓reduceIte, G]
      ring
    · simp only [ht, ↓reduceIte]
      refine sum_eq_zero fun z _ ↦ sum_eq_zero fun j _ ↦ ?_
      by_cases hj : t.1.2 = j
      · subst hj
        simp [e, ht]
      · simp [e, hj]
  -- the differences of the column
  have hD1 : ∀ z : ι → ZMod n, torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, μ), ()) (z, ()) =
      (if z = x + Pi.single μ 1 then 1 else 0) - (if z = x then 1 else 0) := fun z ↦ by
    simp [torusDiffMatrix, covariantDiffMatrix]
  simp only [Matrix.mul_assoc, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, hG, torusDiffMatrix_one_apply, hD1]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  by_cases hi : i = c.1.2
  · subst hi
    simp only [↓reduceIte, e, Equiv.subtypeUnivEquiv_symm_apply]
    have hs : ∀ z : ι → ZMod n, ∑ j : κ, (if c.1.2 = j then
        ((if z = x + Pi.single μ 1 then 1 else 0) - (if z = x then 1 else 0) : ℂ) else 0) *
          (if j = c.1.2 then ((g z * σ : ℝ) : ℂ) else 0) =
        ((if z = x + Pi.single μ 1 then 1 else 0) - (if z = x then 1 else 0)) *
          ((g z * σ : ℝ) : ℂ) := fun z ↦ by
      rw [sum_eq_single c.1.2 (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp
    rw [sum_congr rfl fun z _ ↦ hs z]
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]
    push_cast
    ring
  · simp only [hi, ↓reduceIte, mul_eq_zero]
    right
    refine sum_eq_zero fun z _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hj : i = j
    · subst hj
      simp [e, hi]
    · simp [e, hj]

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **A colour-blind kernel on colour vectors**: if
`(A v)(r, i) = ∑_{c'} [i = col c'] β(base c') v(c')` with `(base, col)` injective, the colour
vector of `A v` at `r` has norm at most `∑_c |β(c)| ‖v_c‖`, `v_c` the coordinates of `v` over `c`
(no factor of the number of colours). -/
theorem sqrt_sum_norm_sq_sum_ite_colour_le {C' C : Type*} [Fintype C'] [Fintype C] [DecidableEq C]
    (base : C' → C) (col : C' → κ) (hinj : ∀ c₁ c₂, base c₁ = base c₂ → col c₁ = col c₂ → c₁ = c₂)
    (β : C → ℂ) (v : C' → ℂ) :
    √(∑ i, ‖∑ c', if i = col c' then β (base c') * v c' else 0‖ ^ 2) ≤
      ∑ c, ‖β c‖ * √(∑ c' ∈ univ.filter (fun c' ↦ base c' = c), ‖v c'‖ ^ 2) := by
  set W : C → 𝔼 := fun c ↦ WithLp.toLp 2 fun i ↦
    ∑ c' ∈ univ.filter (fun c' ↦ base c' = c), if i = col c' then v c' else 0 with hW
  have hvec : (WithLp.toLp 2 fun i ↦ ∑ c', if i = col c' then β (base c') * v c' else 0 : 𝔼) =
      ∑ c, β c • W c := by
    ext i
    simp only [hW, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sum]
    rw [← sum_fiberwise_of_maps_to (g := base) (fun c' _ ↦ mem_univ (base c'))]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' hc' ↦ ?_
    rw [(mem_filter.1 hc').2]
    split_ifs <;> simp
  have hW : ∀ c, ‖W c‖ ≤ √(∑ c' ∈ univ.filter (fun c' ↦ base c' = c), ‖v c'‖ ^ 2) := fun c ↦ by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    rw [← sum_fiberwise_of_maps_to (g := col) (fun c' _ ↦ mem_univ (col c'))]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hW, ← sum_filter, filter_filter]
    have hcard : (univ.filter fun c' ↦ base c' = c ∧ i = col c').card ≤ 1 :=
      card_le_one.2 fun c₁ h₁ c₂ h₂ ↦ hinj c₁ c₂ ((mem_filter.1 h₁).2.1.trans
        (mem_filter.1 h₂).2.1.symm) ((mem_filter.1 h₁).2.2.symm.trans (mem_filter.1 h₂).2.2)
    have hs : (univ.filter fun c' ↦ base c' = c ∧ col c' = i) =
        univ.filter fun c' ↦ base c' = c ∧ i = col c' := by
      ext c'
      simp [eq_comm]
    rw [hs]
    rcases (univ.filter fun c' ↦ base c' = c ∧ i = col c').eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
    · simp [h]
    · have h1 : (univ.filter fun c' ↦ base c' = c ∧ i = col c') = {c₀} :=
        eq_singleton_iff_unique_mem.2 ⟨hc₀, fun c₁ h₁ ↦ card_le_one.1 hcard _ h₁ _ hc₀⟩
      simp [h1]
  have hle := norm_sum_le univ fun c ↦ β c • W c
  rw [← hvec, EuclideanSpace.norm_eq] at hle
  refine hle.trans (sum_le_sum fun c _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hW c) (norm_nonneg _)

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The source power of (27.2)**: if `ℓ_x ≤ K ℓ_c`, then
`ℓ_x² ℓ_c^{-(d+4)/2} ≤ K^{(d+4)/2} ℓ_x^{-d/2}`. -/
theorem sq_mul_inv_sqrt_pow_le_of_le {ℓx ℓc K : ℝ} (hx : 0 < ℓx) (hc : 0 < ℓc) (hK : 0 ≤ K)
    (h : ℓx ≤ K * ℓc) (d : ℕ) :
    ℓx ^ 2 * (√(ℓc ^ (d + 4)))⁻¹ ≤ √(K ^ (d + 4)) * (√(ℓx ^ d))⁻¹ := by
  have hsx : 0 < √(ℓx ^ d) := Real.sqrt_pos.2 (pow_pos hx d)
  have hsc : 0 < √(ℓc ^ (d + 4)) := Real.sqrt_pos.2 (pow_pos hc _)
  have h1 : ℓx ^ 2 * √(ℓx ^ d) = √(ℓx ^ (d + 4)) := by
    rw [pow_add, Real.sqrt_mul (pow_nonneg hx.le d), show ℓx ^ 4 = (ℓx ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), mul_comm]
  have h2 : √(ℓx ^ (d + 4)) ≤ √(K ^ (d + 4)) * √(ℓc ^ (d + 4)) := by
    rw [← Real.sqrt_mul (pow_nonneg hK _), ← mul_pow]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ hx.le h _)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hsc hsx, h1]
  exact h2

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- `(L e^t)^{(d+4)/2} = L^{(d+4)/2} e^{(d/2 + 2) t}`. -/
theorem sqrt_mul_exp_pow_add_four {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (d : ℕ) :
    √((L * Real.exp t) ^ (d + 4)) = √(L ^ (d + 4)) * Real.exp (((d : ℝ) / 2 + 2) * t) := by
  rw [mul_pow, Real.sqrt_mul (pow_nonneg hL _), ← Real.exp_nat_mul, ← Real.exp_half]
  congr 2
  push_cast
  ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Summing a chain of three exponentials** (the counting of rs17 (27.3)): for a symmetric
nonnegative `D` with the triangle inequality, rates `a₁, a₂, a₃ ≥ 2 μ ≥ 0` and
`∑_{c ∈ T} e^{-μ D(y, c)} ≤ κ` for every `y`,
`∑_{c, c', z ∈ T} e^{-a₁ D(y, c)} e^{-a₂ D(c, c')} e^{-a₃ D(z, c')} N(z) ≤
κ² ∑_{z ∈ T} e^{-μ D(y, z)} N(z)` for `N ≥ 0`. -/
theorem sum_sum_sum_exp_chain_le {X : Type*} {D : X → X → ℝ} (hD0 : ∀ x y, 0 ≤ D x y)
    (hsymm : ∀ x y, D x y = D y x) (htri : ∀ x y z, D x z ≤ D x y + D y z) (T : Finset X)
    {μ a₁ a₂ a₃ κ : ℝ} (hμ : 0 ≤ μ) (h1 : 2 * μ ≤ a₁) (h2 : 2 * μ ≤ a₂) (h3 : 2 * μ ≤ a₃)
    (hκ : ∀ y, ∑ c ∈ T, Real.exp (-(μ * D y c)) ≤ κ) {N : X → ℝ} (hN : ∀ z, 0 ≤ N z) (y : X) :
    ∑ c ∈ T, ∑ c' ∈ T, ∑ z ∈ T, Real.exp (-(a₁ * D y c)) * Real.exp (-(a₂ * D c c')) *
        Real.exp (-(a₃ * D z c')) * N z ≤
      κ ^ 2 * ∑ z ∈ T, Real.exp (-(μ * D y z)) * N z := by
  have hκ0 : 0 ≤ κ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ y)
  have hstep : ∀ c c' z, Real.exp (-(a₁ * D y c)) * Real.exp (-(a₂ * D c c')) *
      Real.exp (-(a₃ * D z c')) * N z ≤
        Real.exp (-(μ * D y c)) * Real.exp (-(μ * D c c')) *
          (Real.exp (-(μ * D y z)) * N z) := fun c c' z ↦ by
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hN z)
    have ht : D y z ≤ D y c + D c c' + D z c' := by
      have h1 := htri y c z
      have h2 := htri c c' z
      rw [hsymm c' z] at h2
      linarith
    nlinarith [hD0 y c, hD0 c c', hD0 z c', mul_le_mul_of_nonneg_right h1 (hD0 y c),
      mul_le_mul_of_nonneg_right h2 (hD0 c c'), mul_le_mul_of_nonneg_right h3 (hD0 z c'),
      mul_le_mul_of_nonneg_left ht hμ]
  calc ∑ c ∈ T, ∑ c' ∈ T, ∑ z ∈ T, Real.exp (-(a₁ * D y c)) * Real.exp (-(a₂ * D c c')) *
        Real.exp (-(a₃ * D z c')) * N z
      ≤ ∑ c ∈ T, ∑ c' ∈ T, ∑ z ∈ T, Real.exp (-(μ * D y c)) * Real.exp (-(μ * D c c')) *
          (Real.exp (-(μ * D y z)) * N z) :=
        sum_le_sum fun c _ ↦ sum_le_sum fun c' _ ↦ sum_le_sum fun z _ ↦ hstep c c' z
    _ = ∑ c ∈ T, Real.exp (-(μ * D y c)) * ∑ c' ∈ T, Real.exp (-(μ * D c c')) *
          ∑ z ∈ T, Real.exp (-(μ * D y z)) * N z := by
        simp only [mul_sum, mul_assoc]
    _ ≤ ∑ c ∈ T, Real.exp (-(μ * D y c)) * (κ * ∑ z ∈ T, Real.exp (-(μ * D y z)) * N z) := by
        have hS : 0 ≤ ∑ z ∈ T, Real.exp (-(μ * D y z)) * N z :=
          sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hN z)
        refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hκ c) hS
    _ ≤ κ * (κ * ∑ z ∈ T, Real.exp (-(μ * D y z)) * N z) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hκ y) (mul_nonneg hκ0
          (sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hN z)))
    _ = _ := by ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- The norm of the colour vector of a field at `p` is the `ℓ²` norm over the fibre of `p`. -/
theorem norm_euclideanField_eq_sqrt_sum_filter {P : Type*} [Fintype P] [DecidableEq P]
    (w : P × κ → ℂ) (p : P) :
    ‖euclideanField w p‖ = √(∑ b ∈ univ.filter (fun b : P × κ ↦ b.1 = p), ‖w b‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single p (fun p' _ hp' ↦ by simp [hp'])
    (by simp)]
  simp [euclideanField]

end Colour

/-! ### The rows of the nonlocal term (rs17 §27.1) -/

section Rows

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Reduction of rs17 (27.2) for `B` to the scalar pointwise bound (27.1)**: if the fine
differences of `G_s 1_c` obey `|(G_s 1_c)(x + e_μ) - (G_s 1_c)(x)| ≤ c_p ℓ(x) e^{-δ D(y, c)}`
(`y` the corner of `x`, every corner `c`), then the row of `B = S D G' Q'* ℓ^{-(d+4)/2}` at the bond
`(x, μ)` maps a coarse field `v` to a colour vector of norm at most
`∑_c c_p ℓ(x)² ℓ(c)^{-(d+4)/2} e^{-δ D(y, c)} ‖v_c‖`, `v_c` the coordinates of `v` at the corner
`c`. The instance of the hypothesis is `exists_norm_sum_inv_flatMultiscaleOperator_smul_le`. -/
theorem norm_euclideanField_scale_torusDiff_inv_averageOn_mulVec_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {c_p δ : ℝ}
    (hp : ∀ c, layerCorner L k Ω c = c → ∀ (x : ι → ZMod n) (μ : ι),
      |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single μ 1) -
        ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) x| ≤
        c_p * layerScale L k Ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) c)))
    (v : CornerIndex L k Ω univ κ → ℂ) (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          Subtype.val *
        (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
        (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ :
        Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) *ᵥ v) (x, μ)‖ ≤
      ∑ c, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) *
        √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c), ‖v c'‖ ^ 2) := by
  set β : (ι → ZMod n) → ℂ := fun c ↦ ((layerScale L k Ω x *
    (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
    (((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
        if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single μ 1) -
      ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
        if layerCorner L k Ω z = c then 1 else 0) x) : ℝ) : ℂ) with hβ
  have hrow : ∀ i, ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          Subtype.val *
        (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
        (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
        diagonal fun i : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ :
        Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) *ᵥ v) ((x, μ), i) =
      ∑ c', if i = c'.1.2 then β c'.1.1 * v c' else 0 := fun i ↦ by
    simp only [mulVec, dotProduct, scale_torusDiff_inv_averageOn_one_apply o hgeom ha, ite_mul,
      zero_mul, hβ]
  rw [EuclideanSpace.norm_eq]
  simp only [euclideanField, PiLp.toLp_apply, hrow]
  refine (sqrt_sum_norm_sq_sum_ite_colour_le (fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1)
    (fun c' ↦ c'.1.2) (fun c₁ c₂ h1 h2 ↦ Subtype.ext (Prod.ext h1 h2)) β v).trans
    (sum_le_sum fun c _ ↦ ?_)
  by_cases hc : layerCorner L k Ω c = c
  · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hℓ := (layerScale_pos (n := n) (k := k) (Ω := Ω) hgeom.one_le x).le
    have hσ : 0 ≤ (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ :=
      inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hℓ,
      abs_of_nonneg hσ]
    calc layerScale L k Ω x * (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
            if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single μ 1) -
          ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
            if layerCorner L k Ω z = c then 1 else 0) x|
        ≤ layerScale L k Ω x * (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          (c_p * layerScale L k Ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) :=
          mul_le_mul_of_nonneg_left (hp c hc x μ) (mul_nonneg hℓ hσ)
      _ = _ := by ring
  · have h0 : (univ.filter fun c' : CornerIndex L k Ω univ κ ↦ c'.1.1 = c) = ∅ := by
      refine filter_eq_empty_iff.2 fun c' _ h ↦ hc ?_
      rw [← h]
      exact c'.2.1
    rw [h0, sum_empty, Real.sqrt_zero, mul_zero, mul_zero]

/-- **Reduction of rs17 (27.3) to (27.1) and the block bounds of (25.1)**: the row of the actual
nonlocal term `S P S = B J B*` (`P = d₀ (I - R) d₀*`, (25.6)) at the bond `(x, ν)` maps a
`1`-form `w` to a colour vector of norm at most
`p_∞ ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `p_∞ = b_∞ c_K b_g κ_μ²`, `b_∞ = c_p L^{(d+4)/2}`,
`w_z` the coordinates of `w` on the bonds based in the cell of `z`, `y` the corner of `x`, if the
scalar pointwise bound (27.1) holds with `c_p, δ`, `|J|(c, c') ≤ c_K e^{-λ_K D(c, c')}` and
`|B|(z, c) ≤ b_g e^{-r_B D(z, c)}` between corners, for `8 μ ≤ δ`, `(d/2 + 2) θ ≤ δ / 2`,
`2 μ ≤ λ_K`, `2 μ ≤ r_B` and the counting condition at `μ`. The instances: `b_g = c_g L`
(`blockNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le`) and
`exists_blockNorm_scaled_inv_cornerGreenSq_le`. -/
theorem norm_euclideanField_scale_landau_mulVec_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {c_p δ c_K lamK b_g r_B μ : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    (hp : ∀ c, layerCorner L k Ω c = c → ∀ (x : ι → ZMod n) (ν : ι),
      |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single ν 1) -
        ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) x| ≤
        c_p * layerScale L k Ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) c)))
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
            (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
          (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          Subtype.val *
        (1 - multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  set θ := Real.log L / (ϱ - 1)
  set B := (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
    (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
      Subtype.val *
    (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
    (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
    diagonal fun i : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹ :
    Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω univ κ) ℂ) with hBdef
  set J := diagonal (fun i : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
    (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) a)⁻¹ *
    diagonal (fun i : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) with hJdef
  rw [scale_torusDiff_mul_one_sub_multiscaleLandauProjection hL0 univ, ← mulVec_mulVec,
    ← mulVec_mulVec]
  set u := Bᴴ *ᵥ w
  set v := J *ᵥ u
  -- the norms of the coordinates over a corner
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
    layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Nu : (ι → ZMod n) → ℝ := fun c ↦ √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦
    c'.1.1 = c), ‖u c'‖ ^ 2) with hNu
  set Nv : (ι → ZMod n) → ℝ := fun c ↦ √(∑ c' ∈ univ.filter (fun c' : CornerIndex L k Ω univ κ ↦
    c'.1.1 = c), ‖v c'‖ ^ 2) with hNv
  have hcorner : ∀ c, c ∉ T → ∀ c' : CornerIndex L k Ω univ κ, c'.1.1 ≠ c := fun c hc c' h ↦
    hc (mem_filter.2 ⟨mem_univ _, h ▸ c'.2.1⟩)
  have hNv0 : ∀ c, c ∉ T → Nv c = 0 := fun c hc ↦ by
    simp only [hNv, filter_false_of_mem fun c' _ ↦ hcorner c hc c', sum_empty, Real.sqrt_zero]
  have hNu0 : ∀ c, c ∉ T → Nu c = 0 := fun c hc ↦ by
    simp only [hNu, filter_false_of_mem fun c' _ ↦ hcorner c hc c', sum_empty, Real.sqrt_zero]
  have hNw0 : ∀ z, z ∉ T → Nw z = 0 := fun z hz ↦ by
    have : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z := fun b h ↦
      hz (mem_filter.2 ⟨mem_univ _, h ▸ layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩)
    simp only [hNw, filter_false_of_mem fun b _ ↦ this b, sum_empty, Real.sqrt_zero]
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDs : ∀ p q, D p q = D q p := fun p q ↦ layerDist_comm hL0' p q
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hℓ : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  -- the coordinates of `v = J u` and of `u = B* w`
  have hNvle : ∀ c, Nv c ≤ ∑ c' ∈ T, c_K * Real.exp (-(lamK * D c c')) * Nu c' := fun c ↦ by
    refine (Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul (fun i : CornerIndex L k Ω univ κ ↦
      i.1.1) (fun i : CornerIndex L k Ω univ κ ↦ i.1.1) J u c).trans ?_
    rw [← sum_filter_of_ne (p := fun c' ↦ layerCorner L k Ω c' = c') fun c' _ h ↦ by
      by_contra hc'
      exact h (mul_eq_zero_of_right _ (hNu0 c' (by simpa [hT] using hc')))]
    exact sum_le_sum fun c' _ ↦ mul_le_mul_of_nonneg_right (hJ c c') (Real.sqrt_nonneg _)
  have hNule : ∀ c' ∈ T, Nu c' ≤ ∑ z ∈ T, b_g * Real.exp (-(r_B * D z c')) * Nw z :=
    fun c' hc' ↦ by
    refine (Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul (fun i : CornerIndex L k Ω univ κ ↦
      i.1.1) (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) Bᴴ w c').trans ?_
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z) fun z _ h ↦ by
      by_contra hz
      exact h (mul_eq_zero_of_right _ (hNw0 z (by simpa [hT] using hz)))]
    refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Matrix.l2_blockNorm_conjTranspose]
    exact hB z c' (mem_filter.1 hz).2 (mem_filter.1 hc').2
  -- the rows of `B` with the source power
  have hrow : ∀ c ∈ T, c_p * layerScale L k Ω x ^ 2 *
      (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
      Real.exp (-(δ * D y c)) ≤ c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        Real.exp (-((δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ) * D y c)) := fun c hc ↦ by
    have hc0 := layerScale_pos (n := n) (k := k) (Ω := Ω) hL0 c
    have hratio : layerScale L k Ω x ≤ L * Real.exp (θ * D y c) * layerScale L k Ω c := by
      have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c y
      have hy : layerScale L k Ω y = layerScale L k Ω x := layerScale_layerCorner hgeom x
      have hd : layerDist 𝕋 (L : ℝ) k Ω c y = D y c := hDs c y
      rw [hy, hd] at h
      calc layerScale L k Ω x ≤ L * layerScale L k Ω c * Real.exp (θ * D y c) := h
        _ = L * Real.exp (θ * D y c) * layerScale L k Ω c := by ring
    have h1 := sq_mul_inv_sqrt_pow_le_of_le hℓ hc0 (by positivity) hratio (Fintype.card ι)
    rw [sqrt_mul_exp_pow_add_four hL0'] at h1
    calc c_p * layerScale L k Ω x ^ 2 * (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ *
          Real.exp (-(δ * D y c))
        = c_p * (layerScale L k Ω x ^ 2 *
          (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹) *
          Real.exp (-(δ * D y c)) := by ring
      _ ≤ c_p * (√((L : ℝ) ^ (Fintype.card ι + 4)) *
          Real.exp (((Fintype.card ι : ℝ) / 2 + 2) * (θ * D y c)) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹) * Real.exp (-(δ * D y c)) := by gcongr
      _ = _ := by
        rw [show -((δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ) * D y c) =
          ((Fintype.card ι : ℝ) / 2 + 2) * (θ * D y c) + -(δ * D y c) by ring, Real.exp_add]
        ring
  -- assembly
  set A := c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹
  set a₁ := δ - ((Fintype.card ι : ℝ) / 2 + 2) * θ
  have hA : 0 ≤ A := by positivity
  have ha₁ : 2 * μ ≤ a₁ := by simp only [a₁]; linarith
  have hNw' : ∀ z, 0 ≤ Nw z := fun z ↦ Real.sqrt_nonneg _
  have hκ : ∀ y', ∑ c ∈ T, Real.exp (-(μ * D y' c)) ≤ layerSumConst (Fintype.card ι) L μ :=
    fun y' ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hμ le_rfl hcond y'
  have hchain := sum_sum_sum_exp_chain_le hD0 hDs hDt T hμ.le ha₁ hlamK hrB hκ hNw' y
  refine (norm_euclideanField_scale_torusDiff_inv_averageOn_mulVec_le o hgeom ha hp v x ν).trans ?_
  calc ∑ c, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ * Real.exp (-(δ * D y c)) *
          Nv c
      = ∑ c ∈ T, c_p * layerScale L k Ω x ^ 2 *
        (Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)))⁻¹ * Real.exp (-(δ * D y c)) *
          Nv c := by
        refine (sum_filter_of_ne fun c _ h ↦ ?_).symm
        by_contra hc
        exact h (by rw [hNv0 c (by simpa [hT] using hc), mul_zero])
    _ ≤ ∑ c ∈ T, A * Real.exp (-(a₁ * D y c)) * ∑ c' ∈ T, c_K * Real.exp (-(lamK * D c c')) *
          ∑ z ∈ T, b_g * Real.exp (-(r_B * D z c')) * Nw z := by
        refine sum_le_sum fun c hc ↦ mul_le_mul (hrow c hc) ((hNvle c).trans
          (sum_le_sum fun c' hc' ↦ mul_le_mul_of_nonneg_left (hNule c' hc') (by positivity)))
          (Real.sqrt_nonneg _) (by positivity)
    _ = A * c_K * b_g * ∑ c ∈ T, ∑ c' ∈ T, ∑ z ∈ T, Real.exp (-(a₁ * D y c)) *
          Real.exp (-(lamK * D c c')) * Real.exp (-(r_B * D z c')) * Nw z := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun c' _ ↦ ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ ↦ by ring
    _ ≤ A * c_K * b_g * (layerSumConst (Fintype.card ι) L μ ^ 2 *
          ∑ z ∈ T, Real.exp (-(μ * D y z)) * Nw z) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = _ := by
        rw [sum_filter_of_ne fun z _ h ↦ by
          by_contra hz
          exact h (by rw [hNw0 z (by simpa [hT] using hz), mul_zero])]
        simp only [A]
        ring

end Rows

/-! ### The rows of the line mass (rs17 (27.4)) -/

section Mass

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The decidable equality of the coarse bonds, named: it keeps the instances of the matrices on
the coarse bonds below the instance size bound. -/
local instance instDecidableEqLevelBondRows {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} : DecidableEq (LevelBond S L k Ω) :=
  inferInstance

omit [LinearOrder ι] [DecidableEq κ] in
/-- **A line sum of a `1`-form carried by one bond**: if `v` vanishes off the bond `(x, ν)`, then
`‖(Q_j v)(y, μ)‖ ≤ L^j ‖v(x, ν)‖`, for every unitary field (each line meets the bond at most once
for each of its `L^j` steps). -/
theorem norm_levelLineSum_le_of_bond [DecidableEq ι] (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {v : ((ι → ZMod n) × ι) × κ → ℂ}
    {x : ι → ZMod n} {ν : ι} (hv : ∀ b, v b ≠ 0 → b.1 = (x, ν)) (y : ι → ZMod n) (μ : ι) :
    ‖levelLineSum o L j U v y μ‖ ≤ (L : ℝ) ^ j * ‖euclideanField v (x, ν)‖ := by
  have hzero : ∀ p : (ι → ZMod n) × ι, p ≠ (x, ν) → euclideanField v p = 0 := fun p hp ↦ by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, PiLp.zero_apply]
    by_contra h
    exact hp (hv (p, i) h)
  unfold levelLineSum
  calc ‖∑ x₀ ∈ univ.filter (fun x₀ ↦ blockCorner L j x₀ = y), ∑ t ∈ range (L ^ j),
        ((blockTransport o L j U x₀ * lineTransport U x₀ μ t : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField v (x₀ + t • (Pi.single μ 1 : ι → ZMod n), μ))‖
      ≤ ∑ x₀ ∈ univ.filter (fun x₀ ↦ blockCorner L j x₀ = y), ∑ t ∈ range (L ^ j),
          ‖euclideanField v (x₀ + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun x₀ _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun t _ ↦ le_of_eq (Unitary.norm_map _ _)))
    _ = ∑ t ∈ range (L ^ j), ∑ x₀ ∈ univ.filter (fun x₀ ↦ blockCorner L j x₀ = y),
          ‖euclideanField v (x₀ + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ := sum_comm
    _ ≤ ∑ _t ∈ range (L ^ j), ‖euclideanField v (x, ν)‖ := by
        refine sum_le_sum fun t _ ↦ ?_
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
          norm_nonneg _).trans ?_
        rw [← Equiv.sum_comp (Equiv.addRight (t • (Pi.single μ 1 : ι → ZMod n))).symm]
        simp only [Equiv.coe_addRight, Equiv.addRight_symm, neg_add_cancel_right]
        rw [sum_eq_single x fun p _ hp ↦ by rw [hzero (p, μ) fun h ↦ hp (Prod.ext_iff.1 h).1,
          norm_zero] ]
        · by_cases hμ : μ = ν
          · rw [hμ]
          · rw [hzero (x, μ) fun h ↦ hμ (Prod.ext_iff.1 h).2, norm_zero]
            exact norm_nonneg _
        · exact fun h ↦ absurd (mem_univ x) h
    _ = (L : ℝ) ^ j * ‖euclideanField v (x, ν)‖ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **A bond column of the normalised line mass** (rs17 (27.4): the entry of `Y` read by one fine
component is at most `m_y^{-d/2}`): the block of `Y = W^{1/2} Q S` between the rows of a bond `c`
of the levels and the single bond `(x, ν)` has norm at most `√a ℓ(x)^{-d/2}`, for every unitary
field (`Q` reads `(x, ν)` at most `L^j` times, `ℓ(x) ≤ L^j` on the read patch). -/
theorem blockNorm_lineMass_bond_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ}
    (ha : 0 ≤ a) (c : LevelBond S L k Ω) (x : ι → ZMod n) (ν : ι) :
    blockNorm (fun r : LevelBond S L k Ω × κ ↦
        (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        levelLineSumMatrix S o L k Ω U *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
      (Sum.inr c) (Sum.inl (x, ν)) ≤
      √a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set j : ℕ := (c.1.1.1 : ℕ)
  have hjk : j ≤ k := Nat.le_of_lt_succ c.1.1.1.2
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hb := c.2
  have hℓ := layerScale_pos (n := n) (k := k) (Ω := Ω) hL x
  have hm : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by linarith) j
  refine Matrix.l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (by positivity)
    fun g f hg hf ↦ ?_
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
    levelLineSumMatrix S o L k Ω U *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))
  have hf' : ∀ b, f b ≠ 0 → b.1 = (x, ν) := fun b hb' ↦ Sum.inl_injective (hf b hb')
  have hg' : ∀ r, g r ≠ 0 → r.1 = c := fun r hr ↦ Sum.inr_injective (hg r hr)
  -- the rows of `Y f` over `c`
  have hYf : ∀ i, (Y *ᵥ f) (c, i) = ((√(levelBondWeight (Fintype.card ι) L j a) : ℝ) : ℂ) *
      levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) c.1.1.2 c.1.2 i := by
    intro i
    have hd : (diagonal fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) *ᵥ f =
        fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b := funext fun b ↦ mulVec_diagonal _ _ _
    simp only [Y, ← mulVec_mulVec, hd]
    rw [mulVec_diagonal, levelLineSumMatrix_mulVec]
  set F := √(∑ b, ‖f b‖ ^ 2)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hW0 : 0 ≤ levelBondWeight (Fintype.card ι) L j a := by unfold levelBondWeight; positivity
  -- the line sum of `ℓ f` at `c`
  have hline : √(levelBondWeight (Fintype.card ι) L j a) *
      ‖levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) c.1.1.2 c.1.2‖ ≤
        √a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * F := by
    by_cases hpatch : blockCorner L j x = c.1.1.2 ∨ blockCorner L j x =
        c.1.1.2 + (L ^ j) • (Pi.single c.1.2 1 : ι → ZMod n)
    · have hlx : layer k Ω x ≤ j := by
        rcases hpatch with h | h
        · exact hb.2.1 x h
        · exact hb.2.2.1 x h
      have hsx : layerScale L k Ω x ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL1 hlx
      have h1 := norm_levelLineSum_le_of_bond o L j U (v := fun b ↦
        (layerScale L k Ω b.1.1 : ℂ) * f b) (x := x) (ν := ν) (fun b h ↦ hf' b
          (right_ne_zero_of_mul h)) c.1.1.2 c.1.2
      have h2 : ‖euclideanField (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ) * f b) (x, ν)‖ ≤ layerScale L k Ω x * F := by
        have : euclideanField (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ) * f b) (x, ν) =
            (layerScale L k Ω x : ℂ) • euclideanField f (x, ν) := by
          ext i
          simp [euclideanField]
        rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
        refine mul_le_mul_of_nonneg_left ?_ hℓ.le
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        simp only [euclideanField, PiLp.toLp_apply]
        rw [Fintype.sum_prod_type (fun b ↦ ‖f b‖ ^ 2)]
        exact single_le_sum (f := fun p ↦ ∑ i, ‖f (p, i)‖ ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ (x, ν))
      have h3 : √(levelBondWeight (Fintype.card ι) L j a) * ((L : ℝ) ^ j * layerScale L k Ω x) ≤
          √a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
        have hsxd : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hℓ _)
        have hm4 : √(((L : ℝ) ^ j) ^ (Fintype.card ι + 4)) =
            √(((L : ℝ) ^ j) ^ Fintype.card ι) * ((L : ℝ) ^ j) ^ 2 := by
          rw [pow_add, Real.sqrt_mul (pow_nonneg hm.le _), show ((L : ℝ) ^ j) ^ 4 =
            (((L : ℝ) ^ j) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        have hmd : √(layerScale L k Ω x ^ Fintype.card ι) ≤ √(((L : ℝ) ^ j) ^ Fintype.card ι) :=
          Real.sqrt_le_sqrt (pow_le_pow_left₀ hℓ.le hsx _)
        rw [levelBondWeight, Real.sqrt_div' _ (pow_nonneg hm.le _), hm4]
        rw [show √a / (√(((L : ℝ) ^ j) ^ Fintype.card ι) * ((L : ℝ) ^ j) ^ 2) *
            ((L : ℝ) ^ j * layerScale L k Ω x) = √a / √(((L : ℝ) ^ j) ^ Fintype.card ι) *
              (layerScale L k Ω x / (L : ℝ) ^ j) by field_simp]
        calc √a / √(((L : ℝ) ^ j) ^ Fintype.card ι) * (layerScale L k Ω x / (L : ℝ) ^ j)
            ≤ √a / √(((L : ℝ) ^ j) ^ Fintype.card ι) * 1 := by
              gcongr
              exact (div_le_one hm).2 hsx
          _ ≤ √a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
              rw [mul_one, div_eq_mul_inv]
              gcongr
      calc √(levelBondWeight (Fintype.card ι) L j a) *
            ‖levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) c.1.1.2 c.1.2‖
          ≤ √(levelBondWeight (Fintype.card ι) L j a) * ((L : ℝ) ^ j * (layerScale L k Ω x * F)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hm.le))
              (Real.sqrt_nonneg _)
        _ = √(levelBondWeight (Fintype.card ι) L j a) * ((L : ℝ) ^ j * layerScale L k Ω x) * F := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hF0
    · have h0 : levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) c.1.1.2 c.1.2 =
          levelLineSum o L j U 0 c.1.1.2 c.1.2 := by
        refine levelLineSum_congr_of_patch o hL hLn U fun w hw i ↦ ?_
        have hfw : f ((w, c.1.2), i) = 0 := by
          by_contra h
          have hwx : w = x := (Prod.ext_iff.1 (hf' _ h)).1
          rw [hwx] at hw
          exact hpatch hw
        simp [hfw]
      have h00 : levelLineSum o L j U (0 : ((ι → ZMod n) × ι) × κ → ℂ) c.1.1.2 c.1.2 = 0 := by
        simp [levelLineSum, euclideanField, ← Pi.zero_def, WithLp.toLp_zero]
      rw [h0, h00, norm_zero, mul_zero]
      positivity
  -- the form against `g`
  have hsum : star g ⬝ᵥ (Y *ᵥ f) = ∑ i, star (g (c, i)) * (Y *ᵥ f) (c, i) := by
    rw [dotProduct, Fintype.sum_prod_type, sum_eq_single c (fun c' _ hc' ↦ sum_eq_zero
      fun i _ ↦ by
        have : g (c', i) = 0 := by
          by_contra h
          exact hc' (hg' (c', i) h)
        rw [Pi.star_apply, this, star_zero, zero_mul]) (by simp)]
    rfl
  have hY2 : √(∑ i, ‖(Y *ᵥ f) (c, i)‖ ^ 2) = √(levelBondWeight (Fintype.card ι) L j a) *
      ‖levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) c.1.1.2 c.1.2‖ := by
    simp only [hYf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _), EuclideanSpace.norm_eq]
  have hg2 : √(∑ i, ‖g (c, i)‖ ^ 2) ≤ √(∑ r, ‖g r‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type (fun r ↦ ‖g r‖ ^ 2)]
    exact single_le_sum (f := fun c' ↦ ∑ i, ‖g (c', i)‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ c)
  rw [hsum]
  calc ‖∑ i, star (g (c, i)) * (Y *ᵥ f) (c, i)‖
      ≤ ∑ i, ‖g (c, i)‖ * ‖(Y *ᵥ f) (c, i)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_star]))
    _ ≤ √(∑ i, ‖g (c, i)‖ ^ 2) * √(∑ i, ‖(Y *ᵥ f) (c, i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ r, ‖g r‖ ^ 2) * (√a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * F) := by
        rw [hY2]
        exact mul_le_mul hg2 hline (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **rs17 (27.4): the rows of the actual line mass**: under the separation `4 d L ≤ ϱ`, for every
unitary field, coupling `a ≥ 0` and rate `μ ≥ 0`, the row of `S M S`, `M = Q* W Q` the line mass
of the operator of the `1`-forms, at the bond `(x, ν)` maps a `1`-form `w` to a colour vector of
norm at most `m_∞ ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `m_∞ = 8 d a e^{2 μ R_Q}`,
`R_Q = 4 d L + 4`, `y` the corner of `x` and `w_z` the coordinates of `w` on the bonds based in
the cell of `z`: a fine component is read by at most `4 d` rows, each with entry at most
`√a ℓ(x)^{-d/2}` (`blockNorm_lineMass_bond_le`), each row has blocks at most `√a`
(`blockNorm_lineMass_le`) and reads only cells within `2 R_Q` of `y`. The proof gives `4 d` for
the printed `8 d`. -/
theorem norm_euclideanField_scale_lineMass_scale_mulVec_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a) {μ : ℝ}
    (hμ : 0 ≤ μ) (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω U)ᴴ *
          diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x
  set Y := diagonal (fun r : LevelBond univ L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
    levelLineSumMatrix univ o L k Ω U *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hstar (t : ℝ) : star (t : ℂ) = t := Complex.conj_ofReal t
  have hYY : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      ((levelLineSumMatrix univ o L k Ω U)ᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω U) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) = Yᴴ * Y := by
    have hW : diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold levelBondWeight; positivity)]
    rw [hYdef, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
      diagonal_conjTranspose, hW]
    simp only [Pi.star_def, hstar, Matrix.mul_assoc]
  rw [hYY, ← mulVec_mulVec, norm_euclideanField_eq_sqrt_sum_filter]
  set u := Y *ᵥ w
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Nu : LevelBond univ L k Ω → ℝ := fun c ↦ √(∑ r ∈ univ.filter
    (fun r : LevelBond univ L k Ω × κ ↦ r.1 = c), ‖u r‖ ^ 2) with hNu
  set sx := (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹
  set E := Real.exp (2 * μ * (4 * Fintype.card ι * L + 4))
  -- the bonds reading `(x, ν)` and the cells read by a bond
  set Rx := univ.filter fun c : LevelBond univ L k Ω ↦ blockCorner L c.1.1.1 x = c.1.1.2 ∨
    blockCorner L c.1.1.1 x = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)
    with hRx
  set T : LevelBond univ L k Ω → Finset (ι → ZMod n) := fun c ↦
    (univ.filter fun w ↦ blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)).image (layerCorner L k Ω)
    with hT
  -- step 1: the bond row of `Y*`
  have h1 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
    (fun b : ((ι → ZMod n) × ι) × κ ↦ (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
    (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Yᴴ u (Sum.inl (x, ν))
  simp only [Sum.inl.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
    Real.sqrt_zero, mul_zero, sum_const_zero, zero_add, Sum.inr.injEq,
    Matrix.l2_blockNorm_conjTranspose] at h1
  refine h1.trans ?_
  -- the blocks vanish off the bonds reading `(x, ν)` and off the cells read by a bond
  have hzeroB : ∀ c, c ∉ Rx → blockNorm (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
      (Sum.inr c) (Sum.inl (x, ν)) = 0 := fun c hc ↦ by
    refine Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_
    have hrc : r.1 = c := Sum.inr_injective hr
    have hbx : b.1 = (x, ν) := Sum.inl_injective hb
    rw [hYdef, mul_diagonal, diagonal_mul, levelLineSumMatrix_apply_eq_zero o hgeom U r b ?_,
      mul_zero, zero_mul]
    rintro ⟨-, hw⟩
    subst hrc
    rw [show b.1.1 = x from (Prod.ext_iff.1 hbx).1] at hw
    exact hc (mem_filter.2 ⟨mem_univ _, hw⟩)
  have hzeroC : ∀ c z, z ∉ T c → blockNorm (fun r : LevelBond univ L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Y
      (Sum.inr c) (Sum.inl z) = 0 := fun c z hz ↦ by
    refine Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_
    have hrc : r.1 = c := Sum.inr_injective hr
    have hbz : layerCorner L k Ω b.1.1 = z := Sum.inl_injective hb
    rw [hYdef, mul_diagonal, diagonal_mul, levelLineSumMatrix_apply_eq_zero o hgeom U r b ?_,
      mul_zero, zero_mul]
    rintro ⟨-, hw⟩
    subst hrc
    exact hz (mem_image.2 ⟨b.1.1, mem_filter.2 ⟨mem_univ _, hw⟩, hbz⟩)
  -- the coarse coordinates of `u = Y w`
  have hNu' : ∀ c, Nu c ≤ ∑ z ∈ T c, √a * Nw z := fun c ↦ by
    have h2 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
      (fun r : LevelBond univ L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond univ L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond univ L k Ω)) Y w
      (Sum.inr c)
    simp only [Sum.inr.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
      Real.sqrt_zero, mul_zero, sum_const_zero, add_zero, Sum.inl.injEq] at h2
    refine h2.trans ?_
    rw [← sum_subset (subset_univ (T c)) fun z _ hz ↦ by rw [hzeroC c z hz, zero_mul]]
    exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (blockNorm_lineMass_le o hgeom U ha _ _)
      (Real.sqrt_nonneg _)
  -- the distance from `y` to a cell read by a bond reading `(x, ν)`
  have hdist : ∀ c ∈ Rx, ∀ z ∈ T c, D y z ≤ 2 * (4 * Fintype.card ι * L + 4) := by
    intro c hc z hz
    have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
    have hx' := (mem_filter.1 hc).2
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hz
    have hw'' := (mem_filter.1 hw').2
    have hlw := (layer_mem_of_isLevelBond hgeom hϱ hsep hjk c.2 hw'').2
    have hz' : blockCorner L c.1.1.1 (layerCorner L k Ω w') = c.1.1.2 ∨
        blockCorner L c.1.1.1 (layerCorner L k Ω w') =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
      rwa [blockCorner_layerCorner_of_layer_le hL hlw]
    have hd1 := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk c.2 hx').2
    have hd2 := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk c.2 hz').2
    have hd3 : layerDist 𝕋 (L : ℝ) k Ω y x ≤ Fintype.card ι :=
      layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
    have ht1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' y x
      (layerCorner L k Ω w')
    have ht2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' x
      (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
      (layerCorner L k Ω w')
    have hcomm := layerDist_comm (k := k) (Ω := Ω) (G := 𝕋) hL0' x
      (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    have hdL : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have : (Fintype.card ι : ℝ) ≤ Fintype.card ι * L := le_mul_of_one_le_right (by positivity) hL1
    simp only [hDdef]
    linarith
  -- the number of bonds reading `(x, ν)`
  have hcard : (Rx.card : ℝ) ≤ 4 * Fintype.card ι := by
    have h := card_filter_levelBond_reads_le (S := univ) hgeom hϱ hsep y
    have hsub : Rx ⊆ univ.filter fun c : LevelBond univ L k Ω ↦ ∃ w, layerCorner L k Ω w = y ∧
        (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) := fun c hc ↦
      mem_filter.2 ⟨mem_univ _, x, rfl, (mem_filter.1 hc).2⟩
    exact_mod_cast (card_le_card hsub).trans h
  -- assembly
  have hsx : 0 ≤ sx := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hE1 : 0 ≤ E := (Real.exp_pos _).le
  have hNw0 : ∀ z, 0 ≤ Nw z := fun z ↦ Real.sqrt_nonneg _
  set Sw := ∑ z, Real.exp (-(μ * D y z)) * Nw z
  have hSw : 0 ≤ Sw := sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hNw0 z)
  have hcell : ∀ c ∈ Rx, ∑ z ∈ T c, √a * Nw z ≤ √a * (E * Sw) := fun c hc ↦ by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [mul_sum]
    refine (sum_le_sum fun z hz ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun z _ _ ↦ mul_nonneg hE1 (mul_nonneg (Real.exp_pos _).le (hNw0 z)))
    have hd := hdist c hc z hz
    calc Nw z = Real.exp (2 * μ * (4 * Fintype.card ι * L + 4) + -(μ * D y z)) *
          Nw z * Real.exp (μ * D y z - 2 * μ * (4 * Fintype.card ι * L + 4)) := by
          rw [mul_comm _ (Nw z), mul_assoc, ← Real.exp_add]
          ring_nf
          rw [Real.exp_zero, mul_one]
      _ ≤ Real.exp (2 * μ * (4 * Fintype.card ι * L + 4) + -(μ * D y z)) * Nw z * 1 := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hd hμ]
      _ = E * (Real.exp (-(μ * D y z)) * Nw z) := by
          rw [mul_one, Real.exp_add]
          ring
  calc ∑ c, blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
        (Sum.inr c) (Sum.inl (x, ν)) * Nu c
      = ∑ c ∈ Rx, blockNorm (fun r : LevelBond univ L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond univ L k Ω)) Y
        (Sum.inr c) (Sum.inl (x, ν)) * Nu c :=
        (sum_subset (subset_univ Rx) fun c _ hc ↦ by rw [hzeroB c hc, zero_mul]).symm
    _ ≤ ∑ _c ∈ Rx, √a * sx * (√a * (E * Sw)) := sum_le_sum fun c hc ↦
        mul_le_mul (blockNorm_lineMass_bond_le o hgeom U ha c x ν) ((hNu' c).trans (hcell c hc))
          (Real.sqrt_nonneg _) (by positivity)
    _ = Rx.card * (a * sx * E * Sw) := by
        rw [sum_const, nsmul_eq_mul, show √a * sx * (√a * (E * Sw)) =
          (√a * √a) * sx * E * Sw by ring, Real.mul_self_sqrt ha]
    _ ≤ 4 * Fintype.card ι * (a * sx * E * Sw) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 8 * Fintype.card ι * a * E * sx * Sw := by
        have : 0 ≤ a * sx * E * Sw := by positivity
        nlinarith [this]

end Mass

/-! ### The componentwise scalar cell mass and the row bound (27.5) -/

section Nonlocal

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The scalar cell mass at `U = 1`**: `(Q'* W Q')((x, i), (z, j)) = [i = j] [x, z in one cell]
W(c)`, `Q'` the cell sums and `W = cellWeight` of the cell. -/
theorem cellMass_one_apply (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ)
    (r s : (ι → ZMod n) × κ) :
    ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) *
        layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) r s =
      if r.2 = s.2 ∧ layerCorner L k Ω r.1 = layerCorner L k Ω s.1 then
        ((cellWeight L k Ω a (layerCorner L k Ω r.1) : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, layerCellSumMatrix_one_apply_colour]
  rw [Fintype.sum_prod_type, sum_eq_single (layerCorner L k Ω r.1) (fun c _ hc ↦
    sum_eq_zero fun j _ ↦ by simp [Ne.symm hc]) (by simp)]
  rw [sum_eq_single r.2 (fun j _ hj ↦ by simp [hj]) (by simp)]
  by_cases h1 : r.2 = s.2
  · by_cases h2 : layerCorner L k Ω r.1 = layerCorner L k Ω s.1
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

/-- **rs17 (27.4), the scalar cell mass**: the row at the bond `(x, ν)` of `S M_s S`, `M_s` the
componentwise scalar cell mass `[ν = ν'] (Q'* W_a Q')` (coupling `a ≥ 0`), maps a `1`-form `w`
to a colour vector of norm at most `a ℓ(x)^{-d/2} ‖w_y‖`, `y` the corner of `x` (rs17:
`‖e_x* S M_s S P_z‖ = m_y^{-d/2}` for `z = y` at `a = 1`, and `0` otherwise). -/
theorem norm_euclideanField_scale_cellMass_scale_mulVec_le (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 ≤ a) (w : ((ι → ZMod n) × ι) × κ → ℂ)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
            layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
            (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = layerCorner L k Ω x), ‖w b‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  set y := layerCorner L k Ω x
  set C := univ.filter fun z : ι → ZMod n ↦ layerCorner L k Ω z = y
  set W := cellWeight L k Ω a y
  have hℓ := layerScale_pos (n := n) (k := k) (Ω := Ω) hL x
  have hℓy : layerScale L k Ω y = layerScale L k Ω x := layerScale_layerCorner hgeom x
  have hW0 : 0 ≤ W := by
    simp only [W, cellWeight]
    exact div_nonneg ha (pow_nonneg (layerScale_pos hL _).le _)
  -- the row as a sum over the cell of `x`
  have hrow : euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
            layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
            (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν) = ∑ z ∈ C, ((layerScale L k Ω x ^ 2 * W : ℝ) : ℂ) • euclideanField w (z, ν) := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_diagonal,
      diagonal_mul, of_apply, cellMass_one_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_eq_single ν (fun ν' _ hν' ↦ sum_eq_zero fun j _ ↦ by simp [Ne.symm hν'])
      (by simp), sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    by_cases hz : layerCorner L k Ω z = y
    · have hℓz : layerScale L k Ω z = layerScale L k Ω x := by
        rw [← layerScale_layerCorner hgeom z, hz, hℓy]
      simp only [hz, y, ↓reduceIte, and_self, hℓz, W]
      push_cast
      ring
    · simp only [hz, ↓reduceIte]
      have : ¬ (layerCorner L k Ω x = layerCorner L k Ω z) := fun h ↦ hz h.symm
      simp [this]
  rw [hrow]
  have hcard : (C.card : ℝ) = layerScale L k Ω x ^ Fintype.card ι := by
    rw [← hℓy]
    exact card_filter_layerCorner_eq hL hgeom.pow_dvd hgeom.nested hgeom.block
      (layerCorner_layerCorner hL hgeom.nested hgeom.block x)
  have hfib : ∑ z ∈ C, ‖euclideanField w (z, ν)‖ ^ 2 ≤ ∑ b ∈ univ.filter
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = y), ‖w b‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, euclideanField]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · exact single_le_sum (f := fun μ ↦ ∑ i, ‖w ((z, μ), i)‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)
    · simp
  have hsx : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos hℓ _)
  calc ‖∑ z ∈ C, ((layerScale L k Ω x ^ 2 * W : ℝ) : ℂ) • euclideanField w (z, ν)‖
      ≤ ∑ z ∈ C, layerScale L k Ω x ^ 2 * W * ‖euclideanField w (z, ν)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun z _ ↦ by
          rw [norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (pow_nonneg hℓ.le 2) hW0)]))
    _ = layerScale L k Ω x ^ 2 * W * ∑ z ∈ C, 1 * ‖euclideanField w (z, ν)‖ := by
        rw [mul_sum]
        simp
    _ ≤ layerScale L k Ω x ^ 2 * W * (√(∑ _z ∈ C, (1 : ℝ) ^ 2) *
          √(∑ z ∈ C, ‖euclideanField w (z, ν)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ ≤ layerScale L k Ω x ^ 2 * W * (√(layerScale L k Ω x ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = y),
            ‖w b‖ ^ 2)) := by
        rw [show ∑ _z ∈ C, (1 : ℝ) ^ 2 = C.card by simp, hcard]
        gcongr
    _ = _ := by
        simp only [W, cellWeight, hℓy]
        rw [pow_add]
        field_simp
        rw [Real.sq_sqrt (pow_nonneg hℓ.le _)]

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- The colour vector of a sum of fields is the sum of the colour vectors. -/
theorem euclideanField_add {P : Type*} (u v : P × κ → ℂ) (p : P) :
    euclideanField (u + v) p = euclideanField u p + euclideanField v p := rfl

/-- **The `P - M` part of rs17 (27.5)** (the majorant of `(P - M) G f` used for (27.10)): under
the hypotheses of `norm_euclideanField_scale_landau_mulVec_le` (scalar coupling `1`) and the
separation `4 d L ≤ ϱ`, the row at the bond `(x, ν)` of `S (P - M) S`, `P = d₀ (I - R) d₀*`,
`M = Q* W_a Q` the line mass at the coupling `a ≥ 0`, maps a `1`-form `w` to a colour vector of norm
at most `(p_∞ + m_∞) ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`: rows (27.3) and (27.4). -/
theorem norm_euclideanField_scale_landau_sub_lineMass_mulVec_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {c_p δ c_K lamK b_g r_B μ : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    (hp : ∀ c, layerCorner L k Ω c = c → ∀ (x : ι → ZMod n) (ν : ι),
      |((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single ν 1) -
        ((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) x| ≤
        c_p * layerScale L k Ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) c)))
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
            (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    {a : ℝ} (ha : 0 ≤ a) (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (1 - multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ -
          (levelLineSumMatrix univ o L k Ω 1)ᴴ *
            diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 +
        8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4))) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hP := norm_euclideanField_scale_landau_mulVec_le o hgeom one_pos hϱ hsep hcp hcK hbg hμ hδ
    hθ hlamK hrB hcond hp hJ hB w x ν
  have hM := norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep 1 ha hμ.le w x ν
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_mulVec, euclideanField_sub]
  simp only [Matrix.mul_assoc] at hP hM ⊢
  exact (norm_sub_le _ _).trans ((add_le_add hP hM).trans (le_of_eq (by ring)))

/-- **Reduction of rs17 (27.5) to (27.1) and the block bounds of (25.1)**: under the hypotheses of
`norm_euclideanField_scale_landau_mulVec_le` (scalar coupling `1`, rs17 §25.1) and the separation
`4 d L ≤ ϱ`, the row at the bond `(x, ν)` of `S V' S`, `V' = P - M + M_s` (`P = d₀ (I - R) d₀*`,
`M = Q* W_a Q` the line mass at the coupling `a ≥ 0`, `M_s` the componentwise scalar cell mass at
coupling `1`), maps a `1`-form `w` to a colour vector of norm at most
`v_∞ ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `v_∞ = p_∞ + m_∞ + 1`,
`p_∞ = c_p L^{(d+4)/2} c_K b_g κ_μ²`, `m_∞ = 8 d a e^{2 μ R_Q}`: rows (27.3), (27.4) and the cell
mass (`norm_euclideanField_scale_cellMass_scale_mulVec_le`); the `P - M` part is
`norm_euclideanField_scale_landau_sub_lineMass_mulVec_le`. -/
theorem norm_euclideanField_scale_nonlocal_mulVec_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {c_p δ c_K lamK b_g r_B μ : ℝ} (hcp : 0 ≤ c_p) (hcK : 0 ≤ c_K) (hbg : 0 ≤ b_g)
    (hμ : 0 < μ) (hδ : 8 * μ ≤ δ)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2)
    (hlamK : 2 * μ ≤ lamK) (hrB : 2 * μ ≤ r_B)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1))
    (hp : ∀ c, layerCorner L k Ω c = c → ∀ (x : ι → ZMod n) (ν : ι),
      |((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) (x + Pi.single ν 1) -
        ((flatMultiscaleOperator L k Ω 1)⁻¹ *ᵥ fun z ↦
          if layerCorner L k Ω z = c then 1 else 0) x| ≤
        c_p * layerScale L k Ω x * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) c)))
    (hJ : ∀ c c' : ι → ZMod n,
      blockNorm (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
          (cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
            (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          diagonal (fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) c c' ≤
        c_K * Real.exp (-(lamK * layerDist 𝕋 (L : ℝ) k Ω c c')))
    (hB : ∀ y c : ι → ZMod n, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun i : CornerIndex L k Ω univ κ ↦ i.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *
          (averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1))ᴴ *
          diagonal fun i : CornerIndex L k Ω univ κ ↦
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) y c ≤
        b_g * Real.exp (-(r_B * layerDist 𝕋 (L : ℝ) k Ω y c)))
    {a : ℝ} (ha : 0 ≤ a) (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            Subtype.val *
          (1 - multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1) *
          ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ -
          (levelLineSumMatrix univ o L k Ω 1)ᴴ *
            diagonal (fun r : LevelBond univ L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1 +
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
                unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
              diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) *
              layerCellSumMatrix o L k Ω 1 : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
              (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 +
        8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hPM := norm_euclideanField_scale_landau_sub_lineMass_mulVec_le o hgeom hϱ hϱL hsep hcp hcK
    hbg hμ hδ hθ hlamK hrB hcond hp hJ hB ha w x ν
  have hMs := norm_euclideanField_scale_cellMass_scale_mulVec_le o hgeom zero_le_one w x ν
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)
  set Sw := ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) * Nw z
  have hy : Nw (layerCorner L k Ω x) ≤ Sw := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun z ↦ Real.exp (-(μ * layerDist 𝕋
      (L : ℝ) k Ω (layerCorner L k Ω x) z)) * Nw z) (fun z _ ↦ mul_nonneg (Real.exp_pos _).le
        (Real.sqrt_nonneg _)) (mem_univ (layerCorner L k Ω x)))
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, add_mulVec, euclideanField_add]
  simp only [Matrix.mul_assoc] at hPM hMs ⊢
  have hs0 : 0 ≤ (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
          layerSumConst (Fintype.card ι) L μ ^ 2 +
          8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4))) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * Sw +
          1 * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * Nw (layerCorner L k Ω x) :=
        add_le_add hPM hMs
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hy hs0
        nlinarith [this]

end Nonlocal

end LatticeGauge.Multiscale
