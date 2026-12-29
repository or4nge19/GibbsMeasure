/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Kronecker
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise

/-!
# The colour structure of the multiscale operators at `U = 1`

At the trivial gauge field every operator of the multiscale chain is the one-colour operator
tensored with the identity of the colour space: the carrier's averaging operators themselves are
`q ⊗ₖ 1_κ` (no hypothesis): the axial cell sum `layerCellSumMatrix o L k Ω 1`
(`layerCellSumMatrix_one_submatrix_eq_kronecker_one`) and the line sums
`levelLineSumMatrix S o L k Ω 1` (`levelLineSumMatrix_one_submatrix_eq_kronecker_one`), and so are
the differences, the componentwise differences `∇`, the curl, `G'`, `Q' G'² Q'*`, the Landau
projection, the `1`-form operator `T = multiscaleOneFormOperator univ L k Ω 1 Q' Q a` and its
inverse, and the line covariance `Q T⁻¹ Q*`. Each statement gives ONE scalar matrix `X` for two
colour types `κ`, `κ'` (`Matrix.exists_kronecker_one_submatrix_mul`, …), so every colour block of
the chain has the same norm for every number of colours: a bound proved at one colour (`κ = Unit`)
holds with the same constants for every `κ`.

## Main statements

* `exists_multiscaleOneFormOperator_one_kronecker`: `T` relabelled is `T₀ ⊗ₖ 1` at `κ` and `κ'`;
  so are `Q T⁻¹ Q*` (`exists_lineCovariance_one_kronecker`), `H m`, `H = G Qᴴ (Q G Qᴴ)⁻¹`
  (`exists_constrainedMinimizer_mul_diagonal_one_kronecker`) and `G Q_meanᴴ`
  (`exists_inv_mul_lineMean_one_kronecker`).
* `exists_norm_sum_smul_toLp_mulVec_le_of_kronecker`: a combination of colour vectors of rows of
  such a kernel is bounded by the one-colour kernel on the source of the norms of the colour
  vectors (phases of the row): pointwise bounds transfer from one colour.
* `gradMatrix_one_submatrix_eq_kronecker_one`: the componentwise first differences `∇` are
  `∇₀ ⊗ₖ 1_κ`.
* These and the transfer lemmas of the Kronecker file
  (`Matrix.blockSchurNorm_eq_of_submatrix_eq_kronecker_one`,
  `Matrix.sum_norm_sq_le_re_star_dotProduct_mulVec_of_kronecker`,
  `Matrix.norm_star_dotProduct_mulVec_le_of_kronecker`) give the rs17 bounds at the cell sums
  constants independent of the number of colours: (25.18)–(25.22)
  (`exists_blockNorm_inv_lineCovariance_le` and its corollaries), (27.9)–(27.10)
  (`exists_norm_euclideanField_inv_multiscaleOneFormOperator_le`), (27.12), (27.13).
* `exists_norm_inv_multiscaleOneFormOperator_endpoint_le`: **rs17 (25.17)**, the four exponential
  Hilbert endpoint estimates of `G = T⁻¹`, uniformly in the volume, the depth, the domains and the
  colour type: (19.4) and (25.7) at one colour, the pairings transferred colour by colour.

## References

* rs17 `solution-r7.md`, §25, §27 (constants independent of the number of colours).
-/

@[expose] public section

open Finset Matrix

open scoped Kronecker

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The colour space of `κ'`. -/
local notation "𝔼'" => EuclideanSpace ℂ κ'

attribute [local instance] instDecidableEqLevelBondRows

/-! ### The averaging operators and the differences are `q ⊗ₖ 1` -/

section Base

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] [Fintype κ] in
/-- **The axial cell sum at `U = 1` is the one-colour cell sum tensored with `1_κ`**:
`Q' = q ⊗ₖ 1`, `q(c, y) = [y ∈ cell c]`. -/
theorem layerCellSumMatrix_one_submatrix_eq_kronecker_one [Fintype κ] (o : List ι) :
    (layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
        (Equiv.refl _).symm (Equiv.refl _).symm =
      (of fun c y : ι → ZMod n ↦ if layerCorner L k Ω y = c then (1 : ℂ) else 0) ⊗ₖ 1 :=
  submatrix_eq_kronecker_one_of_apply fun c i y j ↦ by
    simpa using layerCellSumMatrix_one_apply_colour o L k Ω (c, i) (y, j)

omit [NeZero n] in
/-- **The differences at `U = 1` are the one-colour differences tensored with `1_κ`.** -/
theorem torusDiffMatrix_one_submatrix_eq_kronecker_one :
    (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
        (Equiv.refl _).symm (Equiv.refl _).symm =
      (of fun b y ↦ torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) (b, ()) (y, ())) ⊗ₖ 1 :=
  submatrix_eq_kronecker_one_of_apply fun b i y j ↦ by
    simpa using torusDiffMatrix_one_apply (b, i) (y, j)

/-- **The componentwise first differences at `U = 1` are the one-colour differences tensored with
`1_κ`**: `∇` (`(∇ f)(μ, b) = (D f_μ)(b)`, `f_μ` the component `μ` of the `1`-form `f`) relabelled
to (row, colour) and (base bond, colour). -/
theorem gradMatrix_one_submatrix_eq_kronecker_one :
    (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦
        if r.1 = i.1.1.2 then torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (𝔼 →L[ℂ] 𝔼)) r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ).submatrix
        (Equiv.prodAssoc ι ((ι → ZMod n) × ι) κ).symm.symm
        (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := fun y : (ι → ZMod n) × ι ↦
          y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
            y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm =
      (of fun (r : ι × ((ι → ZMod n) × ι))
          (y : {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
            y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}) ↦
        if r.1 = y.1.2 then torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) (r.2, ()) (y.1.1, ())
        else 0) ⊗ₖ 1 :=
  submatrix_eq_kronecker_one_of_apply fun r i y j ↦ by
    change (if r.1 = y.1.2 then torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (𝔼 →L[ℂ] 𝔼)) (r.2, i) (y.1.1, j) else 0) = _
    rw [torusDiffMatrix_one_apply (κ := κ)]
    by_cases h : r.1 = y.1.2 <;> by_cases hij : i = j <;> simp [h, hij]

/-- **The covariant step at `U = 1` is the one-colour step tensored with `1_κ`.** -/
theorem covariantStep_one_submatrix_eq_kronecker_one (ν : ι) :
    (covariantStep (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) ν).submatrix
        (Equiv.refl _).symm (Equiv.refl _).symm =
      (of fun x y : ι → ZMod n ↦ (if y = x + Pi.single ν 1 then (1 : ℂ) else 0) -
        if y = x then 1 else 0) ⊗ₖ 1 :=
  submatrix_eq_kronecker_one_of_mulVec fun w x i ↦ by
    change (covariantStep (Pi.single · 1) _ ν *ᵥ w) (x, i) = _
    rw [covariantStep_one_mulVec]
    simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- **The curl at `U = 1` is the one-colour curl tensored with `1_κ`.** -/
theorem covariantCurlMatrix_one_submatrix_eq_kronecker_one :
    (covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
        (Equiv.refl _).symm (Equiv.refl _).symm =
      (of fun (r : (ι → ZMod n) × (ι × ι)) (b : (ι → ZMod n) × ι) ↦
        (if b.2 = r.2.2 then (if b.1 = r.1 + Pi.single r.2.1 1 then (1 : ℂ) else 0) -
          (if b.1 = r.1 then 1 else 0) else 0) -
        (if b.2 = r.2.1 then (if b.1 = r.1 + Pi.single r.2.2 1 then (1 : ℂ) else 0) -
          (if b.1 = r.1 then 1 else 0) else 0)) ⊗ₖ 1 := by
  refine submatrix_eq_kronecker_one_of_apply fun r i b j ↦ ?_
  have h₁ := apply_eq_of_submatrix_eq_kronecker_one
    (covariantStep_one_submatrix_eq_kronecker_one (n := n) (κ := κ) r.2.1) r.1 i b.1 j
  have h₂ := apply_eq_of_submatrix_eq_kronecker_one
    (covariantStep_one_submatrix_eq_kronecker_one (n := n) (κ := κ) r.2.2) r.1 i b.1 j
  simp only [Equiv.refl_symm, Equiv.refl_apply, of_apply] at h₁ h₂ ⊢
  simp only [covariantCurlMatrix, of_apply, h₁, h₂]
  split_ifs <;> simp

omit [DecidableEq κ] in
/-- The line sums of level `j` at `U = 1`, colour by colour. -/
theorem levelLineSum_one_apply (o : List ι) (L j : ℕ) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (y : ι → ZMod n) (μ : ι) (i : κ) :
    levelLineSum o L j (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) v y μ i =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ t ∈ range (L ^ j),
        v ((x + t • (Pi.single μ 1 : ι → ZMod n), μ), i) := by
  simp [levelLineSum, blockTransport, lineTransport, euclideanField]

/-- **The line sums at `U = 1` are the one-colour line sums tensored with `1_κ`**:
`Q = q ⊗ₖ 1`, `q((j, y, μ), b)` the number of `(x, t)`, `x` in the `j`-block of `y`, `t < L^j`,
with `b = (x + t e_μ, μ)`. -/
theorem levelLineSumMatrix_one_submatrix_eq_kronecker_one (S : Finset (ι → ZMod n))
    (o : List ι) :
    (levelLineSumMatrix S o L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
        (Equiv.refl _).symm (Equiv.refl _).symm =
      (of fun (r : LevelBond S L k Ω) (b : (ι → ZMod n) × ι) ↦
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L r.1.1.1 x = r.1.1.2),
          ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)),
            if b = (x + t • (Pi.single r.1.2 1 : ι → ZMod n), r.1.2) then (1 : ℂ) else 0) ⊗ₖ 1 :=
  submatrix_eq_kronecker_one_of_mulVec fun v r i ↦ by
    change (levelLineSumMatrix S o L k Ω 1 *ᵥ v) (r, i) = _
    rw [levelLineSumMatrix_mulVec, levelLineSum_one_apply]
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul,
      Equiv.refl_symm, Equiv.refl_apply]
    symm
    rw [Finset.sum_comm (s := (univ : Finset ((ι → ZMod n) × ι)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm (s := (univ : Finset ((ι → ZMod n) × ι)))]
    exact Finset.sum_congr rfl fun t _ ↦ by simp

end Base

/-! ### The operators of the chain are `X ⊗ₖ 1` at every pair of colour types -/

section Chain

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The multiscale operator of the cell sums at `U = 1` is `B₀ ⊗ₖ 1`** for the colour types
`κ` and `κ'` with one `B₀`. -/
theorem exists_multiscaleOperator_one_kronecker (o : List ι) (a : ℝ) :
    ∃ X : Matrix (ι → ZMod n) (ι → ZMod n) ℂ,
      (multiscaleOperator L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a).submatrix (Equiv.refl _).symm (Equiv.refl _).symm =
          X ⊗ₖ 1 ∧
      (multiscaleOperator L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))
        (layerCellSumMatrix o L k Ω 1) a).submatrix (Equiv.refl _).symm (Equiv.refl _).symm =
          X ⊗ₖ 1 := by
  have hD := exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ'))
  have hQ := exists_kronecker_one_of_eq
    (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) o)
    (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ') o)
  have hW := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl ((ι → ZMod n) × κ)) (eβ' := Equiv.refl ((ι → ZMod n) × κ'))
    (d := fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ))
    (d' := fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ))
    (w := fun x ↦ ((cellWeight L k Ω a x : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp only [multiscaleOperator, multiscaleOperatorW]
  exact exists_kronecker_one_submatrix_add
    (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_conjTranspose hD) hD)
    (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_conjTranspose hQ) hW)
      hQ)

/-- **`Ω₀ B Ω₀` at `U = 1` is `B₀ ⊗ₖ 1`**, the sites of `S` relabelled with their colour. -/
theorem exists_multiscaleOperatorOn_one_kronecker (S : Finset (ι → ZMod n)) (o : List ι)
    (a : ℝ) :
    ∃ X : Matrix {x // x ∈ S} {x // x ∈ S} ℂ,
      (multiscaleOperatorOn S L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 ∧
      (multiscaleOperatorOn S L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 := by
  unfold multiscaleOperatorOn
  exact exists_kronecker_one_submatrix_submatrix (exists_multiscaleOperator_one_kronecker o a)
    (f₀ := Subtype.val) (g₀ := Subtype.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

omit [NeZero n] in
/-- **The averaging `Q'` restricted to `S` at `U = 1` is `q ⊗ₖ 1`.** -/
theorem exists_averageOn_one_kronecker (S : Finset (ι → ZMod n)) (o : List ι) :
    ∃ X : Matrix {x // layerCorner L k Ω x = x ∧ x ∈ S} {x // x ∈ S} ℂ,
      (averageOn S L k Ω (layerCellSumMatrix o L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 ∧
      (averageOn S L k Ω (layerCellSumMatrix o L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼')))).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 := by
  unfold averageOn
  exact exists_kronecker_one_submatrix_submatrix
    (exists_kronecker_one_of_eq
      (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) o)
      (layerCellSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ') o))
    (f₀ := Subtype.val) (g₀ := Subtype.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- **`Q' G'² Q'*` at `U = 1` is `K₀ ⊗ₖ 1`**, the corners of `S` relabelled with their colour. -/
theorem exists_cornerGreenSq_one_kronecker (S : Finset (ι → ZMod n)) (o : List ι) (a : ℝ) :
    ∃ X : Matrix {x // layerCorner L k Ω x = x ∧ x ∈ S}
        {x // layerCorner L k Ω x = x ∧ x ∈ S} ℂ,
      (cornerGreenSq S L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm = X ⊗ₖ 1 ∧
      (cornerGreenSq S L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun x ↦ layerCorner L k Ω x = x ∧ x ∈ S)).symm = X ⊗ₖ 1 := by
  have hA := exists_averageOn_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := κ') S o
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOperatorOn_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := κ')
      S o a)
  unfold cornerGreenSq
  exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hA hG) hG) (exists_kronecker_one_submatrix_conjTranspose hA)

/-- **The Landau projection at `U = 1` is `R₀ ⊗ₖ 1`.** -/
theorem exists_multiscaleLandauProjection_one_kronecker (S : Finset (ι → ZMod n)) (o : List ι)
    (a : ℝ) :
    ∃ X : Matrix {x // x ∈ S} {x // x ∈ S} ℂ,
      (multiscaleLandauProjection S L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 ∧
      (multiscaleLandauProjection S L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))
        (layerCellSumMatrix o L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ S))).symm = X ⊗ₖ 1 := by
  have hA := exists_averageOn_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := κ') S o
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOperatorOn_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := κ')
      S o a)
  have hK := exists_kronecker_one_submatrix_inv
    (exists_cornerGreenSq_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := κ') S o a)
  unfold multiscaleLandauProjection
  exact exists_kronecker_one_submatrix_sub
    (exists_kronecker_one_submatrix_one (R := ℂ)
      (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := (· ∈ S)))
      (Equiv.prodSubtypeFstEquivSubtypeProd (β := κ') (p := (· ∈ S))))
    (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul hG (exists_kronecker_one_submatrix_conjTranspose hA)) hK)
      (exists_kronecker_one_submatrix_mul hA hG))

/-- **The `1`-form operator at `U = 1` is `T₀ ⊗ₖ 1`** (rs17 §25: `T`, `G = T⁻¹` and `J` act on
each colour as the one-colour operators), the bonds of `S` relabelled with their colour. -/
theorem exists_multiscaleOneFormOperator_one_kronecker (S : Finset (ι → ZMod n))
    (o o' : List ι) (a : ℝ) :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S}
        {y : (ι → ZMod n) × ι // y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S} ℂ,
      (multiscaleOneFormOperator S L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o' L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm =
        X ⊗ₖ 1 ∧
      (multiscaleOneFormOperator S L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o' L k Ω 1) a).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm =
        X ⊗ₖ 1 := by
  have hC := exists_kronecker_one_of_eq
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ'))
  have hD := exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ'))
  have hDv := exists_kronecker_one_submatrix_submatrix hD (f := id) (g := Subtype.val)
    (f' := id) (g' := Subtype.val) (f₀ := id) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ) (p := (· ∈ S)))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ') (p := (· ∈ S)))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hR := exists_multiscaleLandauProjection_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
    (κ' := κ') S o a
  have hQ := exists_kronecker_one_of_eq
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) S o')
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ') S o')
  have hW := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond S L k Ω × κ)) (eβ' := Equiv.refl (LevelBond S L k Ω × κ'))
    (d := fun b ↦ ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
    (d' := fun b ↦ ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
    (w := fun r ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1 a : ℝ) : ℂ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  unfold multiscaleOneFormOperator
  exact exists_kronecker_one_submatrix_submatrix
    (exists_kronecker_one_submatrix_add (exists_kronecker_one_submatrix_add
      (exists_kronecker_one_submatrix_smul _
        (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_conjTranspose hC) hC))
      (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hDv hR)
        (exists_kronecker_one_submatrix_conjTranspose hDv)))
      (exists_kronecker_one_submatrix_mul
        (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_conjTranspose hQ) hW)
        hQ))
    (f₀ := Subtype.val) (g₀ := Subtype.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- **The line sums on the bonds of `S` at `U = 1` are `q ⊗ₖ 1`**, the bonds relabelled with
their colour. -/
theorem exists_levelLineSumMatrix_one_submatrix_kronecker (S : Finset (ι → ZMod n))
    (o : List ι) :
    ∃ X : Matrix (LevelBond S L k Ω)
        {y : (ι → ZMod n) × ι // y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S} ℂ,
      ((levelLineSumMatrix S o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          Subtype.val).submatrix (Equiv.refl _).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm =
        X ⊗ₖ 1 ∧
      ((levelLineSumMatrix S o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))).submatrix id
          Subtype.val).submatrix (Equiv.refl _).symm
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm =
        X ⊗ₖ 1 :=
  exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_of_eq
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) S o)
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ') S o))
    (f := id) (g := Subtype.val) (f' := id) (g' := Subtype.val) (f₀ := id) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ')
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **The line covariance at `U = 1` is `C₀ ⊗ₖ 1`**: `Q T⁻¹ Q*` on the bonds of the levels,
`Q` the line sums, `T` the `1`-form operator of the cell sums. -/
theorem exists_lineCovariance_one_kronecker (S : Finset (ι → ZMod n)) (o o' : List ι) (a : ℝ) :
    ∃ X : Matrix (LevelBond S L k Ω) (LevelBond S L k Ω) ℂ,
      ((levelLineSumMatrix S o' L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val *
        (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω 1) a)⁻¹ *
        ((levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val)ᴴ).submatrix
          (Equiv.refl _).symm (Equiv.refl _).symm = X ⊗ₖ 1 ∧
      ((levelLineSumMatrix S o' L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))).submatrix id Subtype.val *
        (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω 1) a)⁻¹ *
        ((levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val)ᴴ).submatrix
          (Equiv.refl _).symm (Equiv.refl _).symm = X ⊗ₖ 1 := by
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := κ') S o'
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') S o o' a)
  exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul hQ hG)
    (exists_kronecker_one_submatrix_conjTranspose hQ)

/-- **The constrained minimiser at `U = 1` is `H₀ ⊗ₖ 1`**: `H m`, `H = G Qᴴ (Q G Qᴴ)⁻¹`,
`G = T⁻¹`, `m_c = L^{j(c)}`, `Q` the line sums, `T` the `1`-form operator of the cell sums. -/
theorem exists_constrainedMinimizer_mul_diagonal_one_kronecker (S : Finset (ι → ZMod n))
    (o o' : List ι) (a : ℝ) :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S}
        (LevelBond S L k Ω) ℂ,
      (constrainedMinimizer (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) a)⁻¹
          ((levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.refl _).symm = X ⊗ₖ 1 ∧
      (constrainedMinimizer (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))) a)⁻¹
          ((levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond S L k Ω × κ' ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.refl _).symm = X ⊗ₖ 1 := by
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := κ') S o'
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') S o o' a)
  have hm := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond S L k Ω × κ)) (eβ' := Equiv.refl (LevelBond S L k Ω × κ'))
    (d := fun r ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))
    (d' := fun r ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))
    (w := fun r ↦ (((L : ℝ) ^ (r.1.1.1 : ℕ) : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  unfold constrainedMinimizer
  exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hG (exists_kronecker_one_submatrix_conjTranspose hQ))
    (exists_kronecker_one_submatrix_inv (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul hQ hG)
      (exists_kronecker_one_submatrix_conjTranspose hQ)))) hm

/-- **The kernel `G Q_meanᴴ` at `U = 1` is `K₀ ⊗ₖ 1`**: `Q_mean = diag(m^{-(d+1)}) Q`, `G = T⁻¹`,
`Q` the line sums, `T` the `1`-form operator of the cell sums. -/
theorem exists_inv_mul_lineMean_one_kronecker (S : Finset (ι → ZMod n)) (o o' : List ι)
    (a : ℝ) :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S}
        (LevelBond S L k Ω) ℂ,
      ((multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) a)⁻¹ *
        ((diagonal (fun r : LevelBond S L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val)ᴴ).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.refl _).symm = X ⊗ₖ 1 ∧
      ((multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
          (levelLineSumMatrix S o' L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼' →L[ℂ] 𝔼'))) a)⁻¹ *
        ((diagonal (fun r : LevelBond S L k Ω × κ' ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix S o' L k Ω 1).submatrix id Subtype.val)ᴴ).submatrix
          (Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S)).symm
          (Equiv.refl _).symm = X ⊗ₖ 1 := by
  have hm := exists_kronecker_one_submatrix_diagonal (R := ℂ)
    (eβ := Equiv.refl (LevelBond S L k Ω × κ)) (eβ' := Equiv.refl (LevelBond S L k Ω × κ'))
    (d := fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ))
    (d' := fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ))
    (w := fun r ↦ (((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hQ := exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_submatrix_mul hm
    (exists_kronecker_one_of_eq
      (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ) S o')
      (levelLineSumMatrix_one_submatrix_eq_kronecker_one (L := L) (k := k) (Ω := Ω) (κ := κ')
        S o')))
    (f := id) (g := Subtype.val) (f' := id) (g' := Subtype.val) (f₀ := id) (g₀ := Subtype.val)
    (eα₂ := Equiv.refl _) (eα₂' := Equiv.refl _)
    (eβ₂ := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ)
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S))
    (eβ₂' := Equiv.prodSubtypeFstEquivSubtypeProd (β := κ')
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ S ∨ y.1 + Pi.single y.2 1 ∈ S))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') S o o' a)) (exists_kronecker_one_submatrix_conjTranspose hQ)

/-- On a coarse colour vector `g` at the coarse bond `c`, a kernel which is `X ⊗ₖ 1` on the bonds
of the torus is `X (·, c)` times the colour vector of `g` at `c`. -/
theorem euclideanField_mulVec_eq_smul_of_kronecker {B : Type*} [Fintype B]
    {M : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (B × κ) ℂ}
    {X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} B ℂ}
    (hM : M.submatrix (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm (Equiv.refl _).symm =
      X ⊗ₖ 1)
    {c : B} {g : B × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) (y : (ι → ZMod n) × ι) :
    euclideanField (fun b ↦ (M *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) y =
      X ⟨y, Or.inl (mem_univ _)⟩ c • (WithLp.toLp 2 fun i ↦ g (c, i) : 𝔼) := by
  ext i
  simp only [euclideanField, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  exact mulVec_apply_eq_mul_of_submatrix_eq_kronecker_one hM hg ⟨y, Or.inl (mem_univ _)⟩ i

omit [Fintype ι] [LinearOrder ι] [NeZero n] [DecidableEq κ] in
/-- The colour vector of `g` at `c` has the norm of `g` when `g` lives on `c`. -/
theorem norm_toLp_apply_eq_sqrt_sum {B : Type*} [Fintype B] {c : B} {g : B × κ → ℂ}
    (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖(WithLp.toLp 2 fun i ↦ g (c, i) : 𝔼)‖ = √(∑ r, ‖g r‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Finset.sum_eq_single c
    (fun y _ hy ↦ Finset.sum_eq_zero fun i _ ↦ ?_) (by simp)]
  by_cases h : g (y, i) = 0
  · simp [h]
  · exact absurd (hg _ h) hy

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- At one colour the colour vector of `v` at `p` has the norm of `v (p, ())`. -/
theorem norm_euclideanField_unit {X : Type*} (v : X × Unit → ℂ) (p : X) :
    ‖euclideanField v p‖ = ‖v (p, ())‖ := by
  simp [euclideanField, EuclideanSpace.norm_eq]

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- At one colour the difference of two colour vectors of `v` has the norm of the difference of
the values. -/
theorem norm_euclideanField_sub_unit {X : Type*} (v : X × Unit → ℂ) (p q : X) :
    ‖euclideanField v p - euclideanField v q‖ = ‖v (p, ()) - v (q, ())‖ := by
  simp [euclideanField, EuclideanSpace.norm_eq, ← WithLp.toLp_sub]

/-- **Transfer of row bounds from one colour.** If `M` (at `κ`) and `M₀` (at one colour) are
`X ⊗ₖ 1` for ONE `X`, columns the bonds of the torus, then for every source `f` there is a
one-colour source `f₀` whose values have the norms of the colour vectors of `f` (the phases of the
combination of rows), with every combination `∑ β x (M f)(x, ·)` of rows at most
`|∑ β x (M₀ f₀)(x)|`. -/
theorem exists_norm_sum_smul_toLp_mulVec_le_of_kronecker {α α' a : Type*} [Fintype a]
    {M : Matrix α (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ}
    {M₀ : Matrix α' (BondOn (univ : Finset (ι → ZMod n)) Unit) ℂ} {eα : α ≃ a × κ}
    {eα' : α' ≃ a × Unit}
    (hM : ∃ X : Matrix a {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      M.submatrix eα.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1 ∧
      M₀.submatrix eα'.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1)
    (β : a → ℂ) (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    ∃ f₀ : {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      (∀ z, ‖f₀ z‖ = ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1‖) ∧
      ‖∑ x, β x • (WithLp.toLp 2 fun i ↦ (M *ᵥ f) (eα.symm (x, i)) : 𝔼)‖ ≤
        ‖∑ x, β x * (M₀ *ᵥ fun b ↦ f₀ ⟨b.1.1, b.2⟩) (eα'.symm (x, ()))‖ := by
  obtain ⟨X, hX, hX'⟩ := hM
  obtain ⟨f₀, hf₀, hle⟩ := exists_norm_eq_and_norm_sum_smul_le univ
    (fun z ↦ ∑ x, β x * X x z) (fun z ↦ euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1)
  refine ⟨f₀, hf₀, ?_⟩
  have h₁ : ∑ x, β x • (WithLp.toLp 2 fun i ↦ (M *ᵥ f) (eα.symm (x, i)) : 𝔼) =
      ∑ z, (∑ x, β x * X x z) • euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1 := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, euclideanField]
    simp only [mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one hX]
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have h₂ : ∑ x, β x * (M₀ *ᵥ fun b ↦ f₀ ⟨b.1.1, b.2⟩) (eα'.symm (x, ())) =
      ∑ z, (∑ x, β x * X x z) * f₀ z := by
    simp only [mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one hX']
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [h₁, h₂]
  exact hle

/-- **Transfer of one row** (`exists_norm_sum_smul_toLp_mulVec_le_of_kronecker` at `β = δ_x`). -/
theorem exists_norm_toLp_mulVec_le_of_kronecker {α α' a : Type*} [Finite a]
    {M : Matrix α (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ}
    {M₀ : Matrix α' (BondOn (univ : Finset (ι → ZMod n)) Unit) ℂ} {eα : α ≃ a × κ}
    {eα' : α' ≃ a × Unit}
    (hM : ∃ X : Matrix a {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      M.submatrix eα.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1 ∧
      M₀.submatrix eα'.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (x : a) :
    ∃ f₀ : {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      (∀ z, ‖f₀ z‖ = ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1‖) ∧
      ‖(WithLp.toLp 2 fun i ↦ (M *ᵥ f) (eα.symm (x, i)) : 𝔼)‖ ≤
        ‖(M₀ *ᵥ fun b ↦ f₀ ⟨b.1.1, b.2⟩) (eα'.symm (x, ()))‖ := by
  classical
  cases nonempty_fintype a
  obtain ⟨f₀, hf₀, hle⟩ := exists_norm_sum_smul_toLp_mulVec_le_of_kronecker hM (Pi.single x 1) f
  exact ⟨f₀, hf₀, by simpa [Pi.single_apply, ite_smul] using hle⟩

/-- **Transfer of a difference of two rows** (`β = δ_x - δ_x'`). -/
theorem exists_norm_toLp_mulVec_sub_le_of_kronecker {α α' a : Type*} [Finite a]
    {M : Matrix α (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ}
    {M₀ : Matrix α' (BondOn (univ : Finset (ι → ZMod n)) Unit) ℂ} {eα : α ≃ a × κ}
    {eα' : α' ≃ a × Unit}
    (hM : ∃ X : Matrix a {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      M.submatrix eα.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1 ∧
      M₀.submatrix eα'.symm (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun y : (ι → ZMod n) × ι ↦ y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm = X ⊗ₖ 1)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (x x' : a) :
    ∃ f₀ : {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      (∀ z, ‖f₀ z‖ = ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1‖) ∧
      ‖(WithLp.toLp 2 fun i ↦ (M *ᵥ f) (eα.symm (x, i)) : 𝔼) -
          WithLp.toLp 2 fun i ↦ (M *ᵥ f) (eα.symm (x', i))‖ ≤
        ‖(M₀ *ᵥ fun b ↦ f₀ ⟨b.1.1, b.2⟩) (eα'.symm (x, ())) -
          (M₀ *ᵥ fun b ↦ f₀ ⟨b.1.1, b.2⟩) (eα'.symm (x', ()))‖ := by
  classical
  cases nonempty_fintype a
  obtain ⟨f₀, hf₀, hle⟩ := exists_norm_sum_smul_toLp_mulVec_le_of_kronecker hM
    (Pi.single x 1 - Pi.single x' 1) f
  exact ⟨f₀, hf₀, by
    simpa [Pi.single_apply, ite_smul, sub_smul, sub_mul, Finset.sum_sub_distrib] using hle⟩

omit [DecidableEq κ] in
/-- The one-colour source of the transfer keeps the cell of `f` and the bound `M` on its colour
vectors. -/
theorem layerCorner_eq_and_norm_euclideanField_le_of_norm_eq {c : ι → ZMod n}
    {f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M)
    {f₀ : {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} → ℂ}
    (hf₀ : ∀ z, ‖f₀ z‖ = ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) z.1‖) :
    (∀ i : BondOn (univ : Finset (ι → ZMod n)) Unit, f₀ ⟨i.1.1, i.2⟩ ≠ 0 →
      layerCorner L k Ω i.1.1.1 = c) ∧
    ∀ p, ‖euclideanField (fun b : ((ι → ZMod n) × ι) × Unit ↦
      f₀ ⟨b.1, Or.inl (mem_univ _)⟩) p‖ ≤ M := by
  refine ⟨fun i hi ↦ ?_, fun p ↦ ?_⟩
  · have h0 : euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) i.1.1 ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hf₀ ⟨i.1.1, i.2⟩]
      exact norm_ne_zero_iff.2 hi
    obtain ⟨j, hj⟩ : ∃ j, f ⟨(i.1.1, j), Or.inl (mem_univ _)⟩ ≠ 0 := by
      by_contra! h
      exact h0 (by ext j; simp [euclideanField, h j])
    exact hf _ hj
  · rw [norm_euclideanField_unit]
    exact (hf₀ ⟨p, Or.inl (mem_univ _)⟩).trans_le (hM p)

end Chain


/-! ### rs17 (25.17) with colour-free constants -/

section Endpoint

universe u

variable (ι) in
/-- **rs17 (25.17): the four exponential Hilbert endpoint estimates of the flat Green operator of
the `1`-forms**, uniformly in the volume, the depth, the domains and the colour type. For `L ≥ 1`
and `a > 0` there are `γ > 0` ((19.4), `γ = (2 (K + 1))⁻¹`) and the constants
`c_g, c_K, λ, λ_K, ϱ₀` of (25.1), such that under the hypotheses of
`exists_re_dotProduct_exp_conj_multiscaleOneFormOperator_ge` (the averaging `Q'` of the cells at
the coupling `a` with the kernel of the axial cell sums, `t ≤ t₀` of (25.13)), `G = T⁻¹`,
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a`, `∇` the componentwise first difference,
`p₀ = (c_g L κ_ν)² c_K κ_ν` (25.7), `b_t = √(1 + p₀/γ) + √d e t/√γ` (25.15), for sources
supported (at the base sites) in `F` and outputs where `t · dist(·, F) ≥ D₀`:
`|⟨g, G f⟩| ≤ (2/γ) e^{-D₀} ‖S g‖ ‖S f‖`, `|⟨J, ∇ G f⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖J‖ ‖S f‖`,
`|⟨g, G ∇* J⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖S g‖ ‖J‖`, `|⟨J₁, ∇ G ∇* J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`.
**Constants are colour-free** (rs17 §25.1): (19.4) and (25.7) at one colour
(`exists_sum_mul_norm_sq_le_gaugeFixed_one`, `exists_blockSchurNorm_landauProjection_le` at
`κ = Unit`, the reductions `norm_star_dotProduct_…_inv_multiscaleOneFormOperator_…_le` at the
cell sums); for every nonempty colour type `κ`, `T(Q') = T(cell sums)`
(`multiscaleOneFormOperator_eq_of_ker`), `G`, `∇ G`, `G ∇*` and `∇ G ∇*` are `X ⊗ₖ 1_κ` with the
one-colour `X`, and the pairings transfer colour by colour
(`Matrix.norm_star_dotProduct_mulVec_le_of_kronecker`). -/
theorem exists_norm_inv_multiscaleOneFormOperator_endpoint_le [Nonempty ι]
    {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ),
    (∀ f g : BondOn univ κ → ℂ, (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)‖ ≤
        2 / γ * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
    (∀ (f : BondOn univ κ → ℂ) (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) → (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ
        ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f))‖ ≤
        2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
    (∀ (g : BondOn univ κ → ℂ) (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
      (∀ r, J r ≠ 0 → r.2.1.1 ∈ F) → (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ
        ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J))‖ ≤
        2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
    (∀ J₁ J₂ : ι × (((ι → ZMod n) × ι) × κ) → ℂ, (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ F) →
      (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) →
      ‖star J₁ ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ) *ᵥ
        ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ
          ((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
          (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦ if r.1 = i.1.1.2 then
            torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
              r.2 (i.1.1.1, i.1.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J₂)))‖ ≤
        2 * (√(1 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  obtain ⟨K, ϱ₁, hK, Hcoer⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι Unit hL ha
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
      min (2 / (Fintype.card ι : ℝ)) 1 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱ₂, hcg, -, hcK, hlam, hlamK, -, HP⟩ :=
    exists_blockSchurNorm_landauProjection_le ι Unit hL one_pos le_rfl hsmall
  refine ⟨(2 * (K + 1))⁻¹, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, by positivity, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' hsep κ _ _ _ Q' γ' hγ' hQ hKQ
      hker t ht ht1 htν ht2 ht3 F hF D₀ ↦ ?_⟩
  -- the four estimates of one colour at the cell sums
  have hγU : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQU : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hKU := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ)
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hB₀ := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ
  have hR := multiscaleLandauProjection_eq_of_ker hgeom hQU.supp hQ₀.supp univ
    (fun x _ ↦ mem_univ _) (isUnit_multiscaleOperatorOn hgeom ha.le hγU hQU univ) hKU hB₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) fun _ ↦ Iff.rfl
  have hP := (HP ν ϱ hν hνl hνK ((le_max_right _ _).trans hϱ) hθ hcount n k Ω 1 o hgeom ho ho'
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]) hsep univ
    (fun _ _ ↦ mem_univ _)).1
  rw [← hR] at hP
  have hT : ∀ w : ((ι → ZMod n) × ι) × Unit → ℂ,
      (2 * (K + 1))⁻¹ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι →
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) +
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × Unit) *
            multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × Unit))ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × Unit ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)) := fun w ↦ by
    rw [hR]
    have h := (sum_mul_norm_sq_le_re_half_gaugeFixed_one hgeom ho ho' ha.le hK
      (Hcoer n k Ω o hgeom ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep) w).1
    refine le_of_eq_of_le ?_ h
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have h0 : layerScale L k Ω b.1.1 ≠ 0 := (layerScale_pos hgeom.one_le _).ne'
    have h1 : K + 1 ≠ 0 := by positivity
    field_simp
  have hγ : (0 : ℝ) < (2 * (K + 1))⁻¹ := by positivity
  -- `T` of `Q'` is `T` of the cell sums, which is `T₀ ⊗ₖ 1_κ`; so are `∇` and `G`
  have hQa : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγU hQa univ
  rw [multiscaleOneFormOperator_eq_of_ker hgeom hQ.supp hQa.supp univ (fun x _ ↦ mem_univ _)
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hBa
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hker]
  have hGk := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := Unit) univ o o a)
  have hD := exists_kronecker_one_of_eq
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))
  obtain ⟨X₂, hX₂, hX₂'⟩ := exists_kronecker_one_submatrix_mul hD hGk
  obtain ⟨X₃, hX₃, hX₃'⟩ :=
    exists_kronecker_one_submatrix_mul hGk (exists_kronecker_one_submatrix_conjTranspose hD)
  obtain ⟨X₄, hX₄, hX₄'⟩ := exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hD hGk) (exists_kronecker_one_submatrix_conjTranspose hD)
  obtain ⟨X₁, hX₁, hX₁'⟩ := hGk
  have e₁ : ∀ x : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
      ∑ r, ‖x r‖ ^ 2 = ∑ r, 1 * ‖x r‖ ^ 2 := fun x ↦ by simp only [one_mul]
  refine ⟨fun f g hf hg ↦ norm_star_dotProduct_mulVec_le_of_kronecker hX₁ hX₁'
      (Pα := fun i ↦ D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1)
      (Pα' := fun i ↦ D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1)
      (Pβ := fun i ↦ i.1.1.1 ∈ F) (Pβ' := fun i ↦ i.1.1.1 ∈ F) (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) (V := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2)
      (V' := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ sq_nonneg _)
      (W := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2)
      (W' := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ sq_nonneg _)
      (by positivity) (fun g₀ f₀ hg₀ hf₀ ↦ norm_star_dotProduct_inv_multiscaleOneFormOperator_le o
        hgeom hϱL hsep ha.le _ hT hγ hν hP ht ht1 htν ht2 ht3 hF hf₀ hg₀) g f hg hf,
    fun f J hf hJ ↦ ?_, fun g J hJ hg ↦ ?_, fun J₁ J₂ hJ₂ hJ₁ ↦ ?_⟩
  · rw [mulVec_mulVec, e₁ J]
    exact norm_star_dotProduct_mulVec_le_of_kronecker hX₂ hX₂'
      (Pα := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pα' := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pβ := fun i ↦ i.1.1.1 ∈ F) (Pβ' := fun i ↦ i.1.1.1 ∈ F) (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) (V := fun _ ↦ 1) (V' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
      (W := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2)
      (W' := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ sq_nonneg _)
      (by positivity) (fun J₀ f₀ hJ₀ hf₀ ↦ by
        rw [← mulVec_mulVec]
        simpa only [one_mul] using
          norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_le
          o hgeom hϱL hsep ha.le _ hT hγ hν hP ht ht1 htν ht2 ht3 hF hf₀ hJ₀) J f hJ hf
  · rw [mulVec_mulVec, e₁ J]
    exact norm_star_dotProduct_mulVec_le_of_kronecker hX₃ hX₃'
      (Pα := fun i ↦ D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1)
      (Pα' := fun i ↦ D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1)
      (Pβ := fun r ↦ r.2.1.1 ∈ F) (Pβ' := fun r ↦ r.2.1.1 ∈ F) (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) (V := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2)
      (V' := fun i ↦ layerScale L k Ω i.1.1.1 ^ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ sq_nonneg _)
      (W := fun _ ↦ 1) (W' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
      (by positivity) (fun g₀ J₀ hg₀ hJ₀ ↦ by
        rw [← mulVec_mulVec]
        simpa only [one_mul] using
          norm_star_dotProduct_inv_multiscaleOneFormOperator_componentwise_le
          o hgeom hϱL hsep ha.le _ hT hγ hν hP ht ht1 htν ht2 ht3 hF hJ₀ hg₀) g J hg hJ
  · rw [mulVec_mulVec, mulVec_mulVec, e₁ J₁, e₁ J₂]
    exact norm_star_dotProduct_mulVec_le_of_kronecker hX₄ hX₄'
      (Pα := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pα' := fun r ↦ D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1)
      (Pβ := fun r ↦ r.2.1.1 ∈ F) (Pβ' := fun r ↦ r.2.1.1 ∈ F) (fun _ _ _ h ↦ h)
      (fun _ _ _ h ↦ h) (V := fun _ ↦ 1) (V' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
      (W := fun _ ↦ 1) (W' := fun _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
      (by positivity) (fun J₀ J₀' hJ₀ hJ₀' ↦ by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        simpa only [one_mul] using
          norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_componentwise_le o
            hgeom hϱL hsep ha.le _ hT hγ hν hP ht ht1 htν ht2 ht3 hF hJ₀' hJ₀) J₁ J₂ hJ₁ hJ₂

end Endpoint

end LatticeGauge.Multiscale
