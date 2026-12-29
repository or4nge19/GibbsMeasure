/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeSlice
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SaddleDeterminant
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Class-diagonal matrices and towers

A matrix `A : Matrix α β R` is class-diagonal for class functions `f : α → Prop`, `g : β → Prop`
when `A i j = 0` whenever `f i` and `g j` differ. This file records that the class-diagonal
matrices are closed under the operations that build the Gaussian tower:

* `Matrix.mul_apply_eq_zero_of_not_iff`: products;
* `Matrix.towerConstraint_apply_eq_zero_of_not_iff`: the composed constraint of a tower whose
  steps are class-diagonal;
* `Matrix.towerSlice_apply_eq_zero_of_not_iff`: the composed slice of such a tower with
  class-diagonal slices;
* `Matrix.submatrix_mul_of_not_iff`, `Matrix.towerConstraint_submatrix_val_of_not_iff`,
  `Matrix.towerSlice_submatrix_val_of_not_iff`: the restriction of a product, of the composed
  constraint and of the composed slice to one class is built from the restrictions of the
  factors;
* `Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp`: **the normaliser of the
  restriction of a class-diagonal tower to one class is one determinant**, that of the block of the
  saddle matrix on that class, with no Faddeev–Popov normalisation of the restriction asked;
* `Matrix.towerConstraint_apply_mk_eq_ite`, `Matrix.towerSlice_apply_mk_eq_ite`,
  `Matrix.transpose_towerSlice_mul_self_apply_mk`: for fields and slice rows indexed by a site and a
  colour, **a tower whose steps and slices are colourwise on the columns of one colour has a
  colourwise composed constraint and composed slice on those columns**, given by the colour-free
  tower; the form `σ_totᵀ σ_tot` on that colour is the colour-free one;
* `Matrix.det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self`,
  `Matrix.submatrix_mul_mul_conjTranspose_of_eq_zero`,
  `Matrix.sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero`: **the neutral block of the entry
  congruence `E R Eᴴ` of a matrix on the coordinates of two levels whose blocks on two colours agree
  and do not couple is `α^{-2m} (det R_c)²`**, when the neutral rows of `E` see only those colours,
  where `E` is a multiple of a unitary.

Consumer: the splitting of the saddle matrix of the tower of `U(2)` into its `su(2)` and central
parts (`LatticeGauge.exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp`). With
equal class functions on both sides, the class-diagonal square matrices are the block-diagonal
ones of `Matrix.twoBlockTriangular_det`.
-/

@[expose] public section


namespace Matrix

/-- **A product of class-diagonal matrices is class-diagonal**: if `A i k = 0` whenever the classes
`f i` and `g k` differ and `B k j = 0` whenever `g k` and `h j` differ, then `(A * B) i j = 0`
whenever `f i` and `h j` differ. -/
theorem mul_apply_eq_zero_of_not_iff {R α β γ : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype γ] {f : α → Prop} {g : γ → Prop} {h : β → Prop} {A : Matrix α γ R}
    {B : Matrix γ β R} (hA : ∀ i k, ¬(f i ↔ g k) → A i k = 0)
    (hB : ∀ k j, ¬(g k ↔ h j) → B k j = 0) (i : α) (j : β) (hij : ¬(f i ↔ h j)) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : (f i ↔ g k)
  · rw [hB k j (fun h' ↦ hij (hk.trans h')), mul_zero]
  · rw [hA i k hk, zero_mul]

/-- **The composed constraint of a class-diagonal tower is class-diagonal.** -/
theorem towerConstraint_apply_eq_zero_of_not_iff {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] (f : ∀ j, Y j → Prop) (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (hq : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0) (k : ℕ) :
    ∀ i i', ¬(f k i ↔ f 0 i') → towerConstraint q k i i' = 0 := by
  induction k generalizing Y with
  | zero =>
    intro i i' hii'
    rw [towerConstraint_zero, one_apply_ne]
    rintro rfl
    exact hii' Iff.rfl
  | succ k ih =>
    intro i i' hii'
    rw [towerConstraint_succ]
    exact mul_apply_eq_zero_of_not_iff
      (ih (fun j ↦ f (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ hq (j + 1))) (hq 0) i i' hii'

/-- **The composed slice of a class-diagonal tower is class-diagonal**: rows of the slice of level
`j` carry the classes `g j`. -/
theorem towerSlice_apply_eq_zero_of_not_iff {Y G : ℕ → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)]
    (f : ∀ j, Y j → Prop) (g : ∀ j, G j → Prop) (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (hq : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (hσ₀ : ∀ i i', ¬(g 0 i ↔ f 0 i') → σ₀ i i' = 0) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ)
    (hσ : ∀ j i i', ¬(g (j + 1) i ↔ f (j + 1) i') → σ j i i' = 0) (k : ℕ) :
    ∀ i i', ¬(Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) i ↔ f 0 i') →
      towerSlice q σ₀ σ k i i' = 0 := by
  rintro (i | ⟨j, i⟩) i' hii'
  · exact hσ₀ i i' hii'
  · exact mul_apply_eq_zero_of_not_iff (hσ j) (towerConstraint_apply_eq_zero_of_not_iff f q hq
      (j + 1)) i i' hii'

/-- **The restriction of a product with a class-diagonal left factor to rows of one class is the
product of the restrictions**: if `A i k = 0` whenever the classes `f i` and `g k` differ, then
for every row map `r` into the class `f` and every column map `c`, `(A * B)` restricted to the
rows `r` and the columns `c` is `A` restricted to the rows `r` and the columns of class `g`, times
`B` restricted to the rows of class `g` and the columns `c`. -/
theorem submatrix_mul_of_not_iff {R α α' β β' γ : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype γ] {f : α → Prop} {g : γ → Prop} [DecidablePred g] {A : Matrix α γ R}
    (B : Matrix γ β R) (hA : ∀ i k, ¬(f i ↔ g k) → A i k = 0) {r : α' → α} (hr : ∀ i, f (r i))
    (c : β' → β) :
    (A * B).submatrix r c =
      A.submatrix r (Subtype.val : {k // g k} → γ) * B.submatrix Subtype.val c := by
  ext i j
  have h0 : ∑ k : {k // ¬g k}, A (r i) k * B k (c j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hA (r i) k fun h ↦ k.2 (h.1 (hr i)), zero_mul]
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype g,
    h0, add_zero]
  rfl

/-- **The composed constraint of the restriction of a class-diagonal tower to one class is the
restriction of its composed constraint**: for steps `q_j` with `q_j i i' = 0` whenever the classes
`f (j + 1) i` and `f j i'` differ, the tower of the steps restricted to the classes `f j` has the
composed constraint `Q_k` restricted to the classes `f k` and `f 0` (the restriction to a class;
for the reindexing of every level by permutations see `Matrix.towerConstraint_submatrix`). -/
theorem towerConstraint_submatrix_val_of_not_iff {Y : ℕ → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)]
    (f : ∀ j, Y j → Prop) [∀ j, DecidablePred (f j)] (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (hq : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0) (k : ℕ) :
    towerConstraint (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k =
      (towerConstraint q k).submatrix Subtype.val Subtype.val := by
  induction k generalizing Y with
  | zero =>
    rw [towerConstraint_zero, towerConstraint_zero]
    exact (submatrix_one _ Subtype.val_injective).symm
  | succ k ih =>
    rw [towerConstraint_succ, towerConstraint_succ,
      ih (fun j ↦ f (j + 1)) (fun j ↦ q (j + 1)) fun j ↦ hq (j + 1)]
    exact (submatrix_mul_of_not_iff (q 0) (towerConstraint_apply_eq_zero_of_not_iff
      (fun j ↦ f (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ hq (j + 1)) k) (fun i ↦ i.2)
      Subtype.val).symm

/-- **The composed slice of the restriction of a class-diagonal tower to one class is the
restriction of its composed slice**: for class-diagonal steps and slices, the composed slice of
the tower restricted to the classes `f j` of the fields and `g j` of the slice rows is the composed
slice restricted to the rows of class `g` (embedded by `Sum.map Subtype.val (Sigma.map id _)`) and
the columns of class `f 0` (for permutations of the levels see `Matrix.towerSlice_submatrix`). -/
theorem towerSlice_submatrix_val_of_not_iff {Y G : ℕ → Type*} [∀ j, Fintype (Y j)]
    [∀ j, DecidableEq (Y j)] (f : ∀ j, Y j → Prop) [∀ j, DecidablePred (f j)]
    (g : ∀ j, G j → Prop)
    (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (hq : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0)
    (σ₀ : Matrix (G 0) (Y 0) ℝ) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ)
    (hσ : ∀ j i i', ¬(g (j + 1) i ↔ f (j + 1) i') → σ j i i' = 0) (k : ℕ) :
    towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
        (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k =
      (towerSlice q σ₀ σ k).submatrix (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val))
        Subtype.val := by
  ext (i | ⟨j, i⟩) x
  · rfl
  · simp only [towerSlice, submatrix_apply, Sum.map_inr, fromRows_apply_inr, of_apply]
    rw [towerConstraint_submatrix_val_of_not_iff f q hq,
      ← submatrix_mul_of_not_iff _ (hσ j) (fun i ↦ i.2)]
    rfl

/-- **The normaliser of the restriction of a class-diagonal tower to one class is one
determinant**: for a tower whose steps `q_j`, fine form `A`, slices `σ₀`, `σ_j`, gauge directions
`D` and regulator `S` are class-diagonal (classes `f j` of the fields, `g j` of the slice rows and
the gauge parameters), with `A` symmetric, steps nondegenerate, `A D = 0`, `Q_k D = 0`,
`det (σ_tot D)` a unit and `A + σ_totᵀ σ_tot + Q_kᵀ S Q_k` positive definite, the tower restricted
to the classes `f j`, `g j` has the normaliser
`∑_{j<k} log Z^{(j)} = (n_0' - n_k')/2 log 2π - ½ log det Σ'`, where `Σ'` is the block of the saddle
matrix `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` on the indices of class `f 0`, `f k`, and
`det Σ' > 0`. The restricted gauge directions are `D' (σ'_tot D')⁻¹` with `D'` the block of `D`:
the class blocks of `σ_tot D` multiply to `det (σ_tot D)` (`Matrix.twoBlockTriangular_det`), so
`σ'_tot D'` is invertible, and no Faddeev–Popov normalisation of the restriction is asked
(`Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks`,
`Matrix.det_fromBlocks_transpose_neg_zero_pos`). -/
theorem towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp {Y G : ℕ → Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]
    (f : ∀ j, Y j → Prop) [∀ j, DecidablePred (f j)] (g : ∀ j, G j → Prop)
    [∀ j, DecidablePred (g j)] (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (hqf : ∀ j i i', ¬(f (j + 1) i ↔ f j i') → q j i i' = 0) {A : Matrix (Y 0) (Y 0) ℝ}
    (hA : Aᵀ = A) (hAf : ∀ i i', ¬(f 0 i ↔ f 0 i') → A i i' = 0) (σ₀ : Matrix (G 0) (Y 0) ℝ)
    (hσ₀ : ∀ i i', ¬(g 0 i ↔ f 0 i') → σ₀ i i' = 0) (σ : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ)
    (hσ : ∀ j i i', ¬(g (j + 1) i ↔ f (j + 1) i') → σ j i i' = 0) (k : ℕ)
    [DecidablePred (Sum.elim (f 0) (f k))] (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    {D : Matrix (Y 0) (G 0 ⊕ (Σ j : Fin k, G (j + 1))) ℝ}
    (hDf : ∀ i r, ¬(f 0 i ↔ Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) r) →
      D i r = 0)
    (hAD : A * D = 0) (hQD : towerConstraint q k * D = 0)
    (hσD : IsUnit (towerSlice q σ₀ σ k * D).det) (S : Matrix (Y k) (Y k) ℝ)
    (hSf : ∀ i i', ¬(f k i ↔ f k i') → S i i' = 0)
    (hPD : (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k +
      (towerConstraint q k)ᵀ * S * towerConstraint q k).PosDef) :
    0 < ((fromBlocks (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k) (towerConstraint q k)ᵀ
        (-towerConstraint q k) 0).toSquareBlockProp (Sum.elim (f 0) (f k))).det ∧
    towerLogNormaliser (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val)
        (fun j ↦ ((σ j).submatrix (Subtype.val : {x // g (j + 1) x} → G (j + 1)) Subtype.val)ᵀ *
          (σ j).submatrix Subtype.val Subtype.val)
        (A.submatrix Subtype.val Subtype.val +
          (σ₀.submatrix (Subtype.val : {x // g 0 x} → G 0) Subtype.val)ᵀ *
            σ₀.submatrix Subtype.val Subtype.val) k =
      ((Fintype.card {x // f 0 x} : ℝ) - Fintype.card {x // f k x}) / 2 *
          Real.log (2 * Real.pi) -
        Real.log ((fromBlocks (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k)
          (towerConstraint q k)ᵀ (-towerConstraint q k) 0).toSquareBlockProp
            (Sum.elim (f 0) (f k))).det / 2 := by
  classical
  have hQc := towerConstraint_apply_eq_zero_of_not_iff f q hqf k
  have hSc := towerSlice_apply_eq_zero_of_not_iff f g q hqf σ₀ hσ₀ σ hσ k
  have hQ' := towerConstraint_submatrix_val_of_not_iff f q hqf k
  have hS' := towerSlice_submatrix_val_of_not_iff f g q hqf σ₀ σ hσ k
  have hcl : ∀ r : {x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x},
      Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) r) := by
    rintro (r | ⟨j, r⟩)
    · exact r.2
    · exact r.2
  have hinj : Function.Injective (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
      ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) → G 0 ⊕ Σ j : Fin k, G (j + 1)) :=
    Subtype.val_injective.sumMap (Function.injective_id.sigma_map fun _ ↦ Subtype.val_injective)
  let ε : ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) ≃
      {r // Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2) r} :=
    Equiv.ofBijective (fun r ↦ ⟨_, hcl r⟩) ⟨fun a b h ↦ hinj (congrArg Subtype.val h), by
      rintro ⟨(r | ⟨j, r⟩), h⟩
      · exact ⟨Sum.inl ⟨r, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨j, ⟨r, h⟩⟩, rfl⟩⟩
  set M := towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
    D.submatrix Subtype.val (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val)) with hMd
  have hM : M = ((towerSlice q σ₀ σ k * D).toSquareBlockProp
      (Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2))).submatrix ε ε := by
    rw [hMd, hS', ← submatrix_mul_of_not_iff D hSc hcl]
    rfl
  have hdetM : IsUnit M.det := by
    have h2 := twoBlockTriangular_det (towerSlice q σ₀ σ k * D)
      (Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2)) fun i hi j hj ↦
        mul_apply_eq_zero_of_not_iff hSc hDf i j fun h ↦ hi (h.2 hj)
    rw [h2] at hσD
    rw [hM, det_submatrix_equiv_self]
    exact isUnit_of_mul_isUnit_left hσD
  have hq' : ∀ j < k, IsUnit ((q j).submatrix (Subtype.val : {x // f (j + 1) x} → Y (j + 1))
      (Subtype.val : {x // f j x} → Y j) * ((q j).submatrix Subtype.val Subtype.val)ᵀ).det := by
    intro j hj
    have h1 : (q j).submatrix (Subtype.val : {x // f (j + 1) x} → Y (j + 1))
        (Subtype.val : {x // f j x} → Y j) * ((q j).submatrix Subtype.val Subtype.val)ᵀ =
        (q j * (q j)ᵀ).toSquareBlockProp (f (j + 1)) := by
      rw [transpose_submatrix, ← submatrix_mul_of_not_iff _ (hqf j) (fun i ↦ i.2)]
      rfl
    have h2 := twoBlockTriangular_det (q j * (q j)ᵀ) (f (j + 1)) fun i hi i' hi' ↦
      mul_apply_eq_zero_of_not_iff (hqf j) (fun a b h ↦ hqf j b a fun h' ↦ h h'.symm) i i'
        fun h ↦ hi (h.2 hi')
    have h3 := hq j hj
    rw [h2] at h3
    rw [h1]
    exact isUnit_of_mul_isUnit_left h3
  have hTT : (towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k)ᵀ *
      towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k =
      ((towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k).submatrix Subtype.val Subtype.val := by
    rw [hS', submatrix_mul_of_not_iff (f := f 0)
      (g := Sum.elim (g 0) (fun r : Σ j : Fin k, G (j + 1) ↦ g (r.1 + 1) r.2))
      (A := (towerSlice q σ₀ σ k)ᵀ) (towerSlice q σ₀ σ k)
      (fun i r h ↦ hSc r i fun h' ↦ h h'.symm) (fun i : {x // f 0 x} ↦ i.2) Subtype.val]
    ext x y
    simp only [Matrix.mul_apply, submatrix_apply, transpose_apply]
    exact Fintype.sum_equiv ε _ _ fun r ↦ rfl
  have hAS : A.submatrix (Subtype.val : {x // f 0 x} → Y 0) Subtype.val +
      (towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k)ᵀ *
      towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k =
      (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k).submatrix Subtype.val Subtype.val := by
    rw [hTT]
    rfl
  have hQT : ∀ i i', ¬(f 0 i ↔ f k i') → (towerConstraint q k)ᵀ i i' = 0 :=
    fun i i' h ↦ hQc i' i fun h' ↦ h h'.symm
  have hQSQ : (towerConstraint (Y := fun j ↦ {x // f j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k)ᵀ * S.submatrix Subtype.val Subtype.val *
      towerConstraint (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k =
      ((towerConstraint q k)ᵀ * S * towerConstraint q k).submatrix Subtype.val Subtype.val := by
    rw [hQ', transpose_submatrix, ← submatrix_mul_of_not_iff (f := f 0) (g := f k) S hQT
      (fun i ↦ i.2) Subtype.val, ← submatrix_mul_of_not_iff (f := f 0) (g := f k)
      (towerConstraint q k) (mul_apply_eq_zero_of_not_iff hQT hSf) (fun i ↦ i.2) Subtype.val]
  have hPD' : (A.submatrix (Subtype.val : {x // f 0 x} → Y 0) Subtype.val +
      (towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k)ᵀ *
      towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k +
      (towerConstraint (Y := fun j ↦ {x // f j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k)ᵀ * S.submatrix Subtype.val Subtype.val *
      towerConstraint (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k).PosDef := by
    rw [hAS, hQSQ]
    exact hPD.submatrix Subtype.val_injective
  have hA' : (A.submatrix (Subtype.val : {x // f 0 x} → Y 0)
      (Subtype.val : {x // f 0 x} → Y 0))ᵀ = A.submatrix Subtype.val Subtype.val := by
    rw [transpose_submatrix, hA]
  have hAD' : A.submatrix (Subtype.val : {x // f 0 x} → Y 0) (Subtype.val : {x // f 0 x} → Y 0) *
      (D.submatrix (Subtype.val : {x // f 0 x} → Y 0)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
          ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) →
            G 0 ⊕ Σ j : Fin k, G (j + 1)) * M⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, ← submatrix_mul_of_not_iff D hAf (fun i ↦ i.2), hAD]
    exact Matrix.zero_mul _
  have hQD' : towerConstraint (Y := fun j ↦ {x // f j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k *
      (D.submatrix (Subtype.val : {x // f 0 x} → Y 0)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
          ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) →
            G 0 ⊕ Σ j : Fin k, G (j + 1)) * M⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, hQ', ← submatrix_mul_of_not_iff D hQc (fun i ↦ i.2), hQD]
    exact Matrix.zero_mul _
  have hσD' : |(towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k *
      (D.submatrix (Subtype.val : {x // f 0 x} → Y 0)
        (Sum.map Subtype.val (Sigma.map id fun _ ↦ Subtype.val) :
          ({x // g 0 x} ⊕ Σ j : Fin k, {x // g (j + 1) x}) →
            G 0 ⊕ Σ j : Fin k, G (j + 1)) * M⁻¹)).det| = 1 := by
    rw [← Matrix.mul_assoc, ← hMd, mul_nonsing_inv _ hdetM, det_one, abs_one]
  have key := towerLogNormaliser_eq_sub_log_det_fromBlocks (Y := fun j ↦ {x // f j x})
    (G := fun j ↦ {x // g j x}) (fun j ↦ (q j).submatrix Subtype.val Subtype.val) hA'
    (σ₀.submatrix Subtype.val Subtype.val) (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k
    hq' hAD' hQD' hσD' (S.submatrix Subtype.val Subtype.val) hPD'
  have hpos := det_fromBlocks_transpose_neg_zero_pos (S.submatrix Subtype.val Subtype.val) hPD'
    (isUnit_det_towerConstraint (Y := fun j ↦ {x // f j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k hq')
  let ε' : ({x // f 0 x} ⊕ {x // f k x}) ≃ {a // Sum.elim (f 0) (f k) a} :=
    Equiv.ofBijective (Sum.elim (fun x ↦ ⟨Sum.inl x.1, x.2⟩) (fun x ↦ ⟨Sum.inr x.1, x.2⟩))
      ⟨by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
        · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
        · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
        · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))),
       by
        rintro ⟨(a | a), h⟩
        · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
  have hBlk : fromBlocks (A.submatrix (Subtype.val : {x // f 0 x} → Y 0) Subtype.val +
      (towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k)ᵀ *
      towerSlice (Y := fun j ↦ {x // f j x}) (G := fun j ↦ {x // g j x})
      (fun j ↦ (q j).submatrix Subtype.val Subtype.val) (σ₀.submatrix Subtype.val Subtype.val)
      (fun j ↦ (σ j).submatrix Subtype.val Subtype.val) k)
      (towerConstraint (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k)ᵀ
      (-towerConstraint (Y := fun j ↦ {x // f j x})
        (fun j ↦ (q j).submatrix Subtype.val Subtype.val) k) 0 =
      ((fromBlocks (A + (towerSlice q σ₀ σ k)ᵀ * towerSlice q σ₀ σ k) (towerConstraint q k)ᵀ
        (-towerConstraint q k) 0).toSquareBlockProp (Sum.elim (f 0) (f k))).submatrix ε' ε' := by
    rw [hAS, hQ']
    ext (i | i) (j | j) <;> rfl
  rw [hBlk, det_submatrix_equiv_self] at key hpos
  exact ⟨hpos, key⟩

/-- **A column of the composed constraint of a tower whose steps are colourwise on that column's
colour**: for fields indexed by `Λ j × κ` (a site and a colour) and steps with
`q_j (l', a') (l, a) = g_j l' l` if `a' = a` and `0` otherwise at the colour `a`, the composed
constraint is colourwise on the columns of colour `a`, with the composed constraint of the
colour-free steps `g_j`: `Q_k (m, a') (l, a) = G_k m l` if `a' = a` and `0` otherwise. -/
theorem towerConstraint_apply_mk_eq_ite {Λ : ℕ → Type*} [∀ j, Fintype (Λ j)]
    [∀ j, DecidableEq (Λ j)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ∀ j, Matrix (Λ (j + 1) × κ) (Λ j × κ) ℝ) (g : ∀ j, Matrix (Λ (j + 1)) (Λ j) ℝ) (a : κ)
    (hq : ∀ j l' a' l, q j (l', a') (l, a) = if a' = a then g j l' l else 0) (k : ℕ) (m : Λ k)
    (a' : κ) (l : Λ 0) :
    towerConstraint (Y := fun j ↦ Λ j × κ) q k (m, a') (l, a) =
      if a' = a then towerConstraint g k m l else 0 := by
  induction k generalizing Λ with
  | zero =>
    rw [towerConstraint_zero, towerConstraint_zero]
    by_cases ha : a' = a <;> by_cases hm : m = l <;> simp [Matrix.one_apply, ha, hm]
  | succ k ih =>
    rw [towerConstraint_succ, towerConstraint_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow : ∀ x : Λ 1, ∑ c : κ, towerConstraint (Y := fun j ↦ Λ (j + 1) × κ)
        (fun j ↦ q (j + 1)) k (m, a') (x, c) * q 0 (x, c) (l, a) =
        (if a' = a then towerConstraint (Y := fun j ↦ Λ (j + 1)) (fun j ↦ g (j + 1)) k m x
        else 0) * g 0 x l := by
      intro x
      simp only [hq 0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact congrArg (· * g 0 x l) (ih (Λ := fun j ↦ Λ (j + 1)) (fun j ↦ q (j + 1))
        (fun j ↦ g (j + 1)) (fun j ↦ hq (j + 1)) m x)
    rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Matrix.mul_apply]
    split_ifs <;> simp

/-- **A column of the composed slice of a tower whose steps and slices are colourwise on that
column's colour**: for fields indexed by `Λ j × κ`, slice rows indexed by `Γ j × κ`, steps as in
`Matrix.towerConstraint_apply_mk_eq_ite` and slices with `σ_j (γ, c) (l, a) = s_j γ l` if `c = a`
and `0` otherwise at the colour `a`, the composed slice on the column `(l, a)` vanishes on the rows
of another colour and is the composed slice of the colour-free data `(g, s₀, s)` on the rows of
colour `a`. -/
theorem towerSlice_apply_mk_eq_ite {Λ Γ : ℕ → Type*} [∀ j, Fintype (Λ j)]
    [∀ j, DecidableEq (Λ j)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ∀ j, Matrix (Λ (j + 1) × κ) (Λ j × κ) ℝ) (g : ∀ j, Matrix (Λ (j + 1)) (Λ j) ℝ) (a : κ)
    (hq : ∀ j l' a' l, q j (l', a') (l, a) = if a' = a then g j l' l else 0)
    (σ₀ : Matrix (Γ 0 × κ) (Λ 0 × κ) ℝ) (s₀ : Matrix (Γ 0) (Λ 0) ℝ)
    (hσ₀ : ∀ γ c l, σ₀ (γ, c) (l, a) = if c = a then s₀ γ l else 0)
    (σ : ∀ j, Matrix (Γ (j + 1) × κ) (Λ (j + 1) × κ) ℝ) (s : ∀ j, Matrix (Γ (j + 1)) (Λ (j + 1)) ℝ)
    (hσ : ∀ j γ c l, σ j (γ, c) (l, a) = if c = a then s j γ l else 0) (k : ℕ)
    (r : Γ 0 × κ ⊕ Σ j : Fin k, Γ (j + 1) × κ) (l : Λ 0) :
    towerSlice (Y := fun j ↦ Λ j × κ) (G := fun j ↦ Γ j × κ) q σ₀ σ k r (l, a) =
      if Sum.elim Prod.snd (fun r : Σ j : Fin k, Γ (j + 1) × κ ↦ r.2.2) r = a then
        towerSlice (Y := Λ) (G := Γ) g s₀ s k
          (Sum.map Prod.fst (Sigma.map id fun _ ↦ Prod.fst) r) l
      else 0 := by
  rcases r with ⟨γ, c⟩ | ⟨j, γ, c⟩
  · simp only [towerSlice, fromRows_apply_inl, Sum.elim_inl, Sum.map_inl]
    exact hσ₀ γ c l
  · simp only [towerSlice, fromRows_apply_inr, of_apply, Sum.elim_inr, Sum.map_inr,
      Sigma.map_mk, id]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [towerConstraint_apply_mk_eq_ite q g a hq, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ, ite_mul, zero_mul]
    by_cases hc : c = a <;> simp [hc]

/-- **The form of the composed slice on a colour where the tower is colourwise is colour-free**:
under the hypotheses of `Matrix.towerSlice_apply_mk_eq_ite`, `(Sᵀ S) (l, a) (l', a) = (Tᵀ T) l l'`
for the composed slice `S` of the tower and `T` that of the colour-free data `(g, s₀, s)`: the
rows of `S` on the columns of colour `a` are those of `T`, on the rows of colour `a`. -/
theorem transpose_towerSlice_mul_self_apply_mk {Λ Γ : ℕ → Type*} [∀ j, Fintype (Λ j)]
    [∀ j, DecidableEq (Λ j)] [∀ j, Fintype (Γ j)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ∀ j, Matrix (Λ (j + 1) × κ) (Λ j × κ) ℝ) (g : ∀ j, Matrix (Λ (j + 1)) (Λ j) ℝ) (a : κ)
    (hq : ∀ j l' a' l, q j (l', a') (l, a) = if a' = a then g j l' l else 0)
    (σ₀ : Matrix (Γ 0 × κ) (Λ 0 × κ) ℝ) (s₀ : Matrix (Γ 0) (Λ 0) ℝ)
    (hσ₀ : ∀ γ c l, σ₀ (γ, c) (l, a) = if c = a then s₀ γ l else 0)
    (σ : ∀ j, Matrix (Γ (j + 1) × κ) (Λ (j + 1) × κ) ℝ) (s : ∀ j, Matrix (Γ (j + 1)) (Λ (j + 1)) ℝ)
    (hσ : ∀ j γ c l, σ j (γ, c) (l, a) = if c = a then s j γ l else 0) (k : ℕ) (l l' : Λ 0) :
    ((towerSlice (Y := fun j ↦ Λ j × κ) (G := fun j ↦ Γ j × κ) q σ₀ σ k)ᵀ *
        towerSlice (Y := fun j ↦ Λ j × κ) (G := fun j ↦ Γ j × κ) q σ₀ σ k) (l, a) (l', a) =
      ((towerSlice (Y := Λ) (G := Γ) g s₀ s k)ᵀ * towerSlice (Y := Λ) (G := Γ) g s₀ s k) l l' := by
  have hS : ∀ r, towerSlice (Y := fun j ↦ Λ j × κ) (G := fun j ↦ Γ j × κ) q σ₀ σ k r (l, a) *
      towerSlice (Y := fun j ↦ Λ j × κ) (G := fun j ↦ Γ j × κ) q σ₀ σ k r (l', a) =
      if Sum.elim Prod.snd (fun r : Σ j : Fin k, Γ (j + 1) × κ ↦ r.2.2) r = a then
        towerSlice (Y := Λ) (G := Γ) g s₀ s k
            (Sum.map Prod.fst (Sigma.map id fun _ ↦ Prod.fst) r) l *
          towerSlice (Y := Λ) (G := Γ) g s₀ s k
            (Sum.map Prod.fst (Sigma.map id fun _ ↦ Prod.fst) r) l'
      else 0 := fun r ↦ by
    rw [towerSlice_apply_mk_eq_ite q g a hq σ₀ s₀ hσ₀ σ s hσ k r l,
      towerSlice_apply_mk_eq_ite q g a hq σ₀ s₀ hσ₀ σ s hσ k r l']
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [transpose_apply, hS]
  symm
  refine Fintype.sum_of_injective
    (Sum.map (fun γ ↦ (γ, a)) (Sigma.map (β₂ := fun j : Fin k ↦ Γ (j + 1) × κ) id
      fun _ γ ↦ (γ, a)))
    (Function.LeftInverse.injective (g := Sum.map Prod.fst
      (Sigma.map (β₂ := fun j : Fin k ↦ Γ (j + 1)) id fun _ ↦ Prod.fst))
      fun r' ↦ by rcases r' with γ | ⟨j, γ⟩ <;> rfl) _ _ ?_ ?_
  · intro r hr
    rw [ite_eq_right]
    intro hc
    apply hr
    rcases r with ⟨γ, c'⟩ | ⟨j, γ, c'⟩
    · change c' = a at hc
      subst hc
      exact ⟨Sum.inl γ, rfl⟩
    · change c' = a at hc
      subst hc
      exact ⟨Sum.inr ⟨j, γ⟩, rfl⟩
  · intro r'
    rcases r' with γ | ⟨j, γ⟩
    · exact (ite_eq_left (show a = a from rfl)).symm
    · exact (ite_eq_left (show a = a from rfl)).symm


/-- **The determinant of a congruence by a scaled unitary**: if `Pᴴ P = c • 1`, then
`det (P M Pᴴ) = c ^ m · det M` for every real matrix `M` (`m` the size), since
`det Pᴴ det P = det (Pᴴ P) = c ^ m`. -/
theorem det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self {m : Type*} [Fintype m]
    [DecidableEq m] {P : Matrix m m ℂ} {c : ℂ} (hP : Pᴴ * P = c • (1 : Matrix m m ℂ))
    (M : Matrix m m ℝ) :
    (P * M.map (algebraMap ℝ ℂ) * Pᴴ).det = c ^ Fintype.card m * algebraMap ℝ ℂ M.det := by
  have h1 : star P.det * P.det = c ^ Fintype.card m := by
    rw [← det_conjTranspose, ← det_mul, hP, det_smul, det_one, mul_one]
  have h2 : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det :=
    ((algebraMap ℝ ℂ).map_det M).symm
  rw [det_mul, det_mul, det_conjTranspose, h2, ← h1]
  ring

/-- **The restriction of a congruence to rows whose entry vectors live on a subset of the
columns**: if the rows `G u` of `E` vanish off the range of an injective `F`, then
`(E M Eᴴ)` restricted to the rows and columns `G` is `E' (M restricted to F) E'ᴴ`, with `E'` the
block of `E` on the rows `G` and the columns `F`. -/
theorem submatrix_mul_mul_conjTranspose_of_eq_zero {α β γ δ : Type*} [Fintype β] [Fintype γ]
    {E : Matrix α β ℂ} {G : δ → α} {F : γ → β} (hF : Function.Injective F)
    (hE : ∀ u y, y ∉ Set.range F → E (G u) y = 0) (M : Matrix β β ℂ) :
    (E * M * Eᴴ).submatrix G G =
      E.submatrix G F * M.submatrix F F * (E.submatrix G F)ᴴ := by
  ext u v
  simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply]
  symm
  refine Fintype.sum_of_injective F hF _ _
    (fun y hy ↦ by rw [hE v y hy, star_zero, mul_zero]) fun w' ↦ ?_
  congr 1
  exact Fintype.sum_of_injective F hF _ _ (fun y hy ↦ by rw [hE u y hy, zero_mul])
    fun w ↦ rfl


section Kronecker

open scoped Kronecker

/-- **The neutral block of the entry congruence of a two-colour-diagonal saddle matrix**: for the
matrices `E_m (x, (i, j)) (y, a) = δ_{x.1 y.1} (b a)_{ij}` on two levels, colours `e 0 ≠ e 1` whose
basis matrices `b (e j)` carry the diagonal entries (`(b a)_{ii} = 0` off the range of `e`) with
`Bᴴ B = α⁻¹ 1` for `B i j = (b (e j))_{ii}`, a real matrix `R` on the coordinates of both levels
whose blocks on the colours `e 0` and `e 1` agree and do not couple, a class `p` whose complement is
the colour `e 0`, and a charge `q = d_i - d_j` with `d 0 ≠ d 1`:
`(det R_{¬p})² = α^{2 m} det (E R Eᴴ)_{q = 0}`, `m` the number of links of both levels. The neutral
rows `(l, (i, i))` see only the columns of the colours `e 0`, `e 1`
(`Matrix.submatrix_mul_mul_conjTranspose_of_eq_zero`), on which `E` is `B ⊗ 1`, a multiple of a
unitary (`Matrix.det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self`), and `R` there is
`1 ⊗ R_{e 0}` (`Matrix.det_kronecker`). -/
theorem sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero {Λ₀ Λ₁ κ : Type*} [Fintype Λ₀]
    [DecidableEq Λ₀] [Fintype Λ₁] [DecidableEq Λ₁] [Fintype κ]
    (b : κ → Matrix (Fin 2) (Fin 2) ℂ) (e : Fin 2 → κ) (he : Function.Injective e)
    (hdiag : ∀ a, a ∉ Set.range e → ∀ i, b a i i = 0) {α : ℝ} (hα : 0 < α)
    (hB : (of fun i j : Fin 2 ↦ b (e j) i i)ᴴ * (of fun i j : Fin 2 ↦ b (e j) i i) =
      ((α : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    {d : Fin 2 → ℝ} (hd : d 0 ≠ d 1) (R : Matrix (Λ₀ × κ ⊕ Λ₁ × κ) (Λ₀ × κ ⊕ Λ₁ × κ) ℝ)
    (hR : R.submatrix (Sum.map (fun x ↦ (x, e 1)) (fun x ↦ (x, e 1)))
        (Sum.map (fun x ↦ (x, e 1)) (fun x ↦ (x, e 1))) =
      R.submatrix (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)))
        (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0))))
    (hR₀₁ : ∀ u w, R (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)) u)
      (Sum.map (fun x ↦ (x, e 1)) (fun x ↦ (x, e 1)) w) = 0)
    (hR₁₀ : ∀ u w, R (Sum.map (fun x ↦ (x, e 1)) (fun x ↦ (x, e 1)) u)
      (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)) w) = 0)
    [DecidableEq (Λ₀ × κ ⊕ Λ₁ × κ)] (p : Λ₀ × κ ⊕ Λ₁ × κ → Prop) [DecidablePred p]
    (hp : ∀ i, ¬p i ↔ Sum.elim Prod.snd Prod.snd i = e 0)
    [DecidableEq (Λ₀ × (Fin 2 × Fin 2) ⊕ Λ₁ × (Fin 2 × Fin 2))] :
    ∀ E₀, E₀ = (of fun (x : Λ₀ × (Fin 2 × Fin 2)) (y : Λ₀ × κ) ↦
      if x.1 = y.1 then b y.2 x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (of fun (x : Λ₁ × (Fin 2 × Fin 2)) (y : Λ₁ × κ) ↦
      if x.1 = y.1 then b y.2 x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : Λ₀ × (Fin 2 × Fin 2) ↦ d x.2.1 - d x.2.2)
      (fun x : Λ₁ × (Fin 2 × Fin 2) ↦ d x.2.1 - d x.2.2) →
    ((R.toSquareBlockProp fun i ↦ ¬p i).det : ℂ) ^ 2 =
      (α : ℂ) ^ (2 * Fintype.card (Λ₀ ⊕ Λ₁)) *
        ((fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock
          q 0).det := by
  intro E₀ hE₀ E₁ hE₁ q hq
  have hdi : ∀ i j : Fin 2, d i = d j → i = j := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hd
    · exact absurd h.symm hd
    · rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 2 × (Λ₀ ⊕ Λ₁) → Λ₀ × (Fin 2 × Fin 2) ⊕ Λ₁ × (Fin 2 × Fin 2),
      G = fun z ↦ Sum.map (fun x ↦ (x, (z.1, z.1))) (fun x ↦ (x, (z.1, z.1))) z.2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 2 × (Λ₀ ⊕ Λ₁) → Λ₀ × κ ⊕ Λ₁ × κ,
      F = fun z ↦ Sum.map (fun x ↦ (x, e z.1)) (fun x ↦ (x, e z.1)) z.2 := ⟨_, rfl⟩
  have hFi : Function.Injective F := by
    rintro ⟨i, u | u⟩ ⟨j, w | w⟩ h <;>
      simp only [hF, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, he.eq_iff] at h ⊢ <;>
      exact h.symm
  have hGq : ∀ z, q (G z) = 0 := by
    rintro ⟨i, u | u⟩ <;> simp [hG, hq]
  have hGb : Function.Bijective fun z ↦ (⟨G z, hGq z⟩ : {x // q x = 0}) := by
    refine ⟨fun z z' h ↦ ?_, fun x ↦ ?_⟩
    · have h' := congrArg Subtype.val h
      rcases z with ⟨i, u | u⟩ <;> rcases z' with ⟨j, w | w⟩ <;>
        simp only [hG, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          reduceCtorEq] at h' ⊢ <;>
        exact ⟨h'.2.1, h'.1⟩
    · obtain ⟨⟨l, i, i'⟩ | ⟨l, i, i'⟩, hx⟩ := x
      · have hii : i = i' := hdi _ _ (by simpa [hq, sub_eq_zero] using hx)
        subst hii
        exact ⟨(i, Sum.inl l), Subtype.ext (by simp [hG])⟩
      · have hii : i = i' := hdi _ _ (by simpa [hq, sub_eq_zero] using hx)
        subst hii
        exact ⟨(i, Sum.inr l), Subtype.ext (by simp [hG])⟩
  have hdet₁ : ((fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
      (fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q 0).det =
      ((fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix G G).det :=
    (det_submatrix_equiv_self (Equiv.ofBijective _ hGb) _).symm
  have hEz : ∀ z y, y ∉ Set.range F → fromBlocks E₀ 0 0 E₁ (G z) y = 0 := by
    rintro ⟨i, u | u⟩ (⟨l, a⟩ | ⟨l, a⟩) hy
    · have ha : a ∉ Set.range e := by
        rintro ⟨j, rfl⟩
        exact hy ⟨(j, Sum.inl l), by simp [hF]⟩
      simp [hG, hE₀, hdiag a ha]
    · simp [hG]
    · simp [hG]
    · have ha : a ∉ Set.range e := by
        rintro ⟨j, rfl⟩
        exact hy ⟨(j, Sum.inr l), by simp [hF]⟩
      simp [hG, hE₁, hdiag a ha]
  rw [submatrix_mul_mul_conjTranspose_of_eq_zero hFi hEz] at hdet₁
  have hP : (fromBlocks E₀ 0 0 E₁).submatrix G F =
      (of fun i j : Fin 2 ↦ b (e j) i i) ⊗ₖ (1 : Matrix (Λ₀ ⊕ Λ₁) (Λ₀ ⊕ Λ₁) ℂ) := by
    subst hG hF hE₀ hE₁
    ext ⟨i, u | u⟩ ⟨j, w | w⟩
    · by_cases h : u = w
      · subst h
        simp
      · simp [h]
    · simp
    · simp
    · by_cases h : u = w
      · subst h
        simp
      · simp [h]
  have hPP : ((fromBlocks E₀ 0 0 E₁).submatrix G F)ᴴ * (fromBlocks E₀ 0 0 E₁).submatrix G F =
      ((α : ℂ)⁻¹) • (1 : Matrix (Fin 2 × (Λ₀ ⊕ Λ₁)) (Fin 2 × (Λ₀ ⊕ Λ₁)) ℂ) := by
    rw [hP, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hB, Matrix.one_mul,
      smul_kronecker, one_kronecker_one]
  have hRF : R.submatrix F F = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
      R.submatrix (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)))
        (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0))) := by
    subst hF
    ext ⟨i, u⟩ ⟨j, w⟩
    fin_cases i <;> fin_cases j
    · simp
    · simpa [kronecker_apply] using hR₀₁ u w
    · simpa [kronecker_apply] using hR₁₀ u w
    · simpa [kronecker_apply] using congrFun (congrFun hR u) w
  have hmap : (R.map (algebraMap ℝ ℂ)).submatrix F F = (R.submatrix F F).map (algebraMap ℝ ℂ) :=
    rfl
  rw [hmap, det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self hPP, hRF, det_kronecker,
    det_one, one_pow, one_mul, Fintype.card_prod, Fintype.card_fin] at hdet₁
  have hσ : Function.Bijective fun u : Λ₀ ⊕ Λ₁ ↦
      (⟨Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)) u, (hp _).2 (by
        rcases u with u | u <;> rfl)⟩ : {i // ¬p i}) := by
    refine ⟨fun u w h ↦ ?_, fun i ↦ ?_⟩
    · have h' := congrArg Subtype.val h
      rcases u with u | u <;> rcases w with w | w <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          reduceCtorEq, and_true] at h' ⊢ <;>
        exact h'
    · obtain ⟨⟨l, a⟩ | ⟨l, a⟩, hi⟩ := i
      · have ha : a = e 0 := (hp _).1 hi
        subst ha
        exact ⟨Sum.inl l, rfl⟩
      · have ha : a = e 0 := (hp _).1 hi
        subst ha
        exact ⟨Sum.inr l, rfl⟩
  have hdet₂ : (R.toSquareBlockProp fun i ↦ ¬p i).det =
      (R.submatrix (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)))
        (Sum.map (fun x ↦ (x, e 0)) (fun x ↦ (x, e 0)))).det :=
    (det_submatrix_equiv_self (Equiv.ofBijective _ hσ) _).symm
  rw [hdet₁, hdet₂, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hα.ne'),
    one_pow, one_mul, map_pow]
  rfl

end Kronecker

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.mul_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_apply_eq_zero_of_not_iff

/-- info:
'Matrix.towerConstraint_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerConstraint_apply_eq_zero_of_not_iff

/-- info:
'Matrix.towerSlice_apply_eq_zero_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerSlice_apply_eq_zero_of_not_iff

/-- info:
'Matrix.submatrix_mul_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.submatrix_mul_of_not_iff

/-- info:
'Matrix.towerConstraint_submatrix_val_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerConstraint_submatrix_val_of_not_iff

/-- info:
'Matrix.towerSlice_submatrix_val_of_not_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerSlice_submatrix_val_of_not_iff

/-- info:
'Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerLogNormaliser_submatrix_eq_sub_log_det_toSquareBlockProp

/-- info:
'Matrix.towerConstraint_apply_mk_eq_ite' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerConstraint_apply_mk_eq_ite

/-- info:
'Matrix.towerSlice_apply_mk_eq_ite' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerSlice_apply_mk_eq_ite

/-- info:
'Matrix.transpose_towerSlice_mul_self_apply_mk' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.transpose_towerSlice_mul_self_apply_mk

/-- info:
'Matrix.det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_mul_map_mul_conjTranspose_of_conjTranspose_mul_self

/-- info:
'Matrix.submatrix_mul_mul_conjTranspose_of_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.submatrix_mul_mul_conjTranspose_of_eq_zero

/-- info:
'Matrix.sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero
