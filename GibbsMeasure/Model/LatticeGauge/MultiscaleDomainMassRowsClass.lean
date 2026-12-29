/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainMassRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# The row-to-cell bound of the mass part for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.42) (p. 397) and its proof for `G = (Δ_a↾Ω₀)⁻¹` under (3.35)
on the plaquettes of `Ω₀` only (p. 396): the row-to-cell bound (a') of `ℓ (M - M_s ⊗ 1) ℓ` for
every matrix of averages of the `1`-forms with the fields `read`, `near`, `entry` of
`IsLevelBondRowsOn`, at the print's averages of the gauge functions.

* `exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows`: (a') for rows on
  the bonds of the levels of the torus;
* `exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRows`,
  `exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRowsOn`: (a')
  for rows in the class on the torus, and on `S` at the torus rows equal to the rows of `S` on the
  bonds meeting `S` and to the covariant line sums elsewhere;
* `block_eq_zero_of_lt_dist_of_eq_dite`, `exists_unitary_near_of_eq_dite`,
  `norm_block_le_of_eq_dite`, `eq_submatrix_of_eq_dite`,
  `apply_eq_zero_of_not_isLevelBond_of_eq_dite`: that extension reads a
  ball, is near the line sums, has bounded blocks, restricts to the rows of `S`, and its other rows
  vanish on the `1`-forms of `S`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Extension

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- **The extension of rows on `S` reads a ball**: if `QT` is `Q` on the bonds of the levels
meeting `S` and the covariant line sums on the others, and the rows of `Q` read the ball of radius
`R L^{j(c)}`, the rows of `QT` read the ball of radius `max R (d + 1) L^{j(c)}`. -/
theorem block_eq_zero_of_lt_dist_of_eq_dite (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω U r p)
    {R : ℕ} (hread : ∀ (c : LevelBond S L k Ω) (x : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) →
      (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι)
    (hx : ((max R (Fintype.card ι + 1) : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ)) :
    (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = 0 := by
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  by_cases hc : c.1.1.2 ∈ S ∨
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) ∈ S
  · have e : (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = Matrix.of fun i i' : κ ↦
        Q ((⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hc⟩ : LevelBond S L k Ω), i) (x, i') := by
      ext i i'
      rw [hQT]
      simp only [Matrix.of_apply]
      exact dite_eq_left hc
    rw [e]
    refine hread _ x (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hL) hx)
    exact_mod_cast le_max_left R (Fintype.card ι + 1)
  · have e : (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = Matrix.of fun i i' : κ ↦
        levelLineSumMatrix univ o L k Ω U (c, i) (x, i') := by
      ext i i'
      rw [hQT]
      simp only [Matrix.of_apply]
      exact dite_eq_right hc
    rw [e]
    refine levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom U c x
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hL) hx)
    have h1 : (Fintype.card ι + 1 : ℕ) ≤ max R (Fintype.card ι + 1) := le_max_right _ _
    exact_mod_cast h1

/-- **The extension of rows on `S` is near the covariant line sums**: if `QT` is `Q` on the bonds of
the levels meeting `S` and the covariant line sums on the others, and every row of `Q` is within
`q` of a unitary image of the covariant line sums on the ball of radius `R L^{j(c)}`, so is every
row of `QT` on the ball of radius `R' L^{j(c)}`, `R' ≥ R` (the other rows with `W_c = 1`). -/
theorem exists_unitary_near_of_eq_dite (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω U r p)
    {R R' : ℕ} (hR : R ≤ R') {q : ℝ}
    (hnear : ∀ c : LevelBond S L k Ω,
      ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i)))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
              ‖euclideanField v x‖ ^ 2)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖WithLp.toLp 2 (fun i ↦ (QT *ᵥ v) (c, i)) -
            (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i)))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) ≤
                  (R' : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
              ‖euclideanField v x‖ ^ 2 := by
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  have hRR : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ (R' : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) hL
  by_cases hc : c.1.1.2 ∈ S ∨
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) ∈ S
  · obtain ⟨Wc, hWc⟩ := hnear ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hc⟩
    refine ⟨Wc, fun v ↦ ?_⟩
    have e1 : (fun i ↦ (QT *ᵥ v) (c, i)) = fun i ↦
        (Q *ᵥ v) ((⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hc⟩ : LevelBond S L k Ω), i) := by
      funext i
      rw [hQT]
      simp only [mulVec, dotProduct, Matrix.of_apply, dite_eq_left hc]
    have e2 : (fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i)) = fun i ↦
        (levelLineSumMatrix S o L k Ω U *ᵥ v)
          ((⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hc⟩ : LevelBond S L k Ω), i) := by
      funext i
      rw [levelLineSumMatrix_mulVec, levelLineSumMatrix_mulVec]
    rw [e1, e2]
    refine (hWc v).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.trans hRR⟩)
      (fun _ _ _ ↦ sq_nonneg _)) (by positivity))
  · refine ⟨1, fun v ↦ ?_⟩
    have e1 : (fun i ↦ (QT *ᵥ v) (c, i)) =
        fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i) := by
      funext i
      rw [hQT]
      simp only [mulVec, dotProduct, Matrix.of_apply, dite_eq_right hc]
    rw [e1, OneMemClass.coe_one, one_apply_eq_self, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity

open scoped Matrix.Norms.L2Operator in
/-- **The extension of rows on `S` has bounded blocks**: if `QT` is `Q` on the bonds of the levels
meeting `S` and the covariant line sums on the others, and the blocks of `Q` are at most
`K_Q L^{j(c)}`, the blocks of `QT` are at most `max K_Q 1 L^{j(c)}`. -/
theorem norm_block_le_of_eq_dite (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω U r p)
    {KQ : ℝ} (hentry : ∀ (c : LevelBond S L k Ω) (x : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι) :
    ‖(Matrix.of fun i i' : κ ↦ QT (c, i) (x, i'))‖ ≤ max KQ 1 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  by_cases hc : c.1.1.2 ∈ S ∨
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) ∈ S
  · have e : (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = Matrix.of fun i i' : κ ↦
        Q ((⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, hc⟩ : LevelBond S L k Ω), i) (x, i') := by
      ext i i'
      rw [hQT]
      simp only [Matrix.of_apply]
      exact dite_eq_left hc
    rw [e]
    exact (hentry _ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  · have e : (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = Matrix.of fun i i' : κ ↦
        levelLineSumMatrix univ o L k Ω U (c, i) (x, i') := by
      ext i i'
      rw [hQT]
      simp only [Matrix.of_apply]
      exact dite_eq_right hc
    rw [e]
    exact (norm_levelLineSumMatrix_block_le o U c x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)

/-- **The rows of `S` of the extension of rows on `S` are the rows of `Q`**: if `QT` is `Q` on the
bonds of the levels meeting `S` and the covariant line sums on the others, `Q` is the submatrix of
`QT` on the bonds of the levels of `S`. -/
theorem eq_submatrix_of_eq_dite (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω U r p) :
    Q = QT.submatrix (fun r : LevelBond S L k Ω × κ ↦
      ((⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω), r.2)) id := by
  ext r p
  rw [hQT]
  simp only [submatrix_apply, Matrix.of_apply, id]
  symm
  exact dite_eq_left r.1.2.2.2.2.2

/-- **The other rows of the extension vanish on the `1`-forms of `S`**: if `Ω₁ ⊆ S` and `QT` is
`Q` on the bonds of the levels meeting `S` and the covariant line sums on the others, every row of
`QT` on a bond of the levels not meeting `S` (of level `0`, a line sum reading its own link)
vanishes on the coordinates of the links of `S`. -/
theorem apply_eq_zero_of_not_isLevelBond_of_eq_dite (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω U r p)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (hr : ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2) (p : BondOn S κ) :
    QT r p.1 = 0 := by
  have hT := r.1.2
  have hn : ¬ (r.1.1.1.2 ∈ S ∨
      r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n) ∈ S) :=
    fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
  have hj : (r.1.1.1.1 : ℕ) = 0 := by
    by_contra hj
    exact hn (IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT)
  have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
    simpa only [hj, pow_zero, one_smul, not_or] using hn
  have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rcases p.2 with h' | h'
    · rw [h1] at h'
      exact hends.1 h'
    · rw [h1, h2] at h'
      exact hends.2 h'
  have hne : ((r.1.1.1.2, r.1.1.2), r.2) ≠ p.1 := fun he ↦ hp (congrArg Prod.fst he).symm
  have h := levelLineSumMatrix_mulVec_apply_of_level_zero o U (Pi.single p.1 (1 : ℂ)) r hj
  rw [mulVec_single_one, Pi.single_apply, ite_eq_right hne] at h
  rw [hQT, Matrix.of_apply, dite_eq_right hn]
  exact h

end Extension

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The row-to-cell bound (a') of the mass part for rows in the class**: for a radius `R`, a
parameter `q` and `K_Q ≥ 0` there are `v ≥ 0`, `μ > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`,
`K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, such that for rows `Q` on the bonds of the levels of
the torus that read the ball of radius `R L^{j(c)}`, are within `q` of unitary images of the
covariant line sums and have blocks at most `K_Q L^{j(c)}`, the row at `(x, ν)` of
`ℓ (M - M_s ⊗ 1) ℓ`, `M = Qᴴ W Q - X (1 - R) Xᴴ`, maps `w` to a colour vector of norm at most
`v ℓ(x)^{-d/2} ∑_z e^{-μ D(r(x), z)} ‖w_z‖`. -/
theorem exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) (q : ℝ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ v μ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ v ∧ 0 < μ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ QT (c, i) (x, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (QT *ᵥ y) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (𝒰 U) *ᵥ y) (c, i)))‖ ^
              2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField y x‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ QT (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
        (ν : ι),
      ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ)) *
          ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
              (torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                ((torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
            of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
              (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                  ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) z)) *
            √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨Cad, hCaddef⟩ : ∃ Cad : ℝ, Cad = 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ :=
    ⟨_, rfl⟩
  have hCad : 0 ≤ Cad := by rw [hCaddef]; positivity
  have hρ : ∀ u : unitary A, ‖(selfAdjoint.adjointColour b τᵣ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cad * ‖(u : A) - 1‖ := fun u ↦ by
    rw [hCaddef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ) hτ hb u
  obtain ⟨c_p, δ, ϱD, εD, νD, hcp, hδ, hεD, HD⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverageKernel_le_of_mem (ι := ι) (κ := κ)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨c_K, β, b_g, νL, ϱJ, εJ, hcK, hβ, hbg, hνL, hεJ, HJ⟩ :=
    exists_blockNorm_inv_cornerGreenSq_and_landau_le_of_near (ι := ι) (κ := κ)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨_, ε₇, ϱ₇, -, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min (δ / 8) (min (β / 2) (νL / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμdef]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hμ1 : μ ≤ δ / 8 := by rw [hμdef]; exact min_le_left _ _
  have hμ2 : μ ≤ β / 2 := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ νL / 2 := by rw [hμdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min εD εJ) ε₇ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min (lt_min hεD hεJ) hε₇
  have hε₁D : ε₁ ≤ εD := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁J : ε₁ ≤ εJ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact min_le_right _ _
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  have h4rP : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP := hrPdef.ge
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : 0 < 32 * Fintype.card ι * Real.log L / μ :=
    div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hd1])) hlog) hμ
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L μ
  refine ⟨√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L μ *
          Real.exp (μ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
      c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * b_g *
        layerSumConst (Fintype.card ι) L μ ^ 2 + a, μ,
    max (max (max ϱD ϱJ) (max ϱ₇ (2 * ((R : ℝ) + 1) * L)))
      (max (rP * L + 4) (1 + 32 * Fintype.card ι * Real.log L / μ)), ε₁, νD, ?_, hμ, hε₁,
    fun N K _ hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT hread hnearQ hentry
      w x ν ↦ ?_⟩
  · positivity
  have hϱa := (le_max_left _ _).trans hϱ
  have hϱb := (le_max_right _ _).trans hϱ
  have hϱD : ϱD ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱa
  have hϱJ : ϱJ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱa
  have hϱ7 : ϱ₇ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱa
  have hϱR : 2 * ((R : ℝ) + 1) * L ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱa
  have hϱP : rP * L + 4 ≤ ϱ := (le_max_left _ _).trans hϱb
  have hϱμ : 1 + 32 * Fintype.card ι * Real.log L / μ ≤ ϱ := (le_max_right _ _).trans hϱb
  have hϱm : 32 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱμ, hq]
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog.le hd1
  have hθ : ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hϱ1])]
    have h8 : 8 * μ * (ϱ - 1) ≤ δ * (ϱ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ1]) (by linarith only [hϱ1])
    linarith only [hϱm, h8, hdlog, hlog]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hK7 := H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP h4rP hnear
  have hJB := HJ N K k Ω hgeom hkK ϱ hϱJ hsep o ho ho' F hF U rP h4rP
    (fun p hp ↦ (hnear p hp).trans (div_le_div_of_nonneg_right hε₁J (sq_nonneg _)))
  have hQ := norm_euclideanField_scale_mass_scale_mulVec_le_of_rows o hgeom hϱ1 hsep hϱR hμ
    hcond (𝒰 U) ha.le hKQ hμ.le QT hread hnearQ hentry
  have h := norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le hgeom hϱ1 hsep (𝒰 U)
    hK7.1.norm_le ha.le (E := 0) (vE := 0) hQ
    (fun w' x' ν' ↦ by
      simp only [Matrix.mul_zero, Matrix.zero_mulVec, zero_mul]
      simp [euclideanField, ← Pi.zero_def, WithLp.toLp_zero])
    hcp hcK hbg hμ (by linarith only [hμ1]) hθ (by linarith only [hμ2]) (by linarith only [hμ3])
    hcond
    (fun c' hc' g m hg hgm x' μ' ↦ ((HD N K hNν k Ω o hkK hgeom ho ho' ϱ hϱD hsep F hF U S hS
      hsepS (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁D (sq_nonneg _))) c' hc'
        g m hg hgm x').2 μ'))
    hJB.1 (fun y c _ _ ↦ hJB.2 y c) w x ν
  simp only [add_zero] at h
  exact h

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The row-to-cell bound (a') for rows in `IsLevelBondRowsOn S`**: the conclusion of
`exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows` for the torus rows
`QT` equal to `Q` on the bonds of the levels meeting `S` and to the covariant line sums on the
others, for every `Q` in the class on `S` at the print's averages of the gauge functions, the
radius `R`, the parameter `q` and `K_Q ≥ 0` (the torus rows read the ball of radius
`max R (d + 1) L^{j(c)}` and have blocks at most `max K_Q 1 L^{j(c)}`). -/
theorem exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRowsOn
    [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) (q : ℝ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ v μ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ v ∧ 0 < μ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QT = (Matrix.of fun r p ↦
        if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
            (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
          Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
        else levelLineSumMatrix univ o L k Ω (𝒰 U) r p) →
      ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
        (ν : ι),
      ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ)) *
          ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
              (torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                ((torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
            of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
              (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                  ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) z)) *
            √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2) := by
  obtain ⟨v, μ, ϱ₀, ε₁, ν₀, hv, hμ, hε₁, H⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha (max R (Fintype.card ι + 1)) q (le_max_of_le_left hKQ :
        (0 : ℝ) ≤ max KQ 1)
  refine ⟨v, μ, ϱ₀, ε₁, ν₀, hv, hμ, hε₁,
    fun N K _ hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q h QT hQT ↦ ?_⟩
  exact H N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT
    (block_eq_zero_of_lt_dist_of_eq_dite hgeom o _ Q QT hQT h.read)
    (exists_unitary_near_of_eq_dite o _ Q QT hQT (le_max_left _ _) h.near)
    (norm_block_le_of_eq_dite o _ Q QT hQT h.entry)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The row-to-cell bound (a') for rows in `IsLevelBondRows`**: the conclusion of
`exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows` for every `QT` in the
class on the torus at the print's averages of the gauge functions, the radius `R`, the parameter
`q` and `K_Q ≥ 0`. -/
theorem exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRows
    [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) (q : ℝ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ v μ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ v ∧ 0 < μ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        QT →
      ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K))
        (ν : ι),
      ‖euclideanField ((diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ)) *
          ((QTᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
                Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QT -
              (torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
                ((torusDiffMatrix (𝒰 U)).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) -
            of fun q q' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ if q.1.2 = q'.1.2 then
              (((cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))))ᴴ *
                diagonal (fun r : (ι → ZMod (towerSize L N K)) × κ ↦
                  ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) *
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) :
                Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
                (q.1.1, q.2) (q'.1.1, q'.2) else 0) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) z)) *
            √(∑ q ∈ univ.filter (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω q.1.1 = z), ‖w q‖ ^ 2) := by
  obtain ⟨v, μ, ϱ₀, ε₁, ν₀, hv, hμ, hε₁, H⟩ :=
    exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows b τ htr hb
      (ι := ι) (κ := κ) hL ha R q hKQ
  exact ⟨v, μ, ϱ₀, ε₁, ν₀, hv, hμ, hε₁,
    fun N K _ hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT h ↦
      H N K hNν k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU QT h.read h.near h.entry⟩

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms block_eq_zero_of_lt_dist_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_unitary_near_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms norm_block_le_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms eq_submatrix_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms apply_eq_zero_of_not_isLevelBond_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_rows

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_euclideanField_scale_oneFormMass_sub_cellMass_mulVec_le_of_isLevelBondRows

end LatticeGauge.Multiscale
