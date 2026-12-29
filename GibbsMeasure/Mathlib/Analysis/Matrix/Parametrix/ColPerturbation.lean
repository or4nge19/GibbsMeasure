/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.RowPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left

/-!
# Left parametrices from column-restricted perturbations of local references

The left walk expansion `A⁻¹ = ∑_ω (h A_k⁻¹ ⁅A, h⁆)_{ω_j} ⋯ (h A_k⁻¹ h)_{ω₀}` needs, for each cube
`k` of a quadratic partition of unity, a local operator `A_k` whose **columns** agree with those
of `A` under the cutoff `h_k`. As in `Mathlib/Analysis/Matrix/Parametrix/RowPerturbation` for the
rows, they are built from references `R_k` with bounded inverses:

  `A_k = R_k + (A - R_k) 1_{S_k}`

agrees with `A` on the columns of `S_k ⊇ supp h_k` and with `R_k` elsewhere
(`Matrix.colRestrict`, `Matrix.localOfRefCol`), and it is a small perturbation of `R_k` when
`A - R_k` is small on those columns.

## Main results

* `Matrix.parametrixLeft_of_colRestrict`: the local inverses exist with `‖A_k⁻¹‖ ≤ 2G`, the left
  parametrix identity `(∑ h_k A_k⁻¹ h_k) A = 1 - ∑ h_k A_k⁻¹ ⁅A, h_k⁆` holds, and with at most `N`
  cutoffs meeting each row the majorants are bounded by `N (2G)` and `N (c (2G))`, `c` a bound on
  the commutators `⁅A, h_k⁆`.
* `Matrix.polymerKernelLeft_of_colRestrict`: hence, when `r^K (2 N c G) ≤ 1/2`, `A` is invertible
  and its left polymer kernels have `‖S'(Z)‖ ≤ 2 r^K (2 N G) / r^{#Z}` and add up to `A⁻¹`.

These are the left companions of `Matrix.parametrix_of_rowRestrict` and
`Matrix.polymerKernel_of_rowRestrict`; together they give the symmetrized polymer propagators of
an operator off the real connections.
-/

@[expose] public section

noncomputable section

open Finset Parametrix
open scoped NNReal

namespace Matrix

variable {ι κ m n R : Type*}

/-- **The columns of `M` in `S`**, the other columns set to zero. -/
def colRestrict [DecidableEq n] [Zero R] (S : Finset n) (M : Matrix m n R) : Matrix m n R :=
  of fun i j ↦ if j ∈ S then M i j else 0

theorem colRestrict_apply [DecidableEq n] [Zero R] (S : Finset n) (M : Matrix m n R) (i : m)
    (j : n) :
    colRestrict S M i j = if j ∈ S then M i j else 0 :=
  rfl

section Local

variable [Fintype m] [DecidableEq m]

/-- **The column-local operator of a reference**: `R + (A - R) 1_S`, the columns of `A` in `S` and
those of `R` elsewhere. -/
def localOfRefCol (S : Finset m) (A R : Matrix m m ℂ) : Matrix m m ℂ :=
  R + colRestrict S (A - R)

/-- On the right of a cutoff supported in `S`, the column-local operator acts as `A`. -/
theorem localOfRefCol_mul_cutoffDiagonal {f : m → ℝ} {S : Finset m}
    (hS : ∀ x, f x ≠ 0 → x ∈ S) (A R : Matrix m m ℂ) :
    localOfRefCol S A R * cutoffDiagonal f = A * cutoffDiagonal f := by
  ext x y
  simp only [cutoffDiagonal, mul_diagonal, localOfRefCol, Matrix.add_apply, colRestrict_apply]
  by_cases hy : f y = 0
  · simp [hy]
  · simp [hS y hy]

variable {ω : m → m → ℝ≥0}

/-- **The local inverse of a reference perturbed on columns**: if `‖R⁻¹‖ ≤ G` and the columns in
`S` of `A - R` have weighted norm at most `v` with `v G ≤ 1/2`, then `R + (A - R) 1_S` is
invertible with `‖(R + (A - R) 1_S)⁻¹‖ ≤ 2 G`. -/
theorem isUnit_and_weightedRowNorm_ringInverse_localOfRefCol_le (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {S : Finset m} {A R : Matrix m m ℂ} (hR : IsUnit R)
    {G v : ℝ≥0} (hRG : weightedRowNorm ω (Ring.inverse R) ≤ G)
    (hV : weightedRowNorm ω (colRestrict S (A - R)) ≤ v) (hvG : v * G ≤ 1 / 2) :
    IsUnit (localOfRefCol S A R) ∧
      weightedRowNorm ω (Ring.inverse (localOfRefCol S A R)) ≤ 2 * G :=
  isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hR hRG hV hvG

/-- **A column-local operator near a base**: if the columns in `S` of `A - B` have weighted row
norm at most `v` and `R - B` at most `v'`, then `R + (A - R) 1_S - B` has at most `v + v'`. -/
theorem weightedRowNorm_localOfRefCol_sub_le {S : Finset m} {A R B : Matrix m m ℂ} {v v' : ℝ≥0}
    (hA : weightedRowNorm ω (colRestrict S (A - B)) ≤ v) (hR : weightedRowNorm ω (R - B) ≤ v') :
    weightedRowNorm ω (localOfRefCol S A R - B) ≤ v + v' := by
  rw [weightedRowNorm_le_iff] at hA hR ⊢
  intro i
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) ((Finset.sum_add_distrib).le.trans
    (add_le_add (hA i) (hR i)))
  by_cases hj : j ∈ S
  · simp [localOfRefCol, colRestrict_apply, hj]
  · simp [localOfRefCol, colRestrict_apply, hj]

omit [Fintype m] in
/-- A column-local operator whose reference has the columns of `A` in `S` is its reference. -/
theorem localOfRefCol_eq_self {S : Finset m} {A R : Matrix m m ℂ}
    (h : ∀ j ∈ S, ∀ i, A i j = R i j) : localOfRefCol S A R = R := by
  ext i j
  by_cases hj : j ∈ S <;> simp [localOfRefCol, colRestrict_apply, hj, h]

end Local

section Parametrix

variable [Fintype ι] [Fintype m] [DecidableEq m] {ω : m → m → ℝ≥0}

/-- **The left parametrix from column-restricted perturbations of references.** Let
`∑ₖ fₖ² = 1` with `0 ≤ fₖ ≤ 1`, `hₖ = diag fₖ`, and for each `k` a reference `Rₖ` with
`‖Rₖ⁻¹‖ ≤ G`, a set `Sₖ ⊇ supp fₖ` on whose columns `A` is within `v` of `Rₖ` (`v G ≤ 1/2`), and
`‖⁅A, hₖ⁆‖ ≤ c`. If every row meets at most `N` cutoffs, then the local operators
`Aₖ = Rₖ + (A - Rₖ) 1_{Sₖ}` are invertible with `‖Aₖ⁻¹‖ ≤ 2G`,
`(∑ₖ hₖ Aₖ⁻¹ hₖ) A = 1 - ∑ₖ hₖ Aₖ⁻¹ ⁅A, hₖ⁆`, and the majorants of the two families are bounded
by `N (2G)` and `N (c (2G))`. -/
theorem parametrixLeft_of_colRestrict (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hωd : ∀ i, ω i i ≤ 1) (f : ι → m → ℝ)
    (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1) (hpart : ∀ x, ∑ k, f k x ^ 2 = 1)
    (A : Matrix m m ℂ) (R : ι → Matrix m m ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω (Ring.inverse (R k)) ≤ G) (S : ι → Finset m)
    (hS : ∀ k x, f k x ≠ 0 → x ∈ S k)
    (hV : ∀ k, weightedRowNorm ω (colRestrict (S k) (A - R k)) ≤ v) (hvG : v * G ≤ 1 / 2)
    (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0) :
    (∀ k, IsUnit (localOfRefCol (S k) A (R k)) ∧
      weightedRowNorm ω (Ring.inverse (localOfRefCol (S k) A (R k))) ≤ 2 * G) ∧
    (∑ k, cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
        cutoffDiagonal (f k)) * A =
      1 - ∑ k, cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
        ⁅A, cutoffDiagonal (f k)⁆ ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
        cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
        ⁅A, cutoffDiagonal (f k)⁆).map (‖·‖)) ≤ N * (c * (2 * G)) := by
  set h : ι → Matrix m m ℂ := fun k ↦ cutoffDiagonal (f k) with hhdef
  set Aloc := fun k ↦ localOfRefCol (S k) A (R k) with hAloc
  have hloc : ∀ k, IsUnit (Aloc k) ∧ weightedRowNorm ω (Ring.inverse (Aloc k)) ≤ 2 * G :=
    fun k ↦ isUnit_and_weightedRowNorm_ringInverse_localOfRefCol_le hω0 hωm (hR k) (hRG k)
      (hV k) hvG
  have hpartM : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffDiagonal, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← hpart b]
      push_cast
      simp [sq]
    · simp [hab]
  have hlocid : ∀ k, h k * Ring.inverse (Aloc k) * A * h k = h k * h k := fun k ↦ by
    have hAh : A * h k = Aloc k * h k :=
      (localOfRefCol_mul_cutoffDiagonal (hS k) A (R k)).symm
    rw [Matrix.mul_assoc (h k * Ring.inverse (Aloc k)), hAh, ← Matrix.mul_assoc,
      Matrix.mul_assoc (h k), Ring.inverse_mul_cancel _ (hloc k).1, Matrix.mul_one]
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hf0 k a)]
      exact hf1 k a) hωd
  have hsand : ∀ k (X : Matrix m m ℂ),
      weightedRowNorm ω (h k * Ring.inverse (Aloc k) * X) ≤
        weightedRowNorm ω (Ring.inverse (Aloc k)) * weightedRowNorm ω X := fun k X ↦
    (weightedRowNorm_mul_le hωm _ _).trans (mul_le_mul_of_nonneg_right
      ((weightedRowNorm_mul_le hωm _ _).trans
        ((mul_le_mul_of_nonneg_right (hh1 k) zero_le).trans (by rw [one_mul]))) zero_le)
  have hNₚ : ∀ (X : ι → Matrix m m ℂ) x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y,
      (h k * Ring.inverse (Aloc k) * X k) x y = 0 := fun X x ↦ by
    obtain ⟨s, hs, hs0⟩ := hNP x
    refine ⟨s, hs, fun k hk y ↦ ?_⟩
    simp [hhdef, cutoffDiagonal, Matrix.mul_assoc, diagonal_mul, hs0 k hk]
  have hP : ∀ k, weightedRowNorm ω (h k * Ring.inverse (Aloc k) * h k) ≤ 2 * G := fun k ↦
    (hsand k (h k)).trans ((mul_le_of_le_one_right zero_le (hh1 k)).trans (hloc k).2)
  have hT : ∀ k, weightedRowNorm ω (h k * Ring.inverse (Aloc k) * ⁅A, h k⁆) ≤ c * (2 * G) :=
    fun k ↦ (hsand k _).trans (by rw [mul_comm]; exact mul_le_mul' (hc k) (hloc k).2)
  exact ⟨hloc, sum_mul_eq_one_sub hpartM hlocid,
    weightedRowNorm_sum_map_norm_le_of_card_le (hNₚ h) hP,
    weightedRowNorm_sum_map_norm_le_of_card_le (hNₚ fun k ↦ ⁅A, h k⁆) hT⟩

/-- **Left polymer kernels from column-restricted perturbations.** Under the hypotheses of
`parametrixLeft_of_colRestrict`, if every walk of length `j` is supported on at most `K (j + 1)`
cubes, `r ≥ 1` and `r^K (N (c (2G))) ≤ 1/2`, then `A` is invertible, every left polymer kernel
`S'(Z)` has `‖S'(Z)‖ ≤ 2 r^K (N (2G)) / r^{#Z}`, and `∑_Z S'(Z) = A⁻¹`. -/
theorem polymerKernelLeft_of_colRestrict [Fintype κ] [DecidableEq κ] (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hωd : ∀ i, ω i i ≤ 1) (f : ι → m → ℝ)
    (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1) (hpart : ∀ x, ∑ k, f k x ^ 2 = 1)
    (A : Matrix m m ℂ) (R : ι → Matrix m m ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω (Ring.inverse (R k)) ≤ G) (S : ι → Finset m)
    (hS : ∀ k x, f k x ≠ 0 → x ∈ S k)
    (hV : ∀ k, weightedRowNorm ω (colRestrict (S k) (A - R k)) ≤ v) (hvG : v * G ≤ 1 / 2)
    (hc : ∀ k, weightedRowNorm ω ⁅A, cutoffDiagonal (f k)⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω', #(supp ω') ≤ K * (ω'.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, weightedRowNorm ω (polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
            cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
            ⁅A, cutoffDiagonal (f k)⁆) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernelLeft supp
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
            cutoffDiagonal (f k))
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
            ⁅A, cutoffDiagonal (f k)⁆) Z = Ring.inverse A := by
  obtain ⟨-, hSA, hPm, hTm⟩ := parametrixLeft_of_colRestrict hω0 hωm hωd f hf0 hf1 hpart A R hR
    hRG S hS hV hvG hc hNP
  set P := fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
    cutoffDiagonal (f k)
  set T := fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRefCol (S k) A (R k)) *
    ⁅A, cutoffDiagonal (f k)⁆
  have hrK : 1 ≤ r ^ K := one_le_pow₀ hr
  have hq : (N : ℝ≥0) * (c * (2 * G)) ≤ 1 / 2 :=
    (le_mul_of_one_le_left zero_le hrK).trans hrq
  have hq1 : (N : ℝ≥0) * (c * (2 * G)) < 1 := hq.trans_lt (by norm_num)
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm hω0 hωm hSA hPm hTm
    hq1
  have hpq : r ^ K * ((N : ℝ≥0) * (c * (2 * G))) < 1 := hrq.trans_lt (by norm_num)
  refine ⟨hU, fun Z ↦ ?_, ?_⟩
  · refine (weightedRowNorm_polymerKernelLeft_le hω0 hωm hsupp P T hPm hTm hr hpq Z).trans ?_
    have hden : (1 : ℝ≥0) / 2 ≤ 1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq
      push_cast at this ⊢
      linarith
    rw [← NNReal.coe_le_coe]
    have hrZ : (0 : ℝ) < (r : ℝ) ^ #Z := pow_pos (by
      have := NNReal.coe_le_coe.2 hr
      push_cast at this
      linarith) _
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_pow, div_le_div_iff_of_pos_right hrZ]
    have hden' : (1 : ℝ) / 2 ≤ ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      exact_mod_cast hden
    have hnum : (0 : ℝ) ≤ (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrK0 : (0 : ℝ) ≤ (r : ℝ) ^ K := pow_nonneg (NNReal.coe_nonneg _) _
    calc (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) /
          ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ))
        ≤ (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) / (1 / 2)) := by
          gcongr
      _ = 2 * (r : ℝ) ^ K * (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := by ring
  · rw [sum_polymerKernelLeft hω0 hωm supp P T hPm hTm hq1]
    exact hsum.tsum_eq

end Parametrix

end Matrix
