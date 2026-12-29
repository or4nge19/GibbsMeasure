/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Parametrices from row-restricted perturbations of local references

A walk expansion needs, for each cube `k` of a quadratic partition of unity `∑ₖ hₖ² = 1`, a local
operator `Aₖ` whose rows agree with those of `A` under the cutoff `hₖ` and whose inverse is
bounded. This file builds them from **references** `Rₖ` with bounded inverses: the operator

  `Aₖ = Rₖ + 1_{Sₖ} (A - Rₖ)`

agrees with `A` on the rows of a set `Sₖ ⊇ supp hₖ` and with `Rₖ` elsewhere, and it is a small
perturbation of `Rₖ` when `A` is close to `Rₖ` on the rows of `Sₖ`
(`Matrix.rowRestrict`, `Matrix.isUnit_and_weightedRowNorm_ringInverse_localOfRef_le`). The
references can be global (the zero-field operator, gauge transformed to the cube) or local (an
operator known to have a walk expansion, perturbed to complex data); in either case only the rows
under the cutoff need to be close.

## Main results

* `Matrix.parametrix_of_rowRestrict`: the local inverses exist with `‖Aₖ⁻¹‖ ≤ 2G`, the parametrix
  identity `A ∑ hₖ Aₖ⁻¹ hₖ = 1 - ∑ ⁅hₖ, A⁆ Aₖ⁻¹ hₖ` holds, and with at most `N` cutoffs meeting
  each row the majorants are bounded by `N (2G)` and `N (c (2G))`, `c` a bound on the
  commutators.
* `Matrix.polymerKernel_of_rowRestrict`: hence, when `r^K (2 N c G) ≤ 1/2`, `A` is invertible and
  its polymer kernels have `‖S(Z)‖ ≤ 2 r^K (2 N G) / r^{#Z}` and add up to `A⁻¹`.

Searched (pin `d13f23b7`): the parametrix identity `Parametrix.mul_sum_eq_one_sub`, the Neumann
perturbation `Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le`, the overlap count
`Matrix.weightedRowNorm_sum_map_norm_le_of_card_le` and the polymer kernels
(`Matrix.weightedRowNorm_polymerKernel_le`, `Matrix.sum_polymerKernel`) of the carrier are
consumed. The carrier builds local operators for real `U(1)` data by continuing the data with a
pure gauge (`AffineSignedPerm.localBlockedChamberDirac`); no row-restricted perturbation exists.
-/

@[expose] public section

noncomputable section

open Finset Parametrix
open scoped NNReal

namespace Matrix

variable {ι κ m n R : Type*}

/-- **The rows of `M` in `S`**, the other rows set to zero. -/
def rowRestrict [DecidableEq m] [Zero R] (S : Finset m) (M : Matrix m n R) : Matrix m n R :=
  of fun i j ↦ if i ∈ S then M i j else 0

theorem rowRestrict_apply [DecidableEq m] [Zero R] (S : Finset m) (M : Matrix m n R) (i : m)
    (j : n) :
    rowRestrict S M i j = if i ∈ S then M i j else 0 :=
  rfl

/-- Restricting to the rows of `S` is multiplication by the diagonal indicator of `S`. -/
theorem rowRestrict_eq_diagonal_mul [DecidableEq m] [Fintype m] [NonAssocSemiring R]
    (S : Finset m) (M : Matrix m n R) :
    rowRestrict S M = diagonal (fun i ↦ if i ∈ S then (1 : R) else 0) * M := by
  ext i j
  rw [rowRestrict_apply, diagonal_mul]
  split_ifs <;> simp

/-- The cutoff matrix `diag (f x)` of a real function. -/
def cutoffDiagonal [DecidableEq m] (f : m → ℝ) : Matrix m m ℂ :=
  diagonal fun x ↦ (f x : ℂ)

section Local

variable [Fintype m] [DecidableEq m]

/-- **The local operator of a reference**: `R + 1_S (A - R)`, the rows of `A` in `S` and those
of `R` elsewhere. -/
def localOfRef (S : Finset m) (A R : Matrix m m ℂ) : Matrix m m ℂ :=
  R + rowRestrict S (A - R)

/-- Under a cutoff supported in `S`, the local operator has the rows of `A`. -/
theorem cutoffDiagonal_mul_localOfRef {f : m → ℝ} {S : Finset m} (hS : ∀ x, f x ≠ 0 → x ∈ S)
    (A R : Matrix m m ℂ) : cutoffDiagonal f * localOfRef S A R = cutoffDiagonal f * A := by
  ext x y
  simp only [cutoffDiagonal, diagonal_mul, localOfRef, Matrix.add_apply, rowRestrict_apply]
  by_cases hx : f x = 0
  · simp [hx]
  · simp [hS x hx]

variable {ω : m → m → ℝ≥0}

/-- **The local inverse of a reference perturbed on rows**: if `‖R⁻¹‖ ≤ G` and the rows in `S`
of `A - R` have weighted norm at most `v` with `v G ≤ 1/2`, then `R + 1_S (A - R)` is invertible
with `‖(R + 1_S (A - R))⁻¹‖ ≤ 2 G`. -/
theorem isUnit_and_weightedRowNorm_ringInverse_localOfRef_le (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {S : Finset m} {A R : Matrix m m ℂ} (hR : IsUnit R)
    {G v : ℝ≥0} (hRG : weightedRowNorm ω (Ring.inverse R) ≤ G)
    (hV : weightedRowNorm ω (rowRestrict S (A - R)) ≤ v) (hvG : v * G ≤ 1 / 2) :
    IsUnit (localOfRef S A R) ∧ weightedRowNorm ω (Ring.inverse (localOfRef S A R)) ≤ 2 * G :=
  isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hR hRG hV hvG

/-- **A local operator near a base**: if the rows in `S` of `A - B` and all the rows of `R - B`
have weighted norm at most `v`, so does `R + 1_S (A - R) - B`. -/
theorem weightedRowNorm_localOfRef_sub_le {S : Finset m} {A R B : Matrix m m ℂ} {v : ℝ≥0}
    (hA : weightedRowNorm ω (rowRestrict S (A - B)) ≤ v) (hR : weightedRowNorm ω (R - B) ≤ v) :
    weightedRowNorm ω (localOfRef S A R - B) ≤ v := by
  rw [weightedRowNorm_le_iff] at hA hR ⊢
  intro i
  by_cases hi : i ∈ S
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (hA i)
    simp [localOfRef, rowRestrict_apply, hi]
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (hR i)
    simp [localOfRef, rowRestrict_apply, hi]

omit [Fintype m] in
/-- A local operator whose reference has the rows of `A` in `S` is its reference. -/
theorem localOfRef_eq_self {S : Finset m} {A R : Matrix m m ℂ}
    (h : ∀ i ∈ S, ∀ j, A i j = R i j) : localOfRef S A R = R := by
  ext i j
  by_cases hi : i ∈ S <;> simp [localOfRef, rowRestrict_apply, hi, h]

end Local

section Parametrix

variable [Fintype ι] [Fintype m] [DecidableEq m] {ω : m → m → ℝ≥0}

/-- **The parametrix from row-restricted perturbations of references.** Let `∑ₖ fₖ² = 1` with
`0 ≤ fₖ ≤ 1`, `hₖ = diag fₖ`, and for each `k` a reference `Rₖ` with `‖Rₖ⁻¹‖ ≤ G`, a row set
`Sₖ ⊇ supp fₖ` on which `A` is within `v` of `Rₖ` (`v G ≤ 1/2`), and `‖⁅hₖ, A⁆‖ ≤ c`. If every row
meets at most `N` cutoffs and at most `N` commutators, then the local operators
`Aₖ = Rₖ + 1_{Sₖ} (A - Rₖ)` are invertible with `‖Aₖ⁻¹‖ ≤ 2G`,
`A ∑ₖ hₖ Aₖ⁻¹ hₖ = 1 - ∑ₖ ⁅hₖ, A⁆ Aₖ⁻¹ hₖ`, and the majorants of the two families are bounded by
`N (2G)` and `N (c (2G))`. -/
theorem parametrix_of_rowRestrict (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hωd : ∀ i, ω i i ≤ 1) (f : ι → m → ℝ)
    (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1) (hpart : ∀ x, ∑ k, f k x ^ 2 = 1)
    (A : Matrix m m ℂ) (R : ι → Matrix m m ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω (Ring.inverse (R k)) ≤ G) (S : ι → Finset m)
    (hS : ∀ k x, f k x ≠ 0 → x ∈ S k)
    (hV : ∀ k, weightedRowNorm ω (rowRestrict (S k) (A - R k)) ≤ v) (hvG : v * G ≤ 1 / 2)
    (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0) :
    (∀ k, IsUnit (localOfRef (S k) A (R k)) ∧
      weightedRowNorm ω (Ring.inverse (localOfRef (S k) A (R k))) ≤ 2 * G) ∧
    A * ∑ k, cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
        cutoffDiagonal (f k) =
      1 - ∑ k, ⁅cutoffDiagonal (f k), A⁆ * Ring.inverse (localOfRef (S k) A (R k)) *
        cutoffDiagonal (f k) ∧
    weightedRowNorm ω (∑ k, (cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
        cutoffDiagonal (f k)).map (‖·‖)) ≤ N * (2 * G) ∧
    weightedRowNorm ω (∑ k, (⁅cutoffDiagonal (f k), A⁆ *
        Ring.inverse (localOfRef (S k) A (R k)) * cutoffDiagonal (f k)).map (‖·‖)) ≤
      N * (c * (2 * G)) := by
  set h : ι → Matrix m m ℂ := fun k ↦ cutoffDiagonal (f k) with hhdef
  set Aloc := fun k ↦ localOfRef (S k) A (R k) with hAloc
  have hloc : ∀ k, IsUnit (Aloc k) ∧ weightedRowNorm ω (Ring.inverse (Aloc k)) ≤ 2 * G :=
    fun k ↦ isUnit_and_weightedRowNorm_ringInverse_localOfRef_le hω0 hωm (hR k) (hRG k) (hV k)
      hvG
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
  have hlocid : ∀ k, h k * A * Ring.inverse (Aloc k) * h k = h k * h k := fun k ↦ by
    have hhA : h k * A = h k * Aloc k :=
      (cutoffDiagonal_mul_localOfRef (hS k) A (R k)).symm
    rw [hhA, Ring.mul_inverse_cancel_right _ _ (hloc k).1]
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hf0 k a)]
      exact hf1 k a) hωd
  have hsand : ∀ k (X : Matrix m m ℂ),
      weightedRowNorm ω (X * Ring.inverse (Aloc k) * h k) ≤
        weightedRowNorm ω X * weightedRowNorm ω (Ring.inverse (Aloc k)) := fun k X ↦
    (weightedRowNorm_mul_le hωm _ _).trans ((mul_le_mul_of_nonneg_left (hh1 k) zero_le).trans
      (by rw [mul_one]; exact weightedRowNorm_mul_le hωm _ _))
  have hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y,
      (h k * Ring.inverse (Aloc k) * h k) x y = 0 := fun x ↦ by
    obtain ⟨s, hs, hs0⟩ := hNP x
    refine ⟨s, hs, fun k hk y ↦ ?_⟩
    simp [hhdef, cutoffDiagonal, mul_diagonal, diagonal_mul, hs0 k hk]
  have hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ y,
      (⁅h k, A⁆ * Ring.inverse (Aloc k) * h k) x y = 0 := fun x ↦ by
    obtain ⟨s, hs, hs0⟩ := hNT x
    refine ⟨s, hs, fun k hk y ↦ ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun e _ ↦ by rw [hs0 k hk e, zero_mul]
  have hP : ∀ k, weightedRowNorm ω (h k * Ring.inverse (Aloc k) * h k) ≤ 2 * G := fun k ↦
    (hsand k (h k)).trans ((mul_le_of_le_one_left zero_le (hh1 k)).trans (hloc k).2)
  have hT : ∀ k, weightedRowNorm ω (⁅h k, A⁆ * Ring.inverse (Aloc k) * h k) ≤ c * (2 * G) :=
    fun k ↦ (hsand k _).trans (mul_le_mul' (hc k) (hloc k).2)
  exact ⟨hloc, mul_sum_eq_one_sub hpartM hlocid,
    weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hP,
    weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hT⟩

/-- **Polymer kernels from row-restricted perturbations.** Under the hypotheses of
`parametrix_of_rowRestrict`, if every walk of length `j` is supported on at most `K (j + 1)`
cubes, `r ≥ 1` and `r^K (N (c (2G))) ≤ 1/2`, then `A` is invertible, every polymer kernel `S(Z)`
of the walk expansion converges absolutely with `‖S(Z)‖ ≤ 2 r^K (N (2G)) / r^{#Z}`, and
`∑_Z S(Z) = A⁻¹`. -/
theorem polymerKernel_of_rowRestrict [Fintype κ] [DecidableEq κ] (hω0 : ∀ i j, ω i j ≠ 0)
    (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hωd : ∀ i, ω i i ≤ 1) (f : ι → m → ℝ)
    (hf0 : ∀ k x, 0 ≤ f k x) (hf1 : ∀ k x, f k x ≤ 1) (hpart : ∀ x, ∑ k, f k x ^ 2 = 1)
    (A : Matrix m m ℂ) (R : ι → Matrix m m ℂ) (hR : ∀ k, IsUnit (R k)) {G v c : ℝ≥0}
    (hRG : ∀ k, weightedRowNorm ω (Ring.inverse (R k)) ≤ G) (S : ι → Finset m)
    (hS : ∀ k x, f k x ≠ 0 → x ∈ S k)
    (hV : ∀ k, weightedRowNorm ω (rowRestrict (S k) (A - R k)) ≤ v) (hvG : v * G ≤ 1 / 2)
    (hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), A⁆ ≤ c) {N : ℕ}
    (hNP : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, f k x = 0)
    (hNT : ∀ x, ∃ s : Finset ι, s.card ≤ N ∧ ∀ k ∉ s, ∀ e, ⁅cutoffDiagonal (f k), A⁆ x e = 0)
    {supp : (j : ℕ) × (Fin (j + 1) → ι) → Finset κ} {K : ℕ}
    (hsupp : ∀ ω', #(supp ω') ≤ K * (ω'.1 + 1)) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * (N * (c * (2 * G))) ≤ 1 / 2) :
    IsUnit A ∧
      (∀ Z, Summable fun ω' : (j : ℕ) × (Fin (j + 1) → ι) ↦
        if supp ω' = Z then (1 : Matrix m m ℂ) * walkProd
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k)) ω'.2 else 0) ∧
      (∀ Z, weightedRowNorm ω (polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k)) Z) ≤ 2 * r ^ K * (N * (2 * G)) / r ^ #Z) ∧
      ∑ Z, polymerKernel supp 1
          (fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k))
          (fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * Ring.inverse (localOfRef (S k) A (R k)) *
            cutoffDiagonal (f k)) Z = Ring.inverse A := by
  obtain ⟨-, hAS, hPm, hTm⟩ := parametrix_of_rowRestrict hω0 hωm hωd f hf0 hf1 hpart A R hR hRG
    S hS hV hvG hc hNP hNT
  set P := fun k ↦ cutoffDiagonal (f k) * Ring.inverse (localOfRef (S k) A (R k)) *
    cutoffDiagonal (f k)
  set T := fun k ↦ ⁅cutoffDiagonal (f k), A⁆ * Ring.inverse (localOfRef (S k) A (R k)) *
    cutoffDiagonal (f k)
  have hrK : 1 ≤ r ^ K := one_le_pow₀ hr
  have hq : (N : ℝ≥0) * (c * (2 * G)) ≤ 1 / 2 :=
    (le_mul_of_one_le_left zero_le hrK).trans hrq
  have hq1 : (N : ℝ≥0) * (c * (2 * G)) < 1 := hq.trans_lt (by norm_num)
  have hP1 : weightedRowNorm ω (∑ i, ((1 : Matrix m m ℂ) * P i).map (‖·‖)) ≤ N * (2 * G) := by
    simpa only [Matrix.one_mul] using hPm
  obtain ⟨hU, hsum, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hω0 hωm hAS hPm hTm hq1
  have hpq : r ^ K * ((N : ℝ≥0) * (c * (2 * G))) < 1 := hrq.trans_lt (by norm_num)
  refine ⟨hU, fun Z ↦ summable_polymerKernel hω0 hωm supp 1 P T hP1 hTm hq1 Z, fun Z ↦ ?_, ?_⟩
  · refine (weightedRowNorm_polymerKernel_le hω0 hωm hsupp 1 P T hP1 hTm hr hpq Z).trans ?_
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
    have hpos : (0 : ℝ) < ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ) := by
      linarith
    have hnum : (0 : ℝ) ≤ (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrK0 : (0 : ℝ) ≤ (r : ℝ) ^ K := pow_nonneg (NNReal.coe_nonneg _) _
    calc (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) /
          ((1 - r ^ K * ((N : ℝ≥0) * (c * (2 * G))) : ℝ≥0) : ℝ))
        ≤ (r : ℝ) ^ K * ((((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) / (1 / 2)) := by
          gcongr
      _ = 2 * (r : ℝ) ^ K * (((N : ℝ≥0) * (2 * G) : ℝ≥0) : ℝ) := by ring
  · rw [sum_polymerKernel hω0 hωm supp 1 P T hP1 hTm hq1]
    simpa only [Matrix.one_mul] using hsum.tsum_eq

end Parametrix

end Matrix
