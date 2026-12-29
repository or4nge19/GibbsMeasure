/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Dirichlet
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# Bounds of the pieces of a Dirichlet parametrix

The per-cube bounds of the random walk expansion
`Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix` in a weighted row norm, from the
bounds of the operator, of the local inverses and of the variation of the cutoffs (T. Bałaban,
CMP 99 (1985), 389, (3.89): `|K(h_□) G'_□ h_□| ≤ O(M⁻¹)` from the bound (3.42) of `G'_□`).

* `Matrix.weightedRowNorm_le_card_mul`: rows with at most `K` entries, each at most `E`.
* `Matrix.weightedRowNorm_mono_of_ne_zero`: the weight is read only on the nonzero entries.
* `Matrix.weightedRowNorm_chartInverse_ofInjOn_val_le`: the weighted row norm of a Dirichlet local
  inverse is at most that of the inverse of the compression, the weight read on the domain.
* `Matrix.weightedRowNorm_cutoffDiagonal_mul_mul_cutoffDiagonal_le`: `‖h G h‖ ≤ ‖G‖`.
* `Matrix.weightedRowNorm_lie_cutoffDiagonal_mul_mul_cutoffDiagonal_le`: **the defect bound**
  `‖⁅h, A⁆ G h‖ ≤ ε ‖A‖ ‖G‖` if `|f x - f y| ≤ ε` wherever `A x y ≠ 0`.
* `Matrix.sum_norm_apply_le_card_mul_sum_l2_blockNorm`: an absolute row sum is at most `K` times
  the sum of the `ℓ²` block norms of its block row, if the blocks of columns have at most `K`
  columns.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.87)–(3.90).
-/

@[expose] public section

noncomputable section

open Finset Parametrix PEquiv
open scoped NNReal

namespace Matrix

section Rows

variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]

/-- **Rows with few entries**: if every row of `A` has at most `K` nonzero entries and every
weighted entry is at most `E`, the weighted row norm of `A` is at most `K E`. -/
theorem weightedRowNorm_le_card_mul {w : m → n → ℝ≥0} {A : Matrix m n R} {K : ℕ} {E : ℝ≥0}
    (hK : ∀ i, ∃ s : Finset n, s.card ≤ K ∧ ∀ j ∉ s, A i j = 0)
    (hE : ∀ i j, w i j * ‖A i j‖₊ ≤ E) : weightedRowNorm w A ≤ K * E := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  obtain ⟨s, hs, h0⟩ := hK i
  rw [← sum_subset (subset_univ s) fun j _ hj ↦ by simp [h0 j hj]]
  calc ∑ j ∈ s, w i j * ‖A i j‖₊ ≤ ∑ _j ∈ s, E := sum_le_sum fun j _ ↦ hE i j
    _ = s.card * E := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) bot_le

/-- **The weighted row norm reads the weight only on the support**: if `w ≤ w'` at the nonzero
entries of `A` and `‖A i j‖ ≤ ‖B i j‖`, then `‖A‖_w ≤ ‖B‖_{w'}`. -/
theorem weightedRowNorm_mono_of_ne_zero {R' : Type*} [SeminormedAddCommGroup R']
    {w w' : m → n → ℝ≥0} {A : Matrix m n R} {B : Matrix m n R'}
    (hw : ∀ i j, A i j ≠ 0 → w i j ≤ w' i j)
    (h : ∀ i j, ‖A i j‖₊ ≤ ‖B i j‖₊) : weightedRowNorm w A ≤ weightedRowNorm w' B :=
  weightedRowNorm_le_iff.2 fun i ↦ (sum_le_sum fun j _ ↦ by
    by_cases hA : A i j = 0
    · simp [hA]
    · exact mul_le_mul' (hw i j hA) (h i j)).trans (sum_le_weightedRowNorm i)

/-- **The row norm for the weight `1` from the absolute row sums.** -/
theorem weightedRowNorm_one_le_of_sum_norm_le {A : Matrix m n R} {c : ℝ≥0}
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : weightedRowNorm 1 A ≤ c :=
  weightedRowNorm_le_iff.2 fun i ↦ by
    rw [← NNReal.coe_le_coe]
    push_cast [Pi.one_apply, one_mul, coe_nnnorm]
    exact h i

end Rows

section Dirichlet

variable {m : Type*} [Fintype m] [DecidableEq m] {p : m → Prop} [DecidablePred p]

/-- **The weighted row norm of a Dirichlet local inverse**: the inverse of a compression
`A' : Matrix {x // p x} {x // p x} ℂ` extended by zero has weighted row norm at most that of
`A'⁻¹` for the weight read on the domain. -/
theorem weightedRowNorm_chartInverse_ofInjOn_val_le (w : m → m → ℝ≥0)
    (A' : Matrix {x // p x} {x // p x} ℂ) :
    weightedRowNorm w (chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) A') ≤
      weightedRowNorm (fun x y : {x // p x} ↦ w x.1 y.1) (Ring.inverse A') := by
  set π := ofInjOn (Subtype.val : {x // p x} → m) univ Subtype.val_injective.injOn
  refine weightedRowNorm_le_iff.2 fun a ↦ ?_
  by_cases ha : p a
  · have hcol : ∀ b, ¬ p b → chartInverse π A' a b = 0 := fun b hb ↦
      toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right π (Ring.inverse A') a
        (ofInjOn_symm_apply_of_notMem fun x _ hx ↦ hb (by rw [← hx]; exact x.2))
    rw [← sum_filter_of_ne (p := p) fun b _ hb ↦ by_contra fun h ↦
        hb (by rw [hcol b h, nnnorm_zero, mul_zero]),
      sum_subtype (p := p) (univ.filter p) (fun x ↦ by simp)
        (fun b ↦ w a b * ‖chartInverse π A' a b‖₊)]
    refine le_of_eq_of_le (sum_congr rfl fun y _ ↦ ?_)
      (sum_le_weightedRowNorm (w := fun x y : {x // p x} ↦ w x.1 y.1) (A := Ring.inverse A')
        ⟨a, ha⟩)
    rw [chartInverse_apply_of_eq_some π A' (x := ⟨a, ha⟩) (y := y)
      (ofInjOn_apply_of_mem (mem_univ _)) (ofInjOn_apply_of_mem (mem_univ _))]
  · rw [sum_eq_zero fun b _ ↦ by
      rw [chartInverse_ofInjOn_val_apply_of_not_left A' ha, nnnorm_zero, mul_zero]]
    exact bot_le

end Dirichlet

section Cutoff

variable {m : Type*} [Fintype m] [DecidableEq m] {w : m → m → ℝ≥0}

/-- A cutoff with values in `[-1, 1]` has weighted row norm at most one. -/
theorem weightedRowNorm_cutoffDiagonal_le_one (hw1 : ∀ x, w x x ≤ 1) {f : m → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : weightedRowNorm w (cutoffDiagonal f) ≤ 1 :=
  weightedRowNorm_diagonal_le_one (d := fun x ↦ (f x : ℂ)) (fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Complex.norm_real, Real.norm_eq_abs]
    exact hf x) hw1

/-- **The piece `h G h`**: `‖h G h‖ ≤ ‖G‖` for a cutoff with values in `[-1, 1]` and a
submultiplicative weight at most one on the diagonal. -/
theorem weightedRowNorm_cutoffDiagonal_mul_mul_cutoffDiagonal_le
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hw1 : ∀ x, w x x ≤ 1) {f : m → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (G : Matrix m m ℂ) :
    weightedRowNorm w (cutoffDiagonal f * G * cutoffDiagonal f) ≤ weightedRowNorm w G := by
  have hh := weightedRowNorm_cutoffDiagonal_le_one hw1 hf
  calc weightedRowNorm w (cutoffDiagonal f * G * cutoffDiagonal f)
      ≤ weightedRowNorm w (cutoffDiagonal f * G) * weightedRowNorm w (cutoffDiagonal f) :=
        weightedRowNorm_mul_le hw _ _
    _ ≤ weightedRowNorm w (cutoffDiagonal f) * weightedRowNorm w G * 1 := by
        gcongr
        exact weightedRowNorm_mul_le hw _ _
    _ ≤ 1 * weightedRowNorm w G * 1 := by gcongr
    _ = weightedRowNorm w G := by ring

/-- **The defect bound** (T. Bałaban, CMP 99 (1985), 389, (3.89), the commutator step): if the
cutoff `f` takes values in `[-1, 1]` and varies by at most `ε` across the entries of `A`
(`|f x - f y| ≤ ε` wherever `A x y ≠ 0`), then `‖⁅h, A⁆ G h‖ ≤ ε ‖A‖ ‖G‖`, `h = diag f`, for a
submultiplicative weight at most one on the diagonal. -/
theorem weightedRowNorm_lie_cutoffDiagonal_mul_mul_cutoffDiagonal_le
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hw1 : ∀ x, w x x ≤ 1) {f : m → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {A : Matrix m m ℂ} {ε : ℝ≥0}
    (hε : ∀ x y, A x y ≠ 0 → |f x - f y| ≤ ε) (G : Matrix m m ℂ) :
    weightedRowNorm w (⁅cutoffDiagonal f, A⁆ * G * cutoffDiagonal f) ≤
      ε * weightedRowNorm w A * weightedRowNorm w G := by
  have hh := weightedRowNorm_cutoffDiagonal_le_one hw1 hf
  have hlie : weightedRowNorm w ⁅cutoffDiagonal f, A⁆ ≤ ε * weightedRowNorm w A :=
    weightedRowNorm_lie_diagonal_le (d := fun x ↦ (f x : ℂ)) (fun _ _ ↦ mul_comm _ _)
      fun x y hxy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact hε x y hxy
  calc weightedRowNorm w (⁅cutoffDiagonal f, A⁆ * G * cutoffDiagonal f)
      ≤ weightedRowNorm w (⁅cutoffDiagonal f, A⁆ * G) *
          weightedRowNorm w (cutoffDiagonal f) := weightedRowNorm_mul_le hw _ _
    _ ≤ weightedRowNorm w ⁅cutoffDiagonal f, A⁆ * weightedRowNorm w G * 1 := by
        gcongr
        exact weightedRowNorm_mul_le hw _ _
    _ ≤ ε * weightedRowNorm w A * weightedRowNorm w G * 1 := by gcongr
    _ = ε * weightedRowNorm w A * weightedRowNorm w G := by ring

end Cutoff

section Block

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n Y : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] [Fintype Y]
  [DecidableEq Y]

/-- **An absolute row sum from the `ℓ²` block norms**: if every block of columns has at most `K`
columns, `∑_b ‖A a b‖ ≤ K ∑_{y'} |A|(p a, y')`. -/
theorem sum_norm_apply_le_card_mul_sum_l2_blockNorm (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) {K : ℕ} (hK : ∀ y', (univ.filter fun b ↦ q b = y').card ≤ K) (a : m) :
    ∑ b, ‖A a b‖ ≤ K * ∑ y', blockNorm p q A (p a) y' := by
  rw [← sum_fiberwise univ q, mul_sum]
  refine sum_le_sum fun y' _ ↦ ?_
  calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖
      ≤ ∑ _b ∈ univ.filter (fun b ↦ q b = y'), blockNorm p q A (p a) y' :=
        sum_le_sum fun b hb ↦ by
          have h := norm_apply_le_l2_opNorm (blockIndicator p q A (p a) y') a b
          rwa [blockIndicator_apply,
            ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, (mem_filter.1 hb).2⟩)] at h
    _ = (univ.filter fun b ↦ q b = y').card * blockNorm p q A (p a) y' := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ K * blockNorm p q A (p a) y' :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK y') (norm_nonneg _)

end Block

end Matrix

/-- info:
'Matrix.weightedRowNorm_le_card_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_le_card_mul

/-- info:
'Matrix.weightedRowNorm_one_le_of_sum_norm_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_one_le_of_sum_norm_le

/-- info:
'Matrix.weightedRowNorm_chartInverse_ofInjOn_val_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_chartInverse_ofInjOn_val_le

/-- info:
'Matrix.weightedRowNorm_cutoffDiagonal_le_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_cutoffDiagonal_le_one

/-- info:
'Matrix.weightedRowNorm_cutoffDiagonal_mul_mul_cutoffDiagonal_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_cutoffDiagonal_mul_mul_cutoffDiagonal_le

/-- info:
'Matrix.weightedRowNorm_lie_cutoffDiagonal_mul_mul_cutoffDiagonal_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_lie_cutoffDiagonal_mul_mul_cutoffDiagonal_le

/-- info:
'Matrix.sum_norm_apply_le_card_mul_sum_l2_blockNorm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_norm_apply_le_card_mul_sum_l2_blockNorm

/-- info:
'Matrix.weightedRowNorm_mono_of_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_mono_of_ne_zero
