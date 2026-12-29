/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Diagonal operators and the standard Hilbert basis of `ℓ²(I; F)`

* `lp.diagonal`: for a uniformly bounded family `D i : E →L[ℂ] G`, `‖D i‖ ≤ C`, the fibrewise
  operator `(D a)_i = D i (a i)` from `ℓ²(I; E)` to `ℓ²(I; G)` (`lp.diagonal_apply`), of norm at
  most `C` (`lp.norm_diagonal_le`), with adjoint the diagonal of the adjoints
  (`lp.adjoint_diagonal`) and composites the diagonal of the composites
  (`lp.diagonal_comp_diagonal`; on one fibre `lp.diagonal_mul_diagonal`) and differences the
  diagonal of the differences (`lp.diagonal_sub`);
* `lp.adjoint_singleContinuousLinearMap_apply`: the adjoint of `lp.single 2 n` is evaluation at `n`.
* `lp.singleHilbertBasis`: for an orthonormal basis `b` of `F`, the vectors `δ_i ⊗ b_k`
  (`lp.single 2 i (b k)`) form a Hilbert basis of `ℓ²(I; F)`.

## Searches

Mathlib has `lp.single`, `lp.inner_single_left` and the Hilbert basis structure `HilbertBasis`
with `HilbertBasis.mkOfOrthogonalEqBot`; it has no diagonal operators on `lp` and no Hilbert basis
of `ℓ²(I; F)` for a vector-valued `F`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

noncomputable section

namespace lp

variable {I E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

omit [InnerProductSpace ℂ F] in
theorem summable_norm_sq (a : lp (fun _ : I ↦ F) 2) : Summable fun i ↦ ‖a i‖ ^ 2 := by
  have := (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using this

/-- `‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2` in `ℓ²`, for any fibres. The statement is QuantumlibCore's (HEAD
`6a7a0222`, `QuantumlibCore/ToMathlib/Analysis/InnerProductSpace/LpShift.lean`, Axiomatic AI),
more general than the carrier's earlier constant-fibre one; the proof is the carrier's. -/
theorem norm_sq_eq_tsum {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (x : lp F 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using this

omit [InnerProductSpace ℂ F] in
theorem enorm_sq_eq_tsum (a : lp (fun _ : I ↦ F) 2) : ‖a‖ₑ ^ 2 = ∑' i, ‖a i‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_norm_sq a)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The diagonal (fibrewise) operator `(D a)_i = D i (a i)` of a family with `‖D i‖ ≤ C`. -/
def diagonal (D : I → E →L[ℂ] G) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) :
    lp (fun _ : I ↦ E) 2 →L[ℂ] lp (fun _ : I ↦ G) 2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨fun i ↦ D i (a i), memℓp_gen (by
        have h : ∀ i, ‖D i (a i)‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ 2 * ‖a i‖ ^ 2 := fun i ↦ by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (((D i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _))) 2
        exact Summable.of_nonneg_of_le (fun i ↦ by positivity) h
          ((summable_norm_sq a).mul_left _))⟩
      map_add' := fun a b ↦ by ext i; simp; rfl
      map_smul' := fun c a ↦ by ext i; simp }
    |C| fun a ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (abs_nonneg C) (norm_nonneg a))
        two_ne_zero).1 ?_
      rw [mul_pow, norm_sq_eq_tsum, norm_sq_eq_tsum, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ ((summable_norm_sq a).mul_left _)
      · simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((D i).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hD i).trans (le_abs_self C))
            (norm_nonneg _))) 2
      · exact summable_norm_sq _

theorem diagonal_apply (D : I → E →L[ℂ] G) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    (a : lp (fun _ : I ↦ E) 2) (i : I) : diagonal D hD a i = D i (a i) := by
  simp only [diagonal, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem norm_diagonal_le (D : I → E →L[ℂ] G) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) (hC : 0 ≤ C) :
    ‖diagonal D hD‖ ≤ C := by
  unfold diagonal
  exact (LinearMap.mkContinuous_norm_le _ (abs_nonneg C) _).trans (abs_of_nonneg hC).le

theorem diagonal_congr {D D' : I → E →L[ℂ] G} {C C' : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    (hD' : ∀ i, ‖D' i‖ ≤ C') (h : ∀ i, D i = D' i) : diagonal D hD = diagonal D' hD' := by
  ext a i
  simp [diagonal_apply, h]

theorem diagonal_sub (D D' : I → E →L[ℂ] G) {C C' : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    (hD' : ∀ i, ‖D' i‖ ≤ C') :
    diagonal D hD - diagonal D' hD' = diagonal (fun i ↦ D i - D' i) (C := C + C') fun i ↦
      (norm_sub_le _ _).trans (add_le_add (hD i) (hD' i)) := by
  ext a i
  simp only [_root_.sub_apply, lp.coeFn_sub, Pi.sub_apply, diagonal_apply]

theorem diagonal_comp_diagonal (D : I → F →L[ℂ] G) (D' : I → E →L[ℂ] F) {C C' : ℝ}
    (hD : ∀ i, ‖D i‖ ≤ C) (hD' : ∀ i, ‖D' i‖ ≤ C') :
    diagonal D hD ∘L diagonal D' hD' = diagonal (fun i ↦ D i ∘L D' i) (C := C * C') fun i ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hD i) (hD' i) (norm_nonneg _)
        ((norm_nonneg _).trans (hD i))) := by
  ext a i
  simp only [ContinuousLinearMap.comp_apply, diagonal_apply]

theorem diagonal_mul_diagonal (D D' : I → F →L[ℂ] F) {C C' : ℝ} (hD : ∀ i, ‖D i‖ ≤ C)
    (hD' : ∀ i, ‖D' i‖ ≤ C') :
    diagonal D hD * diagonal D' hD' = diagonal (fun i ↦ D i * D' i) (C := C * C') fun i ↦
      (norm_mul_le _ _).trans (mul_le_mul (hD i) (hD' i) (norm_nonneg _)
        ((norm_nonneg _).trans (hD i))) :=
  diagonal_comp_diagonal D D' hD hD'

theorem diagonal_eq_one {D : I → F →L[ℂ] F} {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) (h1 : ∀ i, D i = 1) :
    diagonal D hD = 1 := by
  ext a i
  simp [diagonal_apply, h1]

/-- **The adjoint of a diagonal operator** is the diagonal of the adjoints. -/
theorem adjoint_diagonal [CompleteSpace E] [CompleteSpace G] (D : I → E →L[ℂ] G) {C : ℝ}
    (hD : ∀ i, ‖D i‖ ≤ C) :
    ContinuousLinearMap.adjoint (diagonal D hD) =
      diagonal (fun i ↦ ContinuousLinearMap.adjoint (D i)) fun i ↦
        (LinearIsometryEquiv.norm_map _ _).le.trans (hD i) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [diagonal_apply, diagonal_apply, ContinuousLinearMap.adjoint_inner_left]

variable [DecidableEq I] [CompleteSpace F]

theorem diagonal_single (D : I → E →L[ℂ] G) {C : ℝ} (hD : ∀ i, ‖D i‖ ≤ C) (n : I) (u : E) :
    diagonal D hD (lp.single 2 n u) = lp.single 2 n (D n u) := by
  ext i
  rw [diagonal_apply, lp.single_apply, lp.single_apply]
  by_cases h : i = n
  · subst h; simp
  · simp [h]

omit [CompleteSpace F] in
theorem inner_single_single (i j : I) (v w : F) :
    ⟪(lp.single 2 i v : lp (fun _ : I ↦ F) 2), lp.single 2 j w⟫_ℂ =
      if i = j then ⟪v, w⟫_ℂ else 0 := by
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The adjoint of `lp.single 2 n` is the evaluation at `n`. -/
theorem adjoint_singleContinuousLinearMap_apply (n : I) (a : lp (fun _ : I ↦ F) 2) :
    ContinuousLinearMap.adjoint (lp.singleContinuousLinearMap ℂ (fun _ : I ↦ F) 2 n) a = a n :=
  ext_inner_right ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, singleContinuousLinearMap_apply,
      lp.inner_single_right]

/-- **The standard Hilbert basis** `δ_i ⊗ b_k` of `ℓ²(I; F)`. -/
def singleHilbertBasis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ F) :
    HilbertBasis (I × κ) ℂ (lp (fun _ : I ↦ F) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p ↦ (lp.single 2 p.1 (b p.2) : lp (fun _ : I ↦ F) 2))
    (by
      classical
      rw [orthonormal_iff_ite]
      rintro ⟨i, k⟩ ⟨j, l⟩
      rw [inner_single_single]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        exact orthonormal_iff_ite.1 b.orthonormal k l
      · simp [h])
    (by
      refine Submodule.eq_bot_iff _ |>.2 fun x hx ↦ ?_
      rw [Submodule.mem_orthogonal'] at hx
      ext i
      have hk : ∀ k, ⟪b k, x i⟫_ℂ = 0 := fun k ↦ by
        have := hx (lp.single 2 i (b k)) (Submodule.subset_span ⟨(i, k), rfl⟩)
        rwa [inner_eq_zero_symm, lp.inner_single_left] at this
      rw [← b.sum_repr' (x i)]
      simp [hk])

@[simp]
theorem singleHilbertBasis_apply {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ F)
    (p : I × κ) : singleHilbertBasis b p = lp.single 2 p.1 (b p.2) := by
  simp [singleHilbertBasis]

end lp
