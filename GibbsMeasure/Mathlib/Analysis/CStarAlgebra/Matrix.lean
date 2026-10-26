/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The `L²` operator norm of matrices: eigenvalues and determinants; traces of unitaries

For the `L²` operator norm on `Matrix n n 𝕜` (scope `Matrix.Norms.L2Operator`):

* `l2_opNorm_one_le`: `‖1‖ ≤ 1`; `norm_apply_le_l2_opNorm`: `‖A i j‖ ≤ ‖A‖`;
  `l2_opNorm_submatrix_le`: submatrices along injections have smaller norm;
  `sum_norm_mulVec_sq_le`: `‖A v‖² ≤ ‖A‖² ‖v‖²` as sums, and conversely
  `l2_opNorm_le_of_sum_norm_mulVec_sq_le`; `sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq`:
  `L ‖v‖² ≤ Re ⟨v, A v⟩` gives `L² ‖v‖² ≤ ‖A v‖²`.
* `abs_eigenvalues_le_l2_opNorm`: the eigenvalues of a Hermitian matrix are bounded by its norm.
* `norm_det_le_l2_opNorm_pow`: `‖det A‖ ≤ ‖A‖ ^ card n` (`|det A|² = det (Aᴴ A)` is the product of
  the eigenvalues of `Aᴴ A`, each at most `‖Aᴴ A‖ = ‖A‖²`).

Searched (pin `d13f23b7`): `Mathlib/Analysis/CStarAlgebra/Matrix.lean` (`l2_opNorm_*`: diagonal,
conjugate transpose, C⋆-identity, `mulVec`), `Mathlib/Analysis/Matrix/Spectrum.lean`
(`IsHermitian.det_eq_prod_eigenvalues`, `mulVec_eigenvectorBasis`), `rg "det.*‖|norm_det"`: no
norm bound for eigenvalues or determinants; `Matrix.det_le` bounds by the entries only.

The entries of a unitary matrix have norm at most `1` (`entry_norm_bound_of_unitary`), so the real
part of its trace is at most the dimension in absolute value:
`|re tr U| ≤ card n` (`Matrix.UnitaryGroup.abs_re_trace_le_card`). This bounds the Wilson action
of a unitary representation plaquette by plaquette.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `‖A v‖² ≤ ‖A‖² ‖v‖²` for the `L²` operator norm, with the squared norms as sums. -/
theorem sum_norm_mulVec_sq_le {m : Type*} [Fintype m] (A : Matrix m n 𝕜) (v : n → 𝕜) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 v)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

/-- **An entry is at most the `L²` operator norm**: `‖A i j‖ ≤ ‖A‖` (`A` applied to the `j`-th
basis vector). -/
theorem norm_apply_le_l2_opNorm {m : Type*} [Fintype m] (A : Matrix m n 𝕜)
    (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := sum_norm_mulVec_sq_le A (Pi.single j 1)
  have hcol : ∀ k, (A *ᵥ Pi.single j 1) k = A k j := fun k ↦ by
    simp [mulVec_single]
  have hone : ∑ l, ‖(Pi.single j (1 : 𝕜) : n → 𝕜) l‖ ^ 2 = 1 := by
    simp [Pi.single_apply, apply_ite]
  simp only [hcol, hone, mul_one] at h
  have hi := Finset.single_le_sum (f := fun k ↦ ‖A k j‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hi.trans h)

/-- An `L²` bound `‖A v‖² ≤ C² ‖v‖²` for every `v`, `C ≥ 0`, bounds the operator norm: `‖A‖ ≤ C`
(also for rectangular `A`). -/
theorem l2_opNorm_le_of_sum_norm_mulVec_sq_le {m : Type*} [Fintype m] {A : Matrix m n 𝕜} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : n → 𝕜, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

omit [DecidableEq n] in
/-- **A coercive real part bounds below**: if `L ‖v‖² ≤ Re ⟨v, A v⟩` with `L ≥ 0`, then
`L² ‖v‖² ≤ ‖A v‖²` (Cauchy–Schwarz). -/
theorem sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq {A : Matrix n n 𝕜} {L : ℝ} (hL : 0 ≤ L)
    (v : n → 𝕜) (h : L * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    L ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := by
  set x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  set y : EuclideanSpace 𝕜 n := WithLp.toLp 2 (A *ᵥ v)
  have hx : ∑ i, ‖v i‖ ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hy : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hCS : RCLike.re (star v ⬝ᵥ (A *ᵥ v)) ≤ ‖x‖ * ‖y‖ := by
    have : star v ⬝ᵥ (A *ᵥ v) = inner 𝕜 x y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [this]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  rw [hx, hy]
  rw [hx] at h
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have h1 : L * ‖x‖ * ‖x‖ ≤ ‖y‖ * ‖x‖ := by nlinarith
    have h2 : L * ‖x‖ ≤ ‖y‖ := le_of_mul_le_mul_right h1 hpos
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rwa [mul_pow] at h3

omit [DecidableEq n] in
/-- **The reverse triangle inequality in `ℓ²`, squared sums**: if `c ‖h‖ ≤ ‖u‖` and
`‖u - v‖ ≤ δ ‖h‖` with `0 ≤ δ ≤ c`, then `(c - δ) ‖h‖ ≤ ‖v‖`. -/
theorem sq_sub_mul_sum_norm_sq_le {κ : Type*} [Fintype κ] {u v : n → 𝕜} {h : κ → 𝕜}
    {c δ : ℝ} (hδ : 0 ≤ δ) (hcδ : δ ≤ c) (hu : c ^ 2 * ∑ j, ‖h j‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (huv : ∑ i, ‖u i - v i‖ ^ 2 ≤ δ ^ 2 * ∑ j, ‖h j‖ ^ 2) :
    (c - δ) ^ 2 * ∑ j, ‖h j‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  set H : EuclideanSpace 𝕜 κ := WithLp.toLp 2 h
  set U : EuclideanSpace 𝕜 n := WithLp.toLp 2 u
  set V : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hH : ∑ j, ‖h j‖ ^ 2 = ‖H‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hU : ∑ i, ‖u i‖ ^ 2 = ‖U‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hV : ∑ i, ‖v i‖ ^ 2 = ‖V‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hUV : ∑ i, ‖u i - v i‖ ^ 2 = ‖U - V‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hH, hU, ← mul_pow] at hu
  rw [hUV, hH, ← mul_pow] at huv
  rw [hH, hV, ← mul_pow]
  have h1 : c * ‖H‖ ≤ ‖U‖ :=
    (pow_le_pow_iff_left₀ (by nlinarith [norm_nonneg H]) (norm_nonneg _) two_ne_zero).1 hu
  have h2 : ‖U - V‖ ≤ δ * ‖H‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 huv
  have h3 : ‖U‖ ≤ ‖V‖ + ‖U - V‖ := by
    have := norm_add_le V (U - V)
    rwa [add_sub_cancel] at this
  have h4 : 0 ≤ (c - δ) * ‖H‖ := mul_nonneg (by linarith) (norm_nonneg _)
  exact pow_le_pow_left₀ h4 (by nlinarith) 2

/-- **A submatrix along injective index maps has smaller `L²` operator norm.** -/
theorem l2_opNorm_submatrix_le {m m' n' : Type*} [Fintype m] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (A : Matrix m n 𝕜) {e : m' → m} {f : n' → n} (he : Function.Injective e)
    (hf : Function.Injective f) : ‖A.submatrix e f‖ ≤ ‖A‖ := by
  classical
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_
  set v' : n → 𝕜 := Function.extend f v 0
  have hv' : ∀ j, v' (f j) = v j := fun j ↦ hf.extend_apply v 0 j
  have hv0 : ∀ k ∉ Finset.univ.image f, v' k = 0 := fun k hk ↦ by
    change Function.extend f v 0 k = 0
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨j, rfl⟩
      exact hk (Finset.mem_image_of_mem f (Finset.mem_univ j))
  have hsum : ∀ g : n → ℝ, (∀ k, v' k = 0 → g k = 0) →
      ∑ k, g k = ∑ j, g (f j) := fun g hg ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      fun k _ hk ↦ hg k (hv0 k hk), Finset.sum_image fun a _ b _ h ↦ hf h]
  have hmul : ∀ i, (A.submatrix e f *ᵥ v) i = (A *ᵥ v') (e i) := by
    intro i
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      fun k _ hk ↦ by rw [hv0 k hk, mul_zero], Finset.sum_image fun a _ b _ h ↦ hf h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv']
  have hnorm : ∑ k, ‖v' k‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
    rw [hsum (fun k ↦ ‖v' k‖ ^ 2) fun k hk ↦ by simp [hk]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv']
  calc ∑ i, ‖(A.submatrix e f *ᵥ v) i‖ ^ 2 = ∑ i, ‖(A *ᵥ v') (e i)‖ ^ 2 := by simp_rw [hmul]
    _ ≤ ∑ k, ‖(A *ᵥ v') k‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun k ↦ ‖(A *ᵥ v') k‖ ^ 2) fun a _ b _ h ↦ he h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ by positivity
    _ ≤ ‖A‖ ^ 2 * ∑ k, ‖v' k‖ ^ 2 := sum_norm_mulVec_sq_le A v'
    _ = ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [hnorm]

/-- Relabeling the rows and columns preserves the `L²` operator norm. -/
theorem l2_opNorm_submatrix_equiv {m m' n' : Type*} [Fintype m] [Fintype m'] [Fintype n']
    [DecidableEq n'] (A : Matrix m n 𝕜) (e : m' ≃ m) (f : n' ≃ n) :
    ‖A.submatrix e f‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_le A e.injective f.injective) ?_
  have h := l2_opNorm_submatrix_le (A.submatrix e f) e.symm.injective f.symm.injective
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h

theorem l2_opNorm_one_le : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

/-- **The eigenvalues of a Hermitian matrix are bounded by its `L²` operator norm.** -/
theorem abs_eigenvalues_le_l2_opNorm {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  have hv : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have h := (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).le_opNorm (hA.eigenvectorBasis i)
  rw [l2_opNorm_toEuclideanCLM, hv, mul_one] at h
  have he : toEuclideanCLM (n := n) (𝕜 := 𝕜) A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
    apply WithLp.ofLp_injective
    rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hA.mulVec_eigenvectorBasis i
  rwa [he, norm_smul, hv, mul_one, RCLike.norm_ofReal] at h

/-- **Determinant bound**: `‖det A‖ ≤ ‖A‖ ^ card n` in the `L²` operator norm. -/
theorem norm_det_le_l2_opNorm_pow (A : Matrix n n 𝕜) : ‖A.det‖ ≤ ‖A‖ ^ Fintype.card n := by
  have hH := isHermitian_conjTranspose_mul_self A
  have h1 : ‖A.det‖ ^ 2 = ∏ i, |hH.eigenvalues i| := by
    have := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose] at this
    rw [sq]
    nth_rewrite 1 [← norm_star]
    rw [← norm_mul, this, norm_prod]
    simp
  have h2 : ∏ i, |hH.eigenvalues i| ≤ (‖A‖ ^ Fintype.card n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, sq, ← l2_opNorm_conjTranspose_mul_self]
    calc _ ≤ ∏ _i : n, ‖Aᴴ * A‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_eigenvalues_le_l2_opNorm hH i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1 ▸ h2)

end Matrix

namespace Matrix.UnitaryGroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem abs_re_trace_le_card (U : unitaryGroup n 𝕜) :
    |RCLike.re (trace (U : Matrix n n 𝕜))| ≤ Fintype.card n := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ entry_norm_bound_of_unitary U.2 i i

end Matrix.UnitaryGroup
