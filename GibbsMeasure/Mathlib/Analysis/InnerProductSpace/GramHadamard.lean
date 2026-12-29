/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hadamard's inequality and the Gram–Hadamard inequality

* `OrthonormalBasis.norm_det_le_prod_norm` (**Hadamard's inequality**): for an orthonormal basis
  `e` of an `n`-dimensional inner product space and vectors `v₁, …, vₙ`,
  `‖det_e v‖ ≤ ∏ᵢ ‖vᵢ‖`. Proof: with the Gram–Schmidt basis `b` of `v`,
  `det_e v = det_e b · det_b v`, `‖det_e b‖ = 1` and `det_b v = ∏ᵢ ⟪bᵢ, vᵢ⟫` is triangular
  (`gramSchmidtOrthonormalBasis_det`).
* `norm_det_inner_le` (**the Gram–Hadamard inequality**): for vectors `fᵢ, gⱼ` of any inner
  product space, `‖det (⟪fᵢ, gⱼ⟫)ᵢⱼ‖ ≤ ∏ᵢ ‖fᵢ‖ ‖gᵢ‖`. If `g` is dependent the determinant
  vanishes; otherwise, in an orthonormal basis of `K = span g` and with `P` the orthogonal
  projection onto `K`, `(⟪fᵢ, gⱼ⟫) = (⟪P fᵢ, gⱼ⟫)` is the product of the conjugate transpose of the
  coordinate matrix of `P f` and the coordinate matrix of `g`, and Hadamard's inequality applies to
  each, with `‖P fᵢ‖ ≤ ‖fᵢ‖`.
* `Matrix.PosSemidef.exists_eq_conjTranspose_mul_self`: a positive semidefinite matrix is a Gram
  matrix `Xᴴ X` (from the spectral theorem).
* `norm_det_mul_inner_le_of_posSemidef`: if `S` is a positive semidefinite real matrix with unit
  diagonal, `‖det (S_{aᵢ bⱼ} ⟪fᵢ, gⱼ⟫)‖ ≤ ∏ᵢ ‖fᵢ‖ ‖gᵢ‖`: with `S = Xᵀ X`, the entries are the inner
  products of `(X_{k aᵢ} fᵢ)_k` and `(X_{k bⱼ} gⱼ)_k` in `ℓ²(V; E)`, of norms `‖fᵢ‖` and `‖gⱼ‖`.

The Gram–Hadamard inequality bounds the fermionic Gaussian integrals of a covariance
`C(x, y) = ⟪f_x, g_y⟫`: by Wick's theorem these are determinants of submatrices of `C`.

## Searches

Mathlib `d13f23b7`: `gramSchmidtOrthonormalBasis_det`,
`OrthonormalBasis.det_to_matrix_orthonormalBasis`, `Matrix.det_le` (entrywise bound via an
absolute value), `Matrix.gram`, `LinearMap.normDet`; no Hadamard inequality and no Gram–Hadamard
inequality (searched `Hadamard`, `det_le`, `norm_det` in
`Mathlib/LinearAlgebra/Matrix`, `Mathlib/Analysis/InnerProductSpace`). The carrier has
`Matrix.norm_det_le_l2_opNorm_pow` (`Analysis/CStarAlgebra/Matrix.lean`), an operator-norm bound.
-/

@[expose] public section

open Module Finset InnerProductSpace Matrix
open scoped ComplexOrder
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **Hadamard's inequality**: the determinant of `n` vectors of an `n`-dimensional inner product
space in an orthonormal basis is at most the product of their norms. -/
theorem OrthonormalBasis.norm_det_le_prod_norm [FiniteDimensional 𝕜 E] {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) (v : Fin n → E) :
    ‖e.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have h : finrank 𝕜 E = Fintype.card (Fin n) := by rw [finrank_eq_card_basis e.toBasis]
  set b := gramSchmidtOrthonormalBasis h v
  have hdet : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, ← b.coe_toBasis,
      Basis.toMatrix_mul_toMatrix]
  rw [hdet, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis, one_mul,
    gramSchmidtOrthonormalBasis_det, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1 i, one_mul]

/-- **The Gram–Hadamard inequality**: `|det (⟪f i, g j⟫)| ≤ ∏ᵢ ‖f i‖ ‖g i‖`. -/
theorem norm_det_inner_le {n : ℕ} (f g : Fin n → E) :
    ‖(Matrix.of fun i j ↦ ⟪f i, g j⟫).det‖ ≤ ∏ i, ‖f i‖ * ‖g i‖ := by
  by_cases hg : LinearIndependent 𝕜 g
  · set K := Submodule.span 𝕜 (Set.range g)
    have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)
    have hK : finrank 𝕜 K = n := by
      rw [finrank_span_eq_card hg, Fintype.card_fin]
    let e : OrthonormalBasis (Fin n) 𝕜 K := (stdOrthonormalBasis 𝕜 K).reindex (finCongr hK)
    let f' : Fin n → K := fun i ↦ K.orthogonalProjectionOnto (f i)
    let g' : Fin n → K := fun j ↦ ⟨g j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hM : (Matrix.of fun i j ↦ ⟪f i, g j⟫) =
        (e.toBasis.toMatrix f')ᴴ * e.toBasis.toMatrix g' := by
      ext i j
      rw [Matrix.of_apply, Matrix.mul_apply]
      have h1 : ⟪f i, g j⟫ = ⟪f' i, g' j⟫ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (g' j) (f i)).symm
      rw [h1, ← e.sum_inner_mul_inner (f' i) (g' j)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Basis.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
    rw [hM, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, ← Basis.det_apply,
      ← Basis.det_apply, Finset.prod_mul_distrib]
    refine mul_le_mul ((e.norm_det_le_prod_norm f').trans ?_)
      ((e.norm_det_le_prod_norm g').trans ?_) (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        K.norm_orthogonalProjectionOnto_apply_le (f i)
    · exact le_of_eq rfl
  · obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hg
    have hdet : (Matrix.of fun i j ↦ ⟪f i, g j⟫).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, fun h ↦ hi (by simp [h]), ?_⟩
      ext k
      have h0 : ⟪f k, ∑ j, c j • g j⟫ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      simpa [Matrix.mulVec, dotProduct, inner_smul_right, mul_comm] using h0
    rw [hdet, norm_zero]
    exact Finset.prod_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A positive semidefinite matrix is a Gram matrix, `A = Xᴴ X`. -/
theorem Matrix.PosSemidef.exists_eq_conjTranspose_mul_self {n : Type*} [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : ∃ X : Matrix n n 𝕜, A = Xᴴ * X := by
  classical
  set U : Matrix n n 𝕜 := ((hA.1.eigenvectorUnitary : unitaryGroup n 𝕜) : Matrix n n 𝕜)
  set D : Matrix n n 𝕜 := diagonal fun i ↦ ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : 𝕜)
  refine ⟨D * star U, ?_⟩
  have hD : Dᴴ = D := by
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hDD : D * D = diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp_apply, ← RCLike.ofReal_mul]
    rw [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  conv_lhs => rw [hA.1.spectral_theorem]
  rw [conjTranspose_mul, hD, star_eq_conjTranspose, conjTranspose_conjTranspose,
    Unitary.conjStarAlgAut_apply, ← hDD]
  simp only [U, star_eq_conjTranspose, Matrix.mul_assoc]

/-- **The Gram–Hadamard inequality for a Gram-weighted kernel**: if `S` is a positive semidefinite
real matrix with unit diagonal, then `‖det (S_{aᵢ bⱼ} ⟪fᵢ, gⱼ⟫)‖ ≤ ∏ᵢ ‖fᵢ‖ ‖gᵢ‖`. -/
theorem norm_det_mul_inner_le_of_posSemidef {V : Type*} [Finite V]
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (hdiag : ∀ a, S a a = 1) {n : ℕ} (a b : Fin n → V)
    (f g : Fin n → E) :
    ‖(Matrix.of fun i j ↦ (S (a i) (b j) : 𝕜) * ⟪f i, g j⟫).det‖ ≤ ∏ i, ‖f i‖ * ‖g i‖ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨X, hX⟩ := hS.exists_eq_conjTranspose_mul_self
  have hS' : ∀ c d, S c d = ∑ k, X k c * X k d := fun c d ↦ by
    rw [hX, Matrix.mul_apply]
    simp [conjTranspose_apply]
  let F : Fin n → PiLp 2 fun _ : V ↦ E := fun i ↦ WithLp.toLp 2 fun k ↦ ((X k (a i) : ℝ) : 𝕜) • f i
  let G : Fin n → PiLp 2 fun _ : V ↦ E := fun j ↦ WithLp.toLp 2 fun k ↦ ((X k (b j) : ℝ) : 𝕜) • g j
  have hinner : ∀ i j, ⟪F i, G j⟫ = (S (a i) (b j) : 𝕜) * ⟪f i, g j⟫ := fun i j ↦ by
    rw [PiLp.inner_apply, hS', RCLike.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F, G, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.ofReal_mul]
    ring
  have hnorm : ∀ (c : V) (h : E), ‖(WithLp.toLp 2 fun k ↦ ((X k c : ℝ) : 𝕜) • h :
      PiLp 2 fun _ : V ↦ E)‖ = ‖h‖ := fun c h ↦ by
    have h1 : ‖(WithLp.toLp 2 fun k ↦ ((X k c : ℝ) : 𝕜) • h : PiLp 2 fun _ : V ↦ E)‖ ^ 2 =
        ‖h‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, ← Finset.sum_mul]
      rw [show ∑ k, X k c ^ 2 = S c c by rw [hS']; simp [sq], hdiag, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hM : (Matrix.of fun i j ↦ (S (a i) (b j) : 𝕜) * ⟪f i, g j⟫) =
      Matrix.of fun i j ↦ ⟪F i, G j⟫ := by
    ext i j
    rw [of_apply, of_apply, hinner]
  rw [hM]
  refine (norm_det_inner_le F G).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hnorm, hnorm]
