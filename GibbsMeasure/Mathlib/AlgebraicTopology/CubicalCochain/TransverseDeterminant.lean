/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.LaplacianDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.MulEqZero
public import GibbsMeasure.Mathlib.Analysis.Matrix.Spectrum.Reduced
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Degenerate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real

/-!
# The transverse Gaussian of a finite cubical torus

On a finite abelian group `X` with `d = |ι|` directions `e`, let `D₀`, `D₁` be the matrices of the
coboundaries `d : C⁰ → C¹` and `d : C¹ → C²`, and `Δ₀ = D₀ᵀ D₀` the scalar Laplacian, the
circulant matrix of `laplacianKernel` with characteristic polynomial `p₀`.

* The Hodge Laplacian on `k`-cochains is block diagonal over the direction sets, each block the
  scalar Laplacian (`CubicalCochain.charpoly_toMatrix'_hodgeLaplacian`):
  `charpoly Δ_k = p₀ ^ (d choose k)`.
* Since `D₁ D₀ = 0`, `charpoly (D₁ᵀ D₁) · charpoly (D₀ D₀ᵀ) = X^{|C¹|} charpoly Δ₁`, and
  `charpoly (D₀ D₀ᵀ)` is `charpoly Δ₀` up to a power of `X`; hence
  `charpoly (D₁ᵀ D₁) = X^{|X|} p₀^{d-1}`
  (`CubicalCochain.charpoly_transpose_mul_toMatrix'_coboundary_one`).
* Let `det′Δ₀ = ∏_{ψ ≠ 0} ∑ⱼ |ψ(e j) - 1|²` (`CubicalCochain.scalarReducedDet`), positive when the
  directions generate `X`. Then `d* d` on `C¹` has `(d - 1)(|X| - 1)` nonzero eigenvalues, with
  product `(det′Δ₀)^{d-1}` (`CubicalCochain.prod_eigenvalues_transpose_mul_coboundary_one`).
* **The transverse Gaussian**: for every Euclidean parametrization `f` of the transverse
  cochains `V_t = d* C²`, the range of `d*` (equal to the range of `d* d`),
  `∫ exp (-‖d A‖² / 2) = √((2π)^{(d-1)(|X|-1)} / (det′Δ₀)^{d-1})`
  (`CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two`); for `d = 3` this is
  `(2π)^{|X|-1} / det′Δ₀` (`CubicalCochain.integral_exp_neg_sum_coboundary_sq_div_two_three`).
-/

@[expose] public section

open Finset Matrix Polynomial CubicalCell
open scoped Real

namespace Matrix

variable {m o α : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o] [CommRing α]

theorem charpoly_blockDiagonal (M : o → Matrix m m α) :
    (blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  simp only [charpoly]
  rw [← det_blockDiagonal]
  congr 1
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [charmatrix_apply, blockDiagonal_apply', diagonal_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    by_cases hij : i = j <;> simp [hij]
  · simp [hk]

end Matrix

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι]

section Matrices

variable {R : Type*} [CommRing R] (e : ι → X)

/-- The matrix of `d*` is the transpose of that of `d`. -/
theorem toMatrix'_codiff (k : ℕ) :
    LinearMap.toMatrix' (codiff (R := R) e k) =
      (LinearMap.toMatrix' (coboundary (R := R) e k))ᵀ := by
  ext i j
  rw [LinearMap.toMatrix'_apply, transpose_apply, LinearMap.toMatrix'_apply]
  have h := sum_coboundary_mul (e := e) (Pi.single i (1 : R)) (Pi.single j (1 : R))
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true] at h
  exact h.symm

omit [Fintype X] in
/-- The entries of the Hodge Laplacian: the scalar kernel between cells of equal directions. -/
theorem hodgeLaplacian_single_apply (k : ℕ) (c c' : CubicalCell X ι k) :
    hodgeLaplacian (R := R) e k (Pi.single c' 1) c =
      if c.dirs = c'.dirs then laplacianKernel R e (c.site - c'.site) else 0 := by
  rw [hodgeLaplacian_apply]
  by_cases h : c.dirs = c'.dirs
  · simp only [h, ite_true, Pi.single_apply, CubicalCell.ext_iff, and_true, laplacianKernel]
    refine sum_congr rfl fun j _ ↦ ?_
    have e1 : (c.site = c'.site) ↔ (c.site - c'.site = 0) := sub_eq_zero.symm
    have e2 : (c.site + e j = c'.site) ↔ (c.site - c'.site = -e j) := by
      rw [← sub_eq_zero, show c.site + e j - c'.site = (c.site - c'.site) - -e j by abel,
        sub_eq_zero]
    have e3 : (c.site - e j = c'.site) ↔ (c.site - c'.site = e j) := by
      rw [← sub_eq_zero, show c.site - e j - c'.site = (c.site - c'.site) - e j by abel,
        sub_eq_zero]
    simp only [e1, e2, e3]
    ring
  · simp [h, CubicalCell.ext_iff]

theorem reindex_toMatrix'_hodgeLaplacian (k : ℕ) :
    reindex equivProd equivProd (LinearMap.toMatrix' (hodgeLaplacian (R := R) e k)) =
      blockDiagonal fun _ : Set.powersetCard ι k ↦ circulant (laplacianKernel R e) := by
  ext ⟨x, I⟩ ⟨y, J⟩
  simp only [reindex_apply, submatrix_apply, LinearMap.toMatrix'_apply,
    hodgeLaplacian_single_apply, blockDiagonal_apply', circulant_apply, equivProd_symm_apply]

/-- **The Hodge Laplacian on `k`-cochains is `d choose k` copies of the scalar Laplacian.** -/
theorem charpoly_toMatrix'_hodgeLaplacian (k : ℕ) :
    (LinearMap.toMatrix' (hodgeLaplacian (R := R) e k)).charpoly =
      (circulant (laplacianKernel R e)).charpoly ^ (Fintype.card ι).choose k := by
  rw [← charpoly_reindex equivProd, reindex_toMatrix'_hodgeLaplacian, charpoly_blockDiagonal,
    prod_const, card_univ, Fintype.card_eq_nat_card, Set.powersetCard.card,
    Nat.card_eq_fintype_card]

theorem toMatrix'_coboundary_one_mul_toMatrix'_coboundary_zero :
    LinearMap.toMatrix' (coboundary (R := R) e 1) * LinearMap.toMatrix' (coboundary (R := R) e 0)
      = 0 := by
  rw [← LinearMap.toMatrix'_comp]
  have : coboundary (R := R) e 1 ∘ₗ coboundary e 0 = 0 :=
    LinearMap.ext fun u ↦ coboundary_coboundary u
  rw [this, map_zero]

theorem toMatrix'_hodgeLaplacian_zero :
    LinearMap.toMatrix' (hodgeLaplacian (R := R) e 0) =
      (LinearMap.toMatrix' (coboundary (R := R) e 0))ᵀ *
        LinearMap.toMatrix' (coboundary (R := R) e 0) := by
  rw [hodgeLaplacian_zero, LinearMap.toMatrix'_comp, toMatrix'_codiff]

theorem toMatrix'_hodgeLaplacian_one :
    LinearMap.toMatrix' (hodgeLaplacian (R := R) e 1) =
      (LinearMap.toMatrix' (coboundary (R := R) e 1))ᵀ *
          LinearMap.toMatrix' (coboundary (R := R) e 1) +
        LinearMap.toMatrix' (coboundary (R := R) e 0) *
          (LinearMap.toMatrix' (coboundary (R := R) e 0))ᵀ := by
  rw [hodgeLaplacian_succ, map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    toMatrix'_codiff, toMatrix'_codiff]

/-- **The characteristic polynomial of `d* d` on `1`-cochains**:
`charpoly (D₁ᵀ D₁) = X^{|X|} p₀^{d-1}`, with `p₀` the characteristic polynomial of the scalar
Laplacian, the circulant matrix of `laplacianKernel`. -/
theorem charpoly_transpose_mul_toMatrix'_coboundary_one [Nonempty ι] :
    ((LinearMap.toMatrix' (coboundary (R := R) e 1))ᵀ *
        LinearMap.toMatrix' (coboundary (R := R) e 1)).charpoly =
      (Polynomial.X : Polynomial R) ^ Fintype.card X *
        (circulant (laplacianKernel R e)).charpoly ^ (Fintype.card ι - 1) := by
  set D₀ := LinearMap.toMatrix' (coboundary (R := R) e 0)
  set D₁ := LinearMap.toMatrix' (coboundary (R := R) e 1)
  have hAB : (D₁ᵀ * D₁) * (D₀ * D₀ᵀ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D₁,
      toMatrix'_coboundary_one_mul_toMatrix'_coboundary_zero, Matrix.zero_mul, Matrix.mul_zero]
  have h1 := charpoly_mul_charpoly_of_mul_eq_zero hAB
  rw [← toMatrix'_hodgeLaplacian_one, charpoly_toMatrix'_hodgeLaplacian, Nat.choose_one_right]
    at h1
  have h2 := charpoly_mul_comm' D₀ D₀ᵀ
  rw [← toMatrix'_hodgeLaplacian_zero, charpoly_toMatrix'_hodgeLaplacian, Nat.choose_zero_right,
    pow_one] at h2
  have hV : Fintype.card (CubicalCell X ι 0) = Fintype.card X := by
    rw [card_eq_mul_choose, Nat.choose_zero_right, mul_one]
  rw [hV] at h2
  obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
    ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  rw [hd'] at h1 ⊢
  rw [Nat.add_sub_cancel]
  set p₀ := (circulant (laplacianKernel R e)).charpoly
  set Y : Polynomial R := Polynomial.X
  set N := Fintype.card (CubicalCell X ι 1)
  have hmonic : (Y ^ N * p₀).Monic := (monic_X_pow (R := R) _).mul (charpoly_monic _)
  refine hmonic.isRegular.right ?_
  change (D₁ᵀ * D₁).charpoly * (Y ^ N * p₀) = Y ^ Fintype.card X * p₀ ^ d' * (Y ^ N * p₀)
  calc (D₁ᵀ * D₁).charpoly * (Y ^ N * p₀)
      = Y ^ Fintype.card X * ((D₁ᵀ * D₁).charpoly * (D₀ * D₀ᵀ).charpoly) := by
        rw [← h2]; ring
    _ = Y ^ Fintype.card X * p₀ ^ d' * (Y ^ N * p₀) := by
        rw [h1, pow_succ]
        ring

end Matrices

section Reduced

/-- `det′Δ₀`, the reduced determinant of the scalar Laplacian: the product of its eigenvalues
`∑ⱼ |ψ(e j) - 1|²` at the nontrivial characters `ψ` of `X`. -/
noncomputable def scalarReducedDet (e : ι → X) : ℝ :=
  ∏ ψ ∈ univ.erase (0 : AddChar X ℂ), ∑ j, ‖ψ (e j) - 1‖ ^ 2

omit [LinearOrder ι] in
theorem sum_circulant_laplacianKernel_row (e : ι → X) (i : X) :
    ∑ j, circulant (laplacianKernel ℝ e) i j = 0 := by
  rw [← sum_laplacianKernel ℝ e]
  exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun k ↦ by simp [circulant_apply]

omit [LinearOrder ι] in
theorem sum_circulant_laplacianKernel_col (e : ι → X) (j : X) :
    ∑ i, circulant (laplacianKernel ℝ e) i j = 0 := by
  rw [← sum_laplacianKernel ℝ e]
  exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun k ↦ by simp [circulant_apply]

/-- `p₀ = X q₀` with `q₀(0) = (-1)^{|X|-1} det′Δ₀`. -/
theorem exists_charpoly_circulant_laplacianKernel_eq (e : ι → X) :
    ∃ q : Polynomial ℝ, (circulant (laplacianKernel ℝ e)).charpoly = Polynomial.X * q ∧
      q.eval 0 = (-1) ^ (Fintype.card X - 1) * scalarReducedDet e := by
  set K := circulant (laplacianKernel ℝ e)
  have h0 : K.charpoly.coeff 0 = 0 := by
    have h := det_eq_sign_charpoly_coeff K
    rw [det_eq_zero_of_sum_row_eq_zero (sum_circulant_laplacianKernel_row e)] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 h0
  refine ⟨q, hq, ?_⟩
  have h1 := charpoly_coeff_one_eq_card_mul_det_submatrix_compl
    (sum_circulant_laplacianKernel_row e) (sum_circulant_laplacianKernel_col e) (0 : X)
  have hgram := card_mul_det_gram_coboundary_vertexIndicator e (0 : X)
  rw [gram_coboundary_vertexIndicator_eq_circulant] at hgram
  rw [hq, Polynomial.coeff_X_mul, mul_assoc, hgram] at h1
  rw [← Polynomial.coeff_zero_eq_eval_zero, h1]
  rfl

omit [Fintype X] [DecidableEq X] [LinearOrder ι] [Fintype ι] in
theorem AddChar.eq_zero_of_apply_eq_one {ψ : AddChar X ℂ} {e : ι → X}
    (he : AddSubgroup.closure (Set.range e) = ⊤) (h : ∀ j, ψ (e j) = 1) : ψ = 0 := by
  ext x
  rw [AddChar.zero_apply]
  have hx : x ∈ AddSubgroup.closure (Set.range e) := he ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h j
  | zero => exact AddChar.map_zero_eq_one ψ
  | add y z _ _ hy hz => rw [AddChar.map_add_eq_mul, hy, hz, mul_one]
  | neg y _ hy => rw [AddChar.map_neg_eq_inv, hy, inv_one]

omit [DecidableEq X] [LinearOrder ι] in
/-- **`det′Δ₀ > 0` when the directions generate `X`.** -/
theorem scalarReducedDet_pos {e : ι → X} (he : AddSubgroup.closure (Set.range e) = ⊤) :
    0 < scalarReducedDet e := by
  refine prod_pos fun ψ hψ ↦ ?_
  have hψ0 : ψ ≠ 0 := ne_of_mem_erase hψ
  refine lt_of_le_of_ne (sum_nonneg fun j _ ↦ sq_nonneg _) fun hsum ↦ hψ0 ?_
  refine AddChar.eq_zero_of_apply_eq_one he fun j ↦ ?_
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖ψ (e j) - 1‖).1 hsum.symm j (mem_univ j)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **The nonzero eigenvalues of `d* d` on `1`-cochains**: there are `(d - 1)(|X| - 1)` of them,
with product `(det′Δ₀)^{d-1}`, when the directions generate `X`. -/
theorem prod_eigenvalues_transpose_mul_coboundary_one [Nonempty ι] {e : ι → X}
    (he : AddSubgroup.closure (Set.range e) = ⊤)
    (hM : ((LinearMap.toMatrix' (coboundary (R := ℝ) e 1))ᵀ *
      LinearMap.toMatrix' (coboundary (R := ℝ) e 1)).IsHermitian) :
    #{i | hM.eigenvalues i ≠ 0} = (Fintype.card ι - 1) * (Fintype.card X - 1) ∧
      ∏ i ∈ univ.filter (fun i ↦ hM.eigenvalues i ≠ 0), hM.eigenvalues i =
        scalarReducedDet e ^ (Fintype.card ι - 1) := by
  obtain ⟨q₀, hq₀, hq₀0⟩ := exists_charpoly_circulant_laplacianKernel_eq e
  have hchar := charpoly_transpose_mul_toMatrix'_coboundary_one (R := ℝ) e
  rw [hq₀, mul_pow, ← mul_assoc, ← pow_add] at hchar
  have hq : (q₀ ^ (Fintype.card ι - 1)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_pow, hq₀0]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (scalarReducedDet_pos he).ne')
  obtain ⟨hcard, hprod⟩ := hM.prod_eigenvalues_ne_zero_of_charpoly_eq hq hchar
  obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
    ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  obtain ⟨n', hn'⟩ : ∃ n', Fintype.card X = n' + 1 :=
    ⟨_, (Nat.sub_add_cancel (Fintype.card_pos (α := X))).symm⟩
  have hL : Fintype.card (CubicalCell X ι 1) = Fintype.card X * Fintype.card ι := by
    rw [card_eq_mul_choose, Nat.choose_one_right]
  have hr : Fintype.card (CubicalCell X ι 1) - (Fintype.card X + (Fintype.card ι - 1)) =
      (Fintype.card ι - 1) * (Fintype.card X - 1) := by
    rw [hL, hd', hn', Nat.add_sub_cancel, Nat.add_sub_cancel,
      show (n' + 1) * (d' + 1) = (n' + 1 + d') + d' * n' by ring, Nat.add_sub_cancel_left]
  rw [hr] at hcard hprod
  refine ⟨hcard, ?_⟩
  rw [RCLike.ofReal_real_eq_id, id, Polynomial.eval_pow, hq₀0, mul_pow, ← mul_assoc, ← pow_mul,
    ← pow_add] at hprod
  rw [hprod, show (Fintype.card ι - 1) * (Fintype.card X - 1) +
      (Fintype.card X - 1) * (Fintype.card ι - 1) =
      2 * ((Fintype.card ι - 1) * (Fintype.card X - 1)) by ring, pow_mul, neg_one_sq, one_pow,
    one_mul]

end Reduced

section Gaussian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq X] in
/-- **The transverse Gaussian of a finite cubical torus**: if the directions generate `X` and `f`
is a linear isometry from `F` onto the transverse cochains `V_t = d* C²`, then
`∫_F exp (-‖d (f y)‖² / 2) dy = √((2π)^{(d-1)(|X|-1)} / (det′Δ₀)^{d-1})`. -/
theorem integral_exp_neg_sum_coboundary_sq_div_two [Nonempty ι] {e : ι → X}
    (he : AddSubgroup.closure (Set.range e) = ⊤)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell X ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∃ w, x.ofLp = codiff (R := ℝ) e 1 w) :
    ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) e 1 (f y).ofLp p ^ 2) / 2) =
      √((2 * π) ^ ((Fintype.card ι - 1) * (Fintype.card X - 1)) /
        scalarReducedDet e ^ (Fintype.card ι - 1)) := by
  classical
  set D₁ := LinearMap.toMatrix' (coboundary (R := ℝ) e 1)
  have hT : D₁ᴴ = D₁ᵀ := conjTranspose_eq_transpose_of_trivial D₁
  have hM : (D₁ᵀ * D₁).IsHermitian := hT ▸ isHermitian_conjTranspose_mul_self D₁
  have hpsd : (D₁ᵀ * D₁).PosSemidef := hT ▸ posSemidef_conjTranspose_mul_self D₁
  -- the quadratic form is `‖d A‖²`
  have hquad : ∀ v, ∑ p, coboundary (R := ℝ) e 1 v p ^ 2 = v ⬝ᵥ ((D₁ᵀ * D₁) *ᵥ v) := fun v ↦ by
    have hD : D₁ *ᵥ v = coboundary (R := ℝ) e 1 v := LinearMap.toMatrix'_mulVec _ v
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hD]
    simp [dotProduct, sq]
  -- the transverse cochains are the range of `D₁ᵀ D₁`
  have hrange : LinearMap.range (D₁ᵀ * D₁).mulVecLin = LinearMap.range D₁ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (fun x ⟨z, hz⟩ ↦ ⟨D₁ *ᵥ z, ?_⟩) ?_
    · rw [← hz]; simp
    · have h1 := rank_transpose_mul_self D₁
      have h2 := rank_transpose D₁
      simp only [rank] at h1 h2
      rw [h1, h2]
  have hcodiff : ∀ w, codiff (R := ℝ) e 1 w = D₁ᵀ *ᵥ w := fun w ↦ by
    rw [← toMatrix'_codiff, LinearMap.toMatrix'_mulVec]
  have hf' : ∀ x : EuclideanSpace ℝ (CubicalCell X ι 1),
      x ∈ Set.range f ↔ ∃ z, x.ofLp = (D₁ᵀ * D₁) *ᵥ z := fun x ↦ by
    rw [hf]
    constructor
    · rintro ⟨w, hw⟩
      have : x.ofLp ∈ LinearMap.range (D₁ᵀ * D₁).mulVecLin := hrange ▸ ⟨w, by
        rw [hw, hcodiff]; rfl⟩
      obtain ⟨z, hz⟩ := this
      exact ⟨z, hz.symm⟩
    · rintro ⟨z, hz⟩
      have : x.ofLp ∈ LinearMap.range D₁ᵀ.mulVecLin := hrange ▸ ⟨z, hz.symm⟩
      obtain ⟨w, hw⟩ := this
      exact ⟨w, by rw [hcodiff]; exact hw.symm⟩
  obtain ⟨hcard, hprod⟩ := prod_eigenvalues_transpose_mul_coboundary_one he hM
  have hint := hM.integral_exp_neg_dotProduct_mulVec_div_two f hf'
  simp only [← hquad] at hint
  rw [hint, ← Real.sqrt_prod _ fun i _ ↦ div_nonneg (by positivity) (hpsd.eigenvalues_nonneg i),
    prod_div_distrib, prod_const, hcard, hprod]

omit [DecidableEq X] in
/-- **The transverse Gaussian in three dimensions**: `𝒢 = (2π)^{|X|-1} / det′Δ₀`. -/
theorem integral_exp_neg_sum_coboundary_sq_div_two_three {e : ι → X}
    (hι : Fintype.card ι = 3) (he : AddSubgroup.closure (Set.range e) = ⊤)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell X ι 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∃ w, x.ofLp = codiff (R := ℝ) e 1 w) :
    ∫ y, Real.exp (-(∑ p, coboundary (R := ℝ) e 1 (f y).ofLp p ^ 2) / 2) =
      (2 * π) ^ (Fintype.card X - 1) / scalarReducedDet e := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [integral_exp_neg_sum_coboundary_sq_div_two he f hf, hι,
    show (3 - 1) * (Fintype.card X - 1) = (Fintype.card X - 1) * 2 by omega, pow_mul,
    show 3 - 1 = 2 by rfl, ← div_pow, Real.sqrt_sq (div_nonneg (by positivity)
      (scalarReducedDet_pos he).le)]

end Gaussian

end CubicalCochain
