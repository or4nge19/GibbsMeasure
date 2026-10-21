/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian integrals of a degenerate quadratic form over its range

Let `A` be a real symmetric positive semidefinite matrix on `ℝ^n`. Its quadratic form is
nondegenerate on the range of `A`, and for every linear isometry `f : F → ℝ^n` onto that range
(that is, every Euclidean parametrization of `range A`, so the Lebesgue measure of `range A`
for the counting inner product)

  `∫_F exp (-(f y)ᵀ A (f y) / 2) dy = ∏_{λ ≠ 0} √(2π / λ)`,

the product over the nonzero eigenvalues of `A` with multiplicity
(`Matrix.IsHermitian.integral_exp_neg_dotProduct_mulVec_div_two`). In the eigenvector
coordinates the range of `A` is spanned by the coordinates of nonzero eigenvalue, and the
integral is a product of one-variable Gaussian integrals.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Finset
open scoped Real

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The orthogonal matrix of eigenvectors. -/
local notation "U" => (hA.eigenvectorUnitary : Matrix n n ℝ)

theorem transpose_mul_mul_eigenvectorUnitary :
    Uᵀ * A * U = diagonal hA.eigenvalues := by
  have h := Matrix.PosDef.eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA
  have h1 := Matrix.PosDef.transpose_eigenvectorUnitary_mul_self hA
  calc Uᵀ * A * U = Uᵀ * (U * diagonal hA.eigenvalues * Uᵀ) * U := by rw [← h]
    _ = (Uᵀ * U) * diagonal hA.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = diagonal hA.eigenvalues := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- In the eigenvector coordinates `Uᵀ x`, `xᵀ A x = ∑ₖ λₖ (Uᵀ x)ₖ²`. -/
theorem dotProduct_mulVec_eq_sum (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ k, hA.eigenvalues k * (Uᵀ *ᵥ x) k ^ 2 := by
  have hx : U *ᵥ (Uᵀ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.PosDef.eigenvectorUnitary_mul_transpose_self, one_mulVec]
  conv_lhs => rw [← hx]
  exact Matrix.PosDef.dotProduct_mulVec_eigenvectorUnitary_mulVec hA _

/-- The eigenvector coordinates of `A z` are `λₖ (Uᵀ z)ₖ`. -/
theorem transpose_mulVec_mulVec (z : n → ℝ) (k : n) :
    (Uᵀ *ᵥ (A *ᵥ z)) k = hA.eigenvalues k * (Uᵀ *ᵥ z) k := by
  have h : Uᵀ *ᵥ (A *ᵥ z) = diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ z) := by
    rw [← transpose_mul_mul_eigenvectorUnitary, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.PosDef.eigenvectorUnitary_mul_transpose_self, Matrix.mul_one,
      ← mulVec_mulVec]
  rw [h, mulVec_diagonal]

/-- The eigenvector coordinates preserve the Euclidean norm. -/
theorem sum_transpose_mulVec_sq (x : n → ℝ) : ∑ k, (Uᵀ *ᵥ x) k ^ 2 = ∑ k, x k ^ 2 := by
  have h : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose, vecMul_vecMul,
      Matrix.PosDef.eigenvectorUnitary_mul_transpose_self, vecMul_one]
  simpa [dotProduct, sq] using h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The eigenvector coordinates of nonzero eigenvalue. -/
def rangeCoord (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ n) :
    F →ₗ[ℝ] EuclideanSpace ℝ {k // hA.eigenvalues k ≠ 0} where
  toFun y := WithLp.toLp 2 fun j ↦ (Uᵀ *ᵥ (f y).ofLp) j
  map_add' y y' := by
    simp only [map_add, WithLp.ofLp_add, mulVec_add]
    rfl
  map_smul' c y := by
    simp only [map_smul, WithLp.ofLp_smul, mulVec_smul, RingHom.id_apply]
    rfl

/-- **The Gaussian integral of a symmetric quadratic form over its range**: for a linear
isometry `f` from `F` onto the range of `A`,
`∫_F exp (-(f y)ᵀ A (f y) / 2) dy = ∏_{λ ≠ 0} √(2π / λ)`. For positive semidefinite `A` this is
the Gaussian integral; if some eigenvalue is negative both sides vanish (the integrand is not
integrable, and `√` of a negative number is `0`). -/
theorem integral_exp_neg_dotProduct_mulVec_div_two (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (hf : ∀ x : EuclideanSpace ℝ n, x ∈ Set.range f ↔ ∃ z, x.ofLp = A *ᵥ z) :
    ∫ y, Real.exp (-((f y).ofLp ⬝ᵥ (A *ᵥ (f y).ofLp)) / 2) =
      ∏ k ∈ univ.filter (fun k ↦ hA.eigenvalues k ≠ 0), √(2 * π / hA.eigenvalues k) := by
  set J := {k // hA.eigenvalues k ≠ 0}
  set g := rangeCoord hA f
  have hg : ∀ y (j : J), (g y).ofLp j = (Uᵀ *ᵥ (f y).ofLp) j := fun _ _ ↦ rfl
  have hzero : ∀ y k, hA.eigenvalues k = 0 → (Uᵀ *ᵥ (f y).ofLp) k = 0 := fun y k hk ↦ by
    obtain ⟨z, hz⟩ := (hf (f y)).1 ⟨y, rfl⟩
    rw [hz, transpose_mulVec_mulVec, hk, zero_mul]
  -- sums over `J` are sums over all coordinates, the others vanishing on the range
  have hsumJ : ∀ y (c : n → ℝ), ∑ j : J, c j * (g y).ofLp j ^ 2 =
      ∑ k, c k * (Uᵀ *ᵥ (f y).ofLp) k ^ 2 := fun y c ↦ by
    simp only [hg]
    rw [← sum_subtype (univ.filter fun k ↦ hA.eigenvalues k ≠ 0) (by simp)
      (fun k ↦ c k * (Uᵀ *ᵥ (f y).ofLp) k ^ 2)]
    refine sum_subset (filter_subset _ _) fun k _ hk ↦ ?_
    rw [hzero y k (by simpa using hk), sq, mul_zero, mul_zero]
  have hnorm : ∀ y, ‖g y‖ = ‖y‖ := fun y ↦ by
    rw [← f.norm_map, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h1 := hsumJ y 1
    simp only [Pi.one_apply, one_mul] at h1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h1, sum_transpose_mulVec_sq]
  set G : F →ₗᵢ[ℝ] EuclideanSpace ℝ J := { g with norm_map' := hnorm }
  have hsurj : Function.Surjective G := fun w ↦ by
    set z : n → ℝ := fun k ↦ if h : hA.eigenvalues k ≠ 0 then w.ofLp ⟨k, h⟩ / hA.eigenvalues k
      else 0
    obtain ⟨y, hy⟩ := (hf (WithLp.toLp 2 (A *ᵥ (U *ᵥ z)))).2 ⟨_, rfl⟩
    refine ⟨y, ?_⟩
    ext j
    change (g y).ofLp j = w.ofLp j
    rw [hg, hy, transpose_mulVec_mulVec, mulVec_mulVec,
      Matrix.PosDef.transpose_eigenvectorUnitary_mul_self, one_mulVec]
    have hj := j.2
    simp only [z, ne_eq, hj, not_false_eq_true, dite_true]
    field_simp
    rfl
  set Ge := LinearIsometryEquiv.ofSurjective G hsurj
  set ψ : EuclideanSpace ℝ J → ℝ := fun w ↦
    ∏ j : J, Real.exp (-(hA.eigenvalues j * w.ofLp j ^ 2) / 2)
  have hGe : ∀ y, Ge y = g y := fun _ ↦ rfl
  have hint : ∀ y, Real.exp (-((f y).ofLp ⬝ᵥ (A *ᵥ (f y).ofLp)) / 2) = ψ (Ge y) := fun y ↦ by
    rw [hA.dotProduct_mulVec_eq_sum, ← hsumJ y hA.eigenvalues]
    simp only [ψ, hGe, ← Real.exp_sum]
    congr 1
    rw [← sum_div, sum_neg_distrib]
  have hmp := Ge.measurePreserving
  calc ∫ y, Real.exp (-((f y).ofLp ⬝ᵥ (A *ᵥ (f y).ofLp)) / 2) = ∫ y, ψ (Ge y) :=
        integral_congr_ae (Filter.Eventually.of_forall hint)
    _ = ∫ w, ψ w := hmp.integral_comp Ge.toHomeomorph.measurableEmbedding ψ
    _ = ∫ v : J → ℝ, ψ (WithLp.toLp 2 v) :=
        ((PiLp.volume_preserving_toLp J).integral_comp
          (MeasurableEquiv.toLp 2 (J → ℝ)).measurableEmbedding ψ).symm
    _ = ∏ j : J, ∫ t : ℝ, Real.exp (-(hA.eigenvalues j * t ^ 2) / 2) :=
        integral_fintype_prod_volume_eq_prod
          (fun (j : J) (t : ℝ) ↦ Real.exp (-(hA.eigenvalues j * t ^ 2) / 2))
    _ = ∏ j : J, √(2 * π / hA.eigenvalues j) := by
        refine prod_congr rfl fun j _ ↦ ?_
        have := integral_gaussian (hA.eigenvalues j / 2)
        rw [show π / (hA.eigenvalues j / 2) = 2 * π / hA.eigenvalues j by field_simp] at this
        rw [← this]
        congr 1
        ext t
        congr 1
        ring
    _ = _ := (prod_subtype (univ.filter fun k ↦ hA.eigenvalues k ≠ 0) (by simp)
        fun k ↦ √(2 * π / hA.eigenvalues k)).symm

end Matrix.IsHermitian
