/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Positive semidefinite kernels

A kernel `K : X → X → 𝕜` is positive semidefinite when every finite sum
`∑ᵢⱼ star cᵢ * K xᵢ xⱼ * cⱼ` is nonnegative. Mathlib states this as `Matrix.PosSemidef` over an
arbitrary index type (the convention of `RKHS`) and proves closure under sums (`posSemidef_sum`),
Schur products (`Matrix.PosSemidef.hadamard`) and pointwise limits (`Matrix.posSemidef_is_closed`).
This file adds the reduction to finite principal submatrices, rank-one and Gram kernels on any
index type, series, entrywise conjugation and real part, and entrywise power series with
nonnegative coefficients, hence `exp (β * re K)` for `β ≥ 0`. For `K` the Gram kernel of matrix
entries this is the weight of a plaquette cut by a reflection plane in Wilson's lattice gauge
theory (`Matrix.posSemidef_exp_mul_re_sum_mul_conj`).
-/

public section

open scoped ComplexOrder ComplexConjugate

namespace Matrix

variable {n R 𝕜 : Type*}

section Ring

variable [Ring R] [PartialOrder R] [StarRing R]

/-- Positive semidefiniteness of a kernel is a property of its finite principal submatrices, so
every finite-index statement transfers to kernels. -/
theorem posSemidef_iff_forall_finset_submatrix {A : Matrix n n R} :
    A.PosSemidef ↔ ∀ s : Finset n, (A.submatrix ((↑) : s → n) (↑)).PosSemidef := by
  classical
  refine ⟨fun h s ↦ h.submatrix _, fun h ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · ext i j
    simpa using (h {i, j}).1.apply ⟨i, by simp⟩ ⟨j, by simp⟩
  · simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain] using
      (h x.support).2 (x.subtypeDomain (· ∈ x.support))

/-- `Matrix.posSemidef_vecMulVec_self_star` on any index type: the rank-one kernel
`(x, y) ↦ a x * star (a y)` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self_star' [StarOrderedRing R] (a : n → R) :
    (vecMulVec a (star a)).PosSemidef :=
  posSemidef_iff_forall_finset_submatrix.2 fun s ↦
    posSemidef_vecMulVec_self_star (a ∘ ((↑) : s → n))

end Ring

variable [RCLike 𝕜]

/-- `Matrix.posSemidef_gram` on any index type: a Gram kernel `(x, y) ↦ ⟪v x, v y⟫` is positive
semidefinite (the converse is `RKHS.OfKernel`). -/
theorem posSemidef_gram' {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (v : n → E) : (gram 𝕜 v).PosSemidef :=
  posSemidef_iff_forall_finset_submatrix.2 fun s ↦ posSemidef_gram 𝕜 (v ∘ ((↑) : s → n))

/-- A `tsum` of positive semidefinite kernels is positive semidefinite, by closedness; no
summability hypothesis is needed since a non-summable `tsum` is `0`. -/
theorem posSemidef_tsum {ι : Type*} {A : ι → Matrix n n 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    (∑' i, A i).PosSemidef := by
  by_cases h : Summable A
  · exact posSemidef_is_closed.mem_of_tendsto h.hasSum
      (.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ hA i)
  · simpa [tsum_eq_zero_of_not_summable h] using PosSemidef.zero

namespace PosSemidef

variable {A : Matrix n n 𝕜}

/-- The entrywise conjugate of a positive semidefinite kernel is its transpose. -/
theorem map_star (hA : A.PosSemidef) : (A.map star).PosSemidef := by
  convert hA.transpose using 1
  ext i j
  exact hA.1.apply j i

/-- `re K = (K + conj K) / 2` is positive semidefinite with `K`. -/
theorem map_re (hA : A.PosSemidef) : (A.map fun z ↦ (RCLike.re z : 𝕜)).PosSemidef := by
  convert (hA.add hA.map_star).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹) using 1
  ext i j
  simp [RCLike.re_eq_add_conj, div_eq_inv_mul, RCLike.real_smul_eq_coe_mul, map_ofNat, mul_add]

/-- Hadamard powers of a positive semidefinite kernel are positive semidefinite (Schur). -/
theorem map_pow (hA : A.PosSemidef) (k : ℕ) : (A.map (· ^ k)).PosSemidef := by
  induction k with
  | zero =>
    convert posSemidef_vecMulVec_self_star' (fun _ : n ↦ (1 : 𝕜)) using 1
    ext i j
    simp [vecMulVec_apply]
  | succ k ih =>
    convert ih.hadamard hA using 1
    ext i j
    simp [pow_succ]

/-- An entrywise power series with nonnegative coefficients, convergent at every entry, preserves
positive semidefiniteness: each term is a nonnegative multiple of a Hadamard power. -/
theorem map_of_hasSum (hA : A.PosSemidef) {f : 𝕜 → 𝕜} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ i j, HasSum (fun k ↦ a k • A i j ^ k) (f (A i j))) : (A.map f).PosSemidef := by
  have h : HasSum (fun k ↦ a k • A.map (· ^ k)) (A.map f) :=
    Pi.hasSum.2 fun i ↦ Pi.hasSum.2 fun j ↦ hf i j
  rw [← h.tsum_eq]
  exact posSemidef_tsum fun k ↦ (hA.map_pow k).smul (ha k)

/-- The entrywise exponential of a positive semidefinite kernel is positive semidefinite. -/
theorem map_exp (hA : A.PosSemidef) : (A.map NormedSpace.exp).PosSemidef :=
  hA.map_of_hasSum (a := fun k ↦ (k.factorial : ℝ)⁻¹) (fun _ ↦ by positivity) fun i j ↦ by
    simpa [div_eq_inv_mul, RCLike.real_smul_eq_coe_mul] using
      NormedSpace.expSeries_div_hasSum_exp (A i j)

/-- For `β ≥ 0` the kernel `exp (β * re K)` is positive semidefinite with `K`. -/
theorem map_exp_mul_re (hA : A.PosSemidef) {β : ℝ} (hβ : 0 ≤ β) :
    (A.map fun z ↦ (Real.exp (β * RCLike.re z) : 𝕜)).PosSemidef := by
  convert (hA.map_re.smul hβ).map_exp using 1
  ext i j
  simp only [map_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, Real.exp_eq_exp_ℝ,
    ← RCLike.ofReal_mul]
  exact NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal _

end PosSemidef

/-- The weight `exp (β * re ∑ᵢ aᵢ x * conj (aᵢ y))`, `β ≥ 0`, is a positive semidefinite kernel.
For `aᵢ` the matrix entries of the two half-paths of a plaquette cut by a reflection plane this is
the Wilson factor `exp (β * re tr (g₊ * star g₋))`. -/
theorem posSemidef_exp_mul_re_sum_mul_conj {ι : Type*} [Fintype ι] (a : ι → n → 𝕜) {β : ℝ}
    (hβ : 0 ≤ β) :
    (of fun x y ↦ (Real.exp (β * RCLike.re (∑ i, a i x * conj (a i y))) : 𝕜)).PosSemidef := by
  convert (posSemidef_sum Finset.univ fun i _ ↦
    posSemidef_vecMulVec_self_star' (a i)).map_exp_mul_re hβ using 1
  ext x y
  simp [vecMulVec_apply, Matrix.sum_apply]

end Matrix
