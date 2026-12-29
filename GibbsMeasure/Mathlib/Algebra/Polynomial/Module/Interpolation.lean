/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# Coefficients of a module-valued polynomial from its values

Mathlib's `Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero` (a vector of scalars annihilated by
the Vandermonde matrix of distinct nodes of a domain is zero) is stated here for vectors in a
module, through the adjugate and without an inverse, and applied to `PolynomialModule`:

* `Matrix.det_vandermonde_smul_eq_sum_adjugate_smul`: over a commutative ring,
  `det V • v k = ∑ j, adjugate V k j • ∑ i, f j ^ i • v i` for the Vandermonde matrix `V` of
  the nodes `f` and a vector `v` in a module;
* `Matrix.eq_zero_of_forall_index_sum_pow_smul_eq_zero`: over a domain, for a torsion-free
  module and injective nodes, `∑ i, f j ^ i • v i = 0` for all `j` gives `v = 0`;
* `PolynomialModule.coeff_map`: the coefficients of the image under a linear map;
* `PolynomialModule.coeff_sum_range_single_eq_zero`: the coefficients of
  `∑_{k < d} single k (c k)` vanish from degree `d` on;
* `PolynomialModule.eval_eq_sum_fin`: evaluation as a sum over `Fin d`;
* `PolynomialModule.eq_of_eval_eq`: the identity theorem at `d` distinct points, over a domain
  and for a torsion-free module;
* `PolynomialModule.coeff_eq_sum_inv_vandermonde_smul_eval`: over a field, every coefficient
  is a fixed linear combination of the `d` values, with the entries of the inverse Vandermonde
  matrix as weights.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

/-- **The Vandermonde matrix acting on a vector in a module, without an inverse**: over a
commutative ring, for nodes `f : Fin n → R` and `v : Fin n → M`,
`det V • v k = ∑ j, adjugate V k j • ∑ i, f j ^ i • v i`, `V = vandermonde f`. -/
theorem det_vandermonde_smul_eq_sum_adjugate_smul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (f : Fin n → R) (v : Fin n → M) (k : Fin n) :
    (vandermonde f).det • v k =
      ∑ j, adjugate (vandermonde f) k j • ∑ i : Fin n, f j ^ (i : ℕ) • v i := by
  have h1 (i : Fin n) :
      ∑ j, adjugate (vandermonde f) k j * f j ^ (i : ℕ) =
        ((vandermonde f).det • (1 : Matrix (Fin n) (Fin n) R)) k i := by
    rw [← adjugate_mul, Matrix.mul_apply]
    rfl
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq univ k, ite_eq_left (mem_univ _)]

/-- **A vector in a torsion-free module annihilated by a Vandermonde matrix with distinct
nodes is zero**: the module form of `Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero`. -/
theorem eq_zero_of_forall_index_sum_pow_smul_eq_zero {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] {n : ℕ} {f : Fin n → R}
    {v : Fin n → M} (hf : Function.Injective f)
    (hfv : ∀ j, ∑ i : Fin n, f j ^ (i : ℕ) • v i = 0) : v = 0 := by
  funext k
  have h := det_vandermonde_smul_eq_sum_adjugate_smul f v k
  simp only [hfv, smul_zero, Finset.sum_const_zero] at h
  exact (smul_eq_zero_iff_right (det_vandermonde_ne_zero_iff.2 hf)).1 h

end Matrix

namespace PolynomialModule

/-- The coefficients of the image of a polynomial under a linear map are the images of its
coefficients. -/
theorem coeff_map {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] (R' : Type*)
    [CommRing R'] [AddCommGroup M'] [Module R' M'] [Module R M'] (f : M →ₗ[R] M')
    (q : PolynomialModule R M) (n : ℕ) : (map R' f q).coeff n = f (q.coeff n) := by
  induction q using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy]
  | single i m =>
    simp only [map_single, coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The coefficients of `∑_{k < d} single k (c k)` vanish from degree `d` on. -/
theorem coeff_sum_range_single_eq_zero {d n : ℕ} (hn : d ≤ n) (c : ℕ → M) :
    (∑ k ∈ range d, single R k (c k)).coeff n = 0 := by
  simp only [coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦
    Finsupp.single_eq_of_ne (by have := mem_range.1 hk; omega)

/-- Evaluation of a polynomial whose coefficients vanish from degree `d` on is the sum of its
first `d` terms. -/
theorem eval_eq_sum_fin {d : ℕ} {p : PolynomialModule R M} (hp : ∀ n, d ≤ n → p.coeff n = 0)
    (r : R) : eval r p = ∑ n : Fin d, r ^ (n : ℕ) • p.coeff n := by
  rw [eval_apply, Fin.sum_univ_eq_sum_range (fun n ↦ r ^ n • p.coeff n) d]
  refine Finsupp.sum_of_support_subset p.coeff (fun n hn ↦ ?_) _ (fun _ _ ↦ smul_zero _)
  rw [mem_range]
  by_contra h
  exact (Finsupp.mem_support_iff.1 hn) (hp n (not_lt.1 h))

/-- **Two polynomials agreeing at `d` distinct points are equal** when the coefficients of both
vanish from degree `d` on, over a domain and for a torsion-free module. -/
theorem eq_of_eval_eq [IsDomain R] [Module.IsTorsionFree R M] {d : ℕ} {t : Fin d → R}
    (ht : Function.Injective t) {p q : PolynomialModule R M} (hp : ∀ n, d ≤ n → p.coeff n = 0)
    (hq : ∀ n, d ≤ n → q.coeff n = 0) (h : ∀ i, eval (t i) p = eval (t i) q) : p = q := by
  have h0 : (fun k : Fin d ↦ p.coeff (k : ℕ) - q.coeff (k : ℕ)) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_pow_smul_eq_zero ht fun j ↦ by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← eval_eq_sum_fin hp, ← eval_eq_sum_fin hq, h j, sub_self]
  rw [← coeff_inj]
  ext n
  by_cases hn : n < d
  · exact sub_eq_zero.1 (congrFun h0 ⟨n, hn⟩)
  · rw [hp n (not_lt.1 hn), hq n (not_lt.1 hn)]

end CommRing

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **The coefficients of a polynomial from its values at `d` distinct points**: if the
coefficients of `p` vanish from degree `d` on and `t` is injective, then for `n < d`
`p.coeff n = ∑ i, (vandermonde t)⁻¹ n i • eval (t i) p`. -/
theorem coeff_eq_sum_inv_vandermonde_smul_eval {d : ℕ} {t : Fin d → K}
    (ht : Function.Injective t) {p : PolynomialModule K M} (hp : ∀ n, d ≤ n → p.coeff n = 0)
    (n : ℕ) (hn : n < d) :
    p.coeff n = ∑ i, (vandermonde t)⁻¹ ⟨n, hn⟩ i • eval (t i) p := by
  have hdet : IsUnit (vandermonde t).det :=
    isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 ht)
  have h1 (k : Fin d) :
      ∑ i, (vandermonde t)⁻¹ ⟨n, hn⟩ i * t i ^ (k : ℕ) =
        (1 : Matrix (Fin d) (Fin d) K) ⟨n, hn⟩ k := by
    rw [← nonsing_inv_mul _ hdet, Matrix.mul_apply]
    rfl
  simp_rw [eval_eq_sum_fin hp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq univ (⟨n, hn⟩ : Fin d), ite_eq_left (mem_univ _)]

end PolynomialModule

/-- info:
'Matrix.det_vandermonde_smul_eq_sum_adjugate_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_vandermonde_smul_eq_sum_adjugate_smul

/-- info:
'Matrix.eq_zero_of_forall_index_sum_pow_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_zero_of_forall_index_sum_pow_smul_eq_zero

/-- info:
'PolynomialModule.coeff_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.coeff_map

/-- info:
'PolynomialModule.coeff_sum_range_single_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.coeff_sum_range_single_eq_zero

/-- info:
'PolynomialModule.eval_eq_sum_fin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.eval_eq_sum_fin

/-- info:
'PolynomialModule.coeff_eq_sum_inv_vandermonde_smul_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.coeff_eq_sum_inv_vandermonde_smul_eval

/-- info:
'PolynomialModule.eq_of_eval_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialModule.eq_of_eval_eq
