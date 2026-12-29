/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A Hessian perturbed by a contraction is coercive

A second-order criterion for global minima: if the Hessian of `F` at every point of a convex
set `D` is `⟪h + T h, h⟫`, with `T` symmetric and a `q`-contraction, `q < 1`, in **some** norm
(not necessarily the inner-product norm), then `F` grows quadratically away from a critical point,
which is therefore the unique global minimiser and the unique critical point in `D`.

* `Module.End.HasEigenvalue.abs_le_of_seminorm_apply_le`: an eigenvalue of an operator which is a
  `q`-contraction for a norm (a seminorm vanishing only at `0`) has `|μ| ≤ q`.
* `LinearMap.IsSymmetric.mul_norm_sq_le_inner_map_self`: a symmetric operator on a
  finite-dimensional real inner product space with all eigenvalues at least `c` has
  `c ‖v‖² ≤ ⟪T v, v⟫` (the eigenvector basis, `LinearMap.IsSymmetric.eigenvectorBasis`).
* `LinearMap.IsSymmetric.one_sub_mul_norm_sq_le_inner_add_map_self`: if moreover `T` is a
  `q`-contraction for a norm, `(1 - q) ‖v‖² ≤ ⟪v + T v, v⟫`.
* `Convex.add_le_of_hessian_eq_inner_add` and `Convex.eq_of_hessian_eq_inner_add`: the last
  bound combined with the second-derivative criteria `Convex.add_fderiv_add_le_of_le_hessian` and
  `Convex.eq_of_le_hessian` (`GibbsMeasure.Mathlib.Analysis.Convex.Deriv`, at the direction
  submodule `⊤`); witness `half_norm_sq_add_le_of_hessian_eq_inner_add` (the hypotheses hold for
  `f = ½ ‖x‖²`, `T = 0`, `q = 0`, on the whole space).

## Source

The repair of the global-minimum step of T. Bałaban, *The variational problem and background
fields in renormalization group method for lattice gauge theories*, CMP 102 (1985) 277–309,
Sect. E (p. 299), where a positive Hessian at the constructed critical point is read as a global
minimum (research note RS14, Lemma 4.1). There `T = 𝔊 V''(A)` is the constrained Green operator
of the quadratic part applied to the Hessian of the remainder, a contraction in the norm of the
contraction argument (CMP 102b (3.6)); the inner product is the quadratic part `⟨h, Δ₁ h⟩` on
the constraint space.

Searched (pin `d13f23b7`): Mathlib has the spectral theorem for symmetric operators
(`LinearMap.IsSymmetric.eigenvectorBasis`), one-dimensional second-derivative convexity
(`convexOn_of_hasDerivWithinAt2_nonneg`) and strong convexity (`StrongConvexOn`), but no
second-derivative criterion in several variables and no eigenvalue bound from a contraction in
an auxiliary norm.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

/-! ### Eigenvalues of contractions -/

/-- **An eigenvalue of a contraction**: if `p (T v) ≤ q p v` for a seminorm `p` vanishing only at
`0`, every eigenvalue of `T` has `|μ| ≤ q`. -/
theorem Module.End.HasEigenvalue.abs_le_of_seminorm_apply_le {E : Type*} [AddCommGroup E]
    [Module ℝ E] {T : Module.End ℝ E} {μ : ℝ} (hμ : T.HasEigenvalue μ) (p : Seminorm ℝ E)
    (hp : ∀ v, p v = 0 → v = 0) {q : ℝ} (hq : ∀ v, p (T v) ≤ q * p v) : |μ| ≤ q := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < p v := lt_of_le_of_ne (apply_nonneg p v) fun h ↦ hv.2 (hp v h.symm)
  have h := hq v
  rw [hv.apply_eq_smul, map_smul_eq_mul, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h hpos

namespace LinearMap.IsSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E}

/-- **A lower bound of the eigenvalues bounds the quadratic form**: for a symmetric operator with
all eigenvalues at least `c`, `c ‖v‖² ≤ ⟪T v, v⟫`. -/
theorem mul_norm_sq_le_inner_map_self (hT : T.IsSymmetric) {c : ℝ}
    (hc : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → c ≤ μ) (v : E) :
    c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
  set b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E) with hb
  set ev := hT.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) with hev
  have hTb (i : Fin (Module.finrank ℝ E)) : ⟪T v, b i⟫ = ev i * ⟪v, b i⟫ := by
    rw [hT v (b i), hb, hev, hT.apply_eigenvectorBasis, real_inner_smul_right]
    rfl
  have hq : ⟪T v, v⟫ = ∑ i, ev i * ⟪v, b i⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner (T v) v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTb i, real_inner_comm v (b i)]
    ring
  rw [hq, ← b.sum_sq_inner_left v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hc _ (hT.hasEigenvalue_eigenvalues _ i)) (sq_nonneg _)

/-- **A symmetric contraction perturbs the identity coercively**: if `T` is symmetric and a
`q`-contraction for a norm `p` (a seminorm vanishing only at `0`), then
`(1 - q) ‖v‖² ≤ ⟪v + T v, v⟫`. -/
theorem one_sub_mul_norm_sq_le_inner_add_map_self (hT : T.IsSymmetric) (p : Seminorm ℝ E)
    (hp : ∀ v, p v = 0 → v = 0) {q : ℝ} (hq : ∀ v, p (T v) ≤ q * p v) (v : E) :
    (1 - q) * ‖v‖ ^ 2 ≤ ⟪v + T v, v⟫ := by
  have h := hT.mul_norm_sq_le_inner_map_self (c := -q)
    (fun μ hμ ↦ neg_le_of_abs_le (hμ.abs_le_of_seminorm_apply_le p hp hq)) v
  rw [inner_add_left, real_inner_self_eq_norm_sq]
  linarith

end LinearMap.IsSymmetric

/-! ### The Hessian perturbed by a contraction -/

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Set E} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
  {T : E → E →ₗ[ℝ] E}

/-- **Quadratic growth from a contraction of the perturbed Hessian** (RS14 Lemma 4.1, (4.5)): if
on a convex set the Hessian of `f` is `⟪h + T x h, h⟫` with every `T x` symmetric and a
`q`-contraction for one norm `p`, then away from a critical point `x`,
`f x + (1 - q) / 2 ‖y - x‖² ≤ f y`. -/
theorem add_le_of_hessian_eq_inner_add (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ D, HasFDerivAt f' (f'' x) x)
    (hT : ∀ x ∈ D, (T x).IsSymmetric) (p : Seminorm ℝ E) (hp : ∀ v, p v = 0 → v = 0) {q : ℝ}
    (hq : ∀ x ∈ D, ∀ v, p (T x v) ≤ q * p v) (hf'' : ∀ x ∈ D, ∀ h, f'' x h h = ⟪h + T x h, h⟫)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hcrit : f' x = 0) :
    f x + (1 - q) / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := hD.add_fderiv_add_le_of_le_hessian (m := 1 - q) ⊤ hf hf'
    (fun z hz h _ ↦ (hf'' z hz h).symm ▸
      (hT z hz).one_sub_mul_norm_sq_le_inner_add_map_self p hp (hq z hz) h) hx hy
    Submodule.mem_top
  have e : f' x (y - x) = 0 := by rw [hcrit]; rfl
  rwa [e, add_zero] at h

/-- **The critical point is unique** (RS14 Lemma 4.1): under the hypotheses of
`Convex.add_le_of_hessian_eq_inner_add` with `q < 1`, two critical points in the set coincide. -/
theorem eq_of_hessian_eq_inner_add (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ D, HasFDerivAt f' (f'' x) x)
    (hT : ∀ x ∈ D, (T x).IsSymmetric) (p : Seminorm ℝ E) (hp : ∀ v, p v = 0 → v = 0) {q : ℝ}
    (hq1 : q < 1) (hq : ∀ x ∈ D, ∀ v, p (T x v) ≤ q * p v)
    (hf'' : ∀ x ∈ D, ∀ h, f'' x h h = ⟪h + T x h, h⟫) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (hx' : f' x = 0) (hy' : f' y = 0) : x = y :=
  hD.eq_of_le_hessian (m := 1 - q) ⊤ hf hf'
    (fun z hz h _ ↦ (hf'' z hz h).symm ▸
      (hT z hz).one_sub_mul_norm_sq_le_inner_add_map_self p hp (hq z hz) h)
    (by linarith) hx hy Submodule.mem_top (fun h _ ↦ by rw [hx']; rfl)
    (fun h _ ↦ by rw [hy']; rfl)

end Convex

/-- **Witness**: the hypotheses of `Convex.add_le_of_hessian_eq_inner_add` hold for
`f = ½ ‖x‖²` (`f' x = ⟪x, ·⟫`, `f'' x = ⟪·, ·⟫`), `T = 0`, `q = 0`, any norm, on the whole space;
the conclusion at the critical point `0` is `(1 / 2) ‖y‖² ≤ ½ ‖y‖²`. -/
theorem half_norm_sq_add_le_of_hessian_eq_inner_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (y : E) :
    (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 + (1 - 0) / 2 * ‖y - 0‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have hf (x : E) (_ : x ∈ (Set.univ : Set E)) :
      HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ x) x := by
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext v
    simp
  have hf' (x : E) (_ : x ∈ (Set.univ : Set E)) :
      HasFDerivAt (fun x : E ↦ innerSL ℝ x) (innerSL ℝ) x := (innerSL ℝ).hasFDerivAt
  exact convex_univ.add_le_of_hessian_eq_inner_add (T := fun _ ↦ 0) hf hf'
    (fun _ _ u v ↦ by simp) (normSeminorm ℝ E)
    (fun v hv ↦ norm_eq_zero.1 hv) (q := 0) (fun _ _ v ↦ by simp)
    (fun _ _ h ↦ by
      simp only [LinearMap.zero_apply, add_zero]
      exact innerSL_apply_apply (𝕜 := ℝ) h h)
    (Set.mem_univ _) (Set.mem_univ y)
    (by ext v; simp)
