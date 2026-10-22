/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm

/-!
# Restriction to a set of monomials and substitution with a loss

For a basis `b` of `M` indexed by a finite linearly ordered type, an element `x` of the Grassmann
algebra is `∑ₛ xₛ bₛ` over the ordered monomials. Keeping the coefficients with `p s` is the linear
**restriction** `coeffRestrict b p` (the part of given bidegree, for `p` a condition on the legs).
The weighted coefficient norm is additive over the split `x = x|ₚ + (x - x|ₚ)`
(`weightedCoeffNorm_coeffRestrict_add_sub`).

A substitution `f` of the generators whose images have norms `v i` changes the norm of `x` by at
most `c` when `∏_{i ∈ s} v i ≤ c ∏_{i ∈ s} w i` on the monomials of `x`
(`weightedCoeffNorm_map_le_mul`; `weightedCoeffNorm_map_le` is `c = 1`, `v = w`). In particular a
substitution inflating every generator by at most `l ≥ 1` costs `l²` on quadratic elements
(`weightedCoeffNorm_map_le_sq_mul`). The constant coefficient is the augmentation
`ExteriorAlgebra.algebraMapInv` (`repr_empty_eq_algebraMapInv`), which every substitution fixes
(`algebraMapInv_map`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2 (eq:rg-adjustment-norm: additivity over bidegrees and the generator inflation).
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- **The augmentation commutes with a substitution of the generators.** -/
theorem algebraMapInv_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) : algebraMapInv (map f x) = algebraMapInv x := by
  have : (algebraMapInv : ExteriorAlgebra R N →ₐ[R] R).comp (map f) = algebraMapInv := by
    ext m
    simp [algebraMapInv]
  exact AlgHom.congr_fun this x

/-- **The constant coefficient is the augmentation.** -/
theorem repr_empty_eq_algebraMapInv (b : Basis I R M) (x : ExteriorAlgebra R M) :
    b.ExteriorAlgebra.repr x ∅ = algebraMapInv x := by
  have h : (Finsupp.lapply (∅ : Finset I) ∘ₗ b.ExteriorAlgebra.repr.toLinearMap) =
      (algebraMapInv : ExteriorAlgebra R M →ₐ[R] R).toLinearMap := by
    refine b.ExteriorAlgebra.ext fun s ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Basis.repr_self,
      Finsupp.lapply_apply, AlgHom.toLinearMap_apply]
    induction s using Finset.induction_on_min with
    | empty => simp [basis_empty]
    | insert j s hj _ =>
      rw [← ι_mul_basis_of_forall_lt b hj, map_mul]
      simp [algebraMapInv, Finset.insert_ne_empty]
  exact LinearMap.congr_fun h x

/-- **The restriction to the monomials `s` with `p s`.** -/
noncomputable def coeffRestrict (b : Basis I R M) (p : Finset I → Prop) [DecidablePred p] :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M where
  toFun x := b.ExteriorAlgebra.repr.symm ((b.ExteriorAlgebra.repr x).filter p)
  map_add' x y := by rw [map_add, Finsupp.filter_add, map_add]
  map_smul' r x := by rw [map_smul, Finsupp.filter_smul, map_smul]; rfl

variable (b : Basis I R M) (p : Finset I → Prop) [DecidablePred p]

theorem repr_coeffRestrict (x : ExteriorAlgebra R M) (s : Finset I) :
    b.ExteriorAlgebra.repr (coeffRestrict b p x) s =
      if p s then b.ExteriorAlgebra.repr x s else 0 := by
  simp [coeffRestrict, Finsupp.filter_apply]

theorem algebraMapInv_coeffRestrict (hp : ¬ p ∅) (x : ExteriorAlgebra R M) :
    algebraMapInv (coeffRestrict b p x) = 0 := by
  rw [← repr_empty_eq_algebraMapInv b, repr_coeffRestrict]
  simp [hp]

end ExteriorAlgebra

namespace ExteriorAlgebra

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I] (b : Basis I R M)

/-- **Additivity over a split of the monomials**: `‖x|ₚ‖ + ‖x - x|ₚ‖ = ‖x‖`. -/
theorem weightedCoeffNorm_coeffRestrict_add_sub (w : I → ℝ) (p : Finset I → Prop)
    [DecidablePred p] (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (coeffRestrict b p x) +
        weightedCoeffNorm b w (x - coeffRestrict b p x) = weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm, weightedCoeffNorm, weightedCoeffNorm, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [map_sub, Finsupp.sub_apply, repr_coeffRestrict, ← add_mul]
  split_ifs <;> simp

/-- **Comparison of weights on the monomials of `x`**: if `∏_{i ∈ s} w' i ≤ c ∏_{i ∈ s} w i` for
every monomial `s` of `x`, then `‖x‖_{w'} ≤ c ‖x‖_w`. -/
theorem weightedCoeffNorm_le_mul_of_prod_le {w w' : I → ℝ} {c : ℝ} {x : ExteriorAlgebra R M}
    (h : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → ∏ i ∈ s, w' i ≤ c * ∏ i ∈ s, w i) :
    weightedCoeffNorm b w' x ≤ c * weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm, weightedCoeffNorm, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  by_cases hs : b.ExteriorAlgebra.repr x s = 0
  · simp [hs]
  · calc ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w' i
        ≤ ‖b.ExteriorAlgebra.repr x s‖ * (c * ∏ i ∈ s, w i) :=
          mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _)
      _ = c * (‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i) := by ring

variable {N J : Type*} [AddCommGroup N] [Module R N] [Fintype J] [LinearOrder J]
  {b' : Basis J R N} {w' : J → ℝ}

/-- **Substitution with a loss**: if the generator images have norms `‖ι (f (b i))‖' ≤ v i` and
`∏_{i ∈ s} v i ≤ c ∏_{i ∈ s} w i` on the monomials of `x`, then `‖map f x‖' ≤ c ‖x‖_w`. -/
theorem weightedCoeffNorm_map_le_mul (hw' : 0 ≤ w') {f : M →ₗ[R] N} {w v : I → ℝ} {c : ℝ}
    (hf : ∀ i, weightedCoeffNorm b' w' (ι R (f (b i))) ≤ v i) {x : ExteriorAlgebra R M}
    (h : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → ∏ i ∈ s, v i ≤ c * ∏ i ∈ s, w i) :
    weightedCoeffNorm b' w' (map f x) ≤ c * weightedCoeffNorm b w x :=
  (weightedCoeffNorm_map_le hw' hf x).trans (weightedCoeffNorm_le_mul_of_prod_le b h)

/-- **A quadratic loss**: a substitution inflating every generator by at most `l ≥ 1`,
`‖ι (f (b i))‖' ≤ l w i`, costs at most `l²` on an element whose monomials have at most two
legs. -/
theorem weightedCoeffNorm_map_le_sq_mul (hw : 0 ≤ w') {w : I → ℝ} (hw0 : 0 ≤ w)
    {f : M →ₗ[R] N} {l : ℝ} (hl : 1 ≤ l)
    (hf : ∀ i, weightedCoeffNorm b' w' (ι R (f (b i))) ≤ l * w i) {x : ExteriorAlgebra R M}
    (hx : ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s.card ≤ 2) :
    weightedCoeffNorm b' w' (map f x) ≤ l ^ 2 * weightedCoeffNorm b w x := by
  refine weightedCoeffNorm_map_le_mul b hw hf fun s hs ↦ ?_
  rw [prod_mul_distrib, prod_const]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ ↦ hw0 i)
  exact pow_le_pow_right₀ hl (hx s hs)

end ExteriorAlgebra
