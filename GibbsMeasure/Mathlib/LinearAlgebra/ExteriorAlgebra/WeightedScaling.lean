/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm

/-!
# Scaling of the weighted coefficient norm

Let the generators of a Grassmann algebra carry types `τ : I → T` (ordinary and pair generators
in [RN1, §4]). Multiplying every weight of type `t` by `κ t ≥ 0` multiplies the weighted
coefficient norm of an element homogeneous of multidegree `n` (with `n t` generators of each
type `t` in every monomial) by `∏ₜ (κ t)^{n t}` (`ExteriorAlgebra.weightedCoeffNorm_mul_weight_eq`).
A substitution sending each generator to a multiple `λᵢ` of a target generator, with
`|λᵢ| w'(σ i) = κ(τ i) w i`, therefore scales homogeneous elements by at most `∏ₜ κ t^{n t}`
(`ExteriorAlgebra.weightedCoeffNorm_map_le_prod_pow`). The constants of the block scaling `S_L`
of [RN1, §4] are `AbelianGauge.Extraction.scalingFactor_ordinary`,
`AbelianGauge.Extraction.scalingFactor_pair` and `AbelianGauge.Extraction.scalingFactor_pow`.

The norm is additive over disjoint monomial parts (`weightedCoeffNorm_eq_monomialPart_add`), so
replacing a part `x_P` by an element of norm at most `C ‖x_P‖` multiplies the norm by at most
`max 1 C` (`weightedCoeffNorm_sub_monomialPart_add_le`), and a substitution bounded on the
generators by typed factors scales homogeneous parts accordingly
(`weightedCoeffNorm_map_le_prod_pow_of_ι`): the norm bound of the shortest-chain adjustment
`E^{nat} = E - E^{[2,0]} + Θ E^{[2,0]}` of [RN1, eq:rg-adjustment-norm], once the chain bounds
`‖Θ ψ‖ ≤ c h_{k,1}` are given.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2 (eq:rg-adjustment-norm) and §4 (the scaling identity
  `‖(S_L F)^{[n,m]}‖_{h_{k+1}} = L^{-p(n,m)} ‖F^{[n,m]}‖_{h_k}`).
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {R M I T : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I] (b : Basis I R M)

/-- An element is **homogeneous of multidegree `n`** for the types `τ` if every monomial in its
expansion has `n t` generators of each type `t`. -/
def IsHomogeneous [DecidableEq T] (τ : I → T) (n : T → ℕ) (x : ExteriorAlgebra R M) : Prop :=
  ∀ S : Finset I, b.ExteriorAlgebra.repr x S ≠ 0 → ∀ t, (S.filter (τ · = t)).card = n t

/-- **Homogeneous scaling of the weights**: if every monomial of `x` has `∏_{i ∈ S} κ i = C`,
then `‖x‖_{κ w} = C ‖x‖_w`. -/
theorem weightedCoeffNorm_mul_weight_eq_of_prod (κ w : I → ℝ) {C : ℝ} (x : ExteriorAlgebra R M)
    (hx : ∀ S : Finset I, b.ExteriorAlgebra.repr x S ≠ 0 → ∏ i ∈ S, κ i = C) :
    weightedCoeffNorm b (κ * w) x = C * weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm, weightedCoeffNorm, Finset.mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hS : b.ExteriorAlgebra.repr x S = 0
  · simp [hS]
  · rw [Pi.mul_def, prod_mul_distrib, hx S hS]
    ring

/-- **Typed scaling**: multiplying the weights of type `t` by `κ t` multiplies the norm of a
homogeneous element of multidegree `n` by `∏ₜ (κ t)^{n t}`. -/
theorem weightedCoeffNorm_mul_weight_eq [Fintype T] [DecidableEq T] (τ : I → T) (n : T → ℕ)
    (κ : T → ℝ) (w : I → ℝ) {x : ExteriorAlgebra R M} (hx : IsHomogeneous b τ n x) :
    weightedCoeffNorm b ((κ ∘ τ) * w) x = (∏ t, κ t ^ n t) * weightedCoeffNorm b w x := by
  refine weightedCoeffNorm_mul_weight_eq_of_prod b _ w x fun S hS ↦ ?_
  rw [← Finset.prod_fiberwise S τ (fun i ↦ (κ ∘ τ) i)]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [prod_congr rfl fun i hi ↦ by rw [Function.comp_apply, (mem_filter.1 hi).2], prod_const,
    hx S hS t]

/-- **The part of `x` on a set `P` of monomials**, `∑_{S ∈ P} x_S b_S` (the bidegree parts
`F^{[n,m]}` of [RN1]). -/
noncomputable def monomialPart (P : Finset (Finset I)) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra R M :=
  ∑ S ∈ P, b.ExteriorAlgebra.repr x S • b.ExteriorAlgebra S

omit [Fintype I] in
theorem repr_monomialPart (P : Finset (Finset I)) (x : ExteriorAlgebra R M) (S : Finset I) :
    b.ExteriorAlgebra.repr (monomialPart b P x) S =
      if S ∈ P then b.ExteriorAlgebra.repr x S else 0 := by
  classical
  simp only [monomialPart, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']

/-- **The norm is additive over disjoint monomial parts** ([RN1, eq:rg-adjustment-norm],
"additivity of the norm over bidegrees"): `‖x‖ = ‖x_P‖ + ‖x - x_P‖`. -/
theorem weightedCoeffNorm_eq_monomialPart_add (w : I → ℝ) (P : Finset (Finset I))
    (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w x =
      weightedCoeffNorm b w (monomialPart b P x) +
        weightedCoeffNorm b w (x - monomialPart b P x) := by
  rw [weightedCoeffNorm, weightedCoeffNorm, weightedCoeffNorm, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [map_sub, Finsupp.sub_apply, repr_monomialPart]
  split_ifs <;> simp

/-- **Replacing a part by a bounded image** ([RN1, eq:rg-adjustment-definition,
eq:rg-adjustment-norm]): if `‖z‖ ≤ C ‖x_P‖`, then `‖x - x_P + z‖ ≤ max 1 C ‖x‖`. -/
theorem weightedCoeffNorm_sub_monomialPart_add_le {w : I → ℝ} (hw : 0 ≤ w)
    (P : Finset (Finset I)) (x z : ExteriorAlgebra R M) {C : ℝ}
    (hz : weightedCoeffNorm b w z ≤ C * weightedCoeffNorm b w (monomialPart b P x)) :
    weightedCoeffNorm b w (x - monomialPart b P x + z) ≤ max 1 C * weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm_eq_monomialPart_add b w P x]
  have h1 := weightedCoeffNorm_add_le (b := b) hw (x - monomialPart b P x) z
  have h2 := weightedCoeffNorm_nonneg (b := b) hw (x - monomialPart b P x)
  have h3 := weightedCoeffNorm_nonneg (b := b) hw (monomialPart b P x)
  have h4 : C * weightedCoeffNorm b w (monomialPart b P x) ≤
      max 1 C * weightedCoeffNorm b w (monomialPart b P x) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) h3
  have h5 : weightedCoeffNorm b w (x - monomialPart b P x) ≤
      max 1 C * weightedCoeffNorm b w (x - monomialPart b P x) :=
    le_mul_of_one_le_left h2 (le_max_left _ _)
  nlinarith

variable {N J : Type*} [AddCommGroup N] [Module R N] [Fintype J] [LinearOrder J]
  (b' : Basis J R N)

/-- **The scaling substitution bound**: a substitution sending each generator `b i` to
`λ i • b' (σ i)`, with `‖λ i‖ w'(σ i) ≤ κ (τ i) w i`, scales an element homogeneous of
multidegree `n` by at most `∏ₜ κ t ^ {n t}`. -/
theorem weightedCoeffNorm_map_le_prod_pow [Fintype T] [DecidableEq T] {w' : J → ℝ}
    (hw' : 0 ≤ w') {f : M →ₗ[R] N} (σ : I → J) (lam : I → R)
    (hf : ∀ i, f (b i) = lam i • b' (σ i)) (τ : I → T) (κ : T → ℝ) (w : I → ℝ)
    (hκw : ∀ i, ‖lam i‖ * w' (σ i) ≤ κ (τ i) * w i) (n : T → ℕ) {x : ExteriorAlgebra R M}
    (hx : IsHomogeneous b τ n x) :
    weightedCoeffNorm b' w' (map f x) ≤ (∏ t, κ t ^ n t) * weightedCoeffNorm b w x := by
  rw [← weightedCoeffNorm_mul_weight_eq b τ n κ w hx]
  refine weightedCoeffNorm_map_le_of_sum_le hw' (fun i ↦ ?_) x
  rw [hf, map_smul, Basis.repr_self, Fintype.sum_eq_single (σ i) fun j hj ↦ by
    simp [Ne.symm hj]]
  simpa [Function.comp_apply, Pi.mul_apply] using hκw i

/-- **The graded substitution bound**: a substitution whose generators have
`‖ι (f (b i))‖_{w'} ≤ κ (τ i) w i` scales an element homogeneous of multidegree `n` by at most
`∏ₜ κ t ^ {n t}` (the adjustment `Θ` of [RN1, §3.2] on the bilinear part, `n = (2, 0)`). -/
theorem weightedCoeffNorm_map_le_prod_pow_of_ι [Fintype T] [DecidableEq T] {w' : J → ℝ}
    (hw' : 0 ≤ w') {f : M →ₗ[R] N} (τ : I → T) (κ : T → ℝ) (w : I → ℝ)
    (hf : ∀ i, weightedCoeffNorm b' w' (ι R (f (b i))) ≤ κ (τ i) * w i) (n : T → ℕ)
    {x : ExteriorAlgebra R M} (hx : IsHomogeneous b τ n x) :
    weightedCoeffNorm b' w' (map f x) ≤ (∏ t, κ t ^ n t) * weightedCoeffNorm b w x := by
  rw [← weightedCoeffNorm_mul_weight_eq b τ n κ w hx]
  exact weightedCoeffNorm_map_le hw' (fun i ↦ by simpa using hf i) x

end ExteriorAlgebra
