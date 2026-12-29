/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Site coefficients and the covariant cubical codifferential

The degree-zero codifferential of a site-dependent coefficient times a one-cochain
has a commutator on the incoming links. Its norm reads precisely that incoming star.
The weighted estimate exposes the square of the neighbouring-weight ratio.
-/

@[expose] public section

open CubicalCell Finset

namespace CubicalCochain

section Algebra

variable {X ι G R M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  [Group G] [AddCommGroup M] [DistribMulAction G M] [Semiring R] [Module R M]

/-- Moving a site coefficient through the degree-zero covariant codifferential leaves
the incoming transport commutator, summed over the star of the vertex. -/
theorem covariantCodiff_zero_coefficient (e : ι → X) (A : CubicalCell X ι 1 → G)
    (T : X → M →ₗ[R] M) (v : CubicalCell X ι 1 → M) (x : X) :
    covariantCodiff e A 0 (fun c ↦ T c.site (v c)) (vertexEquiv x) -
        T x (covariantCodiff e A 0 v (vertexEquiv x)) =
      ∑ j, ((A (linkEquiv (x - e j, j)))⁻¹ •
          T (x - e j) (v (linkEquiv (x - e j, j))) -
        T x ((A (linkEquiv (x - e j, j)))⁻¹ • v (linkEquiv (x - e j, j)))) := by
  rw [covariantCodiff_zero_apply, covariantCodiff_zero_apply, map_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [linkEquiv_apply, map_sub]
  abel

end Algebra

section Norm

variable {X ι 𝕜 M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- The norm of the coefficient commutator is bounded by the sum of incoming operator
norms times the one-cochain values. No norm of a derivative of the cochain occurs. -/
theorem norm_covariantCodiff_zero_coefficient_sub_le (e : ι → X)
    (A : CubicalCell X ι 1 → M ≃L[𝕜] M) (T : X → M →L[𝕜] M)
    (v : CubicalCell X ι 1 → M) (x : X) :
    ‖covariantCodiff e (fun q ↦ (A q).toLinearEquiv) 0 (fun c ↦ T c.site (v c)) (vertexEquiv x) -
        T x (covariantCodiff e (fun q ↦ (A q).toLinearEquiv) 0 v (vertexEquiv x))‖ ≤
      ∑ j, ‖((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap.comp (T (x - e j)) -
          (T x).comp ((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap‖ *
        ‖v (linkEquiv (x - e j, j))‖ := by
  refine (congrArg norm (covariantCodiff_zero_coefficient e
    (fun q ↦ (A q).toLinearEquiv) (fun y ↦ (T y).toLinearMap) v x)).le.trans ?_
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  exact ContinuousLinearMap.le_opNorm
    (((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap.comp (T (x - e j)) -
      (T x).comp ((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap) _

/-- Squared base-site weights cost the square of the neighbouring-weight ratio in
the covariant coefficient commutator. The weight is positive at every site; the
quantitative hypotheses read only the incoming star. -/
theorem weighted_norm_covariantCodiff_zero_coefficient_sub_le (e : ι → X)
    (A : CubicalCell X ι 1 → M ≃L[𝕜] M) (T : X → M →L[𝕜] M)
    (v : CubicalCell X ι 1 → M) (w : X → ℝ) (x : X)
    {L a b c : ℝ}
    (hw : ∀ y, 0 < w y) (hcollar : ∀ j, w x ≤ L * w (x - e j))
    (hv : ∀ j, w (x - e j) * ‖v (linkEquiv (x - e j, j))‖ ≤ a)
    (hT : ∀ j, w (x - e j) *
      ‖((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap.comp (T (x - e j)) -
        (T x).comp ((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap‖ ≤ c * b) :
    w x ^ 2 * ‖covariantCodiff e (fun q ↦ (A q).toLinearEquiv) 0
        (fun q ↦ T q.site (v q)) (vertexEquiv x) -
        T x (covariantCodiff e (fun q ↦ (A q).toLinearEquiv) 0 v (vertexEquiv x))‖ ≤
      Fintype.card ι * (c * L ^ 2 * a * b) := by
  have h := mul_le_mul_of_nonneg_left
    (norm_covariantCodiff_zero_coefficient_sub_le e A T v x) (sq_nonneg (w x))
  refine h.trans ?_
  rw [mul_sum]
  calc _ ≤ ∑ _j : ι, c * L ^ 2 * a * b := sum_le_sum fun j _ ↦ by
        let B := ((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap.comp (T (x - e j)) -
          (T x).comp ((A (linkEquiv (x - e j, j)))⁻¹).toContinuousLinearMap
        have hcb : 0 ≤ c * b := (mul_nonneg (hw _).le (norm_nonneg B)).trans (hT j)
        have hprod := mul_le_mul (hT j) (hv j)
          (mul_nonneg (hw _).le (norm_nonneg _)) hcb
        have hweight := pow_le_pow_left₀ (hw x).le (hcollar j) 2
        have hterm := mul_le_mul_of_nonneg_right hweight
          (mul_nonneg (norm_nonneg B) (norm_nonneg (v (linkEquiv (x - e j, j)))))
        change w x ^ 2 * (‖B‖ * ‖v (linkEquiv (x - e j, j))‖) ≤ _
        calc _ ≤ (L * w (x - e j)) ^ 2 *
              (‖B‖ * ‖v (linkEquiv (x - e j, j))‖) := hterm
          _ = L ^ 2 * ((w (x - e j) * ‖B‖) *
              (w (x - e j) * ‖v (linkEquiv (x - e j, j))‖)) := by ring
          _ ≤ L ^ 2 * ((c * b) * a) := mul_le_mul_of_nonneg_left hprod (sq_nonneg L)
          _ = _ := by ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Norm

end CubicalCochain

/-- info:
'CubicalCochain.covariantCodiff_zero_coefficient' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CubicalCochain.covariantCodiff_zero_coefficient

/-- info:
'CubicalCochain.norm_covariantCodiff_zero_coefficient_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CubicalCochain.norm_covariantCodiff_zero_coefficient_sub_le

/-- info:
'CubicalCochain.weighted_norm_covariantCodiff_zero_coefficient_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CubicalCochain.weighted_norm_covariantCodiff_zero_coefficient_sub_le
