/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# The adjoint representation reads a projection that commutators do not see

In a C⋆-algebra `A` with a trace `τ` and a `τ`-orthonormal basis `b` of the self-adjoint part, the
linear part of `u ↦ Ad u` at `1` pairs the increment with commutators: the entries of
`∑ (Ad u_t - Ad v_t)` are `τ (⁅b_j, b_i⁆ ∑ (u_t - v_t))` up to the squares `‖u_t - 1‖²`,
`‖v_t - 1‖²`. A linear map `π` with `τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)` can therefore be put on
the linear term (for `τ = re tr` on matrices, `π` the projection onto the traceless part).

* `mul_mul_star_sub_mul_mul_star_eq`: `u z u⋆ - v z v⋆` through the commutator of `z` with
  `u - v`, the quadratic terms and `z (u u⋆ - v v⋆)` (in every star ring);
* `CStarRing.norm_map_mul_sum_mul_mul_star_sub_le_of_proj`: the pairing
  `τ (y ∑ (u_t z u_t⋆ - v_t z v_t⋆))` for unitaries, with `π` on the linear term;
* `selfAdjoint.norm_sum_adjointColour_sub_le_of_proj`:
  `‖∑ (Ad u_t - Ad v_t)‖ ≤ C_b (2 ‖π ∑ (u_t - v_t)‖ + 2 ∑ (‖u_t - 1‖² + ‖v_t - 1‖²))`,
  `C_b = ∑_i ∑_j ‖τ‖ ‖b_i‖ ‖b_j‖` (the form of `selfAdjoint.norm_sum_adjointColour_sub_le` with
  `π` on the linear term).
-/

@[expose] public section

open Finset

/-- **`u z u⋆ - v z v⋆` through the commutator with `u - v`** (in every star ring):
`u z u⋆ - v z v⋆ = ((u - v) z - z (u - v)) + ((u - 1) z (u - 1)⋆ - (v - 1) z (v - 1)⋆ -
z ((u - 1) (u - 1)⋆ - (v - 1) (v - 1)⋆)) + z (u u⋆ - v v⋆)`. For unitaries the last term
vanishes, and the linear part is the commutator of `u - v` with `z`. -/
theorem mul_mul_star_sub_mul_mul_star_eq {R : Type*} [Ring R] [StarRing R] (u v z : R) :
    u * z * star u - v * z * star v =
      ((u - v) * z - z * (u - v)) +
        ((u - 1) * z * star (u - 1) - (v - 1) * z * star (v - 1) -
          z * ((u - 1) * star (u - 1) - (v - 1) * star (v - 1))) +
        z * (u * star u - v * star v) := by
  simp only [star_sub, star_one]
  noncomm_ring

namespace CStarRing

/-- **The trace pairing of a sum of conjugation differences reads a projection on the linear
term**: for a real functional `τ` with `τ (x y) = τ (y x)`, a complex-linear `π` with
`τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)`, unitaries `u_t`, `v_t` and `y`, `z ∈ A`,
`‖τ (y ∑ (u_t z u_t⋆ - v_t z v_t⋆))‖ ≤ ‖τ‖ ‖y‖ ‖z‖ (2 ‖π ∑ (u_t - v_t)‖ +
2 ∑ (‖u_t - 1‖² + ‖v_t - 1‖²))`. Proof: `mul_mul_star_sub_mul_mul_star_eq` with `u u⋆ = 1`; the
linear term pairs as `τ (y (D z - z D)) = τ (⁅z, y⁆ D) = τ (⁅z, y⁆ π D)`, `D = ∑ (u_t - v_t)`,
and the quadratic terms are bounded in norm. -/
theorem norm_map_mul_sum_mul_mul_star_sub_le_of_proj {A : Type*} [CStarAlgebra A]
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y w : A, τ (⁅x, y⁆ * proj w) = τ (⁅x, y⁆ * w)) {ι : Type*} (s : Finset ι)
    (u v : ι → unitary A) (y z : A) :
    ‖τ (y * ∑ t ∈ s, ((u t : A) * z * star (u t : A) - (v t : A) * z * star (v t : A)))‖ ≤
      ‖τ‖ * ‖y‖ * ‖z‖ * (2 * ‖proj (∑ t ∈ s, ((u t : A) - (v t : A)))‖ +
        2 * ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2)) := by
  have hterm : ∀ t ∈ s, (u t : A) * z * star (u t : A) - (v t : A) * z * star (v t : A) =
      (((u t : A) - (v t : A)) * z - z * ((u t : A) - (v t : A))) +
        (((u t : A) - 1) * z * star ((u t : A) - 1) -
          ((v t : A) - 1) * z * star ((v t : A) - 1) -
          z * (((u t : A) - 1) * star ((u t : A) - 1) -
            ((v t : A) - 1) * star ((v t : A) - 1))) := fun t _ ↦ by
    rw [mul_mul_star_sub_mul_mul_star_eq, Unitary.mul_star_self_of_mem (u t).2,
      Unitary.mul_star_self_of_mem (v t).2, sub_self, mul_zero, add_zero]
  have hlin : ∑ t ∈ s, (((u t : A) - (v t : A)) * z - z * ((u t : A) - (v t : A))) =
      (∑ t ∈ s, ((u t : A) - (v t : A))) * z - z * ∑ t ∈ s, ((u t : A) - (v t : A)) := by
    rw [sum_sub_distrib, sum_mul, mul_sum]
  have hcomm : ∀ D : A, τ (y * (D * z - z * D)) = τ (⁅z, y⁆ * proj D) := fun D ↦ by
    rw [hproj, Ring.lie_def,
      show y * (D * z - z * D) = y * D * z - y * z * D by noncomm_ring,
      show (z * y - y * z) * D = z * (y * D) - y * z * D by noncomm_ring,
      map_sub, map_sub, hτ (y * D) z]
  have hE : ∀ w : A, ‖(w - 1) * z * star (w - 1)‖ ≤ ‖w - 1‖ ^ 2 * ‖z‖ := fun w ↦ by
    calc ‖(w - 1) * z * star (w - 1)‖ ≤ ‖w - 1‖ * ‖z‖ * ‖star (w - 1)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖w - 1‖ ^ 2 * ‖z‖ := by rw [norm_star]; ring
  have hF : ∀ w : A, ‖(w - 1) * star (w - 1)‖ ≤ ‖w - 1‖ ^ 2 := fun w ↦ by
    calc ‖(w - 1) * star (w - 1)‖ ≤ ‖w - 1‖ * ‖star (w - 1)‖ := norm_mul_le _ _
      _ = ‖w - 1‖ ^ 2 := by rw [norm_star]; ring
  have hquad : ‖∑ t ∈ s, (((u t : A) - 1) * z * star ((u t : A) - 1) -
      ((v t : A) - 1) * z * star ((v t : A) - 1) -
      z * (((u t : A) - 1) * star ((u t : A) - 1) - ((v t : A) - 1) * star ((v t : A) - 1)))‖ ≤
      2 * ‖z‖ * ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
    have h3 := norm_sub_le (((u t : A) - 1) * z * star ((u t : A) - 1) -
      ((v t : A) - 1) * z * star ((v t : A) - 1))
      (z * (((u t : A) - 1) * star ((u t : A) - 1) - ((v t : A) - 1) * star ((v t : A) - 1)))
    have h4 := norm_sub_le (((u t : A) - 1) * z * star ((u t : A) - 1))
      (((v t : A) - 1) * z * star ((v t : A) - 1))
    have h5 := norm_mul_le z (((u t : A) - 1) * star ((u t : A) - 1) -
      ((v t : A) - 1) * star ((v t : A) - 1))
    have h6 := norm_sub_le (((u t : A) - 1) * star ((u t : A) - 1))
      (((v t : A) - 1) * star ((v t : A) - 1))
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add (hF (u t : A)) (hF (v t : A))))
      (norm_nonneg z)
    have h8 := hE (u t : A)
    have h9 := hE (v t : A)
    linarith
  have hA : ‖τ (⁅z, y⁆ * proj (∑ t ∈ s, ((u t : A) - (v t : A))))‖ ≤
      ‖τ‖ * (2 * ‖z‖ * ‖y‖ * ‖proj (∑ t ∈ s, ((u t : A) - (v t : A)))‖) := by
    refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _))
    rw [Ring.lie_def]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))
  have hB : ‖τ (y * ∑ t ∈ s, (((u t : A) - 1) * z * star ((u t : A) - 1) -
      ((v t : A) - 1) * z * star ((v t : A) - 1) -
      z * (((u t : A) - 1) * star ((u t : A) - 1) - ((v t : A) - 1) * star ((v t : A) - 1))))‖ ≤
      ‖τ‖ * (‖y‖ * (2 * ‖z‖ * ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2))) :=
    (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hquad (norm_nonneg _))) (norm_nonneg _))
  rw [sum_congr rfl hterm, sum_add_distrib, hlin, mul_add, map_add, hcomm]
  refine (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  ring

end CStarRing

namespace selfAdjoint

/-- **The adjoint representation preserves linear cancellation through a projection that
commutators do not see**: for a trace `τ` with `τ (b a b a') = δ_{a a'}`, a complex-linear `π`
with `τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)` and unitaries `u_t`, `v_t`,
`‖∑ (Ad u_t - Ad v_t)‖ ≤ C_b (2 ‖π ∑ (u_t - v_t)‖ + 2 ∑ (‖u_t - 1‖² + ‖v_t - 1‖²))`,
`C_b = ∑_i ∑_j ‖τ‖ ‖b_i‖ ‖b_j‖`. Proof: the operator norm by the entries
(`ContinuousLinearMap.norm_le_sum_norm_single`), the entries as the pairings
`τ (b_i ∑ (u_t b_j u_t⋆ - v_t b_j v_t⋆))` (`repr_eq_trace_mul`), and
`CStarRing.norm_map_mul_sum_mul_mul_star_sub_le_of_proj`. -/
theorem norm_sum_adjointColour_sub_le_of_proj {A : Type*} [CStarAlgebra A] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y w : A, τ (⁅x, y⁆ * proj w) = τ (⁅x, y⁆ * w)) {ι : Type*} (s : Finset ι)
    (u v : ι → unitary A) :
    ‖∑ t ∈ s, ((adjointColour b τ hτ hb (u t) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - adjointColour b τ hτ hb (v t))‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * ‖proj (∑ t ∈ s, ((u t : A) - (v t : A)))‖ +
          2 * ∑ t ∈ s, (‖(u t : A) - 1‖ ^ 2 + ‖(v t : A) - 1‖ ^ 2)) := by
  let T := ∑ t ∈ s, ((adjointColour b τ hτ hb (u t) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - adjointColour b τ hτ hb (v t))
  refine (ContinuousLinearMap.norm_le_sum_norm_single T).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  have he : T (EuclideanSpace.single j 1) i =
      (b.repr (∑ t ∈ s, (unitaryConjLinear (u t) (b j) -
        unitaryConjLinear (v t) (b j))) i : ℂ) := by
    simp only [T, _root_.sum_apply, _root_.sub_apply,
      WithLp.ofLp_sum, PiLp.sub_apply, adjointColour_apply_single, LinearMap.toMatrix_apply,
      map_sum, map_sub, Finsupp.coe_finsetSum, Finsupp.coe_sub, Finset.sum_apply,
      Pi.sub_apply, Complex.ofReal_sum, Complex.ofReal_sub]
  rw [he, Complex.norm_real, repr_eq_trace_mul b hb]
  simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_sub, coe_unitaryConjLinear_apply]
  exact CStarRing.norm_map_mul_sum_mul_mul_star_sub_le_of_proj hτ proj hproj s u v _ _

end selfAdjoint

/-- info:
'mul_mul_star_sub_mul_mul_star_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_mul_star_sub_mul_mul_star_eq

/-- info:
'CStarRing.norm_map_mul_sum_mul_mul_star_sub_le_of_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CStarRing.norm_map_mul_sum_mul_mul_star_sub_le_of_proj

/-- info:
'selfAdjoint.norm_sum_adjointColour_sub_le_of_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.norm_sum_adjointColour_sub_le_of_proj
