/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# Products of unitaries perturbed by arbitrary elements

In a C⋆-ring multiplication by a unitary is an isometry. Hence an ordered product of unitaries
whose factors are perturbed by ARBITRARY elements (not unitaries, e.g. `exp a · u` with `a` not
skew-adjoint) moves by at most `(1 + δ)ⁿ - 1` when each factor moves by at most `δ`:

* `CStarRing.norm_mul_sub_coe_unitary_mul_le`:
  `‖x y - u v‖ ≤ ‖x - u‖ ‖y - v‖ + ‖x - u‖ + ‖y - v‖` for unitaries `u`, `v`;
* `CStarRing.norm_mul_sub_coe_unitary_mul_le_pow`: the same in the form
  `(1 + δ)^m - 1`, `(1 + δ)^k - 1` ⟹ `(1 + δ)^(m + k) - 1`, to chain along a product;
* `CStarRing.norm_list_ofFn_prod_sub_coe_unitary_prod_le`: `‖x₀ ⋯ xₙ₋₁ - u₀ ⋯ uₙ₋₁‖ ≤
  (1 + δ)ⁿ - 1` if `‖xᵢ - uᵢ‖ ≤ δ`;
* `Unitary.norm_exp_mul_coe_sub_le`, `Unitary.norm_coe_mul_exp_sub_le`: `exp a · u` and
  `u · exp a` are within `e^{‖a‖} - 1` of `u` in a C⋆-algebra;
* `CStarRing.norm_coe_unitary_mul_mul_inv_sub_le`: `‖a b c⁻¹ - b‖ ≤ ‖a - 1‖ + ‖c - 1‖` for
  unitaries `a`, `b`, `c`: a unitary multiplied on both sides by unitaries near `1`.

Compare `CStarRing.norm_coe_unitary_list_ofFn_prod_sub_le` (`UnitaryTelescoping`), where the
perturbed factors are themselves unitaries and the bound is the sum of the distances.
-/

@[expose] public section

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- **A product of two unitaries perturbed by arbitrary elements**:
`‖x y - u v‖ ≤ ‖x - u‖ ‖y - v‖ + ‖x - u‖ + ‖y - v‖`. -/
theorem norm_mul_sub_coe_unitary_mul_le (x y : E) (u v : unitary E) :
    ‖x * y - ((u * v : unitary E) : E)‖ ≤ ‖x - u‖ * ‖y - v‖ + ‖x - u‖ + ‖y - v‖ := by
  have h : x * y - ((u * v : unitary E) : E) =
      (x - u) * (y - v) + (x - u) * v + (u : E) * (y - v) := by
    rw [show ((u * v : unitary E) : E) = (u : E) * v from rfl]
    noncomm_ring
  rw [h]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul_coe_unitary, norm_coe_unitary_mul]
  exact add_le_add (add_le_add (norm_mul_le _ _) le_rfl) le_rfl

/-- **The perturbation bound of a product of unitaries, in chainable form**: if `x` is within
`(1 + δ)^m - 1` of the unitary `u` and `y` within `(1 + δ)^k - 1` of the unitary `v`
(`0 ≤ δ`), then `x y` is within `(1 + δ)^(m + k) - 1` of `u v`. -/
theorem norm_mul_sub_coe_unitary_mul_le_pow {x y : E} {u v : unitary E} {δ : ℝ} {m k : ℕ}
    (hδ : 0 ≤ δ) (hx : ‖x - u‖ ≤ (1 + δ) ^ m - 1) (hy : ‖y - v‖ ≤ (1 + δ) ^ k - 1) :
    ‖x * y - ((u * v : unitary E) : E)‖ ≤ (1 + δ) ^ (m + k) - 1 := by
  have hm : 0 ≤ (1 + δ) ^ m - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have hxy : ‖x - u‖ * ‖y - v‖ ≤ ((1 + δ) ^ m - 1) * ((1 + δ) ^ k - 1) :=
    mul_le_mul hx hy (norm_nonneg _) hm
  have hpow : ((1 + δ) ^ m - 1) * ((1 + δ) ^ k - 1) + ((1 + δ) ^ m - 1) + ((1 + δ) ^ k - 1) =
      (1 + δ) ^ (m + k) - 1 := by
    rw [pow_add]
    ring
  have h := norm_mul_sub_coe_unitary_mul_le x y u v
  linarith

/-- **An ordered product of unitaries perturbed factor by factor by arbitrary elements**: if
`‖xᵢ - uᵢ‖ ≤ δ` for the `n` factors, `‖x₀ ⋯ xₙ₋₁ - u₀ ⋯ uₙ₋₁‖ ≤ (1 + δ)ⁿ - 1`. -/
theorem norm_list_ofFn_prod_sub_coe_unitary_prod_le {δ : ℝ} :
    ∀ {n : ℕ} (x : Fin n → E) (u : Fin n → unitary E), (∀ i, ‖x i - u i‖ ≤ δ) →
      ‖(List.ofFn x).prod - (((List.ofFn u).prod : unitary E) : E)‖ ≤ (1 + δ) ^ n - 1
  | 0, x, u, _ => by simp
  | n + 1, x, u, h => by
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0)
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have h0 : ‖x 0 - u 0‖ ≤ (1 + δ) ^ 1 - 1 := by
      rw [pow_one, add_sub_cancel_left]
      exact h 0
    have key := norm_mul_sub_coe_unitary_mul_le_pow hδ h0
      (norm_list_ofFn_prod_sub_coe_unitary_prod_le _ _ fun i ↦ h i.succ)
    rwa [add_comm 1 n] at key

/-- **A unitary multiplied by unitaries near `1` on both sides**: for unitaries `a`, `b`, `c`,
`‖a b c⁻¹ - b‖ ≤ ‖a - 1‖ + ‖c - 1‖`. -/
theorem norm_coe_unitary_mul_mul_inv_sub_le (a b c : unitary E) :
    ‖((a * b * c⁻¹ : unitary E) : E) - b‖ ≤ ‖(a : E) - 1‖ + ‖(c : E) - 1‖ := by
  have e : ((a * b * c⁻¹ : unitary E) : E) - b =
      ((a : E) - 1) * ((b * c⁻¹ : unitary E) : E) + (b : E) * (((c⁻¹ : unitary E) : E) - 1) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul_coe_unitary, norm_coe_unitary_mul, norm_coe_unitary_inv_sub_one]

end CStarRing

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- **A unitary twisted on the left by an exponential**: `‖exp a · u - u‖ ≤ e^{‖a‖} - 1`. -/
theorem norm_exp_mul_coe_sub_le (a : A) (u : unitary A) :
    ‖NormedSpace.exp a * u - u‖ ≤ Real.exp ‖a‖ - 1 := by
  have h : NormedSpace.exp a * (u : A) - u = (NormedSpace.exp a - 1) * u := by
    rw [sub_mul, one_mul]
  rw [h, CStarRing.norm_mul_coe_unitary]
  exact NormedSpace.norm_exp_sub_one_le a

/-- **A unitary twisted on the right by an exponential**: `‖u · exp a - u‖ ≤ e^{‖a‖} - 1`. -/
theorem norm_coe_mul_exp_sub_le (u : unitary A) (a : A) :
    ‖(u : A) * NormedSpace.exp a - u‖ ≤ Real.exp ‖a‖ - 1 := by
  have h : (u : A) * NormedSpace.exp a - u = u * (NormedSpace.exp a - 1) := by
    rw [mul_sub, mul_one]
  rw [h, CStarRing.norm_coe_unitary_mul]
  exact NormedSpace.norm_exp_sub_one_le a

end Unitary

/-- info:
'CStarRing.norm_coe_unitary_mul_mul_inv_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CStarRing.norm_coe_unitary_mul_mul_inv_sub_le
