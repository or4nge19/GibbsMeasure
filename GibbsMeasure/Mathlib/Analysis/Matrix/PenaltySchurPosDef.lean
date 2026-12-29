/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur
public import GibbsMeasure.Mathlib.Analysis.Normed.QuadraticForm

/-!
# The penalty Schur complement of a real positive definite matrix

The harmonic coercivity of the penalty Schur complement
(`Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec`) takes the
coercivity constant `μ` of the fine operator as a premise. For a real positive definite fine
operator `μ` exists by finite dimension: a positive definite quadratic form on a
finite-dimensional space is coercive (`QuadraticMap.PosDef.exists_pos_mul_norm_sq_le`, at the
form `x ↦ ⟨x, A x⟩` of `Matrix.toQuadraticForm'` on `EuclideanSpace ℝ ι`), so the bound holds
with a proved `μ`:

* `Matrix.inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur`: the real form of the
  harmonic coercivity, `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `D = penaltySchur A Q b`, for
  `μ ‖x‖² ≤ ⟨x, A x⟩`, `μ > 0`, `‖Q x‖² ≤ c ‖x‖²` and `b > 0`;
* `Matrix.PosDef.exists_pos_mul_dotProduct_le`: a real positive definite `A` has
  `μ ‖x‖² ≤ ⟨x, A x⟩` for some `μ > 0`;
* `Matrix.PosDef.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur`: for such `A`,
  every `Q` with `‖Q x‖² ≤ c ‖x‖²` and every `b > 0` there is `μ > 0` with both bounds.

The `μ` found here depends on `A`; a bound uniform in a family of fine operators (the volume, the
number of steps) is a statement about the family.
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Harmonic coercivity of the coarse operator, real form**: for a real fine operator with
`μ ‖x‖² ≤ ⟨x, A x⟩` (not necessarily symmetric), `μ > 0`, a block average with
`‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and a penalty `b > 0`, `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`,
`D = penaltySchur A Q b`. -/
theorem inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Q : Matrix κ ι ℝ} {b μ c : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hc : 0 ≤ c) (hA : ∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hQ : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) (v : κ → ℝ) :
    (b⁻¹ + c * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (penaltySchur A Q b *ᵥ v) := by
  have hA' : ∀ x, μ * RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := fun x ↦ by
    simpa only [star_trivial, RCLike.re_to_real] using hA x
  have hQ' : ∀ x, RCLike.re (star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x) :=
    fun x ↦ by simpa only [star_trivial, RCLike.re_to_real] using hQ x
  have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ hc hA' hQ' v
  simpa only [star_trivial, RCLike.re_to_real] using H

/-- **A real positive definite matrix is coercive**: `μ ‖x‖² ≤ ⟨x, A x⟩` for some `μ > 0`. -/
theorem PosDef.exists_pos_mul_dotProduct_le {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ μ > 0, ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  classical
  have hQ : (A.toQuadraticForm'.comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap).PosDef :=
    fun v hv ↦ hA.toQuadraticForm' _ ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).map_ne_zero_iff.2 hv)
  obtain ⟨μ, hμ, h⟩ := QuadraticMap.PosDef.exists_pos_mul_norm_sq_le hQ
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  have hx := h (WithLp.toLp 2 x)
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp] at hx
  simpa [Matrix.toQuadraticForm', toLinearMap₂'_apply', WithLp.coe_linearEquiv] using hx

/-- **The penalty Schur complement of a real positive definite matrix**, with the coercivity
constant proved: for every block average with `‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and every penalty
`b > 0` there is `μ > 0` with `μ ‖x‖² ≤ ⟨x, A x⟩` and `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩` for every
coarse field `v`, `D = penaltySchur A Q b`. -/
theorem PosDef.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.PosDef) (Q : Matrix κ ι ℝ) {b c : ℝ} (hb : 0 < b)
    (hc : 0 ≤ c) (hQ : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    ∃ μ > 0, (∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) ∧
      ∀ v, (b⁻¹ + c * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (penaltySchur A Q b *ᵥ v) := by
  obtain ⟨μ, hμ, hA'⟩ := hA.exists_pos_mul_dotProduct_le
  exact ⟨μ, hμ, hA', inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur hb hμ hc hA' hQ⟩

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.PosDef.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur

/-- info:
'Matrix.inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur

/-- info:
'Matrix.PosDef.exists_pos_mul_dotProduct_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.exists_pos_mul_dotProduct_le
