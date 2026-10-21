/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Combes–Thomas estimate

Let `ι` be a finite pseudometric space and `A : Matrix ι ι 𝕜` (`𝕜 = ℝ` or `ℂ`) a matrix whose
Hermitian part is at least `γ`, `(A + Aᴴ - 2γ).PosSemidef`, that is `γ ‖v‖² ≤ Re ⟨v, A v⟩` for every
`v` (`Matrix.mul_re_dotProduct_le_re_dotProduct_mulVec`); `A` need not be Hermitian. Suppose its
weighted Schur norm for the exponential weight `exp (δ d(x, y))` is at most `K`
(`Matrix.weightedSchurNorm`, `Matrix.expWeight`). For `0 ≤ ε < δ` and `t : 𝕜` with
`ε K / (δ - ε) < γ + Re t`, the matrix `A + t` is invertible and

`‖(A + t)⁻¹ x y‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ · exp (-ε d(x, y))`

(`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`). The constants do not depend on
the number of indices. Method: conjugation by the diagonal `exp (ε d(·, y))` changes `A` by a
matrix `D` with `‖D x z‖ ≤ ε / (δ - ε) · exp (δ d(x, z)) ‖A x z‖`; by the Schur test for the
quadratic form (`Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le`) the conjugate keeps the
lower bound `γ - ε K / (δ - ε)` (`Matrix.mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec`), and
a right inverse of a matrix with `c ‖v‖² ≤ Re ⟨v, B v⟩` has entries at most `c⁻¹`
(`Matrix.norm_apply_le_inv_of_mul_eq_one`).

## Main results

* `Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`: the estimate above, and
  `Matrix.norm_inv_apply_le_of_weightedSchurNorm_le` (`t = 0`);
  `Matrix.weightedSchurNorm_inv_add_smul_one_le_of_weightedSchurNorm_le`: the same in a weighted
  Schur norm of the inverse, given summable tails `∑_y exp (-(ε - b) d(x, y)) ≤ κ`.
* `Matrix.norm_inv_add_smul_one_apply_le_of_norm_apply_le`: the form with entrywise decay
  `‖A x y‖ ≤ c exp (-δ d(x, y))`, tails `∑_y exp (-(δ / 4) d(x, y)) ≤ κ`, the constant
  `2 (γ + t)⁻¹` and any rate `ε ≤ δ / 2` with `4 ε c κ / δ ≤ γ / 2`.
* Restriction: `Matrix.norm_inv_submatrix_add_smul_one_apply_le`, the same bound for
  `(A.submatrix e e + t)⁻¹`, `e` injective, with the same constants.
* Domain difference: `Matrix.norm_inv_submatrix_apply_sub_inv_apply_le`. For `s : Finset ι` and
  `x, x' ∈ s`, the inverses on `s` and on `ι` differ by at most
  `C² K κ exp (-(ε / 4) (d(x, x') + d(x, sᶜ) + d(x', sᶜ)))`, from the geometric resolvent identity
  `Matrix.inv_submatrix_apply_eq`.
* Perturbation localized near a set: `Matrix.norm_inv_add_add_smul_one_apply_sub_le`. If the
  weighted row norm of `B` for the weight `exp (ε (d(z, w) + D z + D w))` is at most `K_B`, with
  `D ≥ 0` `1`-Lipschitz (e.g. the distance to a set), then the inverses of `A + B + t` and `A + t`
  differ by at most `C C' K_B κ exp (-(ε / 4) (d(x, x') + D x + D x'))`; the same holds for the
  restrictions to `e : ι' → ι` injective, with the same constants
  (`Matrix.norm_inv_submatrix_add_add_smul_one_apply_sub_le`).
* `Matrix.sum_exp_mul_mul_exp_le`: the summation of three-factor chains behind the last two.

Here `C = (γ + Re t - ε K / (δ - ε))⁻¹`, and `κ` bounds `∑_z exp (-(ε / 2) d(x, z))` uniformly in
`x`. A finite-range matrix, `A x y = 0` for `d(x, y) > r`, has weighted row and column norms at
most `exp (δ r)` times the unweighted ones (`Matrix.weightedRowNorm_expWeight_le_of_apply_eq_zero`,
`Matrix.weightedColNorm_expWeight_le_of_apply_eq_zero`), so the hypothesis holds with a constant
independent of the number of indices.

## Provenance

Ported from balaban-lean `Balaban/Green/CombesThomas.lean` at `7721834`, together with
`Coercive.lean`, `Restriction.lean`, `GeometricResolvent.lean`, `Summation.lean`,
`DomainDifference.lean` and `Perturbation.lean` of the same directory (Scott Armstrong, Apache 2.0;
the route follows Armstrong–Loher, `scottnarmstrong/Frohlich-Spencer` `b47bc3d`). Changes in the
port: scalars in any `RCLike` field instead of `ℂ`; the lower bound is the `PosSemidef` statement
of Mathlib; the decay hypothesis is a weighted Schur norm (`Matrix.weightedSchurNorm`) and the
conjugation error is bounded by `ε / (δ - ε)` times it, so that the entrywise form with ball sums
is a corollary; any shift `t : 𝕜`; conjugation by Mathlib's `Matrix.diagonal`; the resolvent
identity is proved from `B⁻¹ * B = 1` on block entries; the domain-difference and perturbation
bounds carry the factor `exp (-(ε / 4) d(x, x'))` in addition to the distances to the boundary, and
are reduced to one summation lemma.

## References

* J. M. Combes, L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger
  operators*, Comm. Math. Phys. 34 (1973) 251–270.
* M. Aizenman, S. Warzel, *Random Operators*, AMS (2015), §10.2.
-/

@[expose] public section

open Finset RCLike
open scoped ComplexOrder NNReal

/-! ### Two elementary bounds on the exponential -/

namespace Real

/-- `|exp s - 1| ≤ exp |s| - 1`. -/
theorem abs_exp_sub_one_le_exp_abs_sub_one (s : ℝ) : |exp s - 1| ≤ exp |s| - 1 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp s])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [exp_le_one_iff.2 h])]
    linarith [add_one_le_exp s, add_one_le_exp (-s)]

/-- For `0 ≤ ε < δ`: `exp (ε t) - 1 ≤ ε / (δ - ε) · exp (δ t)`. -/
theorem exp_mul_sub_one_le_div_mul_exp {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε < δ) (t : ℝ) :
    exp (ε * t) - 1 ≤ ε / (δ - ε) * exp (δ * t) := by
  have hd : 0 < δ - ε := by linarith
  have h1 : exp (ε * t) - 1 ≤ ε * t * exp (ε * t) := by
    have h2 : exp (-(ε * t)) * exp (ε * t) = 1 := by rw [← exp_add]; simp
    nlinarith [add_one_le_exp (-(ε * t)), exp_pos (ε * t)]
  have h3 : t ≤ exp ((δ - ε) * t) / (δ - ε) := by
    rw [le_div_iff₀ hd]
    nlinarith [add_one_le_exp ((δ - ε) * t)]
  calc exp (ε * t) - 1 ≤ ε * t * exp (ε * t) := h1
    _ ≤ ε * (exp ((δ - ε) * t) / (δ - ε)) * exp (ε * t) := by gcongr
    _ = ε / (δ - ε) * exp (δ * t) := by
        rw [show δ * t = (δ - ε) * t + ε * t by ring, exp_add]
        field_simp

end Real

namespace Matrix

variable {ι ι' 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-! ### Matrices with a positive Hermitian part -/

omit [DecidableEq ι] in
/-- `⟨v, v⟩ = ∑ ‖v i‖ ^ 2`. -/
theorem star_dotProduct_self_eq (v : ι → 𝕜) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [dotProduct, RCLike.star_def, RCLike.conj_mul]

omit [DecidableEq ι] in
theorem re_star_dotProduct_self (v : ι → 𝕜) : re (star v ⬝ᵥ v) = ∑ i, ‖v i‖ ^ 2 := by
  rw [star_dotProduct_self_eq, ofReal_re]

/-- A matrix whose Hermitian part is at least `γ` has `γ ‖v‖² ≤ Re ⟨v, A v⟩`. -/
theorem mul_re_dotProduct_le_re_dotProduct_mulVec {A : Matrix ι ι 𝕜} {γ : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (v : ι → 𝕜) :
    γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)) := by
  have h := hA.re_dotProduct_nonneg v
  have hstar : star v ⬝ᵥ (Aᴴ *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hstar, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, map_sub, map_add, RCLike.star_def, conj_re, re_ofReal_mul] at h
  linarith

/-- Adding `t` shifts the quadratic form by `Re t ‖v‖²`. -/
theorem re_dotProduct_add_smul_one_mulVec (A : Matrix ι ι 𝕜) (t : 𝕜) (v : ι → 𝕜) :
    re (star v ⬝ᵥ ((A + t • 1) *ᵥ v)) = re (star v ⬝ᵥ (A *ᵥ v)) + re t * re (star v ⬝ᵥ v) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, map_add,
    star_dotProduct_self_eq, re_mul_ofReal, ofReal_re]

/-- A matrix with `γ ‖v‖² ≤ Re ⟨v, A v⟩`, `γ > 0`, is invertible. -/
theorem isUnit_of_mul_re_dotProduct_le {A : Matrix ι ι 𝕜} {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h := hA (v - w)
  rw [mulVec_sub, hvw, sub_self, dotProduct_zero, map_zero, re_star_dotProduct_self] at h
  have h0 : 0 ≤ ∑ i, ‖(v - w) i‖ ^ 2 := sum_nonneg fun i _ ↦ by positivity
  have hS : ∑ i, ‖(v - w) i‖ ^ 2 = 0 := by nlinarith
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 hS i (mem_univ i)
  simpa [sub_eq_zero] using this

/-- **Entries of a right inverse.** If `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0` and `A * B = 1`, then
`‖B x y‖ ≤ c⁻¹`. -/
theorem norm_apply_le_inv_of_mul_eq_one {A B : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (hAB : A * B = 1) (x y : ι) :
    ‖B x y‖ ≤ c⁻¹ := by
  set u : ι → 𝕜 := fun i ↦ B i y with hu
  have hAu : A *ᵥ u = Pi.single y 1 := by
    funext i
    have := congrFun (congrFun hAB i) y
    rw [mul_apply, one_apply] at this
    simp only [mulVec, dotProduct, hu, Pi.single_apply]
    exact this
  have h := hA u
  rw [hAu, re_star_dotProduct_self, dotProduct_single, mul_one, Pi.star_apply, RCLike.star_def,
    conj_re] at h
  set S := ∑ i, ‖u i‖ ^ 2
  have hx : ‖u x‖ ^ 2 ≤ S :=
    single_le_sum (f := fun i ↦ ‖u i‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ x)
  have hy : ‖u y‖ ^ 2 ≤ S :=
    single_le_sum (f := fun i ↦ ‖u i‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ y)
  have hre : re (u y) ≤ ‖u y‖ := re_le_norm _
  have hy1 : c * ‖u y‖ ≤ 1 := by
    rcases (norm_nonneg (u y)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · nlinarith
  have hS : S ≤ c⁻¹ ^ 2 := by
    have hcy : ‖u y‖ ≤ c⁻¹ := calc
      ‖u y‖ = c⁻¹ * (c * ‖u y‖) := by field_simp
      _ ≤ c⁻¹ * 1 := by gcongr
      _ = c⁻¹ := mul_one _
    have : c * S ≤ c⁻¹ := by linarith
    calc S = c⁻¹ * (c * S) := by field_simp
      _ ≤ c⁻¹ * c⁻¹ := by gcongr
      _ = c⁻¹ ^ 2 := (sq _).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.2 hc).le two_ne_zero).1 (hx.trans hS)

/-- **Entries of the inverse.** If `c ‖v‖² ≤ Re ⟨v, A v⟩` with `c > 0`, then `‖A⁻¹ x y‖ ≤ c⁻¹`. -/
theorem norm_inv_apply_le_inv {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (x y : ι) : ‖A⁻¹ x y‖ ≤ c⁻¹ :=
  norm_apply_le_inv_of_mul_eq_one hc hA
    (mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 (isUnit_of_mul_re_dotProduct_le hc hA))) x y

/-- A matrix whose Hermitian part is at least `γ` is invertible after adding `t` with
`0 < γ + Re t`. -/
theorem isUnit_add_smul_one_of_posSemidef {A : Matrix ι ι 𝕜} {γ : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) {t : 𝕜} (ht : 0 < γ + re t) :
    IsUnit (A + t • 1) :=
  isUnit_of_mul_re_dotProduct_le ht fun v ↦ by
    rw [re_dotProduct_add_smul_one_mulVec, add_mul]
    linarith [mul_re_dotProduct_le_re_dotProduct_mulVec hA v]

omit [Fintype ι] in
/-- The lower bound of the Hermitian part passes to submatrices along injective maps. -/
theorem posSemidef_submatrix_add_conjTranspose_sub [DecidableEq ι'] {A : Matrix ι ι 𝕜} {c : 𝕜}
    (hA : (A + Aᴴ - c • 1).PosSemidef) {e : ι' → ι} (he : Function.Injective e) :
    (A.submatrix e e + (A.submatrix e e)ᴴ - c • 1).PosSemidef := by
  have heq : (A + Aᴴ - c • 1).submatrix e e = A.submatrix e e + (A.submatrix e e)ᴴ - c • 1 := by
    ext a b
    simp only [submatrix_apply, sub_apply, add_apply, conjTranspose_apply, smul_apply, one_apply,
      he.eq_iff]
  rw [← heq]
  exact hA.submatrix e

/-! ### Conjugation by a Lipschitz exponential -/

variable [PseudoMetricSpace ι]

/-- **Conjugation by a Lipschitz exponential keeps the lower bound up to `ε K / (δ - ε)`.** If
`γ ‖v‖² ≤ Re ⟨v, A v⟩`, the weighted Schur norm of `A` for the weight `exp (δ d)` is at most `K`,
and `|a x - a y| ≤ ε d(x, y)` with `0 ≤ ε < δ`, then `exp a · A · exp (-a)` satisfies the lower
bound with `γ - ε K / (δ - ε)`. -/
theorem mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec {A : Matrix ι ι 𝕜} {γ δ ε : ℝ}
    {K : ℝ≥0} (hA : ∀ v, γ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {a : ι → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ ε * dist x y) (v : ι → 𝕜) :
    (γ - ε * K / (δ - ε)) * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
        diagonal (fun x ↦ (Real.exp (-a x) : 𝕜))) *ᵥ v)) := by
  set D : Matrix ι ι 𝕜 := diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
    diagonal (fun x ↦ (Real.exp (-a x) : 𝕜)) - A with hD
  have hDapp : ∀ x y, D x y = ((Real.exp (a x - a y) - 1 : ℝ) : 𝕜) * A x y := by
    intro x y
    rw [hD, sub_apply, mul_diagonal, diagonal_mul, sub_eq_add_neg (a x), Real.exp_add]
    push_cast
    ring
  have hDle : ∀ x y, ‖D x y‖ ≤ ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) := by
    intro x y
    rw [hDapp, norm_mul, norm_ofReal, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |Real.exp (a x - a y) - 1| ≤ Real.exp |a x - a y| - 1 :=
          Real.abs_exp_sub_one_le_exp_abs_sub_one _
      _ ≤ Real.exp (ε * dist x y) - 1 := by gcongr; exact ha x y
      _ ≤ ε / (δ - ε) * Real.exp (δ * dist x y) :=
          Real.exp_mul_sub_one_le_div_mul_exp hε hεδ _
  have hrowK : ∀ x : ι, ∑ y, Real.exp (δ * dist x y) * ‖A x y‖ ≤ K := fun x ↦ by
    have h := (sum_le_weightedRowNorm (w := expWeight δ dist) (A := A) x).trans
      (weightedRowNorm_le_weightedSchurNorm.trans hK)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa using h
  have hcolK : ∀ y, ∑ x, Real.exp (δ * dist x y) * ‖A x y‖ ≤ K := fun y ↦ by
    have h := (sum_le_weightedColNorm (w := expWeight δ dist) (A := A) y).trans
      (weightedColNorm_le_weightedSchurNorm.trans hK)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa using h
  have hq : 0 ≤ ε / (δ - ε) := div_nonneg hε (by linarith)
  have hrow : ∀ x, ∑ y, ‖D x y‖ ≤ ε * K / (δ - ε) := fun x ↦ calc
    ∑ y, ‖D x y‖ ≤ ∑ y, ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) :=
        sum_le_sum fun y _ ↦ hDle x y
    _ = ε / (δ - ε) * ∑ y, Real.exp (δ * dist x y) * ‖A x y‖ := (mul_sum _ _ _).symm
    _ ≤ ε / (δ - ε) * K := mul_le_mul_of_nonneg_left (hrowK x) hq
    _ = ε * K / (δ - ε) := by ring
  have hcol : ∀ y, ∑ x, ‖D x y‖ ≤ ε * K / (δ - ε) := fun y ↦ calc
    ∑ x, ‖D x y‖ ≤ ∑ x, ε / (δ - ε) * (Real.exp (δ * dist x y) * ‖A x y‖) :=
        sum_le_sum fun x _ ↦ hDle x y
    _ = ε / (δ - ε) * ∑ x, Real.exp (δ * dist x y) * ‖A x y‖ := (mul_sum _ _ _).symm
    _ ≤ ε / (δ - ε) * K := mul_le_mul_of_nonneg_left (hcolK y) hq
    _ = ε * K / (δ - ε) := by ring
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  have hS := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hR0 hrow hcol v
  rw [Real.sqrt_mul_self hR0] at hS
  have hsplit : diagonal (fun x ↦ (Real.exp (a x) : 𝕜)) * A *
      diagonal (fun x ↦ (Real.exp (-a x) : 𝕜)) = A + D := by
    rw [hD, add_sub_cancel]
  rw [hsplit, add_mulVec, dotProduct_add, map_add, re_star_dotProduct_self]
  have h1 := hA v
  rw [re_star_dotProduct_self] at h1
  have h2 := neg_le_of_abs_le ((abs_re_le_norm (star v ⬝ᵥ (D *ᵥ v))).trans hS)
  rw [sub_mul]
  linarith

/-- **The Combes–Thomas estimate.** If the Hermitian part of `A` is at least `γ`, the weighted
Schur norm of `A` for the weight `exp (δ d)` is at most `K`, `0 ≤ ε < δ` and
`ε K / (δ - ε) < γ + Re t`, then
`‖(A + t)⁻¹ x y‖ ≤ (γ + Re t - ε K / (δ - ε))⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜} {γ δ ε : ℝ}
    {K : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (x y : ι) :
    ‖(A + t • 1)⁻¹ x y‖ ≤ (γ + re t - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hA' := mul_re_dotProduct_le_re_dotProduct_mulVec hA
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  set a : ι → ℝ := fun z ↦ ε * dist z y with ha_def
  have ha : ∀ z z', |a z - a z'| ≤ ε * dist z z' := fun z z' ↦ by
    simp only [ha_def, ← mul_sub, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le z z' y) hε
  set W := diagonal (fun z ↦ (Real.exp (a z) : 𝕜))
  set W' := diagonal (fun z ↦ (Real.exp (-a z) : 𝕜))
  have hWW' : W * W' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hW'W : W' * W = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  set B := A + t • (1 : Matrix ι ι 𝕜)
  have hB : IsUnit B := isUnit_add_smul_one_of_posSemidef hA (by linarith)
  have hBG : B * B⁻¹ = 1 := mul_nonsing_inv B ((isUnit_iff_isUnit_det B).1 hB)
  set c := γ + re t - ε * K / (δ - ε)
  have hc : 0 < c := by simp only [c]; linarith
  have hconj : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ ((W * B * W') *ᵥ v)) := fun v ↦ by
    have hsplit : W * B * W' = W * A * W' + t • 1 := by
      simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hWW']
    rw [hsplit, re_dotProduct_add_smul_one_mulVec]
    have h := mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec hA' hK hε hεδ ha v
    simp only [c]
    linarith [show (γ + re t - ε * K / (δ - ε)) * re (star v ⬝ᵥ v) =
      (γ - ε * K / (δ - ε)) * re (star v ⬝ᵥ v) + re t * re (star v ⬝ᵥ v) by ring]
  have hprod : (W * B * W') * (W * B⁻¹ * W') = 1 := by
    rw [show W * B * W' * (W * B⁻¹ * W') = W * B * (W' * W) * B⁻¹ * W' by
      simp only [Matrix.mul_assoc], hW'W, Matrix.mul_one, Matrix.mul_assoc W B, hBG,
      Matrix.mul_one, hWW']
  have hent := norm_apply_le_inv_of_mul_eq_one hc hconj hprod x y
  rw [mul_diagonal, diagonal_mul] at hent
  simp only [ha_def, dist_self, mul_zero, neg_zero, Real.exp_zero, ofReal_one, mul_one,
    norm_mul, norm_ofReal, abs_of_pos (Real.exp_pos _)] at hent
  calc ‖B⁻¹ x y‖ = Real.exp (-(ε * dist x y)) * (Real.exp (ε * dist x y) * ‖B⁻¹ x y‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(ε * dist x y)) * c⁻¹ := mul_le_mul_of_nonneg_left hent (Real.exp_pos _).le
    _ = c⁻¹ * Real.exp (-(ε * dist x y)) := mul_comm _ _

/-- **The Combes–Thomas estimate** for `A⁻¹`: if the Hermitian part of `A` is at least `γ`, the
weighted Schur norm of `A` for `exp (δ d)` is at most `K`, `0 ≤ ε < δ` and `ε K / (δ - ε) < γ`, then
`‖A⁻¹ x y‖ ≤ (γ - ε K / (δ - ε))⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_apply_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜} {γ δ ε : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ)
    (hγ : ε * K / (δ - ε) < γ) (x y : ι) :
    ‖A⁻¹ x y‖ ≤ (γ - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist x y)) := by
  simpa using norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ (t := 0)
    (by simpa using hγ) x y

/-- **The Combes–Thomas estimate in a weighted Schur norm.** Under the hypotheses of
`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le`, if
`∑_y exp (-(ε - b) d(x, y)) ≤ κ` for every `x`, the weighted Schur norm of `(A + t)⁻¹` for the
weight `exp (b d)` is at most `(γ + Re t - ε K / (δ - ε))⁻¹ κ`. -/
theorem weightedSchurNorm_inv_add_smul_one_le_of_weightedSchurNorm_le {A : Matrix ι ι 𝕜}
    {γ δ ε b : ℝ} {K κ : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (hκ : ∀ x : ι, ∑ y, Real.exp (-((ε - b) * dist x y)) ≤ κ) :
    weightedSchurNorm (expWeight b dist) (A + t • 1)⁻¹ ≤
      Real.toNNReal (γ + re t - ε * K / (δ - ε))⁻¹ * κ := by
  have hc : 0 ≤ (γ + re t - ε * K / (δ - ε))⁻¹ := inv_nonneg.2 (by linarith)
  have hent : ∀ x y, ‖(A + t • 1)⁻¹ x y‖ ≤
      (Real.toNNReal (γ + re t - ε * K / (δ - ε))⁻¹ : ℝ) * Real.exp (-(ε * dist x y)) :=
    fun x y ↦ by
      rw [Real.coe_toNNReal _ hc]
      exact norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ ht x y
  refine weightedSchurNorm_le_iff.2 ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hent hκ,
    weightedColNorm_expWeight_le_of_norm_apply_le hent fun y ↦ ?_⟩
  simpa only [dist_comm] using hκ y

/-- **The Combes–Thomas estimate from entrywise decay.** If the Hermitian part of `A` is at least
`γ > 0`, `‖A x y‖ ≤ c exp (-δ d(x, y))`, `∑_y exp (-(δ / 4) d(x, y)) ≤ κ` for every `x`, and
`0 ≤ ε ≤ δ / 2` with `4 ε c κ / δ ≤ γ / 2`, then for `t ≥ 0`
`‖(A + t)⁻¹ x y‖ ≤ 2 (γ + t)⁻¹ exp (-ε d(x, y))`. -/
theorem norm_inv_add_smul_one_apply_le_of_norm_apply_le {A : Matrix ι ι 𝕜} {γ c δ κ ε t : ℝ}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (hγ : 0 < γ) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hAc : ∀ x y, ‖A x y‖ ≤ c * Real.exp (-(δ * dist x y)))
    (hκ : ∀ x : ι, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ) (hε : 0 ≤ ε) (hεδ : ε ≤ δ / 2)
    (hεγ : 4 * ε * c * κ / δ ≤ γ / 2) (ht : 0 ≤ t) (x y : ι) :
    ‖(A + (t : 𝕜) • 1)⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-(ε * dist x y)) := by
  have hκ0 : 0 ≤ κ := (sum_nonneg fun y _ ↦ (Real.exp_pos _).le).trans (hκ x)
  have hrate : δ - 3 * δ / 4 = δ / 4 := by ring
  have hAc' : ∀ x y, ‖A x y‖ ≤ (c.toNNReal : ℝ) * Real.exp (-(δ * dist x y)) := fun x y ↦ by
    rw [Real.coe_toNNReal _ hc]
    exact hAc x y
  have hκ' : ∀ x : ι, ∑ y, Real.exp (-((δ - 3 * δ / 4) * dist x y)) ≤ (κ.toNNReal : ℝ) := fun x ↦ by
    rw [Real.coe_toNNReal _ hκ0, hrate]
    exact hκ x
  have hK : weightedSchurNorm (expWeight (3 * δ / 4) dist) A ≤ c.toNNReal * κ.toNNReal :=
    weightedSchurNorm_le_iff.2 ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hAc' hκ',
      weightedColNorm_expWeight_le_of_norm_apply_le hAc' fun y ↦ by
        simpa only [dist_comm] using hκ' y⟩
  have hKc : ((c.toNNReal * κ.toNNReal : ℝ≥0) : ℝ) = c * κ := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hc, Real.coe_toNNReal _ hκ0]
  have hδε : δ / 4 ≤ 3 * δ / 4 - ε := by linarith
  have herr : ε * ((c.toNNReal * κ.toNNReal : ℝ≥0) : ℝ) / (3 * δ / 4 - ε) ≤ γ / 2 := by
    rw [hKc]
    calc ε * (c * κ) / (3 * δ / 4 - ε) ≤ ε * (c * κ) / (δ / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hδε
      _ = 4 * ε * c * κ / δ := by field_simp
      _ ≤ γ / 2 := hεγ
  have h := norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le (t := (t : 𝕜)) hA hK hε
    (by linarith) (by rw [ofReal_re]; linarith) x y
  rw [ofReal_re] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [show 2 * (γ + t)⁻¹ = ((γ + t) / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by linarith) (by linarith)

/-! ### Restriction to a subset -/

/-- **Restriction keeps the Combes–Thomas bound.** For an injective `e : ι' → ι`, the submatrix
`A.submatrix e e` satisfies the bound of
`Matrix.norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le` with the same constants, in the
distance `d(e a, e b)`. -/
theorem norm_inv_submatrix_add_smul_one_apply_le [Fintype ι'] [DecidableEq ι'] {e : ι' → ι}
    (he : Function.Injective e) {A : Matrix ι ι 𝕜} {γ δ ε : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : ε < δ) {t : 𝕜}
    (ht : ε * K / (δ - ε) < γ + re t) (a b : ι') :
    ‖(A.submatrix e e + t • 1)⁻¹ a b‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * Real.exp (-(ε * dist (e a) (e b))) := by
  let _ : PseudoMetricSpace ι' := PseudoMetricSpace.induced e inferInstance
  have hAe := posSemidef_submatrix_add_conjTranspose_sub hA he
  have hKe : weightedSchurNorm (expWeight δ dist) (A.submatrix e e) ≤ K :=
    (weightedSchurNorm_submatrix_le (w := expWeight δ dist) A he he).trans hK
  exact norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hAe hKe hε hεδ ht a b

/-! ### Summation of chains with exponential tails -/

omit [DecidableEq ι] in
/-- **Summation of three-factor chains with exponential tails.** Let `D ≥ 0` be `1`-Lipschitz,
`q ≥ 0` with `∑_w q z w exp (ε (d(z, w) + D z + D w)) ≤ K` for every `z`, and
`∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`. Then for `ε ≥ 0`
`∑_{z, w} exp (-ε d(x, z)) q z w exp (-ε d(w, x')) ≤ K κ exp (-(ε / 4) (d(x, x') + D x + D x'))`. -/
theorem sum_exp_mul_mul_exp_le {ε K κ : ℝ} (hε : 0 ≤ ε) {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D) {q : ι → ι → ℝ} (hq0 : ∀ z w, 0 ≤ q z w)
    (hq : ∀ z, ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) ≤ K)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (x x' : ι) :
    ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x')) ≤
      K * κ * Real.exp (-(ε / 4 * (dist x x' + D x + D x'))) := by
  have hDl : ∀ y z, D y ≤ dist y z + D z := fun y z ↦ by
    have := hD.dist_le_mul y z
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [le_abs_self (D y - D z)]
  set T := dist x x' + D x + D x'
  have hpt : ∀ z w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x')) ≤
      Real.exp (-(ε / 4 * T)) * (Real.exp (-(ε / 2 * dist x z)) *
        (q z w * Real.exp (ε * (dist z w + D z + D w)))) := fun z w ↦ by
    have hT : T ≤ 2 * (dist x z + dist z w + D z + D w + dist w x') := by
      have h1 := dist_triangle4 x z w x'
      have h2 := hDl x z
      have h3 := hDl x' w
      rw [dist_comm x' w] at h3
      linarith [hD0 z, hD0 w, dist_nonneg (x := z) (y := w)]
    have hkey : ε / 4 * T + ε / 2 * dist x z ≤
        ε * (dist x z + dist z w + D z + D w + dist w x') := by
      have hS : dist x z ≤ dist x z + dist z w + D z + D w + dist w x' := by
        linarith [hD0 z, hD0 w, dist_nonneg (x := z) (y := w), dist_nonneg (x := w) (y := x')]
      nlinarith [mul_le_mul_of_nonneg_left hT hε, mul_le_mul_of_nonneg_left hS hε]
    calc Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x'))
        = q z w * Real.exp (-(ε * dist x z) + -(ε * dist w x')) := by
          rw [Real.exp_add]; ring
      _ ≤ q z w * Real.exp (-(ε / 4 * T) + (-(ε / 2 * dist x z) +
            ε * (dist z w + D z + D w))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (hq0 z w)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  calc ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * q z w * Real.exp (-(ε * dist w x'))
      ≤ ∑ z, ∑ w, Real.exp (-(ε / 4 * T)) * (Real.exp (-(ε / 2 * dist x z)) *
          (q z w * Real.exp (ε * (dist z w + D z + D w)))) :=
        sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ hpt z w
    _ = Real.exp (-(ε / 4 * T)) * ∑ z, Real.exp (-(ε / 2 * dist x z)) *
          ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) := by
        simp only [mul_sum]
    _ ≤ Real.exp (-(ε / 4 * T)) * ∑ z, Real.exp (-(ε / 2 * dist x z)) * K := by
        gcongr with z _
        exact hq z
    _ = Real.exp (-(ε / 4 * T)) * (K * ∑ z, Real.exp (-(ε / 2 * dist x z))) := by
        rw [← sum_mul, mul_comm (∑ z, _) K]
    _ ≤ Real.exp (-(ε / 4 * T)) * (K * κ) := by
        have hK : 0 ≤ K := (sum_nonneg fun w _ ↦ mul_nonneg (hq0 x w)
          (Real.exp_pos _).le).trans (hq x)
        gcongr
        exact hκ x
    _ = K * κ * Real.exp (-(ε / 4 * T)) := by ring

/-! ### The domain difference -/

omit [PseudoMetricSpace ι] in
/-- **The geometric resolvent identity.** For `s : Finset ι`, `B` invertible and its restriction
`B_s` to `s` invertible, for `x, x' ∈ s`:
`B_s⁻¹ x x' = B⁻¹ x x' + ∑_{z ∉ s} ∑_{u ∈ s} B⁻¹ x z B z u B_s⁻¹ u x'`. -/
theorem inv_submatrix_apply_eq {B : Matrix ι ι 𝕜} (s : Finset ι) (hB : IsUnit B)
    (hBs : IsUnit (B.submatrix (↑) (↑) : Matrix s s 𝕜)) (x x' : s) :
    (B.submatrix (↑) (↑) : Matrix s s 𝕜)⁻¹ x x' = B⁻¹ x x' +
      ∑ z ∈ sᶜ, ∑ u : s, B⁻¹ x z * B z u * (B.submatrix (↑) (↑) : Matrix s s 𝕜)⁻¹ u x' := by
  set Bs : Matrix s s 𝕜 := B.submatrix (↑) (↑) with hBs_def
  set H := Bs⁻¹
  set G := B⁻¹
  have hGB : G * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).1 hB)
  have hBH : Bs * H = 1 := mul_nonsing_inv Bs ((isUnit_iff_isUnit_det Bs).1 hBs)
  have hrow : ∀ z : ι, ∀ w : s, ∑ y, G z y * B y w = if z = (w : ι) then 1 else 0 := by
    intro z w
    have := congrFun (congrFun hGB z) w
    rwa [mul_apply, one_apply] at this
  have hcol : ∀ z w : s, ∑ u : s, B z u * H u w = if z = w then 1 else 0 := by
    intro z w
    have := congrFun (congrFun hBH z) w
    rw [mul_apply, one_apply] at this
    simpa only [hBs_def, submatrix_apply] using this
  calc H x x' = ∑ w : s, (if (x : ι) = (w : ι) then 1 else 0) * H w x' := by
        simp only [Subtype.coe_inj, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    _ = ∑ w : s, (∑ y, G x y * B y w) * H w x' := by simp only [hrow]
    _ = ∑ y, G x y * ∑ w : s, B y w * H w x' := by
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = ∑ y ∈ s, G x y * ∑ w : s, B y w * H w x' +
          ∑ y ∈ sᶜ, G x y * ∑ w : s, B y w * H w x' := (sum_add_sum_compl s _).symm
    _ = G x x' + ∑ z ∈ sᶜ, ∑ u : s, G x z * B z u * H u x' := by
        congr 1
        · rw [← sum_coe_sort s]
          simp only [hcol]
          simp
        · simp only [mul_sum, mul_assoc]

/-- **The domain difference of inverses.** If the Hermitian part of `A` is at least `γ`, the
weighted Schur norm of `A` for `exp (δ d)` is at most `K`, `0 ≤ 2 ε ≤ δ`, `0 < δ`,
`ε K / (δ - ε) < γ + Re t` and `∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`, then for
`s : Finset ι` and `x, x' ∈ s` the inverses of `A + t` restricted to `s` and on `ι` differ by at
most `C² K κ exp (-(ε / 4) (d(x, x') + d(x, sᶜ) + d(x', sᶜ)))`, `C = (γ + Re t - ε K / (δ - ε))⁻¹`.
-/
theorem norm_inv_submatrix_apply_sub_inv_apply_le {A : Matrix ι ι 𝕜} {γ δ ε κ : ℝ} {K : ℝ≥0}
    (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K) (hε : 0 ≤ ε) (hεδ : 2 * ε ≤ δ)
    (hδ : 0 < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (s : Finset ι) (x x' : s) :
    ‖((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ ^ 2 * K * κ *
        Real.exp (-(ε / 4 * (dist (x : ι) x' + Metric.infDist (x : ι) (s : Set ι)ᶜ +
          Metric.infDist (x' : ι) (s : Set ι)ᶜ))) := by
  have hεδ' : ε < δ := by linarith
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  set C := (γ + re t - ε * K / (δ - ε))⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith)
  set B := A + t • (1 : Matrix ι ι 𝕜)
  have hBs : (B.submatrix (↑) (↑) : Matrix s s 𝕜) = A.submatrix (↑) (↑) + t • 1 := by
    ext a b
    simp only [B, submatrix_apply, add_apply, smul_apply, one_apply, Subtype.coe_inj]
  have hBu : IsUnit B := isUnit_add_smul_one_of_posSemidef hA (by linarith)
  have hBsu : IsUnit (B.submatrix (↑) (↑) : Matrix s s 𝕜) := by
    rw [hBs]
    exact isUnit_add_smul_one_of_posSemidef
      (posSemidef_submatrix_add_conjTranspose_sub hA Subtype.val_injective) (by linarith)
  have hid := inv_submatrix_apply_eq s hBu hBsu x x'
  rw [hBs] at hid
  rw [hid, add_sub_cancel_left]
  have hG : ∀ y z, ‖B⁻¹ y z‖ ≤ C * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ' ht
  have hH : ∀ u w : s, ‖((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ u w‖ ≤
      C * Real.exp (-(ε * dist (u : ι) w)) :=
    norm_inv_submatrix_add_smul_one_apply_le Subtype.val_injective hA hK hε hεδ' ht
  set D : ι → ℝ := fun y ↦ Metric.infDist y (s : Set ι)ᶜ
  set q : ι → ι → ℝ := fun z w ↦ if z ∉ s ∧ w ∈ s then ‖A z w‖ else 0
  have hq0 : ∀ z w, 0 ≤ q z w := fun z w ↦ by
    simp only [q]
    split_ifs <;> positivity
  have hq : ∀ z, ∑ w, q z w * Real.exp (ε * (dist z w + D z + D w)) ≤ K := fun z ↦ by
    by_cases hz : z ∈ s
    · simp [q, hz]
    · have hDz : D z = 0 := Metric.infDist_zero_of_mem (by simpa using hz)
      have hrowK := (sum_le_weightedRowNorm (w := expWeight δ dist) (A := A) z).trans
        (weightedRowNorm_le_weightedSchurNorm.trans hK)
      rw [← NNReal.coe_le_coe, NNReal.coe_sum] at hrowK
      simp only [NNReal.coe_mul, coe_expWeight, coe_nnnorm] at hrowK
      refine le_trans (sum_le_sum fun w _ ↦ ?_) hrowK
      simp only [q, hz, not_false_eq_true, true_and]
      split_ifs with hw
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have hDw : D w ≤ dist z w := by
          rw [dist_comm]
          exact Metric.infDist_le_dist_of_mem (by simpa using hz)
        rw [hDz]
        nlinarith [mul_le_mul_of_nonneg_left hDw hε,
          mul_le_mul_of_nonneg_right hεδ (dist_nonneg (x := z) (y := w))]
      · rw [zero_mul]
        positivity
  have hsum := sum_exp_mul_mul_exp_le hε (fun y ↦ Metric.infDist_nonneg)
    (Metric.lipschitz_infDist_pt _) hq0 hq hκ x x'
  calc ‖∑ z ∈ sᶜ, ∑ u : s, B⁻¹ x z * B z u *
        ((A.submatrix (↑) (↑) : Matrix s s 𝕜) + t • 1)⁻¹ u x'‖
      ≤ ∑ z ∈ sᶜ, ∑ u : s, C * Real.exp (-(ε * dist (x : ι) z)) * ‖A z u‖ *
          (C * Real.exp (-(ε * dist (u : ι) x'))) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun z hz ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ ?_)
        have hzu : B z u = A z u := by
          have hne : z ≠ (u : ι) := fun h ↦ (mem_compl.1 hz) (h ▸ u.2)
          simp [B, one_apply_ne hne]
        rw [hzu, norm_mul, norm_mul]
        gcongr
        exacts [hG _ _, hH _ _]
    _ = C ^ 2 * ∑ z, ∑ w, Real.exp (-(ε * dist (x : ι) z)) * q z w *
          Real.exp (-(ε * dist w x')) := by
        rw [mul_sum, ← sum_compl_add_sum s]
        have hin : ∑ z ∈ s, C ^ 2 * ∑ w, Real.exp (-(ε * dist (x : ι) z)) * q z w *
            Real.exp (-(ε * dist w x')) = 0 :=
          sum_eq_zero fun z hz ↦ by simp [q, hz]
        rw [hin, add_zero]
        refine sum_congr rfl fun z hz ↦ ?_
        have hz' : z ∉ s := mem_compl.1 hz
        rw [mul_sum, ← sum_compl_add_sum s, ← sum_coe_sort s]
        have hout : ∑ w ∈ sᶜ, C ^ 2 * (Real.exp (-(ε * dist (x : ι) z)) * q z w *
            Real.exp (-(ε * dist w x'))) = 0 :=
          sum_eq_zero fun w hw ↦ by simp [q, mem_compl.1 hw]
        rw [hout, zero_add]
        refine sum_congr rfl fun u _ ↦ ?_
        simp only [q, hz', u.2, not_false_eq_true, and_self, ite_true]
        ring
    _ ≤ C ^ 2 * (K * κ * Real.exp (-(ε / 4 * (dist (x : ι) x' + D x + D x')))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-! ### Perturbations localized near a set -/

/-- **A perturbation localized near a set changes the inverse only near it.** Let the Hermitian
parts of `A` and `A + B` be at least `γ` and `γ'`, their weighted Schur norms for `exp (δ d)` at
most `K` and `K'`, and let `D ≥ 0` be `1`-Lipschitz with
`‖B‖_{exp (ε (d(z, w) + D z + D w)), row} ≤ K_B`. If `0 ≤ ε < δ`, `ε K / (δ - ε) < γ + Re t`,
`ε K' / (δ - ε) < γ' + Re t` and `∑_z exp (-(ε / 2) d(x, z)) ≤ κ` for every `x`, then
`‖(A + B + t)⁻¹ x x' - (A + t)⁻¹ x x'‖ ≤ C C' K_B κ exp (-(ε / 4) (d(x, x') + D x + D x'))` with
`C = (γ + Re t - ε K / (δ - ε))⁻¹` and `C' = (γ' + Re t - ε K' / (δ - ε))⁻¹`. -/
theorem norm_inv_add_add_smul_one_apply_sub_le {A B : Matrix ι ι 𝕜} {γ γ' δ ε κ : ℝ}
    {K K' KB : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hAB : (A + B + (A + B)ᴴ - ((2 * γ' : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K)
    (hK' : weightedSchurNorm (expWeight δ dist) (A + B) ≤ K') {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D)
    (hB : weightedRowNorm (expWeight ε fun z w ↦ dist z w + D z + D w) B ≤ KB) (hε : 0 ≤ ε)
    (hεδ : ε < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (ht' : ε * K' / (δ - ε) < γ' + re t) (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ)
    (x x' : ι) :
    ‖(A + B + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * (γ' + re t - ε * K' / (δ - ε))⁻¹ * KB * κ *
        Real.exp (-(ε / 4 * (dist x x' + D x + D x'))) := by
  have hR0 : 0 ≤ ε * K / (δ - ε) := div_nonneg (by positivity) (by linarith)
  have hR0' : 0 ≤ ε * K' / (δ - ε) := div_nonneg (by positivity) (by linarith)
  set C := (γ + re t - ε * K / (δ - ε))⁻¹
  set C' := (γ' + re t - ε * K' / (δ - ε))⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith)
  have hC' : 0 ≤ C' := inv_nonneg.2 (by linarith)
  set M := A + t • (1 : Matrix ι ι 𝕜)
  set M' := A + B + t • (1 : Matrix ι ι 𝕜)
  have hMu : IsUnit M := isUnit_add_smul_one_of_posSemidef hA (by linarith)
  have hM'u : IsUnit M' := isUnit_add_smul_one_of_posSemidef hAB (by linarith)
  have hid : M'⁻¹ - M⁻¹ = -(M⁻¹ * B * M'⁻¹) := by
    have e : B = M' - M := by simp only [M, M']; abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 hM'u), Matrix.nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 hMu), Matrix.one_mul]
    abel
  have hG : ∀ y z, ‖M⁻¹ y z‖ ≤ C * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hA hK hε hεδ ht
  have hG' : ∀ y z, ‖M'⁻¹ y z‖ ≤ C' * Real.exp (-(ε * dist y z)) :=
    norm_inv_add_smul_one_apply_le_of_weightedSchurNorm_le hAB hK' hε hεδ ht'
  have hq : ∀ z, ∑ w, ‖B z w‖ * Real.exp (ε * (dist z w + D z + D w)) ≤ KB := fun z ↦ by
    have h := (sum_le_weightedRowNorm (w := expWeight ε fun z w ↦ dist z w + D z + D w)
      (A := B) z).trans hB
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa [mul_comm] using h
  have hsum := sum_exp_mul_mul_exp_le hε hD0 hD (fun z w ↦ norm_nonneg (B z w)) hq hκ x x'
  rw [show (A + B + t • 1)⁻¹ x x' - (A + t • 1)⁻¹ x x' = (M'⁻¹ - M⁻¹) x x' from rfl, hid,
    neg_apply, norm_neg, mul_apply]
  calc ‖∑ w, (M⁻¹ * B) x w * M'⁻¹ w x'‖
      ≤ ∑ z, ∑ w, C * Real.exp (-(ε * dist x z)) * ‖B z w‖ *
          (C' * Real.exp (-(ε * dist w x'))) := by
        simp only [mul_apply, sum_mul]
        rw [sum_comm]
        refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun w _ ↦ ?_)
        rw [norm_mul, norm_mul]
        gcongr
        exacts [hG _ _, hG' _ _]
    _ = C * C' * ∑ z, ∑ w, Real.exp (-(ε * dist x z)) * ‖B z w‖ *
          Real.exp (-(ε * dist w x')) := by
        simp only [mul_sum]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
        ring
    _ ≤ C * C' * (KB * κ * Real.exp (-(ε / 4 * (dist x x' + D x + D x')))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **A perturbation localized near a set, restricted to a subset.** Under the hypotheses of
`Matrix.norm_inv_add_add_smul_one_apply_sub_le`, for an injective `e : ι' → ι` the inverses of the
restrictions `A.submatrix e e + B.submatrix e e + t` and `A.submatrix e e + t` differ by at most
`C C' K_B κ exp (-(ε / 4) (d(e a, e a') + D (e a) + D (e a')))`. -/
theorem norm_inv_submatrix_add_add_smul_one_apply_sub_le [Fintype ι'] [DecidableEq ι']
    {e : ι' → ι} (he : Function.Injective e) {A B : Matrix ι ι 𝕜} {γ γ' δ ε κ : ℝ}
    {K K' KB : ℝ≥0} (hA : (A + Aᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef)
    (hAB : (A + B + (A + B)ᴴ - ((2 * γ' : ℝ) : 𝕜) • 1).PosSemidef)
    (hK : weightedSchurNorm (expWeight δ dist) A ≤ K)
    (hK' : weightedSchurNorm (expWeight δ dist) (A + B) ≤ K') {D : ι → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hD : LipschitzWith 1 D)
    (hB : weightedRowNorm (expWeight ε fun z w ↦ dist z w + D z + D w) B ≤ KB) (hε : 0 ≤ ε)
    (hεδ : ε < δ) {t : 𝕜} (ht : ε * K / (δ - ε) < γ + re t)
    (ht' : ε * K' / (δ - ε) < γ' + re t)
    (hκ : ∀ x : ι, ∑ z, Real.exp (-(ε / 2 * dist x z)) ≤ κ) (a a' : ι') :
    ‖(A.submatrix e e + B.submatrix e e + t • 1)⁻¹ a a' - (A.submatrix e e + t • 1)⁻¹ a a'‖ ≤
      (γ + re t - ε * K / (δ - ε))⁻¹ * (γ' + re t - ε * K' / (δ - ε))⁻¹ * KB * κ *
        Real.exp (-(ε / 4 * (dist (e a) (e a') + D (e a) + D (e a')))) := by
  let _ : PseudoMetricSpace ι' := PseudoMetricSpace.induced e inferInstance
  have hsub : (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
  have hDe : LipschitzWith 1 (D ∘ e) := LipschitzWith.of_dist_le_mul fun a b ↦ hD.dist_le_mul _ _
  have hκe : ∀ a : ι', ∑ z : ι', Real.exp (-(ε / 2 * dist (e a) (e z))) ≤ κ := fun a ↦ by
    have h := tsum_comp_le_tsum_of_inj (f := fun z ↦ Real.exp (-(ε / 2 * dist (e a) z)))
      Summable.of_finite (fun z ↦ (Real.exp_pos _).le) he
    rw [tsum_fintype, tsum_fintype] at h
    exact h.trans (hκ (e a))
  exact norm_inv_add_add_smul_one_apply_sub_le (posSemidef_submatrix_add_conjTranspose_sub hA he)
    (hsub ▸ posSemidef_submatrix_add_conjTranspose_sub hAB he)
    ((weightedSchurNorm_submatrix_le (w := expWeight δ dist) A he he).trans hK)
    (hsub ▸ (weightedSchurNorm_submatrix_le (w := expWeight δ dist) (A + B) he he).trans hK')
    (fun a ↦ hD0 (e a)) hDe
    ((weightedRowNorm_submatrix_le (w := expWeight ε fun z w ↦ dist z w + D z + D w) B e he).trans
      hB) hε hεδ ht ht' hκe a a'

end Matrix
