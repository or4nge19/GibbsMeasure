/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import GibbsMeasure.Mathlib.Analysis.Complex.Schwarz

/-!
# Cauchy gains of normalized holomorphic Grassmann families

Let `t ↦ F t` be a Grassmann-valued function, holomorphic coefficientwise on the disc `|t| < R`,
`1 < R`, with weighted coefficient norm at most `K` there. If the constant coefficient of `F`
vanishes at `0` and is even in `t`, and the part of `F 0` on a set `p` of monomials vanishes,
then at `t = 1` the constant coefficient is at most `K / R²` and the `p`-part at most `2 K / R`:

* `ExteriorAlgebra.norm_repr_empty_le_of_even` (the even Schwarz lemma
  `Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even` on the constant coefficient);
* `ExteriorAlgebra.weightedCoeffNorm_coeffRestrict_le_of_differentiableOn` (the Schwarz
  difference estimate `ExteriorAlgebra.weightedCoeffNorm_sub_le_of_differentiableOn` on the
  `p`-part).

`ExteriorAlgebra.weightedCoeffNorm_map_le_of_cauchyGain` combines them for an element `x` which
has the constant coefficient of `F 1` and `p`-coefficients at most `c₀` times those of `F 1`: for
a substitution `f` with generator images `‖ι (f (b i))‖ ≤ v i`, gaining `c` on the monomials of
`p` and `c'` on the other nonconstant monomials of `x`,
`‖f x‖ ≤ K / R² + c c₀ 2 K / R + c' K`.

* `ExteriorAlgebra.norm_repr_empty_le_weightedCoeffNorm`,
  `ExteriorAlgebra.weightedCoeffNorm_le_of_norm_repr_le`,
  `ExteriorAlgebra.weightedCoeffNorm_coeffRestrict_le`: comparison of coefficients.
-/

@[expose] public section

noncomputable section

open Module Metric Finset

namespace ExteriorAlgebra

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  (b : Basis I ℂ M) {w : I → ℝ}

/-- The constant coefficient is at most the weighted coefficient norm. -/
theorem norm_repr_empty_le_weightedCoeffNorm (hw : 0 ≤ w) (x : ExteriorAlgebra ℂ M) :
    ‖b.ExteriorAlgebra.repr x ∅‖ ≤ weightedCoeffNorm b w x := by
  have h := single_le_sum (f := fun s : Finset I ↦ ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i)
    (fun s _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)) (mem_univ ∅)
  simpa [weightedCoeffNorm] using h

/-- **Coefficientwise comparison**: `‖yₛ‖ ≤ c ‖xₛ‖` for every monomial gives
`‖y‖_w ≤ c ‖x‖_w`. -/
theorem weightedCoeffNorm_le_of_norm_repr_le (hw : 0 ≤ w) {c : ℝ} {x y : ExteriorAlgebra ℂ M}
    (h : ∀ s, ‖b.ExteriorAlgebra.repr y s‖ ≤ c * ‖b.ExteriorAlgebra.repr x s‖) :
    weightedCoeffNorm b w y ≤ c * weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm, weightedCoeffNorm, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h s) (prod_nonneg fun i _ ↦ hw i)

/-- A part of an element has at most its norm. -/
theorem weightedCoeffNorm_coeffRestrict_le (hw : 0 ≤ w) (p : Finset I → Prop) [DecidablePred p]
    (x : ExteriorAlgebra ℂ M) :
    weightedCoeffNorm b w (coeffRestrict b p x) ≤ weightedCoeffNorm b w x := by
  simpa using weightedCoeffNorm_le_of_norm_repr_le b hw (c := 1) (x := x) fun s ↦ by
    rw [repr_coeffRestrict, one_mul]
    split_ifs <;> simp

/-- **The even Cauchy gain of the constant coefficient**: if the constant coefficient of `F` is
holomorphic on `|t| < R`, even, zero at `0`, and `‖F t‖ ≤ K` there, then
`|F(z)_∅| ≤ K (|z| / R)²`. -/
theorem norm_repr_empty_le_of_even (hw : 0 ≤ w) {F : ℂ → ExteriorAlgebra ℂ M} {R K : ℝ}
    (hF : DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (F t) ∅) (ball 0 R))
    (hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm b w (F t) ≤ K)
    (h0 : b.ExteriorAlgebra.repr (F 0) ∅ = 0)
    (heven : ∀ t ∈ ball (0 : ℂ) R,
      b.ExteriorAlgebra.repr (F (-t)) ∅ = b.ExteriorAlgebra.repr (F t) ∅)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖b.ExteriorAlgebra.repr (F z) ∅‖ ≤ K * (‖z‖ / R) ^ 2 :=
  Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even hF
    (fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_repr_empty_le_weightedCoeffNorm b hw _).trans (hK t ht)) h0 heven hz

/-- **The Cauchy gain of a part vanishing at `0`**: if `F` is holomorphic coefficientwise on
`|t| < R` with `‖F t‖ ≤ K` there and the `p`-part of `F 0` vanishes, then the `p`-part of `F z`
is at most `2 K / R · |z|`. -/
theorem weightedCoeffNorm_coeffRestrict_le_of_differentiableOn (hw : 0 ≤ w)
    (p : Finset I → Prop) [DecidablePred p] {F : ℂ → ExteriorAlgebra ℂ M} {R K : ℝ}
    (hF : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (F t) S) (ball 0 R))
    (hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm b w (F t) ≤ K)
    (h0 : coeffRestrict b p (F 0) = 0) {z : ℂ} (hz : z ∈ ball 0 R) :
    weightedCoeffNorm b w (coeffRestrict b p (F z)) ≤ 2 * K / R * ‖z‖ := by
  have h := weightedCoeffNorm_sub_le_of_differentiableOn b hw
    (F := fun t ↦ coeffRestrict b p (F t)) (c := 0)
    (fun S ↦ by
      simp only [repr_coeffRestrict]
      split_ifs
      · exact hF S
      · exact differentiableOn_const 0)
    (fun t ht ↦ (weightedCoeffNorm_coeffRestrict_le b hw p _).trans (hK t ht)) hz
  rwa [h0, sub_zero, dist_zero_right] at h

variable {N J : Type*} [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]
  {b' : Basis J ℂ N} {w' : J → ℝ}

/-- **Cauchy gains under a substitution**: let `F` be holomorphic coefficientwise on `|t| < R`,
`1 < R`, with `‖F t‖ ≤ K` there, constant coefficient even and zero at `0`, and `p`-part of
`F 0` zero (`p` not containing `∅`). Let `x` have the constant coefficient of `F 1`, its
`p`-coefficients at most `c₀` times those of `F 1`, and `‖x‖ ≤ K`. For a substitution `f` with
`‖ι (f (b i))‖' ≤ v i`, `∏_{i ∈ S} v i ≤ c ∏_{i ∈ S} w i` on the monomials of `p` and
`≤ c' ∏_{i ∈ S} w i` on the other nonconstant monomials of `x`,
`‖f x‖' ≤ K / R² + c (c₀ (2 K / R)) + c' K`. -/
theorem weightedCoeffNorm_map_le_of_cauchyGain (hw : 0 ≤ w) (hw' : 0 ≤ w') {f : M →ₗ[ℂ] N}
    {v : I → ℝ} (hf : ∀ i, weightedCoeffNorm b' w' (ι ℂ (f (b i))) ≤ v i)
    (p : Finset I → Prop) [DecidablePred p] (hp : ¬ p ∅) {F : ℂ → ExteriorAlgebra ℂ M}
    {R K : ℝ} (hR : 1 < R)
    (hF : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (F t) S) (ball 0 R))
    (hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm b w (F t) ≤ K)
    (h00 : b.ExteriorAlgebra.repr (F 0) ∅ = 0)
    (heven : ∀ t ∈ ball (0 : ℂ) R,
      b.ExteriorAlgebra.repr (F (-t)) ∅ = b.ExteriorAlgebra.repr (F t) ∅)
    (h0p : coeffRestrict b p (F 0) = 0) {x : ExteriorAlgebra ℂ M}
    (hx0 : b.ExteriorAlgebra.repr x ∅ = b.ExteriorAlgebra.repr (F 1) ∅) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hxp : ∀ S, p S → ‖b.ExteriorAlgebra.repr x S‖ ≤ c₀ * ‖b.ExteriorAlgebra.repr (F 1) S‖)
    (hxK : weightedCoeffNorm b w x ≤ K) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hvp : ∀ S, p S → ∏ i ∈ S, v i ≤ c * ∏ i ∈ S, w i)
    (hvr : ∀ S, S ≠ ∅ → ¬ p S → b.ExteriorAlgebra.repr x S ≠ 0 →
      ∏ i ∈ S, v i ≤ c' * ∏ i ∈ S, w i) :
    weightedCoeffNorm b' w' (map f x) ≤ K / R ^ 2 + c * (c₀ * (2 * K / R)) + c' * K := by
  have h1 : (1 : ℂ) ∈ ball 0 R := by simpa using hR
  set x₀ := coeffRestrict b (· = ∅) x with hx₀
  set xp := coeffRestrict b p x with hxp_def
  set r := x - x₀ - xp with hr
  have hsplit : x = x₀ + xp + r := by rw [hr]; abel
  have hrepr_r (S : Finset I) : b.ExteriorAlgebra.repr r S =
      if S = ∅ ∨ p S then 0 else b.ExteriorAlgebra.repr x S := by
    rw [hr, map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, hx₀, hxp_def,
      repr_coeffRestrict, repr_coeffRestrict]
    by_cases hS : S = ∅
    · subst hS; simp [hp]
    · by_cases hpS : p S <;> simp [hS, hpS]
  -- the constant part
  have hx₀_eq : x₀ = b.ExteriorAlgebra.repr x ∅ • b.ExteriorAlgebra ∅ := by
    refine b.ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)
    rw [hx₀, repr_coeffRestrict, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hS : S = ∅
    · subst hS; simp
    · simp [hS, Ne.symm hS]
  have hN₀ : weightedCoeffNorm b' w' (map f x₀) ≤ K / R ^ 2 := by
    rw [hx₀_eq, basis_empty, map_smul, map_one, ← basis_empty b', weightedCoeffNorm_smul_basis,
      prod_empty, mul_one, hx0]
    have h := norm_repr_empty_le_of_even b hw (hF ∅) hK h00 heven h1
    rwa [norm_one, div_pow, one_pow, mul_one_div] at h
  -- the `p` part
  have hNp : weightedCoeffNorm b' w' (map f xp) ≤ c * (c₀ * (2 * K / R)) := by
    refine (weightedCoeffNorm_map_le_mul b hw' (w := w) hf fun S hS ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hc)
    · rw [hxp_def, repr_coeffRestrict] at hS
      split_ifs at hS with hpS
      · exact hvp S hpS
      · exact absurd rfl hS
    · have hFp := weightedCoeffNorm_coeffRestrict_le_of_differentiableOn b hw p hF hK h0p h1
      rw [norm_one, mul_one] at hFp
      refine (weightedCoeffNorm_le_of_norm_repr_le b hw (x := coeffRestrict b p (F 1))
        fun S ↦ ?_).trans (mul_le_mul_of_nonneg_left hFp hc₀)
      rw [hxp_def, repr_coeffRestrict, repr_coeffRestrict]
      split_ifs with hpS
      · exact hxp S hpS
      · simp
  -- the rest
  have hNr : weightedCoeffNorm b' w' (map f r) ≤ c' * K := by
    refine (weightedCoeffNorm_map_le_mul b hw' (w := w) hf fun S hS ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hc')
    · rw [hrepr_r] at hS
      split_ifs at hS with hS'
      · exact absurd rfl hS
      · exact hvr S (fun h ↦ hS' (Or.inl h)) (fun h ↦ hS' (Or.inr h)) hS
    · refine (weightedCoeffNorm_le_of_norm_repr_le b hw (c := 1) (x := x) fun S ↦ ?_).trans
        (by rw [one_mul]; exact hxK)
      rw [hrepr_r, one_mul]
      split_ifs <;> simp
  rw [hsplit, map_add, map_add]
  calc weightedCoeffNorm b' w' (map f x₀ + map f xp + map f r)
      ≤ weightedCoeffNorm b' w' (map f x₀) + weightedCoeffNorm b' w' (map f xp) +
          weightedCoeffNorm b' w' (map f r) :=
        (weightedCoeffNorm_add_le hw' _ _).trans
          (add_le_add (weightedCoeffNorm_add_le hw' _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hN₀ hNp) hNr

end ExteriorAlgebra
