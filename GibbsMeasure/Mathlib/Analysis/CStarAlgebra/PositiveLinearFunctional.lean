/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positive functionals are Hermitian

A complex-linear functional `τ` on a unital `⋆`-algebra over `ℂ` with `τ (a a⋆) ≥ 0` for every
`a` (in the complex order: real and nonnegative) satisfies `τ (a⋆) = conj (τ a)`
(`map_star_of_forall_mul_star_nonneg`): polarize `τ ((a + 1) (a + 1)⋆)` and
`τ ((a + i) (a + i)⋆)`. No norm, order or completeness on the algebra is used, so it applies to
a trace `τ` on any `⋆`-algebra. Searched: Mathlib at the pin,
`Algebra/Order/Module/PositiveLinearMap`, `Analysis/CStarAlgebra/PositiveLinearMap`,
`Analysis/CStarAlgebra/PositiveLinearFunctional` (positive maps for a `StarOrderedRing` order;
no `map_star` from `0 ≤ τ (a a⋆)`).

In finite dimension a faithful positive functional dominates the square of the norm:
`c ‖a‖² ≤ Re τ (a a⋆)` for some `c > 0` (`exists_pos_mul_norm_sq_le_re_map_mul_star`; the
minimum of `Re τ (a a⋆)` on the compact unit sphere).
-/

@[expose] public section

open Complex ComplexConjugate
open scoped ComplexOrder

variable {A F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FunLike F A ℂ]
  [LinearMapClass F ℂ A ℂ]

/-- **A positive functional is Hermitian**: `τ (a⋆) = conj (τ a)` when `τ (a a⋆) ≥ 0` for all
`a`. -/
theorem map_star_of_forall_mul_star_nonneg (τ : F) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (a : A) : τ (star a) = conj (τ a) := by
  have him (b : A) : (τ (b * star b)).im = 0 := (Complex.nonneg_iff.1 (hpos b)).2.symm
  have h₁ := him (a + 1)
  have h₂ := him (a + I • 1)
  have h₀ := him 1
  have hA := him a
  have e₁ : (a + 1) * star (a + 1) = a * star a + a + star a + 1 := by
    simp only [star_add, star_one, mul_add, add_mul, mul_one, one_mul]
    abel
  have e₂ : (a + I • 1) * star (a + I • 1) = a * star a + (-I) • a + I • star a + 1 := by
    simp only [star_add, star_smul, star_one, Complex.star_def, conj_I, mul_add, add_mul,
      mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp [I_mul_I]
  rw [e₁, map_add, map_add, map_add] at h₁
  rw [e₂, map_add, map_add, map_add, map_smul, map_smul] at h₂
  rw [one_mul, star_one] at h₀
  simp only [add_im, smul_eq_mul, neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul,
    zero_add, hA, h₀, add_zero] at h₁ h₂
  apply Complex.ext
  · simp only [conj_re]
    linarith
  · simp only [conj_im]
    linarith

section Norm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
  [StarModule ℂ A] [FiniteDimensional ℂ A]

/-- **A faithful positive functional dominates the square of the norm** in finite dimension:
`c ‖a‖² ≤ Re τ (a a⋆)` for some `c > 0`. -/
theorem exists_pos_mul_norm_sq_le_re_map_mul_star (τ : A →L[ℂ] ℂ)
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ c > 0, ∀ a : A, c * ‖a‖ ^ 2 ≤ (τ (a * star a)).re := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨1, one_pos, fun a ↦ by simp [Subsingleton.elim a 0]⟩
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  have hK : IsCompact (Metric.sphere (0 : A) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : A) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hc : Continuous fun a : A ↦ (τ (a * star a)).re :=
    Complex.continuous_re.comp (τ.continuous.comp (continuous_id.mul continuous_star))
  obtain ⟨a₀, ha₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have ha₀' : ‖a₀‖ = 1 := by simpa using ha₀
  have h0 := Complex.nonneg_iff.1 (hpos a₀)
  refine ⟨(τ (a₀ * star a₀)).re, lt_of_le_of_ne h0.1 fun h ↦ ?_, fun a ↦ ?_⟩
  · have hz : τ (a₀ * star a₀) = 0 := Complex.ext h.symm h0.2.symm
    have := hfaith a₀ hz
    rw [this, norm_zero] at ha₀'
    exact zero_ne_one ha₀'
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    set r : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ)
    have hmem : r • a ∈ Metric.sphere (0 : A) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hm := hmin hmem
    have hstar : star (r • a) = r • star a := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal]
    have he : τ ((r • a) * star (r • a)) = ((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) * τ (a * star a) := by
      rw [hstar, smul_mul_smul_comm, map_smul, smul_eq_mul]
      simp only [r]
      push_cast
      ring
    simp only [Set.mem_ofPred_eq, he, Complex.re_ofReal_mul] at hm
    have hsq : 0 < ‖a‖ ^ 2 := by positivity
    calc (τ (a₀ * star a₀)).re * ‖a‖ ^ 2 ≤ ‖a‖⁻¹ ^ 2 * (τ (a * star a)).re * ‖a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hm hsq.le
      _ = (τ (a * star a)).re := by field_simp

end Norm
