/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateSpecialUnitary

/-!
# Special unitary matrices within `1 / (12 n)` of `1` have intrinsic logarithms

[CA] I:L823–826: the intrinsic logarithm of `SU(n)` is the inverse of `Y ↦ exp (i Y)` on the
traceless self-adjoint matrices whose eigenvalues differ by less than `2π`
(`Matrix.intrinsicLogDomain`).

* `Matrix.mem_image_intrinsicLogDomain_of_norm_sub_one_le`, every `n`: every `u ∈ SU(n)` with
  `‖u - 1‖ ≤ 1 / (12 n)` is `exp (i Y)` with `Y` in the intrinsic-logarithm domain: `u = exp X`
  with `‖X‖ ≤ 1 / 10` (`NormedSpace.exists_exp_eq_one_add`) and `‖X‖ ≤ 2 ‖u - 1‖`
  (`NormedSpace.norm_sub_le_two_mul_norm_exp_sub_exp`), `X` is skew-Hermitian
  (`NormedSpace.star_eq_neg_of_exp_mem_unitary`), `Y = -i X` is traceless
  (`Matrix.trace_eq_zero_of_det_exp_eq_one`, `n ‖Y‖ < 2π`), and its eigenvalues lie in
  `[-‖Y‖, ‖Y‖]`.
-/

@[expose] public section

open NormedSpace
open Complex (I)
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A special unitary matrix within `1 / (12 n)` of `1` has an intrinsic logarithm**, every
`n`: it is `exp (i Y)` with `Y` traceless, self-adjoint, of norm `≤ 2 ‖u - 1‖ < π`, so its
eigenvalues differ by less than `2π`. -/
theorem mem_image_intrinsicLogDomain_of_norm_sub_one_le {u : Matrix n n ℂ}
    (hu : u ∈ specialUnitaryGroup n ℂ) (h : ‖u - 1‖ ≤ 1 / (12 * Fintype.card n)) :
    u ∈ (fun Y : selfAdjoint (Matrix n n ℂ) ↦ exp (I • (Y : Matrix n n ℂ))) ''
      intrinsicLogDomain n := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, zero_mem_intrinsicLogDomain n, Subsingleton.elim _ _⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h12 : 1 / (12 * (Fintype.card n : ℝ)) ≤ 1 / 12 := by
    gcongr
    linarith
  obtain ⟨X, hX, hXu⟩ := exists_exp_eq_one_add (h.trans h12)
  have hexp : exp X = u := by rw [hXu, add_sub_cancel]
  have hX4 : ‖X‖ ≤ 1 / 4 := hX.trans (by norm_num)
  have hX2 : ‖X‖ ≤ 2 * ‖u - 1‖ := by
    have h2 := norm_sub_le_two_mul_norm_exp_sub_exp (a := 0) (b := X) (by simp) hX4
    rwa [sub_zero, NormedSpace.exp_zero, hexp] at h2
  have hskew : star X = -X := star_eq_neg_of_exp_mem_unitary hX4
    (hexp ▸ (mem_specialUnitaryGroup_iff.1 hu).1)
  set Y : Matrix n n ℂ := -(I • X) with hY
  have hI : star I = -I := Complex.conj_I
  have hYs : star Y = Y := by
    rw [hY, star_neg, star_smul, hskew, hI, smul_neg, neg_smul, neg_neg]
  have hIY : I • Y = X := by rw [hY, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hYn : ‖Y‖ = ‖X‖ := by rw [hY, norm_neg, norm_smul, Complex.norm_I, one_mul]
  have ht : 1 / (12 * (Fintype.card n : ℝ)) * (12 * Fintype.card n) = 1 :=
    one_div_mul_cancel (by positivity)
  have hYb : (Fintype.card n : ℝ) * ‖Y‖ ≤ 1 / 6 := by
    rw [hYn]
    have h3 : (Fintype.card n : ℝ) * ‖X‖ ≤
        (Fintype.card n : ℝ) * (2 * (1 / (12 * Fintype.card n))) :=
      mul_le_mul_of_nonneg_left (hX2.trans (by linarith)) (by positivity)
    linarith
  have hY1 : ‖Y‖ ≤ 1 / 6 := by nlinarith [norm_nonneg Y, hn1, hYb]
  refine ⟨⟨Y, selfAdjoint.mem_iff.2 hYs⟩, ⟨?_, fun a ha b hb ↦ ?_⟩, ?_⟩
  · refine trace_eq_zero_of_det_exp_eq_one ?_ (hYb.trans_lt (by linarith [Real.two_le_pi]))
    change (exp (I • Y)).det = 1
    rw [hIY, hexp]
    exact (mem_specialUnitaryGroup_iff.1 hu).2
  · have hab (c : ℝ) (hc : c ∈ spectrum ℝ Y) : |c| ≤ 1 / 6 :=
      (by simpa using spectrum.norm_le_norm_of_mem hc : |c| ≤ ‖Y‖).trans hY1
    linarith [(abs_le.1 (hab a ha)).2, (abs_le.1 (hab b hb)).1, Real.two_le_pi]
  · change exp (I • Y) = u
    rw [hIY, hexp]

end Matrix
