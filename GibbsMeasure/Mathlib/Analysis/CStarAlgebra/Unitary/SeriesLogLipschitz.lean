/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Exp
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The logarithmic series is `2`-Lipschitz on the unitaries within `1` of the identity

YM3/YM3_main.tex @5d883a6, Lemma I-3-15 (L1416–1420, proof L1485–1494): "For unitary `A, B` with
`|A - 1|, |B - 1| < 1`, the sharper uniform estimate is `|log A - log B| ≤ 2|A - B|`", in a
C⋆-algebra, `log` the logarithmic series (`NormedSpace.seriesLog`):

* `CStarRing.mul_norm_le_norm_one_add_smul_mul`: for a unitary `a` with `‖a - 1‖ ≤ 1` and
  `0 ≤ t ≤ 1`, `(1 - t/2) ‖y‖ ≤ ‖(1 + t (a - 1)) y‖`; hence the resolvent bound of the source,
  `‖(1 + t (a - 1))⁻¹‖ ≤ (1 - t/2)⁻¹` (`CStarRing.norm_inverse_one_add_smul_le`). The source
  diagonalises `a`; here `(1 + t(a - 1))⋆(1 + t(a - 1)) = 1 - (t - t²)(a - 1)⋆(a - 1)` and
  `‖(a - 1)⋆(a - 1)‖ ≤ 1` give `‖(1 + t(a - 1)) y‖² ≥ (1 - t + t²) ‖y‖²`.
* `CStarRing.norm_seriesLog_sub_seriesLog_le_two_mul`: the estimate, from (I-3-16) in its
  differential form `d/dt [log(1 + tE) - log(1 + tF)] = R_t (E - F) S_t`,
  `R_t = (1 + tE)⁻¹`, `S_t = (1 + tF)⁻¹`, and `∫₀¹ (1 - t/2)⁻² dt = 2`.
-/

@[expose] public section

open NormedSpace Set

namespace CStarRing

variable {A : Type*} [CStarAlgebra A]

/-- `(1 + t(a - 1))⋆(1 + t(a - 1)) = 1 - (t - t²)(a - 1)⋆(a - 1)` for a unitary `a`. -/
theorem star_one_add_smul_mul_one_add_smul {a : A} (ha : a ∈ unitary A) (t : ℝ) :
    star (1 + t • (a - 1)) * (1 + t • (a - 1)) =
      1 - (t - t ^ 2) • (star (a - 1) * (a - 1)) := by
  have h1 : star a * a = 1 := Unitary.star_mul_self_of_mem ha
  have hs : star (a - 1) * (a - 1) = -((a - 1) + star (a - 1)) := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, h1, one_mul, mul_one, one_mul]
    abel
  rw [star_add, star_one, star_smul, star_trivial, add_mul, mul_add, mul_add, one_mul, one_mul,
    mul_one, smul_mul_smul_comm, sub_smul, pow_two]
  rw [hs]
  simp only [smul_neg, smul_add]
  abel

/-- **The lower bound behind the resolvent estimate of I-3-15** (YM3 L1488–1490): for a unitary
`a` with `‖a - 1‖ ≤ 1` and `0 ≤ t ≤ 1`, `(1 - t/2) ‖y‖ ≤ ‖(1 + t (a - 1)) y‖`. -/
theorem mul_norm_le_norm_one_add_smul_mul {a : A} (ha : a ∈ unitary A) (ha1 : ‖a - 1‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (y : A) :
    (1 - t / 2) * ‖y‖ ≤ ‖(1 + t • (a - 1)) * y‖ := by
  set s : A := star (a - 1) * (a - 1) with hs_def
  have hs : ‖s‖ ≤ 1 := by
    rw [hs_def, CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg (a - 1)]
  have hw0 : 0 ≤ t - t ^ 2 := by nlinarith
  have hsq : ‖(1 + t • (a - 1)) * y‖ ^ 2 =
      ‖star y * y - (t - t ^ 2) • (star y * s * y)‖ := by
    rw [pow_two, ← CStarRing.norm_star_mul_self, star_mul]
    congr 1
    rw [mul_assoc, ← mul_assoc (star (1 + t • (a - 1))),
      star_one_add_smul_mul_one_add_smul ha t, sub_mul, one_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    simp only [hs_def, mul_assoc]
  have hlow : (1 - (t - t ^ 2)) * ‖y‖ ^ 2 ≤ ‖(1 + t • (a - 1)) * y‖ ^ 2 := by
    rw [hsq]
    have h1 : ‖star y * y‖ = ‖y‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]
    have h2 : ‖(t - t ^ 2) • (star y * s * y)‖ ≤ (t - t ^ 2) * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hw0]
      refine mul_le_mul_of_nonneg_left ?_ hw0
      calc ‖star y * s * y‖ ≤ ‖star y‖ * ‖s‖ * ‖y‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ ‖y‖ * 1 * ‖y‖ := by
            rw [norm_star]
            gcongr
        _ = ‖y‖ ^ 2 := by ring
    have h3 := norm_sub_norm_le (star y * y) ((t - t ^ 2) • (star y * s * y))
    nlinarith
  have hc : (1 - t / 2) ^ 2 * ‖y‖ ^ 2 ≤ (1 - (t - t ^ 2)) * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hfin : ((1 - t / 2) * ‖y‖) ^ 2 ≤ ‖(1 + t • (a - 1)) * y‖ ^ 2 := by
    rw [mul_pow]
    exact hc.trans hlow
  exact (pow_le_pow_iff_left₀ (by nlinarith [norm_nonneg y]) (norm_nonneg _) two_ne_zero).1 hfin

/-- `1 + t (a - 1)` is a unit for `‖a - 1‖ < 1`, `|t| ≤ 1`. -/
theorem isUnit_one_add_smul {E : A} (hE : ‖E‖ < 1) {t : ℝ} (ht : |t| ≤ 1) :
    IsUnit (1 + t • E) := by
  have h : ‖-(t • E)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖E‖ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hE
  simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h

/-- **The resolvent bound of I-3-15** (YM3 L1488–1490): for a unitary `a` with `‖a - 1‖ < 1`
and `0 ≤ t ≤ 1`, `‖(1 + t (a - 1))⁻¹‖ ≤ (1 - t/2)⁻¹`. -/
theorem norm_inverse_one_add_smul_le {a : A} (ha : a ∈ unitary A) (ha1 : ‖a - 1‖ < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖Ring.inverse (1 + t • (a - 1))‖ ≤ (1 - t / 2)⁻¹ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (Ring.inverse (1 + t • (a - 1))) 0, norm_zero]
    exact inv_nonneg.2 (by linarith)
  have hu := isUnit_one_add_smul ha1 (abs_le.2 ⟨by linarith, ht1⟩)
  have h := mul_norm_le_norm_one_add_smul_mul ha ha1.le ht0 ht1 (Ring.inverse (1 + t • (a - 1)))
  rw [Ring.mul_inverse_cancel _ hu, norm_one] at h
  have hpos : 0 < 1 - t / 2 := by linarith
  rw [← one_div]
  exact (le_div_iff₀' hpos).2 h

omit [CStarAlgebra A] in
/-- An element commuting with a unit commutes with its inverse. -/
theorem commute_ring_inverse {R : Type*} [Ring R] {x F : R} (hx : IsUnit x) (h : F * x = x * F) :
    F * Ring.inverse x = Ring.inverse x * F := by
  calc F * Ring.inverse x = Ring.inverse x * x * F * Ring.inverse x := by
        rw [Ring.inverse_mul_cancel _ hx, one_mul]
    _ = Ring.inverse x * (F * x) * Ring.inverse x := by rw [h]; simp only [mul_assoc]
    _ = Ring.inverse x * F := by rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hx, mul_one]

omit [CStarAlgebra A] in
/-- **(I-3-16) in differential form**: `(1 + tE)⁻¹ E - (1 + tF)⁻¹ F = (1 + tE)⁻¹ (E - F) (1 + tF)⁻¹`
when both are units. -/
theorem inverse_mul_sub_inverse_mul {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] {E F : R} {t : ℝ} (hE : IsUnit (1 + t • E)) (hF : IsUnit (1 + t • F)) :
    Ring.inverse (1 + t • E) * E - Ring.inverse (1 + t • F) * F =
      Ring.inverse (1 + t • E) * (E - F) * Ring.inverse (1 + t • F) := by
  have hc : F * Ring.inverse (1 + t • F) = Ring.inverse (1 + t • F) * F :=
    commute_ring_inverse hF (by simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc])
  have key : E * (1 + t • F) - (1 + t • E) * F = E - F := by
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    abel
  have e1 : Ring.inverse (1 + t • E) * (E * (1 + t • F)) * Ring.inverse (1 + t • F) =
      Ring.inverse (1 + t • E) * E := by
    rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hF, mul_one]
  have e2 : Ring.inverse (1 + t • E) * ((1 + t • E) * F) * Ring.inverse (1 + t • F) =
      F * Ring.inverse (1 + t • F) := by
    rw [← mul_assoc (Ring.inverse (1 + t • E)), Ring.inverse_mul_cancel _ hE, one_mul]
  rw [← key, mul_sub, sub_mul, ← hc, e1, e2]

/-- **The unitary logarithm estimate of I-3-15** (YM3_main.tex L1416–1420, proof L1485–1494): for
unitaries `a`, `b` with `‖a - 1‖, ‖b - 1‖ < 1`, `‖log a - log b‖ ≤ 2 ‖a - b‖`, `log` the
logarithmic series. -/
theorem norm_seriesLog_sub_seriesLog_le_two_mul {a b : A} (ha : a ∈ unitary A)
    (hb : b ∈ unitary A) (ha1 : ‖a - 1‖ < 1) (hb1 : ‖b - 1‖ < 1) :
    ‖seriesLog ℂ a - seriesLog ℂ b‖ ≤ 2 * ‖a - b‖ := by
  set E : A := a - 1 with hE_def
  set F : A := b - 1 with hF_def
  set m : ℝ := max ‖E‖ ‖F‖ with hm_def
  have hm1 : m < 1 := max_lt ha1 hb1
  have hm0 : 0 ≤ m := (norm_nonneg E).trans (le_max_left _ _)
  set R : ℝ := 2 / (1 + m) with hR_def
  have hR1 : 1 < R := (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hRm : R * m < 1 := by
    rw [hR_def, div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  have hRE : R * ‖E‖ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans_lt hRm
  have hRF : R * ‖F‖ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)).trans_lt hRm
  let f : ℝ → A := fun t ↦ seriesLog ℝ (1 + t • E) - seriesLog ℝ (1 + t • F)
  let f' : ℝ → A := fun t ↦
    Ring.inverse (1 + t • E) * E - Ring.inverse (1 + t • F) * F
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f' t) t := by
    have htR : ‖t‖ < R := by
      rw [Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    exact (hasDerivAt_seriesLog_one_add_smul E (by linarith) hRE htR).sub
      (hasDerivAt_seriesLog_one_add_smul F (by linarith) hRF htR)
  have hf'b (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖f' t‖ ≤ ‖a - b‖ * (4 / (2 - t) ^ 2) := by
    have ht0 := ht.1
    have ht1 := ht.2.le
    have hab : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
    have hEu := isUnit_one_add_smul ha1 hab
    have hFu := isUnit_one_add_smul hb1 hab
    have hEF : E - F = a - b := by rw [hE_def, hF_def]; abel
    have h1 := norm_inverse_one_add_smul_le ha ha1 ht0 ht1
    have h2 := norm_inverse_one_add_smul_le hb hb1 ht0 ht1
    have hpos : 0 < 1 - t / 2 := by linarith
    have he : (1 - t / 2)⁻¹ * (1 - t / 2)⁻¹ = 4 / (2 - t) ^ 2 := by
      field_simp
      ring
    change ‖Ring.inverse (1 + t • E) * E - Ring.inverse (1 + t • F) * F‖ ≤ _
    rw [inverse_mul_sub_inverse_mul hEu hFu, hEF, ← he]
    calc ‖Ring.inverse (1 + t • E) * (a - b) * Ring.inverse (1 + t • F)‖
        ≤ ‖Ring.inverse (1 + t • E)‖ * ‖a - b‖ * ‖Ring.inverse (1 + t • F)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ (1 - t / 2)⁻¹ * ‖a - b‖ * (1 - t / 2)⁻¹ := by gcongr
      _ = ‖a - b‖ * ((1 - t / 2)⁻¹ * (1 - t / 2)⁻¹) := by ring
  let B : ℝ → ℝ := fun t ↦ ‖a - b‖ * (4 * (2 - t)⁻¹ - 2)
  have hB (t : ℝ) (ht : t < 2) : HasDerivAt B (‖a - b‖ * (4 / (2 - t) ^ 2)) t := by
    have h2 : (2 : ℝ) - t ≠ 0 := by linarith
    have hi := ((hasDerivAt_id t).const_sub (2 : ℝ)).inv h2
    have h := ((hi.const_mul 4).sub_const 2).const_mul ‖a - b‖
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := 0) (b := 1)
    (f' := f') (B := B) (B' := fun t ↦ ‖a - b‖ * (4 / (2 - t) ^ 2))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp only [f, B, zero_smul, add_zero, sub_self, norm_zero, sub_zero]; norm_num)
    (fun t ht ↦ (hB t (by linarith [ht.2])).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (by linarith [ht.2])).hasDerivWithinAt) hf'b
    (right_mem_Icc.2 zero_le_one)
  have hf1 : f 1 = seriesLog ℂ a - seriesLog ℂ b := by
    simp only [f, one_smul, hE_def, hF_def, add_sub_cancel, seriesLog_restrictScalars]
  rw [hf1] at hbound
  refine hbound.trans (le_of_eq ?_)
  simp only [B]
  norm_num
  ring

end CStarRing
