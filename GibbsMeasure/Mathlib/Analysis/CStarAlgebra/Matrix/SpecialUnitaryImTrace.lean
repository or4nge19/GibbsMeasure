/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal

/-!
# Special unitary matrices near `1` whose trace is not real

The trace of the imaginary part of a complex square matrix is the imaginary part of its trace
(`Matrix.trace_imaginaryPart`). With three distinct colours there is, within any distance of `1`
in the `L²` operator norm, a special unitary matrix whose trace has positive imaginary part
(`Matrix.specialUnitaryGroup.exists_norm_sub_one_le_and_im_trace_pos`).
-/

@[expose] public section

open Complex ComplexStarModule
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The trace of the imaginary part `ℑ a = (a - a⋆) / 2i` is the imaginary part of the trace. -/
theorem trace_imaginaryPart (a : Matrix n n ℂ) :
    trace (ℑ a : Matrix n n ℂ) = ((trace a).im : ℂ) := by
  rw [imaginaryPart_apply_coe, trace_smul, trace_smul, trace_sub, star_eq_conjTranspose,
    trace_conjTranspose]
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

end Matrix

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A special unitary matrix near `1` with non-real trace**: for three distinct colours `i, j, k`
and `η > 0` there is `u = diag(e^{it}, e^{it}, e^{-2it}, 1, …)` in `SU(n)` with `‖u - 1‖ ≤ η`
and `0 < Im tr u`. -/
theorem exists_norm_sub_one_le_and_im_trace_pos {i j k : n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {η : ℝ} (hη : 0 < η) :
    ∃ u : specialUnitaryGroup n ℂ, ‖(u : Matrix n n ℂ) - 1‖ ≤ η ∧
      0 < (trace (u : Matrix n n ℂ)).im := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 (η / 2) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ lt_min one_pos (half_pos hη)
  have ht1 : t ≤ 1 := ht ▸ min_le_left _ _
  have htη : t ≤ η / 2 := ht ▸ min_le_right _ _
  obtain ⟨a, ha⟩ : ∃ a, a = expI (tracelessSelfAdjoint.diagonalSub i k t) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = expI (tracelessSelfAdjoint.diagonalSub j k t) := ⟨_, rfl⟩
  refine ⟨a * b, ?_, ?_⟩
  · have hna : ‖(a : Matrix n n ℂ) - 1‖ ≤ t := by
      have h := tracelessSelfAdjoint.norm_expI_diagonalSub_sub_one_le i k t
      rwa [← ha, abs_of_pos ht0] at h
    have hnb : ‖(b : Matrix n n ℂ) - 1‖ ≤ t := by
      have h := tracelessSelfAdjoint.norm_expI_diagonalSub_sub_one_le j k t
      rwa [← hb, abs_of_pos ht0] at h
    have hu : ‖(a : Matrix n n ℂ) * ((b : Matrix n n ℂ) - 1)‖ = ‖(b : Matrix n n ℂ) - 1‖ :=
      CStarRing.norm_coe_unitary_mul ⟨(a : Matrix n n ℂ), (mem_specialUnitaryGroup_iff.1 a.2).1⟩ _
    have e : ((a * b : specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
        (a : Matrix n n ℂ) * ((b : Matrix n n ℂ) - 1) + ((a : Matrix n n ℂ) - 1) := by
      rw [Submonoid.coe_mul, mul_sub, mul_one]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [hu]
    linarith
  · have hcoe : ((a * b : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = diagonal fun m ↦
        Complex.exp (I * (((Pi.single i t - Pi.single k t : n → ℝ) m : ℝ) : ℂ)) *
          Complex.exp (I * (((Pi.single j t - Pi.single k t : n → ℝ) m : ℝ) : ℂ)) := by
      rw [Submonoid.coe_mul, ha, hb, tracelessSelfAdjoint.coe_expI_diagonalSub,
        tracelessSelfAdjoint.coe_expI_diagonalSub, diagonal_mul_diagonal]
    have hθ (m : n) : (Complex.exp (I * (((Pi.single i t - Pi.single k t : n → ℝ) m : ℝ) : ℂ)) *
        Complex.exp (I * (((Pi.single j t - Pi.single k t : n → ℝ) m : ℝ) : ℂ))).im =
        (if m = i then Real.sin t else 0) + (if m = j then Real.sin t else 0) +
          (if m = k then -Real.sin (2 * t) else 0) := by
      rw [← Complex.exp_add, ← mul_add, mul_comm I, ← Complex.ofReal_add,
        Complex.exp_ofReal_mul_I_im]
      by_cases hmi : m = i
      · subst hmi
        simp [hij, hik]
      · by_cases hmj : m = j
        · subst hmj
          simp [hmi, hjk]
        · by_cases hmk : m = k
          · subst hmk
            have e : (((Pi.single i t - Pi.single m t : n → ℝ) m : ℝ) +
                ((Pi.single j t - Pi.single m t : n → ℝ) m : ℝ)) = -(2 * t) := by
              simp only [Pi.sub_apply, Pi.single_apply, hmi, hmj, ↓reduceIte]
              ring
            rw [e, Real.sin_neg]
            simp [hmi, hmj]
          · simp [hmi, hmj, hmk]
    rw [hcoe, trace_diagonal, Complex.im_sum]
    simp only [hθ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.two_le_pi])
    have hcos : Real.cos t < 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi]) ht0
      rwa [Real.cos_zero] at h
    have hp : 0 < Real.sin t * (1 - Real.cos t) := mul_pos hsin (sub_pos.2 hcos)
    have key : Real.sin t + Real.sin t + -Real.sin (2 * t) =
        2 * (Real.sin t * (1 - Real.cos t)) := by
      rw [Real.sin_two_mul]
      ring
    rw [key]
    exact mul_pos two_pos hp

end Matrix.specialUnitaryGroup

/-- info:
'Matrix.trace_imaginaryPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.trace_imaginaryPart

/-- info:
'Matrix.specialUnitaryGroup.exists_norm_sub_one_le_and_im_trace_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_norm_sub_one_le_and_im_trace_pos
