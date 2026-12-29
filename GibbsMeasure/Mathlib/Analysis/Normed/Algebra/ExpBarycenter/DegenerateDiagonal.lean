/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateUnitary

/-!
# Degenerate diagonal barycenters in `sl(2, ℂ)` are not isolated

T. Bałaban, CMP 109 (1987), (0.10): the mean of a family of `SU(2)` is a solution `V` of
`∑ j, log (U j V⁻¹) = 0` in `SL(2, ℂ)`. For a diagonal family
`U j = diag (exp λ_j, exp (-λ_j))` with `∑ j, λ_j = 0`, the identity `1` is a barycenter in
`sl(2, ℂ)` with logarithms `diag (λ_j, -λ_j)`. The exponential of an upper-triangular perturbation
of a diagonal matrix is exactly affine in the perturbation
(`Matrix.exp_diagonal_add_smul_single_fin_two`), so if

  `∑ j, 2 λ_j / (1 - exp (-2 λ_j)) = 0`,

every `1 + t E₁₂`, `t ∈ ℂ`, is a barycenter in `sl(2, ℂ)` with logarithms
`diag (λ_j, -λ_j) + t c_j E₁₂` (`Matrix.isLieExpBarycenter_sl_one_add_smul_single_fin_two`). Hence
the barycenter `1` is the only one within NO radius exceeding the norms of its logarithms
(`Matrix.exists_isLieExpBarycenter_sl_ne_one_fin_two`): such a degenerate diagonal barycenter is
never the mean within such a radius; if the logarithms have norm `< π` it is never the Lie mean
(`Matrix.lieExpMean_ne_one_fin_two`: within a radius `r ≤ π` every logarithm in `sl(2, ℂ)` of
the family at `1` is `diag (λ_j, -λ_j)`, `Matrix.eq_of_exp_eq_of_trace_eq_zero_fin_two`, so `r`
exceeds their norms). For purely imaginary `λ_j` the family is in `SU(2)`
(`Matrix.diagonal_exp_mem_specialUnitaryGroup_fin_two`). Witness of the hypotheses: the antipodal
pair `(diag (i, -i), diag (-i, i))` (`Matrix.antipodal_hypotheses_fin_two`).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

/-- **The exponential of an upper-triangular perturbation of a diagonal `2 × 2` matrix** is
affine in the perturbation: for `a ≠ b`,
`exp (diag (a, b) + s E₁₂) = diag (exp a, exp b) + s (exp b - exp a) / (b - a) E₁₂` (conjugate by
`1 + s / (b - a) E₁₂`, `Matrix.exp_conj`, `Matrix.exp_diagonal`). -/
theorem exp_diagonal_add_smul_single_fin_two {a b : ℂ} (hab : a ≠ b) (s : ℂ) :
    exp (diagonal ![a, b] + s • single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) =
      diagonal ![Complex.exp a, Complex.exp b] +
        (s * ((Complex.exp b - Complex.exp a) / (b - a))) • single (0 : Fin 2) (1 : Fin 2) 1 := by
  have hb : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  set P : Matrix (Fin 2) (Fin 2) ℂ := 1 + (s / (b - a)) • single 0 1 1 with hP
  set Q : Matrix (Fin 2) (Fin 2) ℂ := 1 - (s / (b - a)) • single 0 1 1 with hQ
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, single_apply]
  have hPinv : P⁻¹ = Q := inv_eq_left_inv hQP
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).2 (by simp [P, det_fin_two])
  have hconj : P * diagonal ![a, b] * P⁻¹ = diagonal ![a, b] + s • single 0 1 1 := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, single_apply,
      diagonal_apply]
    field_simp
    ring
  rw [← hconj, exp_conj P _ hPu, exp_diagonal, hPinv, Pi.exp_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, single_apply,
    diagonal_apply, ← Complex.exp_eq_exp_ℂ]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

/-- **A complex line of barycenters through a degenerate diagonal one**: if
`exp (-2 λ_j) ≠ 1`, `∑ j, λ_j = 0` and `∑ j, 2 λ_j / (1 - exp (-2 λ_j)) = 0`, then for every
`t ∈ ℂ` the matrix `1 + t E₁₂` is a barycenter in `sl(2, ℂ)` of the family
`diag (exp λ_j, exp (-λ_j))`, with the traceless logarithms
`diag (λ_j, -λ_j) + t c_j E₁₂`, `c_j = -2 λ_j / (1 - exp (-2 λ_j))`, summing to `0`
(`exp_diagonal_add_smul_single_fin_two`). -/
theorem isLieExpBarycenter_sl_one_add_smul_single_fin_two (lam : ι → ℂ)
    (hlam : ∀ j, Complex.exp (-(2 * lam j)) ≠ 1) (hsum : ∑ j, lam j = 0)
    (hdeg : ∑ j, 2 * lam j / (1 - Complex.exp (-(2 * lam j))) = 0) (t : ℂ) :
    (∀ j, diagonal ![lam j, -lam j] + (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
        single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ∈
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) ∧
      (∀ j, diagonal ![Complex.exp (lam j), Complex.exp (-lam j)] =
        exp (diagonal ![lam j, -lam j] + (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
          single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) * (1 + t • single (0 : Fin 2) (1 : Fin 2) 1)) ∧
      ∑ j, (diagonal ![lam j, -lam j] + (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
        single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) = 0 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · change _ ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
    rw [LinearMap.mem_ker, traceLinearMap_apply]
    simp
  · have hD : 1 - Complex.exp (-(2 * lam j)) ≠ 0 := sub_ne_zero.2 (hlam j).symm
    have h0 : lam j ≠ 0 := fun h ↦ hlam j (by simp [h])
    have hab : lam j ≠ -lam j := fun h ↦ h0 (by linear_combination h / 2)
    have h2 : Complex.exp (-(2 * lam j)) = Complex.exp (-lam j) * Complex.exp (-lam j) := by
      rw [← Complex.exp_add]
      ring_nf
    have hE1 : Complex.exp (lam j) = (Complex.exp (-lam j))⁻¹ := by rw [Complex.exp_neg, inv_inv]
    have hE2 : Complex.exp (-lam j) ≠ 0 := Complex.exp_ne_zero _
    have hD2 : 1 - Complex.exp (-lam j) ^ 2 ≠ 0 := by rw [sq, ← h2]; exact hD
    rw [exp_diagonal_add_smul_single_fin_two hab, h2, hE1]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, single_apply,
        diagonal_apply]
    field_simp
    ring
  · have hc : ∑ j, t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j)))) = 0 := by
      rw [← Finset.mul_sum]
      simp only [neg_div, Finset.sum_neg_distrib, hdeg, neg_zero, mul_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, hsum, hc]

/-- **A degenerate diagonal barycenter is the only one within no radius containing its
logarithms**: under the hypotheses of `isLieExpBarycenter_sl_one_add_smul_single_fin_two`, for
every `r` exceeding the norms of the logarithms `diag (λ_j, -λ_j)`, `1` is a barycenter in
`sl(2, ℂ)` within `r` of the family `diag (exp λ_j, exp (-λ_j))`, and so is some `W ≠ 1` (the
barycenter `1 + t E₁₂` for a small `t ≠ 0`). -/
theorem exists_isLieExpBarycenter_sl_ne_one_fin_two (lam : ι → ℂ)
    (hlam : ∀ j, Complex.exp (-(2 * lam j)) ≠ 1) (hsum : ∑ j, lam j = 0)
    (hdeg : ∑ j, 2 * lam j / (1 - Complex.exp (-(2 * lam j))) = 0) {r : ℝ}
    (hr : ∀ j, ‖(diagonal ![lam j, -lam j] : Matrix (Fin 2) (Fin 2) ℂ)‖ < r) :
    IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
        (fun j ↦ diagonal ![Complex.exp (lam j), Complex.exp (-lam j)]) 1 ∧
      ∃ W ≠ 1, IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
        (fun j ↦ diagonal ![Complex.exp (lam j), Complex.exp (-lam j)]) W := by
  have hline := isLieExpBarycenter_sl_one_add_smul_single_fin_two lam hlam hsum hdeg
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, ‖diagonal ![lam j, -lam j] +
      (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
        single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)‖ < r := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hc : Continuous fun t : ℂ ↦ ‖diagonal ![lam j, -lam j] +
        (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
          single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)‖ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr j)
  have hbar (t : ℂ) (ht : ∀ j, ‖diagonal ![lam j, -lam j] +
      (t * (-(2 * lam j) / (1 - Complex.exp (-(2 * lam j))))) •
        single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)‖ < r) :
      IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule r
        (fun j ↦ diagonal ![Complex.exp (lam j), Complex.exp (-lam j)])
        (1 + t • single (0 : Fin 2) (1 : Fin 2) 1) :=
    ⟨_, (hline t).1, ht, (hline t).2.1, (hline t).2.2⟩
  refine ⟨?_, ?_⟩
  · have h := hbar 0 hev.self_of_nhds
    have e : (1 : Matrix (Fin 2) (Fin 2) ℂ) + (0 : ℂ) • single (0 : Fin 2) (1 : Fin 2) 1 = 1 := by
      simp
    rwa [e] at h
  · obtain ⟨t, ht, ht0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    refine ⟨1 + t • single (0 : Fin 2) (1 : Fin 2) 1, fun h ↦ ht0 ?_, hbar t ht⟩
    have h01 := congrFun (congrFun h 0) 1
    simpa [single_apply] using h01

/-- **The diagonal families of the lemma are in `SU(2)`** when every `λ_j` is purely imaginary:
`diag (exp (i a), exp (-(i a)))` is special unitary for real `a`. -/
theorem diagonal_exp_mem_specialUnitaryGroup_fin_two (a : ℝ) :
    diagonal ![Complex.exp (a * Complex.I), Complex.exp (-(a * Complex.I))] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h1 : Complex.exp (a * Complex.I) * Complex.exp (-(a * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [h1]⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Complex.exp_conj, ← Complex.exp_add, Complex.conj_ofReal]

/-- **A degenerate diagonal barycenter with logarithms of norm `< π` is never the Lie mean**:
under the hypotheses of `exists_isLieExpBarycenter_sl_ne_one_fin_two`, if
`‖diag (λ_j, -λ_j)‖ < π` for every `j`, the family `diag (exp λ_j, exp (-λ_j))` has no Lie mean
`1` in `sl(2, ℂ)`. If `1` were the unique barycenter within `r`, its logarithms within `r` would
be `diag (λ_j, -λ_j)` when `r ≤ π` (`exp` is injective on the traceless matrices of norm `< π`,
`eq_of_exp_eq_of_trace_eq_zero_fin_two`), so `r` exceeds their norms in every case, and a second
barycenter within `r` exists (`exists_isLieExpBarycenter_sl_ne_one_fin_two`). -/
theorem lieExpMean_ne_one_fin_two (lam : ι → ℂ) (hlam : ∀ j, Complex.exp (-(2 * lam j)) ≠ 1)
    (hsum : ∑ j, lam j = 0) (hdeg : ∑ j, 2 * lam j / (1 - Complex.exp (-(2 * lam j))) = 0)
    (hπ : ∀ j, ‖(diagonal ![lam j, -lam j] : Matrix (Fin 2) (Fin 2) ℂ)‖ < Real.pi)
    (hD : (fun j ↦ diagonal ![Complex.exp (lam j), Complex.exp (-lam j)]) ∈
      lieExpMeanDomain (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) :
    lieExpMean (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule
      (fun j ↦ diagonal ![Complex.exp (lam j), Complex.exp (-lam j)]) ≠ 1 := by
  obtain ⟨r, V, hV, hu⟩ := hD
  rw [lieExpMean_eq_of_unique hV hu]
  rintro rfl
  obtain ⟨X', hX', hX'r, hUV', -⟩ := hV
  have htr (Y : Matrix (Fin 2) (Fin 2) ℂ)
      (hY : Y ∈ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) : Y.trace = 0 := by
    have h2 : Y ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := hY
    rwa [LinearMap.mem_ker, traceLinearMap_apply] at h2
  have hr (j : ι) : ‖(diagonal ![lam j, -lam j] : Matrix (Fin 2) (Fin 2) ℂ)‖ < r := by
    rcases lt_or_ge Real.pi r with hrπ | hrπ
    · exact (hπ j).trans hrπ
    have he : exp (X' j) = exp (diagonal ![lam j, -lam j]) := by
      have h1 := hUV' j
      rw [mul_one] at h1
      rw [← h1, exp_diagonal, Pi.exp_def]
      refine congrArg diagonal (funext fun i ↦ ?_)
      fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
    have hdtr : (diagonal ![lam j, -lam j] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
      simp [trace_diagonal, Fin.sum_univ_two]
    rw [← eq_of_exp_eq_of_trace_eq_zero_fin_two (htr _ (hX' j)) hdtr
      ((hX'r j).trans_le hrπ) (hπ j) he]
    exact hX'r j
  obtain ⟨-, W, hW1, hW⟩ := exists_isLieExpBarycenter_sl_ne_one_fin_two lam hlam hsum hdeg hr
  exact hW1 (hu W hW)

/-- **Witness: the antipodal pair.** For `λ = (π i / 2, -(π i / 2))` (the family
`(diag (i, -i), diag (-i, i))` of `SU(2)`, `diagonal_exp_mem_specialUnitaryGroup_fin_two`), the
hypotheses of `exists_isLieExpBarycenter_sl_ne_one_fin_two` hold: `exp (-2 λ_j) = -1`,
`∑ j, λ_j = 0`, and `∑ j, 2 λ_j / (1 - exp (-2 λ_j)) = (π i - π i) / 2 = 0`. -/
theorem antipodal_hypotheses_fin_two :
    (∀ j, Complex.exp (-(2 * ![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j))
        ≠ 1) ∧
      ∑ j, ![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j = 0 ∧
      ∑ j, 2 * ![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j /
        (1 - Complex.exp (-(2 * ![(Real.pi : ℂ) / 2 * Complex.I,
          -((Real.pi : ℂ) / 2 * Complex.I)] j))) = 0 := by
  have e1 : Complex.exp (-(2 * ((Real.pi : ℂ) / 2 * Complex.I))) = -1 := by
    rw [show -(2 * ((Real.pi : ℂ) / 2 * Complex.I)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have e2 : Complex.exp (-(2 * -((Real.pi : ℂ) / 2 * Complex.I))) = -1 := by
    rw [show -(2 * -((Real.pi : ℂ) / 2 * Complex.I)) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hn : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    · change Complex.exp (-(2 * ((Real.pi : ℂ) / 2 * Complex.I))) ≠ 1
      rw [e1]
      exact hn
    · change Complex.exp (-(2 * -((Real.pi : ℂ) / 2 * Complex.I))) ≠ 1
      rw [e2]
      exact hn
  · simp [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e1, e2]
    ring

/-- **Witness at the source instance: the antipodal pair has no Lie mean `1`.** The family
`(diag (i, -i), diag (-i, i))` of `SU(2)` (`λ = (π i / 2, -(π i / 2))`, logarithms of norm
`π / 2 < π`) has the degenerate barycenter `1` (`antipodal_hypotheses_fin_two`), which is not its
Lie mean (`lieExpMean_ne_one_fin_two`). -/
theorem lieExpMean_ne_one_antipodal_fin_two
    (hD : (fun j ↦ diagonal
      ![Complex.exp (![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j),
        Complex.exp (-![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j)]) ∈
      lieExpMeanDomain (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule) :
    lieExpMean (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (fun j ↦ diagonal
      ![Complex.exp (![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j),
        Complex.exp (-![(Real.pi : ℂ) / 2 * Complex.I, -((Real.pi : ℂ) / 2 * Complex.I)] j)]) ≠
      1 := by
  obtain ⟨h1, h2, h3⟩ := antipodal_hypotheses_fin_two
  refine lieExpMean_ne_one_fin_two _ h1 h2 h3 (fun j ↦ ?_) hD
  rw [l2_opNorm_diagonal, pi_norm_lt_iff Real.pi_pos]
  have hπ : ‖(Real.pi : ℂ) / 2 * Complex.I‖ < Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, Complex.norm_ofNat]
    linarith [Real.pi_pos]
  intro i
  fin_cases j <;> fin_cases i <;> simpa using hπ

end Matrix
