/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.NondegenerateSpecialUnitary
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# Small logarithms of special unitary matrices

The Lie algebra of `SU(n)` near `1`, read through the exponential: a small matrix whose
exponential is special unitary is skew-Hermitian and traceless, and conversely.

* `Matrix.star_eq_neg_and_trace_eq_zero_of_exp_mem_specialUnitaryGroup`: if `exp X ∈ SU(n)`,
  `‖X‖ ≤ 1 / 4` and `n ‖X‖ < 2π`, then `X⋆ = -X` and `tr X = 0`
  (`NormedSpace.star_eq_neg_of_exp_mem_unitary`,
  `Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup`).
* `Matrix.star_eq_self_and_trace_eq_zero_of_exp_I_smul_mem_specialUnitaryGroup`: the same read on
  `X = i Y`: `Y` is Hermitian and traceless.
* `Matrix.exp_mem_specialUnitaryGroup_of_star_eq_neg`: the converse, `exp X ∈ SU(n)` for `X`
  skew-Hermitian and traceless, of any size.
* `Matrix.exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup`: on a ball about `1`, the local
  logarithm `NormedSpace.localLog` of an element of `SU(n)` is skew-Hermitian and traceless.
* `Matrix.star_eq_self_and_trace_eq_zero_of_exp_I_smul_eq`: a small `Y` with
  `exp (i Y) = exp (-a) g exp b`, `g ∈ SU(n)` and `a`, `b` skew-Hermitian traceless, is Hermitian
  and traceless (the shape of a normalised average).

See also the existing lemmas these overlap (a collapse onto one statement each is staged for a
later batch): `NormedSpace.star_eq_neg_of_exp_mem_unitary` with
`Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup` (the first item);
`Matrix.exp_I_smul_mem_specialUnitaryGroup` (the third, in Hermitian form);
`NormedSpace.eventually_localLog_coe_unitary` with `Matrix.exists_trace_argSelfAdjoint_eq_zero`
(the fourth).
-/

@[expose] public section

open NormedSpace Filter Topology
open Complex (I)
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A small logarithm of a special unitary matrix is skew-Hermitian and traceless**: if
`exp X ∈ SU(n)`, `‖X‖ ≤ 1 / 4` and `n ‖X‖ < 2π`, then `X⋆ = -X` and `tr X = 0`. See also
`NormedSpace.star_eq_neg_of_exp_mem_unitary` and
`Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup`, of which it is the conjunction. -/
theorem star_eq_neg_and_trace_eq_zero_of_exp_mem_specialUnitaryGroup {X : Matrix n n ℂ}
    (hX : ‖X‖ ≤ 1 / 4) (hs : Fintype.card n * ‖X‖ < 2 * Real.pi)
    (hu : exp X ∈ specialUnitaryGroup n ℂ) : star X = -X ∧ X.trace = 0 := by
  refine ⟨star_eq_neg_of_exp_mem_unitary hX (mem_specialUnitaryGroup_iff.1 hu).1, ?_⟩
  have hIY : I • (-(I • X)) = X := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hn : ‖-(I • X)‖ = ‖X‖ := by rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have h := trace_eq_zero_of_exp_mem_specialUnitaryGroup (Y := -(I • X)) (by rw [hIY]; exact hu)
    (by rw [hn]; exact hs)
  rw [trace_neg, trace_smul, neg_eq_zero, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero

/-- **A small Hermitian logarithm**: if `exp (i Y) ∈ SU(n)`, `‖Y‖ ≤ 1 / 4` and `n ‖Y‖ < 2π`, then
`Y` is Hermitian and traceless. -/
theorem star_eq_self_and_trace_eq_zero_of_exp_I_smul_mem_specialUnitaryGroup
    {Y : Matrix n n ℂ} (hY : ‖Y‖ ≤ 1 / 4) (hs : Fintype.card n * ‖Y‖ < 2 * Real.pi)
    (hu : exp (I • Y) ∈ specialUnitaryGroup n ℂ) : star Y = Y ∧ Y.trace = 0 := by
  have hn : ‖I • Y‖ = ‖Y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  obtain ⟨h1, h2⟩ := star_eq_neg_and_trace_eq_zero_of_exp_mem_specialUnitaryGroup (X := I • Y)
    (hn ▸ hY) (hn ▸ hs) hu
  have hI : star I = -I := Complex.conj_I
  refine ⟨?_, ?_⟩
  · rw [star_smul, hI, neg_smul] at h1
    exact smul_right_injective (Matrix n n ℂ) Complex.I_ne_zero (neg_injective h1)
  · rw [trace_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero

/-- **The exponential of a skew-Hermitian traceless matrix is special unitary**, of any size. See
also `Matrix.exp_I_smul_mem_specialUnitaryGroup` (the same in Hermitian form). -/
theorem exp_mem_specialUnitaryGroup_of_star_eq_neg {X : Matrix n n ℂ} (hX : star X = -X)
    (htr : X.trace = 0) : exp X ∈ specialUnitaryGroup n ℂ := by
  have hIY : I • (-(I • X)) = X := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hI : star I = -I := Complex.conj_I
  have hH : star (-(I • X)) = -(I • X) := by
    rw [star_neg, star_smul, hX, hI, smul_neg, neg_smul, neg_neg]
  rw [← hIY]
  exact exp_I_smul_mem_specialUnitaryGroup hH (by rw [trace_neg, trace_smul, htr, smul_zero,
    neg_zero])

/-- **On a ball about `1` the local logarithm of `SU(n)` is skew-Hermitian and traceless**: there is
`δ > 0` such that for `u ∈ SU(n)` with `‖u - 1‖ < δ`, `X = localLog u` has `X⋆ = -X`, `tr X = 0`
and `exp X = u`. See also `NormedSpace.eventually_localLog_coe_unitary` and
`Matrix.exists_trace_argSelfAdjoint_eq_zero`. -/
theorem exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup :
    ∃ δ > 0, ∀ u : Matrix n n ℂ, u ∈ specialUnitaryGroup n ℂ → ‖u - 1‖ < δ →
      star (localLog ℂ (Matrix n n ℂ) u) = -localLog ℂ (Matrix n n ℂ) u ∧
        (localLog ℂ (Matrix n n ℂ) u).trace = 0 ∧ exp (localLog ℂ (Matrix n n ℂ) u) = u := by
  obtain ⟨han, h0, -, -, hright⟩ := localLog_spec ℂ (Matrix n n ℂ)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (4 * (Fintype.card n + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hsmall : ∀ᶠ u in 𝓝 (1 : Matrix n n ℂ), ‖localLog ℂ (Matrix n n ℂ) u‖ < ε := by
    have hc : Tendsto (localLog ℂ (Matrix n n ℂ)) (𝓝 1) (𝓝 0) := by
      have := han.continuousAt.tendsto
      rwa [h0] at this
    exact hc.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hε0))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hright.and hsmall)
  refine ⟨δ, hδ, fun u hu hu1 ↦ ?_⟩
  obtain ⟨hexp, hX⟩ := hδ' (y := u) (by rw [dist_eq_norm]; exact hu1)
  have hc0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hε4 : ε ≤ 1 / 4 := by
    rw [hε]
    gcongr
    linarith
  have hεn : (Fintype.card n : ℝ) * ε ≤ 1 / 4 := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hs : (Fintype.card n : ℝ) * ‖localLog ℂ (Matrix n n ℂ) u‖ < 2 * Real.pi := by
    have h1 : (Fintype.card n : ℝ) * ‖localLog ℂ (Matrix n n ℂ) u‖ ≤ Fintype.card n * ε :=
      mul_le_mul_of_nonneg_left hX.le hc0
    linarith [Real.two_le_pi]
  obtain ⟨h1, h2⟩ := star_eq_neg_and_trace_eq_zero_of_exp_mem_specialUnitaryGroup
    (hX.le.trans hε4) hs (by rw [hexp]; exact hu)
  exact ⟨h1, h2, hexp⟩

/-- **A small logarithm of a normalised special unitary product is Hermitian and traceless**: if
`exp (i Y) = exp (-a) g exp b` with `g ∈ SU(n)`, `a`, `b` skew-Hermitian and traceless,
`‖Y‖ ≤ 1 / 4` and `n ‖Y‖ < 2π`, then `Y` is Hermitian and traceless. -/
theorem star_eq_self_and_trace_eq_zero_of_exp_I_smul_eq {Y a b g : Matrix n n ℂ}
    (hY : ‖Y‖ ≤ 1 / 4) (hs : Fintype.card n * ‖Y‖ < 2 * Real.pi) (ha : star a = -a)
    (hta : a.trace = 0) (hb : star b = -b) (htb : b.trace = 0) (hg : g ∈ specialUnitaryGroup n ℂ)
    (h : exp (I • Y) = exp (-a) * g * exp b) : star Y = Y ∧ Y.trace = 0 := by
  refine star_eq_self_and_trace_eq_zero_of_exp_I_smul_mem_specialUnitaryGroup hY hs ?_
  rw [h]
  refine mul_mem (mul_mem (exp_mem_specialUnitaryGroup_of_star_eq_neg ?_ ?_) hg)
    (exp_mem_specialUnitaryGroup_of_star_eq_neg hb htb)
  · rw [star_neg, ha]
  · rw [trace_neg, hta, neg_zero]

end Matrix
