/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Inverse
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ExpInjective
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The intrinsic logarithm of `SU(n)` inverts `exp (i ·)` on its domain, for every `n`

[CA] I:L823 (`theorem_0_complete_account_raw_I.tex` @5d883a6): `Y ↦ exp (i Y)` is injective on the
traceless self-adjoint matrices whose largest and smallest eigenvalues differ by less than `2π`
(`Matrix.intrinsicLogDomain`).

* `Matrix.exists_norm_sub_smul_one_lt_pi_of_mem_intrinsicLogDomain`: an element of the domain is
  within `π` of the multiple of `1` by the midpoint of its extreme eigenvalues;
* `Matrix.injOn_intrinsicLogDomain`: **the injectivity**. If `exp (i Y) = exp (i Y')` on the
  domain, `Y` and `Y'` commute (`selfAdjoint.commute_of_expUnitary_eq`), so `d = Y' - Y` has
  `exp (i d) = 1` and its eigenvalues lie in `2π ℤ`
  (`selfAdjoint.exists_int_of_mem_spectrum_of_expUnitary_eq_one`), all within `2π` of the
  difference of the midpoints, so any two differ by at most one period; they sum to
  `tr Y' - tr Y = 0`, so all of them have one sign, and they vanish;
* `Matrix.intrinsicLog_exp_of_mem`: on the domain the intrinsic logarithm of `exp (i Y)` is `Y`;
* `Matrix.intrinsicLog_unitary_conj`: **covariance**: on the image of the domain, the intrinsic
  logarithm of `g X g⋆` is `g (log X) g⋆` for unitary `g` (the domain is invariant under unitary
  conjugation: trace and spectrum).

This removes the restriction to `n = 2` of `Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`: for
every `n` the intrinsic logarithm is THE inverse of `Y ↦ exp (i Y)` on the domain.
-/

@[expose] public section

open Complex Set selfAdjoint
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **An element of the intrinsic-logarithm domain is within `π` of a multiple of `1`**: of the
midpoint `c` of its extreme eigenvalues, which differ by less than `2π`. -/
theorem exists_norm_sub_smul_one_lt_pi_of_mem_intrinsicLogDomain
    {Y : selfAdjoint (Matrix n n ℂ)} (hY : Y ∈ intrinsicLogDomain n) :
    ∃ c : ℝ, ‖Y - c • (1 : selfAdjoint (Matrix n n ℂ))‖ < Real.pi := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨0, ?_⟩
    have h0 : (Y - (0 : ℝ) • (1 : selfAdjoint (Matrix n n ℂ))) = 0 := Subsingleton.elim _ _
    rw [h0, _root_.norm_zero]
    exact Real.pi_pos
  have hH : (Y : Matrix n n ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.2 Y.2
  obtain ⟨ia, -, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  obtain ⟨ib, -, hib⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  have hab : hH.eigenvalues ib - hH.eigenvalues ia < 2 * Real.pi :=
    hY.2 _ (hH.eigenvalues_mem_spectrum_real ib) _ (hH.eigenvalues_mem_spectrum_real ia)
  refine ⟨(hH.eigenvalues ia + hH.eigenvalues ib) / 2,
    norm_sub_smul_one_lt_of_forall_mem_spectrum Real.pi_pos fun θ hθ ↦ ?_⟩
  rw [hH.spectrum_real_eq_range_eigenvalues] at hθ
  obtain ⟨i, rfl⟩ := hθ
  have h1 : hH.eigenvalues ia ≤ hH.eigenvalues i := by
    rw [← hia]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have h2 : hH.eigenvalues i ≤ hH.eigenvalues ib := by
    rw [← hib]
    exact Finset.le_sup' _ (Finset.mem_univ i)
  rw [abs_lt]
  constructor <;> linarith

/-- **`Y ↦ exp (i Y)` is injective on the intrinsic-logarithm domain** ([CA] I:L823), for every
`n`. If `exp (i Y) = exp (i Y')`, then `Y` and `Y'` commute
(`selfAdjoint.commute_of_expUnitary_eq`), `d = Y' - Y` has `exp (i d) = 1`, its eigenvalues are
in `2π ℤ` and within `2π` of `c' - c` (the midpoints), so they differ pairwise by at most one
period; they sum to `0` (both traces vanish), so they have one sign and vanish. -/
theorem injOn_intrinsicLogDomain :
    InjOn (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ)))
      (intrinsicLogDomain n) := by
  intro Y hY Y' hY' h
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hE : expUnitary Y = expUnitary Y' :=
    Subtype.ext (by simpa only [expUnitary_coe] using h)
  obtain ⟨c, hc⟩ := exists_norm_sub_smul_one_lt_pi_of_mem_intrinsicLogDomain hY
  obtain ⟨c', hc'⟩ := exists_norm_sub_smul_one_lt_pi_of_mem_intrinsicLogDomain hY'
  have hcomm : Commute ((Y' - Y : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)
      (Y : Matrix n n ℂ) := by
    rw [AddSubgroupClass.coe_sub]
    exact (commute_of_expUnitary_eq hc hE).symm.sub_left (Commute.refl _)
  have hd : expUnitary (Y' - Y) = 1 := by
    have h2 : expUnitary Y' = expUnitary (Y' - Y) * expUnitary Y := by
      rw [← hcomm.expUnitary_add, sub_add_cancel]
    rw [← hE] at h2
    exact mul_eq_right.1 h2.symm
  have hH : ((Y' - Y : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.2 (Y' - Y).2
  have hbd : ‖(Y' - Y) - (c' - c) • (1 : selfAdjoint (Matrix n n ℂ))‖ < 2 * Real.pi := by
    have e : (Y' - Y) - (c' - c) • (1 : selfAdjoint (Matrix n n ℂ)) =
        (Y' - c' • (1 : selfAdjoint (Matrix n n ℂ))) - (Y - c • 1) := by
      rw [sub_smul]
      abel
    rw [e]
    linarith [norm_sub_le (Y' - c' • (1 : selfAdjoint (Matrix n n ℂ))) (Y - c • 1)]
  have hev (i : n) : ∃ k : ℤ, hH.eigenvalues i = k * (2 * Real.pi) ∧
      |hH.eigenvalues i - (c' - c)| < 2 * Real.pi := by
    have hi := hH.eigenvalues_mem_spectrum_real i
    obtain ⟨k, hk⟩ := exists_int_of_mem_spectrum_of_expUnitary_eq_one hd hi
    exact ⟨k, hk, (abs_sub_le_norm_sub_smul_one (c' - c) hi).trans_lt hbd⟩
  choose k hk hm using hev
  have hpair (i j : n) : k i - 1 ≤ k j := by
    have h1 := abs_lt.1 (hm i)
    have h2 := abs_lt.1 (hm j)
    have hπ := Real.pi_pos
    have h3 : ((k i : ℝ) - k j) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
      rw [sub_mul, ← hk i, ← hk j]
      linarith
    have h4 : (k i : ℝ) - k j < 2 := lt_of_mul_lt_mul_right h3 (by positivity)
    have h5 : k i - k j < 2 := by exact_mod_cast h4
    omega
  have htr : ∑ i, hH.eigenvalues i = 0 := by
    have h0 : ((Y' - Y : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
      rw [AddSubgroupClass.coe_sub, Matrix.trace_sub, hY.1, hY'.1, sub_zero]
    rw [hH.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum] at h0
    exact RCLike.ofReal_eq_zero.1 h0
  have hzero : hH.eigenvalues = 0 := by
    by_cases hpos : ∃ i, 1 ≤ k i
    · obtain ⟨i, hi⟩ := hpos
      have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ hH.eigenvalues j := fun j _ ↦ by
        have hkj : (0 : ℝ) ≤ k j := by exact_mod_cast (by have := hpair i j; omega : 0 ≤ k j)
        rw [hk j]
        exact mul_nonneg hkj (by positivity)
      funext j
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 htr j (Finset.mem_univ j)
    · simp only [not_exists, not_le] at hpos
      have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ -hH.eigenvalues j := fun j _ ↦ by
        have hkj : (k j : ℝ) ≤ 0 := by exact_mod_cast (by have := hpos j; omega : k j ≤ 0)
        rw [hk j, neg_nonneg]
        exact mul_nonpos_of_nonpos_of_nonneg hkj (by positivity)
      have htr' : ∑ j, -hH.eigenvalues j = 0 := by rw [Finset.sum_neg_distrib, htr, neg_zero]
      funext j
      exact neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 htr' j (Finset.mem_univ j))
  have hd0 : Y' - Y = 0 := Subtype.ext (hH.eigenvalues_eq_zero_iff.1 hzero)
  exact (sub_eq_zero.1 hd0).symm

/-- **On the domain the intrinsic logarithm of `exp (i Y)` is `Y`**, for every `n`
(`injOn_intrinsicLogDomain`). -/
theorem intrinsicLog_exp_of_mem {Y : selfAdjoint (Matrix n n ℂ)} (hY : Y ∈ intrinsicLogDomain n) :
    intrinsicLog (NormedSpace.exp (I • (Y : Matrix n n ℂ))) = Y :=
  injOn_intrinsicLogDomain.leftInvOn_invFunOn hY

/-- **The intrinsic-logarithm domain is invariant under unitary conjugation**: the trace and the
spectrum are (`Matrix.trace_mul_cycle`, `spectrum.units_conjugate`). -/
theorem conj_mem_intrinsicLogDomain {Y : selfAdjoint (Matrix n n ℂ)}
    (hY : Y ∈ intrinsicLogDomain n) (g : unitary (Matrix n n ℂ)) :
    (⟨(g : Matrix n n ℂ) * Y * star (g : Matrix n n ℂ), Y.2.conjugate _⟩ :
      selfAdjoint (Matrix n n ℂ)) ∈ intrinsicLogDomain n := by
  have hs : spectrum ℝ ((g : Matrix n n ℂ) * (Y : Matrix n n ℂ) * star (g : Matrix n n ℂ)) =
      spectrum ℝ (Y : Matrix n n ℂ) :=
    spectrum.units_conjugate (u := Unitary.toUnits g)
  refine ⟨?_, ?_⟩
  · change ((g : Matrix n n ℂ) * (Y : Matrix n n ℂ) * star (g : Matrix n n ℂ)).trace = 0
    rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem g.2, Matrix.one_mul]
    exact hY.1
  · change ∀ a ∈ spectrum ℝ ((g : Matrix n n ℂ) * (Y : Matrix n n ℂ) * star (g : Matrix n n ℂ)),
      ∀ b ∈ spectrum ℝ ((g : Matrix n n ℂ) * (Y : Matrix n n ℂ) * star (g : Matrix n n ℂ)),
        a - b < 2 * Real.pi
    rw [hs]
    exact hY.2

/-- **`exp (i ·)` intertwines unitary conjugation.** -/
theorem exp_I_smul_unitary_conj (g : unitary (Matrix n n ℂ)) (Y : Matrix n n ℂ) :
    NormedSpace.exp (I • ((g : Matrix n n ℂ) * Y * star (g : Matrix n n ℂ))) =
      (g : Matrix n n ℂ) * NormedSpace.exp (I • Y) * star (g : Matrix n n ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [← smul_mul_assoc, ← mul_smul_comm]
  exact NormedSpace.exp_units_conj (Unitary.toUnits g) (I • Y)

/-- **The image of the intrinsic-logarithm domain is invariant under unitary conjugation.** -/
theorem conj_mem_image_intrinsicLogDomain {X : Matrix n n ℂ}
    (hX : X ∈ (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ))) ''
      intrinsicLogDomain n) (g : unitary (Matrix n n ℂ)) :
    (g : Matrix n n ℂ) * X * star (g : Matrix n n ℂ) ∈
      (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ))) ''
        intrinsicLogDomain n := by
  obtain ⟨Y, hY, rfl⟩ := hX
  exact ⟨_, conj_mem_intrinsicLogDomain hY g, exp_I_smul_unitary_conj g Y⟩

/-- **Covariance of the intrinsic logarithm under unitary conjugation**, for every `n`: on the
image of the domain, `log (g X g⋆) = g (log X) g⋆` (`conj_mem_intrinsicLogDomain`,
`intrinsicLog_exp_of_mem`). -/
theorem coe_intrinsicLog_unitary_conj {X : Matrix n n ℂ}
    (hX : X ∈ (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ))) ''
      intrinsicLogDomain n) (g : unitary (Matrix n n ℂ)) :
    (intrinsicLog ((g : Matrix n n ℂ) * X * star (g : Matrix n n ℂ)) : Matrix n n ℂ) =
      (g : Matrix n n ℂ) * (intrinsicLog X : Matrix n n ℂ) * star (g : Matrix n n ℂ) := by
  obtain ⟨hmem, hexp⟩ := intrinsicLog_mem_and_exp hX
  have hconj : (g : Matrix n n ℂ) * X * star (g : Matrix n n ℂ) =
      NormedSpace.exp (I • ((g : Matrix n n ℂ) * (intrinsicLog X : Matrix n n ℂ) *
        star (g : Matrix n n ℂ))) := by
    rw [exp_I_smul_unitary_conj, hexp]
  rw [hconj]
  exact congrArg Subtype.val (intrinsicLog_exp_of_mem (conj_mem_intrinsicLogDomain hmem g))

end Matrix
