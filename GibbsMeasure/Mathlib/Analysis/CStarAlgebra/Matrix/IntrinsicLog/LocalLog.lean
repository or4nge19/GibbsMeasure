/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Injective
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.NearOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# Near `1` the intrinsic logarithm of `SU(n)` is the local logarithm

The intrinsic logarithm `Matrix.intrinsicLog` of `SU(n)` (the inverse of `Y ↦ exp (i Y)` on the
traceless self-adjoint matrices with eigenvalue spread `< 2π`) and the local logarithm
`NormedSpace.localLog ℂ` (the analytic local inverse of `exp` at `0`) agree near `1`, up to the
factor `i`, for every `n`:

* `Matrix.eventually_I_smul_intrinsicLog_eq_localLog`: near `1`, every `u ∈ SU(n)` has
  `i · log_G u = localLog u`. Proof: `X = localLog u` is small with `exp X = u`; it is
  skew-adjoint (`NormedSpace.star_eq_neg_of_exp_mem_unitary`), so `Y = -i X` is self-adjoint,
  traceless (`Matrix.trace_eq_zero_of_det_exp_eq_one`) and of spectrum in `[-‖Y‖, ‖Y‖]`, hence in
  the intrinsic-logarithm domain, and `log_G u = Y` (`Matrix.intrinsicLog_exp_of_mem`).
* `Matrix.eventually_intrinsicLog_exp_I_smul`: near `0`, every traceless Hermitian `Y` has
  `log_G (exp (i Y)) = Y` (the same, read on the generators); along a line
  `Matrix.eventually_intrinsicLog_exp_I_smul_smul` (witness).

This is the identification used to read the Lie-mean block average ([CA]'s branch (a), which
takes intrinsic logarithms of the loops) near the flat field as an analytic function of the
field, in which the logarithm is `localLog`.
-/

@[expose] public section

open NormedSpace Filter Topology
open Complex (I)
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Near `1` the intrinsic logarithm of `SU(n)` is the local logarithm**, every `n`: for `u`
near `1` in `SU(n)`, `i · log_G u = localLog u`. -/
theorem eventually_I_smul_intrinsicLog_eq_localLog :
    ∀ᶠ u in 𝓝 (1 : Matrix n n ℂ), u ∈ specialUnitaryGroup n ℂ →
      I • (intrinsicLog u : Matrix n n ℂ) = localLog ℂ (Matrix n n ℂ) u := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨han, h0, -, -, hright⟩ := localLog_spec ℂ (Matrix n n ℂ)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (4 * (Fintype.card n + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hsmall : ∀ᶠ u in 𝓝 (1 : Matrix n n ℂ), ‖localLog ℂ (Matrix n n ℂ) u‖ < ε := by
    have hc : Tendsto (localLog ℂ (Matrix n n ℂ)) (𝓝 1) (𝓝 0) := by
      have := han.continuousAt.tendsto
      rwa [h0] at this
    exact hc.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hε0))
  filter_upwards [hright, hsmall] with u hexp hX hu
  rcases isEmpty_or_nonempty n with hn | hn
  · ext i
    exact isEmptyElim i
  obtain ⟨X, hXdef⟩ : ∃ X, X = localLog ℂ (Matrix n n ℂ) u := ⟨_, rfl⟩
  rw [← hXdef] at hexp hX ⊢
  have hc0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hε4 : ε ≤ 1 / 4 := by
    rw [hε]
    gcongr
    linarith
  have hεn : (Fintype.card n : ℝ) * ε ≤ 1 / 4 := by
    rw [hε, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hX4 : ‖X‖ ≤ 1 / 4 := hX.le.trans hε4
  have hskew : star X = -X := star_eq_neg_of_exp_mem_unitary hX4
    (hexp ▸ (mem_specialUnitaryGroup_iff.1 hu).1)
  set Y : Matrix n n ℂ := -(I • X) with hY
  have hI : star I = -I := Complex.conj_I
  have hYs : star Y = Y := by
    rw [hY, star_neg, star_smul, hskew, hI, smul_neg, neg_smul, neg_neg]
  have hIY : I • Y = X := by rw [hY, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hYn : ‖Y‖ = ‖X‖ := by rw [hY, norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hY4 : ‖Y‖ ≤ 1 / 4 := hYn ▸ hX4
  have htr : Y.trace = 0 := by
    refine trace_eq_zero_of_det_exp_eq_one ?_ ?_
    · rw [hIY, hexp]
      exact (mem_specialUnitaryGroup_iff.1 hu).2
    · have h1 : (Fintype.card n : ℝ) * ‖Y‖ ≤ (Fintype.card n : ℝ) * ε := by
        rw [hYn]
        exact mul_le_mul_of_nonneg_left hX.le hc0
      linarith [Real.two_le_pi]
  set Ys : selfAdjoint (Matrix n n ℂ) := ⟨Y, selfAdjoint.mem_iff.2 hYs⟩ with hYsdef
  have hdom : Ys ∈ intrinsicLogDomain n := by
    refine ⟨htr, fun a ha b hb ↦ ?_⟩
    have hab (c : ℝ) (hc : c ∈ spectrum ℝ (Ys : Matrix n n ℂ)) : |c| ≤ 1 / 4 :=
      (by simpa using spectrum.norm_le_norm_of_mem hc : |c| ≤ ‖Y‖).trans hY4
    linarith [(abs_le.1 (hab a ha)).2, (abs_le.1 (hab b hb)).1, Real.two_le_pi]
  have hu' : exp (I • (Ys : Matrix n n ℂ)) = u := by
    change exp (I • Y) = u
    rw [hIY, hexp]
  have hlog : intrinsicLog u = Ys := (congrArg intrinsicLog hu'.symm).trans
    (intrinsicLog_exp_of_mem hdom)
  rw [hlog]
  exact hIY

/-- **Near `0` the intrinsic logarithm of `exp (i Y)` is `Y`**, every `n`, for traceless
Hermitian `Y`. -/
theorem eventually_intrinsicLog_exp_I_smul :
    ∀ᶠ Y in 𝓝 (0 : Matrix n n ℂ), star Y = Y → Y.trace = 0 →
      (intrinsicLog (exp (I • Y)) : Matrix n n ℂ) = Y := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hcont : Continuous fun Y : Matrix n n ℂ ↦ I • Y := continuous_const_smul I
  have hT : Tendsto (fun Y : Matrix n n ℂ ↦ I • Y) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hE : Tendsto (fun Y : Matrix n n ℂ ↦ exp (I • Y)) (𝓝 0) (𝓝 1) := by
    have h := (exp_continuous.comp hcont).tendsto (0 : Matrix n n ℂ)
    simpa [Function.comp_def] using h
  filter_upwards [hE.eventually eventually_I_smul_intrinsicLog_eq_localLog,
    hT.eventually (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1] with Y h₁ h₂ hY htr
  have hSU : exp (I • Y) ∈ specialUnitaryGroup n ℂ :=
    exp_I_smul_mem_specialUnitaryGroup hY htr
  have h := (h₁ hSU).trans h₂
  exact smul_right_injective (Matrix n n ℂ) Complex.I_ne_zero h

/-- **Witness of `eventually_intrinsicLog_exp_I_smul` along a line**: for every traceless Hermitian
`Y₀` (e.g. `diag (1, -1)`), `log_G (exp (i t Y₀)) = t Y₀` for all real `t` near `0`; for `Y₀ ≠ 0`
and `t ≠ 0` these are non-trivial points of `SU(n)`. -/
theorem eventually_intrinsicLog_exp_I_smul_smul {Y₀ : Matrix n n ℂ} (hY₀ : star Y₀ = Y₀)
    (htr : Y₀.trace = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (intrinsicLog (exp (I • (t • Y₀))) : Matrix n n ℂ) = t • Y₀ := by
  have hT : Tendsto (fun t : ℝ ↦ t • Y₀) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const Y₀
  filter_upwards [hT.eventually eventually_intrinsicLog_exp_I_smul] with t ht
  refine ht ?_ ?_
  · rw [star_smul, hY₀, star_trivial]
  · rw [trace_smul, htr, smul_zero]

end Matrix
