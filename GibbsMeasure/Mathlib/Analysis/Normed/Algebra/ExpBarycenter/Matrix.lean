/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The exponential barycenter of special unitary matrices

For the complex `n × n` matrices with the `L²` operator norm (a C⋆-algebra, scope
`Matrix.Norms.L2Operator`), an exponential barycenter within a small radius of a family of special
unitary matrices is special unitary
(`Matrix.eventually_isExpBarycenter_mem_specialUnitaryGroup`; T. Bałaban, CMP 109 (1987), (0.9)
for `G = SU(n)`), and one of a family of complex matrices of determinant `1` has determinant `1`
(`Matrix.eventually_isExpBarycenter_det_eq_one`).

It is unitary (`NormedSpace.eventually_isExpBarycenter_mem_unitary`). If `U j = exp (X j) V` with
`det (U j) = 1`, then `exp (tr (X j)) det V = 1` for every `j` (`Matrix.det_exp`). For small `X j`
the traces lie in the strip `|im| < π`, where `exp` is injective, so they are all equal, and
their sum `tr (∑ j, X j) = 0` forces them to vanish: `det V = 1`. Hence for all small `r` and `ε`
the unitary barycenter `NormedSpace.unitaryExpBarycenter` of special unitary matrices with a
special unitary default is special unitary
(`Matrix.eventually_unitaryExpBarycenter_mem_specialUnitaryGroup`).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Determinant `1` is preserved by the barycenter** (0.9 for `SU(n)`, the determinant part):
for every sufficiently small `r`, an exponential barycenter within `r` of a family of complex
matrices of determinant `1` has determinant `1`. -/
theorem eventually_isExpBarycenter_det_eq_one [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
      (∀ j, (U j).det = 1) → IsExpBarycenter r U V → V.det = 1 := by
  have htr : Continuous fun X : Matrix n n ℂ ↦ X.trace :=
    (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
  have h0 : Tendsto (fun X : Matrix n n ℂ ↦ X.trace) (𝓝 0) (𝓝 0) := by
    simpa using htr.tendsto 0
  obtain ⟨r₁, hr₁, htr₁⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos))
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr U V hU hV
  obtain ⟨X, hX, hUV, hs⟩ := hV
  have hsmall (j : ι) : ‖(X j).trace‖ < Real.pi := by
    have := htr₁ (y := X j) (by simpa using (hX j).trans hr.2)
    simpa using this
  have him (j : ι) : |((X j).trace).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (hsmall j)
  -- `exp (tr X j) * det V = 1` for every `j`
  have hdet (j : ι) : Complex.exp (X j).trace * V.det = 1 := by
    have h := hU j
    rwa [hUV j, det_mul, det_exp, ← Complex.exp_eq_exp_ℂ] at h
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have heq (j : ι) : (X j).trace = (X j₀).trace := by
    have hV0 : V.det ≠ 0 := right_ne_zero_of_mul_eq_one (hdet j₀)
    have h : Complex.exp (X j).trace = Complex.exp (X j₀).trace :=
      mul_right_cancel₀ hV0 ((hdet j).trans (hdet j₀).symm)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 (him j)).1])
      ((le_abs_self _).trans (him j).le) (by linarith [(abs_lt.1 (him j₀)).1])
      ((le_abs_self _).trans (him j₀).le) h
  have hzero : (X j₀).trace = 0 := by
    have h := congrArg Matrix.trace hs
    rw [trace_sum, trace_zero, Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have h := hdet j₀
  rwa [hzero, Complex.exp_zero, one_mul] at h

/-- **Special unitarity of the barycenter** (0.9) for `SU(n)`: for every sufficiently small `r`,
an exponential barycenter within `r` of a family of special unitary matrices is special
unitary: it is unitary (`NormedSpace.eventually_isExpBarycenter_mem_unitary`) and has
determinant `1` (`eventually_isExpBarycenter_det_eq_one`). -/
theorem eventually_isExpBarycenter_mem_specialUnitaryGroup [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
      (∀ j, U j ∈ specialUnitaryGroup n ℂ) → IsExpBarycenter r U V →
        V ∈ specialUnitaryGroup n ℂ := by
  filter_upwards [eventually_isExpBarycenter_mem_unitary (A := Matrix n n ℂ) (ι := ι),
    eventually_isExpBarycenter_det_eq_one (n := n) (ι := ι)] with r hunit hdet U V hU hV
  exact (mem_specialUnitaryGroup_iff).2
    ⟨hunit U V (fun j ↦ ((mem_specialUnitaryGroup_iff).1 (hU j)).1) hV,
      hdet U V (fun j ↦ ((mem_specialUnitaryGroup_iff).1 (hU j)).2) hV⟩

/-- **Special unitarity of the unitary barycenter** (0.9) for `SU(n)`: for all small `r` and `ε`,
the unitary barycenter of a family of special unitary matrices with a special unitary default is
special unitary. Within diameter `ε` it is a barycenter within `r`, special unitary by
`Matrix.eventually_isExpBarycenter_mem_specialUnitaryGroup`; otherwise it is the default. -/
theorem eventually_unitaryExpBarycenter_mem_specialUnitaryGroup [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary (Matrix n n ℂ))
      (d : unitary (Matrix n n ℂ)), (∀ j, (U j : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ) →
        (d : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ →
          (unitaryExpBarycenter r ε U d : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  filter_upwards [eventually_unitaryExpBarycenter (A := Matrix n n ℂ) (ι := ι),
    eventually_isExpBarycenter_mem_specialUnitaryGroup (n := n) (ι := ι)] with r hr hsu
  filter_upwards [hr] with ε hε U d hU hd
  by_cases hdiam : ∀ j k, ‖(U j : Matrix n n ℂ) - U k‖ < ε
  · exact hsu _ _ hU (hε U d hdiam).1
  · rw [unitaryExpBarycenter_of_not d hdiam]
    exact hd

end Matrix
