/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping

/-!
# Traceless logarithms of special unitary matrices, and a rank-uniform obstruction

Two facts about `exp (i Y)` for matrices `Y` with the `L²` operator norm.

* **Fixed rank** (`Matrix.trace_eq_zero_of_det_exp_eq_one`,
  `Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup`): if `det (exp (i Y)) = 1` and
  `n ‖Y‖ < 2π`, `n` the rank, then `tr Y = 0`. Indeed `exp (i tr Y) = det (exp (i Y)) = 1`, so
  `tr Y ∈ 2π ℤ`, while `|tr Y| ≤ n ‖Y‖ < 2π`. The bound is sharp: `Y = 2π` in rank one.
* **No rank-uniform form** (`Matrix.coe_list_ofFn_prod_expUnitary_ne_smul_one`): an ordered
  product of exponentials `exp (i X₀) ⋯ exp (i X_{m-1})` of traceless Hermitian matrices with
  `∑ ‖Xⱼ‖ < 2` is never the central element `exp (2π i / n)` of `SU(n)`, `n > 2`, whatever the
  rank `n`. Along `t ↦ ∏ exp (i t Xⱼ)` the product stays within `2` of `1`, so its argument
  `arg` (`Unitary.argSelfAdjoint`) is continuous, and `tr (arg)` is continuous with values in
  `2π ℤ` (`exp (i tr arg) = det = 1`); it is `0` at `t = 0` and would be `2π` at `t = 1`.

The second fact is the obstruction to a rank-independent small Lie-algebra potential in an axial
gauge: an `SU(n)` field with one link `exp (2π i / n)` and all others `1` has plaquette defects
`|exp (2π i / n) - 1| ≤ 2π / n`, arbitrarily small, while a plaquette with central holonomy
`exp (2π i / n)` has no four traceless potentials of total norm below `2`. With the first fact a
fixed-rank ceiling `n b < 2π` on the potentials makes the self-adjoint potentials traceless
(`HasCubeGauge.exists_traceless`).

## Source

Codex research note rs19 (`solution-r2.md` §5.3, (R8)–(R9)), against [CA] I:142638–142646.
-/

@[expose] public section

open Complex Set
open scoped Real Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A matrix `Y` with `det (exp (i Y)) = 1` and `n ‖Y‖ < 2π` is traceless**, `n` the rank:
`tr Y ∈ 2π ℤ` and `|tr Y| ≤ n ‖Y‖`. -/
theorem trace_eq_zero_of_det_exp_eq_one {Y : Matrix n n ℂ}
    (h1 : (NormedSpace.exp (I • Y)).det = 1) (hs : Fintype.card n * ‖Y‖ < 2 * π) :
    Y.trace = 0 := by
  rw [det_exp, ← Complex.exp_eq_exp_ℂ, trace_smul, smul_eq_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have htr : ‖Y.trace‖ ≤ Fintype.card n * ‖Y‖ := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖Matrix.diag Y i‖ ≤ ∑ _i : n, ‖Y‖ :=
          Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm Y i i
      _ = Fintype.card n * ‖Y‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnorm : ‖Y.trace‖ = |(k : ℝ)| * (2 * π) := by
    have h := congrArg norm hk
    rw [norm_mul, norm_I, one_mul] at h
    rw [h, norm_mul, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← hnorm]
      exact htr.trans_lt hs
    have hk1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt (by positivity)
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact (mul_eq_zero.1 hk).resolve_left I_ne_zero

/-- **The logarithm of a special unitary matrix below `2π / n` is traceless**: if
`exp (i Y) ∈ SU(n)` and `n ‖Y‖ < 2π`, then `tr Y = 0`. -/
theorem trace_eq_zero_of_exp_mem_specialUnitaryGroup {Y : Matrix n n ℂ}
    (h1 : NormedSpace.exp (I • Y) ∈ specialUnitaryGroup n ℂ)
    (hs : Fintype.card n * ‖Y‖ < 2 * π) : Y.trace = 0 :=
  trace_eq_zero_of_det_exp_eq_one (mem_specialUnitaryGroup_iff.1 h1).2 hs

/-- The exponential of a real multiple of the identity: `exp (i c) = exp (i c) • 1`. -/
theorem coe_expUnitary_smul_one (c : ℝ) :
    ((selfAdjoint.expUnitary (c • (1 : selfAdjoint (Matrix n n ℂ))) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) = Complex.exp (I * c) • (1 : Matrix n n ℂ) := by
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, selfAdjoint.val_one]
  have h : I • ((c : ℝ) • (1 : Matrix n n ℂ)) = algebraMap ℂ (Matrix n n ℂ) (I * c) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_smul]
  rw [h, ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]

/-- **An ordered product of exponentials of traceless Hermitian matrices of total norm below `2`
is not the central element `exp (2π i / n)` of `SU(n)`**, `n > 2`, in every rank `n`: along
`t ↦ ∏ⱼ exp (i t Xⱼ)` the trace of the argument is continuous with values in `2π ℤ`, `0` at
`t = 0`, and it would be `2π` at `t = 1`. -/
theorem coe_list_ofFn_prod_expUnitary_ne_smul_one (hn : 2 < Fintype.card n) {m : ℕ}
    (X : Fin m → selfAdjoint (Matrix n n ℂ)) (htr : ∀ j, (X j : Matrix n n ℂ).trace = 0)
    (hs : ∑ j, ‖X j‖ < 2) :
    (((List.ofFn fun j ↦ selfAdjoint.expUnitary (X j)).prod : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) ≠ Complex.exp (2 * π * I / Fintype.card n) • (1 : Matrix n n ℂ) := by
  intro hZ1
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  -- the path
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → unitary (Matrix n n ℂ), Z = fun t ↦
      (List.ofFn fun j ↦ selfAdjoint.expUnitary (t • X j)).prod := ⟨_, rfl⟩
  have hZc : Continuous Z := by
    rw [hZ]
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun j _ ↦
      selfAdjoint.continuous_expUnitary.comp (continuous_id.smul continuous_const)
  have hZ2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(Z t : Matrix n n ℂ) - 1‖ < 2 := by
    rw [hZ]
    refine (CStarRing.norm_coe_unitary_list_ofFn_prod_sub_one_le _).trans_lt ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ ?_) hs
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  -- the path is special unitary
  have hmem (t : ℝ) : (Z t : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
    rw [hZ]
    simp only
    rw [Submonoid.coe_list_prod, List.map_ofFn]
    refine Submonoid.list_prod_mem _ (List.forall_mem_ofFn_iff.2 fun j ↦ ?_)
    simp only [Function.comp_apply, selfAdjoint.expUnitary_coe]
    exact exp_I_smul_mem_specialUnitaryGroup (t • X j).2
      (by rw [selfAdjoint.val_smul, trace_smul, htr j, smul_zero])
  -- the trace of the argument lies in `2π ℤ`
  have hlog (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ k : ℤ,
      ((Unitary.argSelfAdjoint (Z t) : Matrix n n ℂ).trace).re = k * (2 * π) := by
    have hexp := congrArg Subtype.val (expUnitary_argSelfAdjoint (hZ2 t ht))
    rw [selfAdjoint.expUnitary_coe] at hexp
    have h := (mem_specialUnitaryGroup_iff.1 (hmem t)).2
    rw [← hexp, det_exp, ← Complex.exp_eq_exp_ℂ, trace_smul, smul_eq_mul,
      Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : (Unitary.argSelfAdjoint (Z t) : Matrix n n ℂ).trace = ((k * (2 * π) : ℝ) : ℂ) := by
      refine mul_left_cancel₀ I_ne_zero ?_
      rw [hk]
      push_cast
      ring
    rw [h2, Complex.ofReal_re]
  -- continuity of the trace of the argument
  have hgc : ContinuousOn (fun t ↦ ((Unitary.argSelfAdjoint (Z t) : Matrix n n ℂ).trace).re)
      (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ Unitary.argSelfAdjoint (Z t)) (Icc 0 1) :=
      Unitary.continuousOn_argSelfAdjoint.comp hZc.continuousOn fun t ht ↦ by
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hZ2 t ht
    have htrc : Continuous fun Y : Matrix n n ℂ ↦ Y.trace :=
      (traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
    exact (Complex.continuous_re.comp htrc).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn h1)
  -- the end points
  have hg0 : ((Unitary.argSelfAdjoint (Z 0) : Matrix n n ℂ).trace).re = 0 := by
    have : Z 0 = 1 := by
      rw [hZ]
      simp [selfAdjoint.expUnitary_zero]
    rw [this, Unitary.argSelfAdjoint_one]
    simp
  have hg1 : ((Unitary.argSelfAdjoint (Z 1) : Matrix n n ℂ).trace).re = 2 * π := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * π / Fintype.card n := ⟨_, rfl⟩
    have hZ1' : Z 1 = selfAdjoint.expUnitary (c • (1 : selfAdjoint (Matrix n n ℂ))) := by
      refine Subtype.ext ?_
      rw [coe_expUnitary_smul_one, hZ]
      simp only [one_smul]
      rw [hZ1, hc]
      congr 2
      push_cast
      ring
    have hcπ : ‖c • (1 : selfAdjoint (Matrix n n ℂ))‖ < π := by
      have h1 : ‖(1 : selfAdjoint (Matrix n n ℂ))‖ = 1 := by
        change ‖(1 : Matrix n n ℂ)‖ = 1
        exact CStarRing.norm_one
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, hc, abs_of_pos (by positivity),
        div_lt_iff₀ hcard]
      have : (2 : ℝ) < Fintype.card n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    rw [hZ1', argSelfAdjoint_expUnitary hcπ, selfAdjoint.val_smul, selfAdjoint.val_one,
      trace_smul, trace_one, hc]
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im]
    field_simp
    ring
  -- the intermediate value `π`
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hgc
    (show π ∈ Icc _ _ by
      rw [hg0, hg1]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  obtain ⟨k, hk⟩ := hlog t ht
  rw [show ((Unitary.argSelfAdjoint (Z t) : Matrix n n ℂ).trace).re = π from hgt] at hk
  have h2k : (2 * k : ℝ) = 1 := by
    have := Real.pi_pos
    field_simp at hk
    linarith
  have : (2 * k : ℤ) = 1 := by exact_mod_cast h2k
  omega

end Matrix
