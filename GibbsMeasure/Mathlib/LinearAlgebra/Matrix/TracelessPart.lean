/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The traceless part of a complex matrix

`Matrix.tracelessPartCLM n : a ↦ a - (tr a / n) 1`, the projection of `M_n(ℂ)` onto `𝔰𝔩(n, ℂ)`
along the scalars, as a continuous linear map for the `L²` operator norm
(`Matrix.Norms.L2Operator`). It is traceless (`trace_tracelessPartCLM`), fixes
the traceless matrices (`tracelessPartCLM_of_trace_eq_zero`), and vanishes exactly on the matrices
trace-orthogonal to `𝔰𝔩(n, ℂ)` (`tracelessPartCLM_eq_zero_iff`), and commutes with unitary
conjugation (`tracelessPartCLM_unitary_conj`). Its norm is at most `2`
(`norm_tracelessPartCLM_le`: `|tr a| / n ≤ ‖a‖`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The traceless part** `a ↦ a - (tr a / n) 1` of a matrix, a continuous linear map. -/
noncomputable def tracelessPartCLM : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ a - (a.trace / Fintype.card n) • 1
      map_add' := fun a b ↦ by
        simp only [trace_add, add_div, add_smul]
        abel
      map_smul' := fun c a ↦ by
        simp only [trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub,
          RingHom.id_apply] }

variable {n}

theorem tracelessPartCLM_apply (a : Matrix n n ℂ) :
    tracelessPartCLM n a = a - (a.trace / Fintype.card n) • 1 :=
  rfl

theorem trace_tracelessPartCLM (a : Matrix n n ℂ) : (tracelessPartCLM n a).trace = 0 := by
  rw [tracelessPartCLM_apply, trace_sub, trace_smul, trace_one, smul_eq_mul]
  rcases eq_or_ne (Fintype.card n) 0 with h | h
  · rw [Fintype.card_eq_zero_iff] at h
    simp [trace]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h), sub_self]

theorem tracelessPartCLM_of_trace_eq_zero {a : Matrix n n ℂ} (h : a.trace = 0) :
    tracelessPartCLM n a = a := by
  rw [tracelessPartCLM_apply, h, zero_div, zero_smul, sub_zero]

/-- **The traceless part of a self-adjoint matrix is self-adjoint** (`tr a` is real). -/
theorem isSelfAdjoint_tracelessPartCLM {a : Matrix n n ℂ} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (tracelessPartCLM n a) := by
  rw [tracelessPartCLM_apply]
  have htr : star a.trace = a.trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, ha.star_eq]
  refine ha.sub (IsSelfAdjoint.smul ?_ (IsSelfAdjoint.one _))
  rw [IsSelfAdjoint, star_div₀, htr]
  simp

open scoped ComplexOrder in
/-- **A matrix has zero traceless part iff it is trace-orthogonal to the traceless matrices**:
`tr (g v) = 0` for every traceless `v`. -/
theorem tracelessPartCLM_eq_zero_iff (g : Matrix n n ℂ) :
    tracelessPartCLM n g = 0 ↔ ∀ v : Matrix n n ℂ, v.trace = 0 → (g * v).trace = 0 := by
  constructor
  · intro h v hv
    have hg : g = (g.trace / Fintype.card n) • 1 := sub_eq_zero.1 h
    rw [hg, smul_mul_assoc, one_mul, trace_smul, hv, smul_zero]
  · intro h
    set p := tracelessPartCLM n g with hp
    have hpg : p = g - (g.trace / Fintype.card n) • 1 := tracelessPartCLM_apply g
    have hpH : pᴴ.trace = 0 := by rw [trace_conjTranspose, trace_tracelessPartCLM, star_zero]
    have h0 : (p * pᴴ).trace = 0 := by
      nth_rewrite 1 [hpg]
      rw [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, hpH, smul_zero, sub_zero]
      exact h _ hpH
    exact trace_mul_conjTranspose_self_eq_zero_iff.1 h0

/-- **The traceless part commutes with unitary conjugation**: `tr (v a v⋆) = tr a` and
`v 1 v⋆ = 1`. -/
theorem tracelessPartCLM_unitary_conj (v : unitary (Matrix n n ℂ)) (a : Matrix n n ℂ) :
    tracelessPartCLM n ((v : Matrix n n ℂ) * a * star (v : Matrix n n ℂ)) =
      (v : Matrix n n ℂ) * tracelessPartCLM n a * star (v : Matrix n n ℂ) := by
  have htr : ((v : Matrix n n ℂ) * a * star (v : Matrix n n ℂ)).trace = a.trace := by
    rw [trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [tracelessPartCLM_apply, tracelessPartCLM_apply, htr, mul_sub, sub_mul, mul_smul_comm,
    mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem v.2]

variable (n) in
/-- **The traceless part has norm at most `2`**: `|tr a| / n ≤ ‖a‖`, the diagonal entries being
bounded by the norm. -/
theorem norm_tracelessPartCLM_le : ‖tracelessPartCLM n‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun a ↦ ?_
  rw [tracelessPartCLM_apply]
  refine (norm_sub_le _ _).trans ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim a 0]
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have htr : ‖a.trace‖ ≤ Fintype.card n * ‖a‖ := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ norm_apply_le_l2_opNorm a i i
  have h1 : ‖(a.trace / Fintype.card n) • (1 : Matrix n n ℂ)‖ ≤ ‖a‖ := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    calc ‖a.trace‖ / Fintype.card n * ‖(1 : Matrix n n ℂ)‖ ≤ ‖a.trace‖ / Fintype.card n * 1 :=
          mul_le_mul_of_nonneg_left l2_opNorm_one_le (by positivity)
      _ ≤ ‖a‖ := by rw [mul_one, div_le_iff₀ hc]; linarith
  linarith

end Matrix
