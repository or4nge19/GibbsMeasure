/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryChart
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint

/-!
# Small paths in the special unitary group

A path staying in the logarithm ball preserves the trace of the logarithm.
The central phase of angle two pi divided by the matrix size shows why the
radius for joining every nearby element to the identity depends on the size.
-/

@[expose] public section

open Complex NormedSpace Filter
open scoped Matrix.Norms.L2Operator Real

/-- A self-adjoint generator of norm less than `π / 3` exponentiates into
the open unit ball around the identity. -/
theorem selfAdjoint.norm_expUnitary_sub_one_lt_one {A : Type*} [CStarAlgebra A]
    {x : selfAdjoint A} (hx : ‖x‖ < π / 3) : ‖(selfAdjoint.expUnitary x : A) - 1‖ < 1 := by
  have hπ : π / 3 ≤ π := by linarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) hπ hx
  rw [Real.cos_pi_div_three] at hcos
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    selfAdjoint.norm_sq_expUnitary_sub_one (hx.le.trans hπ)]
  linarith

/-- On scalar matrices each diagonal entry contributes the principal logarithm. -/
theorem Matrix.trace_seriesLog_smul_one {n : Type*} [Fintype n] [d : DecidableEq n]
    {z : ℂ} (h : ‖z • (1 : Matrix n n ℂ) - 1‖ < 1) :
    (seriesLog ℂ (z • (1 : Matrix n n ℂ))).trace = Fintype.card n • log z := by
  let ord : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  have he : d = @LinearOrder.toDecidableEq n ord := Subsingleton.elim _ _
  subst d
  have hu : (z • (1 : Matrix n n ℂ) - 1).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [hij.ne']
  have hl (i : n) : seriesLog ℂ (z • (1 : Matrix n n ℂ)) i i = log z := by
    simpa only [add_sub_cancel, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, mul_one] using Matrix.seriesLog_one_add_apply_self_of_isUpperTriangular hu h i
  simp [Matrix.trace, Matrix.diag_apply, hl]

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "SU" => specialUnitaryGroup n ℂ
local notation "A" => Matrix n n ℂ

/-- On any path in the logarithm ball in SU the trace of the logarithm is constant. -/
theorem trace_seriesLog_eq_of_joinedIn {u v : SU}
    (h : JoinedIn {g : SU | ‖(g : A) - 1‖ < 1} u v) :
    (seriesLog ℂ (u : A)).trace = (seriesLog ℂ (v : A)).trace := by
  obtain ⟨γ, hγ⟩ := h
  have hc : IsLocallyConstant (fun t ↦ (seriesLog ℂ (γ t : A)).trace) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
      eventually_trace_seriesLog_eq_of_det (fun s ↦ (γ s : A))
        (continuous_subtype_val.comp γ.continuous).continuousAt (hγ t) ?_
    exact Eventually.of_forall fun s ↦ (γ s).2.2.trans (γ t).2.2.symm
  simpa only [γ.source, γ.target] using hc.apply_eq_of_preconnectedSpace 0 1

/-- The traceless exponential can be joined to the identity within the norm of
its projected generator. -/
theorem joinedIn_expTracelessPart (Y : selfAdjoint A) :
    JoinedIn {g : SU | ‖(g : A) - 1‖ ≤ ‖tracelessPart n Y‖} (expTracelessPart Y) 1 := by
  apply JoinedIn.symm
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ expTracelessPart (t • Y))
    (continuous_expTracelessPart.comp (continuous_id.smul continuous_const)).continuousOn
    (by simp [expTracelessPart_zero]) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  change ‖((toUnitary (expTracelessPart (t • Y)) : unitary A) : A) - 1‖ ≤ _
  rw [toUnitary_expTracelessPart]
  refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
  rw [LinearIsometry.norm_map, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The norm of the traceless projection is at most two in every matrix size. -/
theorem _root_.Matrix.norm_tracelessPart_le_two_mul (Y : selfAdjoint A) :
    ‖tracelessPart n Y‖ ≤ 2 * ‖(Y : A)‖ := by
  have he : (tracelessPart n Y : A) = tracelessPartCLM n (Y : A) := by
    rw [coe_tracelessPart, tracelessPartCLM_apply, ← Complex.coe_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, IsHermitian.ofReal_re_trace Y.2]
  change ‖(tracelessPart n Y : A)‖ ≤ _
  rw [he]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_tracelessPartCLM_le n) (norm_nonneg _))

/-- The principal argument gives a path without enlarging the norm ball as
long as it is traceless. -/
theorem joinedIn_one_of_trace_argSelfAdjoint_eq_zero {u : SU}
    (ht : (Unitary.argSelfAdjoint (toUnitary u) : A).trace = 0) :
    JoinedIn {g : SU | ‖(g : A) - 1‖ ≤ ‖(u : A) - 1‖} u 1 := by
  let v : unitary A := toUnitary u
  let Y := Unitary.argSelfAdjoint v
  have he (t : ℝ) : toUnitary (expTracelessPart (t • Y)) =
      selfAdjoint.expUnitary (t • Y) := by
    apply toUnitary_expTracelessPart_of_trace_eq_zero
    rw [selfAdjoint.val_smul, trace_smul, show (Y : A).trace = 0 from ht, smul_zero]
  have hY : expTracelessPart Y = u := by
    apply isEmbedding_toUnitary.injective
    rw [toUnitary_expTracelessPart_of_trace_eq_zero (X := Y) ht]
    -- Even at −1, the argument is continuous on this fixed finite spectrum.
    apply Subtype.ext
    have : ContinuousOn arg (spectrum ℂ (v : A)) := (Matrix.finite_spectrum _).continuousOn _
    unfold Y
    rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe,
      ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (v : A)]
    apply cfc_congr
    intro y hy
    have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary v.2 hy
    have hlog : I * y.arg = log y :=
      Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
    change NormedSpace.exp (I * y.arg) = y
    rw [← exp_eq_exp_ℂ, hlog, exp_log (norm_pos_iff.mp (by rw [hy₁]; norm_num))]
  apply JoinedIn.symm
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ expTracelessPart (t • Y))
    (continuous_expTracelessPart.comp (continuous_id.smul continuous_const)).continuousOn
    (by rw [zero_smul, expTracelessPart_zero]) (by rw [one_smul, hY]) ?_
  rintro _ ⟨t, ht', rfl⟩
  change ‖(expTracelessPart (t • Y) : A) - 1‖ ≤ ‖(v : A) - 1‖
  rw [← coe_toUnitary, he]
  by_cases hv : ‖(v : A) - 1‖ < 2
  · exact Unitary.norm_expUnitary_smul_argSelfAdjoint_sub_one_le v ht' hv
  have : Nonempty n := by
    by_contra! h
    exact hv (by simp [Subsingleton.elim (v : A) 1])
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_coe_unitary, CStarRing.norm_one, one_add_one_eq_two]
  exact le_of_not_gt hv

/-- The first central phase has logarithm of trace `2πi`, at distance at most
`2π / n` from the identity. -/
theorem exists_scalar_trace_seriesLog [Nonempty n]
    (hs : 2 * π / Fintype.card n < π / 3) :
    ∃ u : SU, (u : A) = Complex.exp (I * ((2 * π / Fintype.card n : ℝ) : ℂ)) • 1 ∧
      ‖(u : A) - 1‖ ≤ 2 * π / Fintype.card n ∧
      (seriesLog ℂ (u : A)).trace = 2 * π * I := by
  let c : ℝ := 2 * π / Fintype.card n
  let Y := c • (1 : selfAdjoint A)
  let v := selfAdjoint.expUnitary Y
  have hc : 0 < c := by unfold c; positivity
  have hn : ‖Y‖ = c := by
    unfold Y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    change c * ‖(1 : A)‖ = c
    rw [CStarRing.norm_one, mul_one]
  have htr : (I • (Y : A)).trace = 2 * π * I := by
    have hne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Y, c, selfAdjoint.val_smul, selfAdjoint.val_one, trace_smul, trace_one,
      Complex.real_smul, smul_eq_mul]
    push_cast
    field_simp
  have hd : (v : A).det = 1 := by
    rw [show v = selfAdjoint.expUnitary Y from rfl, selfAdjoint.expUnitary_coe,
      det_exp, htr, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
  refine ⟨⟨v, mem_specialUnitaryGroup_iff.mpr ⟨v.2, hd⟩⟩, coe_expUnitary_smul_one c,
    (Unitary.norm_expUnitary_sub_one_le Y).trans_eq hn, ?_⟩
  have hc' : c < π / 3 := hs
  have hball : ‖(v : A) - 1‖ < 1 :=
    selfAdjoint.norm_expUnitary_sub_one_lt_one (hn.trans_lt hc')
  change (seriesLog ℂ (v : A)).trace = _
  rw [show (v : A) = Complex.exp (I * (c : ℂ)) • 1 from coe_expUnitary_smul_one c] at hball ⊢
  rw [Matrix.trace_seriesLog_smul_one hball, Complex.log_exp (by simp; linarith [Real.pi_pos])
    (by simp; linarith [Real.pi_pos]), nsmul_eq_mul]
  simpa only [Y, selfAdjoint.val_smul, selfAdjoint.val_one, trace_smul, trace_one,
    Complex.real_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using htr

end Matrix.specialUnitaryGroup
