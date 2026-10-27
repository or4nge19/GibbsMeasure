/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Haar measure on `SU(n)` in exponential coordinates

For the complex `n × n` matrices with the `L²` operator norm (a C⋆-algebra, scope
`Matrix.Norms.L2Operator`), the Lie algebra of `SU(n)` in the physicists' convention
`U = exp (i X)` is the real subspace `Matrix.tracelessSelfAdjoint n` of the traceless self-adjoint
matrices (`𝔰𝔲(n) = i · tracelessSelfAdjoint n`, the traceless skew-Hermitian matrices), with the
isometric inclusion `Matrix.tracelessToSelfAdjoint n` into the self-adjoint matrices and the
projection `Matrix.tracelessPart n : X ↦ X - (tr X / n) 1` back, a left inverse
(`Matrix.tracelessPart_tracelessToSelfAdjoint`) commuting with unitary conjugation
(`Matrix.coe_tracelessPart_of_coe_eq_mul_mul_star`).

* `exp (i X) ∈ SU(n)` for traceless self-adjoint `X`, by `det (exp A) = exp (tr A)`
  (`Matrix.exp_I_smul_mem_specialUnitaryGroup`, from LieDynamics
  `LieDynamics/ToMathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`); for every self-adjoint
  `X`, `Matrix.specialUnitaryGroup.expTracelessPart X = exp (i X₀)` is in `SU(n)`, continuous in
  `X` and covariant under conjugation
  (`Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star`).
* Conversely, the argument of a special unitary matrix near `1` is traceless
  (`Matrix.exists_trace_argSelfAdjoint_eq_zero`): `exp (i tr (arg U)) = det U = 1`, and for small
  `arg U` the trace `i tr (arg U)` lies in the strip `|im| < π`, where `exp` is injective;
  quantitatively, within `2 / n` of `1` (`Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`).
* Hence `Matrix.specialUnitaryGroup.toUnitary : SU(n) →* U(n)`, a topological embedding, with the
  Lie algebra `tracelessSelfAdjoint n` satisfies the hypotheses of
  `GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup`, and
  **Haar measure on `SU(n)` and Lebesgue measure on `tracelessSelfAdjoint n` have the same null
  sets in exponential coordinates**
  (`Matrix.specialUnitaryGroup.eventually_exists_expChart`): for all small `r` there is an
  exponential chart `U ↦ arg U`, `X ↦ exp (i X)` between the special unitary matrices within `2`
  of `1` with argument of norm `< r` and the ball of radius `r`, in which a set is null for a
  left-invariant `μ` positive on open sets if and only if its image is null for a Haar measure `ν`
  of `tracelessSelfAdjoint n`.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace of a Hermitian matrix is real. -/
theorem IsHermitian.ofReal_re_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A.trace.re : ℝ) : ℂ) = A.trace := by
  have h := trace_conjTranspose A
  rw [hA.eq] at h
  exact Complex.conj_eq_iff_re.1 h.symm

variable (n) in
/-- **The traceless self-adjoint matrices**: the Lie algebra of `SU(n)` in the convention
`U = exp (i X)`, `𝔰𝔲(n) = i · tracelessSelfAdjoint n`. -/
def tracelessSelfAdjoint : Submodule ℝ (Matrix n n ℂ) where
  carrier := {X | IsSelfAdjoint X ∧ X.trace = 0}
  add_mem' {X Y} hX hY := ⟨hX.1.add hY.1, by rw [trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨IsSelfAdjoint.zero _, trace_zero n ℂ⟩
  smul_mem' c X hX := ⟨(IsSelfAdjoint.all c).smul hX.1, by rw [trace_smul, hX.2, smul_zero]⟩

omit [DecidableEq n] in
theorem mem_tracelessSelfAdjoint {X : Matrix n n ℂ} :
    X ∈ tracelessSelfAdjoint n ↔ IsSelfAdjoint X ∧ X.trace = 0 :=
  Iff.rfl

variable (n) in
/-- The inclusion of the traceless self-adjoint matrices into the self-adjoint matrices. -/
def tracelessToSelfAdjoint : tracelessSelfAdjoint n →ₗᵢ[ℝ] selfAdjoint (Matrix n n ℂ) where
  toFun X := ⟨X, X.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem coe_tracelessToSelfAdjoint (X : tracelessSelfAdjoint n) :
    ((tracelessToSelfAdjoint n X : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = X :=
  rfl

/-- The traceless part `X - (tr X / n) 1` of a self-adjoint matrix is traceless. -/
theorem sub_smul_one_mem_tracelessSelfAdjoint (X : selfAdjoint (Matrix n n ℂ)) :
    (X : Matrix n n ℂ) - ((X : Matrix n n ℂ).trace.re / Fintype.card n) • (1 : Matrix n n ℂ) ∈
      tracelessSelfAdjoint n := by
  refine ⟨X.2.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)), ?_⟩
  rw [trace_sub, trace_smul, trace_one]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [trace]
  · have hc : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [sub_eq_zero, Complex.real_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hc]
    exact (IsHermitian.ofReal_re_trace X.2).symm

variable (n) in
/-- **The projection onto the traceless self-adjoint matrices** `X ↦ X - (tr X / n) 1`. -/
noncomputable def tracelessPart : selfAdjoint (Matrix n n ℂ) →L[ℝ] tracelessSelfAdjoint n :=
  LinearMap.toContinuousLinearMap
    { toFun X := ⟨_, sub_smul_one_mem_tracelessSelfAdjoint X⟩
      map_add' X Y := by
        ext1
        simp only [AddMemClass.coe_add, trace_add, Complex.add_re, add_div, add_smul]
        abel
      map_smul' c X := by
        ext1
        simp only [SetLike.val_smul, selfAdjoint.val_smul, trace_smul, Complex.real_smul,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_sub, mul_div_assoc, mul_smul] }

theorem coe_tracelessPart (X : selfAdjoint (Matrix n n ℂ)) :
    (tracelessPart n X : Matrix n n ℂ) =
      (X : Matrix n n ℂ) - ((X : Matrix n n ℂ).trace.re / Fintype.card n) • 1 :=
  rfl

/-- The projection fixes the traceless self-adjoint matrices. -/
theorem tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero {X : selfAdjoint (Matrix n n ℂ)}
    (hX : (X : Matrix n n ℂ).trace = 0) :
    tracelessToSelfAdjoint n (tracelessPart n X) = X := by
  ext1
  rw [coe_tracelessToSelfAdjoint, coe_tracelessPart, hX, Complex.zero_re, zero_div, zero_smul,
    sub_zero]

@[simp]
theorem tracelessPart_tracelessToSelfAdjoint (X : tracelessSelfAdjoint n) :
    tracelessPart n (tracelessToSelfAdjoint n X) = X := by
  ext1
  rw [coe_tracelessPart, coe_tracelessToSelfAdjoint, X.2.2, Complex.zero_re, zero_div,
    zero_smul, sub_zero]

/-- **The projection onto the traceless part commutes with unitary conjugation.** -/
theorem coe_tracelessPart_of_coe_eq_mul_mul_star {X Y : selfAdjoint (Matrix n n ℂ)}
    (v : unitary (Matrix n n ℂ)) (h : (Y : Matrix n n ℂ) = v * X * star (v : Matrix n n ℂ)) :
    (tracelessPart n Y : Matrix n n ℂ) =
      v * (tracelessPart n X : Matrix n n ℂ) * star (v : Matrix n n ℂ) := by
  have htr : (Y : Matrix n n ℂ).trace = (X : Matrix n n ℂ).trace := by
    rw [h, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [coe_tracelessPart, coe_tracelessPart, htr, h, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.mul_star_self_of_mem v.2]

/-- `exp (i X) ∈ SU(n)` for traceless Hermitian `X` (LieDynamics). -/
theorem exp_I_smul_mem_specialUnitaryGroup {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (htr : trace X = 0) : NormedSpace.exp (I • X) ∈ specialUnitaryGroup n ℂ := by
  refine mem_specialUnitaryGroup_iff.2
    ⟨(selfAdjoint.expUnitary (⟨X, hX⟩ : selfAdjoint (Matrix n n ℂ))).2, ?_⟩
  rw [det_exp, trace_smul, htr, smul_zero, NormedSpace.exp_zero]

/-- **The argument of a special unitary matrix near `1` is traceless**: `exp (i tr (arg U)) =
det U = 1`, and `i tr (arg U)` lies in the strip `|im| < π` for small `arg U`. -/
theorem exists_trace_argSelfAdjoint_eq_zero : ∃ r > 0, ∀ u : unitary (Matrix n n ℂ),
    (u : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ → ‖(u : Matrix n n ℂ) - 1‖ < r →
      (Unitary.argSelfAdjoint u : Matrix n n ℂ).trace = 0 := by
  have htr : Continuous fun X : Matrix n n ℂ ↦ X.trace :=
    (traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
  have h0 : Tendsto (fun X : Matrix n n ℂ ↦ X.trace) (𝓝 0) (𝓝 0) := by
    simpa using htr.tendsto 0
  obtain ⟨r₁, hr₁, htr₁⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos))
  obtain ⟨δ, hδ, hδ'⟩ := Unitary.exists_norm_argSelfAdjoint_lt (A := Matrix n n ℂ) hr₁
  refine ⟨min δ 2, by positivity, fun u hu hu1 ↦ ?_⟩
  have h2 : ‖(u : Matrix n n ℂ) - 1‖ < 2 := hu1.trans_le (min_le_right _ _)
  set X := Unitary.argSelfAdjoint u
  have hX : ‖(X : Matrix n n ℂ)‖ < r₁ := hδ' u (hu1.trans_le (min_le_left _ _))
  have hsmall : ‖(I • (X : Matrix n n ℂ)).trace‖ < π := by
    have := htr₁ (y := I • (X : Matrix n n ℂ)) (by
      rw [dist_zero_right, norm_smul, norm_I, one_mul]
      exact hX)
    simpa using this
  have hexp : NormedSpace.exp (I • (X : Matrix n n ℂ)) = u := by
    have := congrArg Subtype.val (expUnitary_argSelfAdjoint h2)
    rwa [selfAdjoint.expUnitary_coe] at this
  have hdet : Complex.exp (I • (X : Matrix n n ℂ)).trace = Complex.exp 0 := by
    have h := (mem_specialUnitaryGroup_iff.1 hu).2
    rw [← hexp, det_exp, ← Complex.exp_eq_exp_ℂ] at h
    rw [h, Complex.exp_zero]
  have him : |((I • (X : Matrix n n ℂ)).trace).im| < π :=
    (Complex.abs_im_le_norm _).trans_lt hsmall
  have h0 : (I • (X : Matrix n n ℂ)).trace = 0 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 him).1])
      ((le_abs_self _).trans him.le) (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
      hdet
  rw [trace_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left I_ne_zero

/-- **The argument of a special unitary matrix within `2 / n` of `1` is traceless** (the
quantitative form of `exists_trace_argSelfAdjoint_eq_zero`): `‖arg U‖ ≤ π / 2 ‖U - 1‖ < π / n`,
so `|tr (arg U)| ≤ n ‖arg U‖ < π`, while `exp (i tr (arg U)) = det U = 1`. -/
theorem trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt {u : unitary (Matrix n n ℂ)}
    (hu : (u : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ)
    (hu1 : ‖(u : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    (Unitary.argSelfAdjoint u : Matrix n n ℂ).trace = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h2 : ‖(u : Matrix n n ℂ) - 1‖ < 2 :=
    hu1.trans_le (div_le_self zero_le_two hc1)
  set X := Unitary.argSelfAdjoint u
  have hX : ‖(X : Matrix n n ℂ)‖ < Real.pi / Fintype.card n := by
    have h := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one u
    calc ‖(X : Matrix n n ℂ)‖ = ‖X‖ := rfl
      _ ≤ Real.pi / 2 * ‖(u : Matrix n n ℂ) - 1‖ := h
      _ < Real.pi / 2 * (2 / Fintype.card n) := by gcongr
      _ = Real.pi / Fintype.card n := by field_simp
  have htr : ‖(X : Matrix n n ℂ).trace‖ < Real.pi := by
    have h : ‖(X : Matrix n n ℂ).trace‖ ≤ Fintype.card n * ‖(X : Matrix n n ℂ)‖ := by
      rw [Matrix.trace]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖Matrix.diag (X : Matrix n n ℂ) i‖ ≤ ∑ _i : n, ‖(X : Matrix n n ℂ)‖ :=
            Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm _ i i
        _ = Fintype.card n * ‖(X : Matrix n n ℂ)‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ‖(X : Matrix n n ℂ).trace‖ ≤ Fintype.card n * ‖(X : Matrix n n ℂ)‖ := h
      _ < Fintype.card n * (Real.pi / Fintype.card n) := by gcongr
      _ = Real.pi := by field_simp
  have hsmall : ‖(I • (X : Matrix n n ℂ)).trace‖ < π := by
    rw [trace_smul, smul_eq_mul, norm_mul, norm_I, one_mul]
    exact htr
  have hexp : NormedSpace.exp (I • (X : Matrix n n ℂ)) = u := by
    have := congrArg Subtype.val (expUnitary_argSelfAdjoint h2)
    rwa [selfAdjoint.expUnitary_coe] at this
  have hdet : Complex.exp (I • (X : Matrix n n ℂ)).trace = Complex.exp 0 := by
    have h := (mem_specialUnitaryGroup_iff.1 hu).2
    rw [← hexp, det_exp, ← Complex.exp_eq_exp_ℂ] at h
    rw [h, Complex.exp_zero]
  have him : |((I • (X : Matrix n n ℂ)).trace).im| < π :=
    (Complex.abs_im_le_norm _).trans_lt hsmall
  have h0 : (I • (X : Matrix n n ℂ)).trace = 0 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 him).1])
      ((le_abs_self _).trans him.le) (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
      hdet
  rw [trace_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left I_ne_zero

namespace specialUnitaryGroup

/-- `exp (i X)` of a traceless self-adjoint `X` is in `SU(n)`. -/
theorem expUnitary_mem_range_toUnitary (X : tracelessSelfAdjoint n) :
    selfAdjoint.expUnitary (tracelessToSelfAdjoint n X) ∈ Set.range (toUnitary (n := n)) := by
  refine ⟨⟨_, exp_I_smul_mem_specialUnitaryGroup X.2.1 X.2.2⟩, ?_⟩
  ext
  rw [selfAdjoint.expUnitary_coe]
  rfl

/-- **The exponential of the traceless part** `exp (i X₀)`, `X₀ = X - (tr X / n) 1`, of a
self-adjoint matrix, in `SU(n)`. -/
noncomputable def expTracelessPart (X : selfAdjoint (Matrix n n ℂ)) : specialUnitaryGroup n ℂ :=
  ⟨NormedSpace.exp (I • (tracelessPart n X : Matrix n n ℂ)),
    exp_I_smul_mem_specialUnitaryGroup (tracelessPart n X).2.1 (tracelessPart n X).2.2⟩

theorem coe_expTracelessPart (X : selfAdjoint (Matrix n n ℂ)) :
    (expTracelessPart X : Matrix n n ℂ) =
      NormedSpace.exp (I • (tracelessPart n X : Matrix n n ℂ)) :=
  rfl

theorem toUnitary_expTracelessPart (X : selfAdjoint (Matrix n n ℂ)) :
    toUnitary (expTracelessPart X) =
      selfAdjoint.expUnitary (tracelessToSelfAdjoint n (tracelessPart n X)) := by
  apply Subtype.ext
  rw [selfAdjoint.expUnitary_coe]
  rfl

/-- For traceless `X`, `exp (i X₀) = exp (i X)`. -/
theorem toUnitary_expTracelessPart_of_trace_eq_zero {X : selfAdjoint (Matrix n n ℂ)}
    (h : (X : Matrix n n ℂ).trace = 0) :
    toUnitary (expTracelessPart X) = selfAdjoint.expUnitary X := by
  rw [toUnitary_expTracelessPart, tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero h]

/-- **`exp (i X₀)` commutes with conjugation**: if `Y = v X v⋆`, `exp (i Y₀) = v exp (i X₀) v⁻¹`. -/
theorem expTracelessPart_of_coe_eq_mul_mul_star {X Y : selfAdjoint (Matrix n n ℂ)}
    (v : specialUnitaryGroup n ℂ) (h : (Y : Matrix n n ℂ) = v * X * star (v : Matrix n n ℂ)) :
    expTracelessPart Y = v * expTracelessPart X * v⁻¹ := by
  refine isEmbedding_toUnitary.injective ?_
  rw [map_mul, map_mul, map_inv, toUnitary_expTracelessPart, toUnitary_expTracelessPart]
  refine selfAdjoint.expUnitary_eq_mul_mul_inv _ ?_
  rw [coe_tracelessToSelfAdjoint, coe_tracelessToSelfAdjoint]
  exact coe_tracelessPart_of_coe_eq_mul_mul_star (toUnitary v) h

theorem continuous_expTracelessPart : Continuous (expTracelessPart (n := n)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  exact NormedSpace.exp_continuous.comp
    ((continuous_subtype_val.comp (tracelessPart n).continuous).const_smul I)

/-- The argument of a special unitary matrix near `1` is in the Lie algebra of `SU(n)`. -/
theorem exists_tracelessToSelfAdjoint_tracelessPart_argSelfAdjoint :
    ∃ r > 0, ∀ g : specialUnitaryGroup n ℂ, ‖(g : Matrix n n ℂ) - 1‖ < r →
      tracelessToSelfAdjoint n (tracelessPart n (Unitary.argSelfAdjoint (toUnitary g))) =
        Unitary.argSelfAdjoint (toUnitary g) := by
  obtain ⟨r, hr, h⟩ := exists_trace_argSelfAdjoint_eq_zero (n := n)
  exact ⟨r, hr, fun g hg ↦ tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero (h _ g.2 hg)⟩

variable [MeasurableSpace (tracelessSelfAdjoint n)] [BorelSpace (tracelessSelfAdjoint n)]

/-- **Haar measure on `SU(n)` and Lebesgue measure on the traceless self-adjoint matrices have the
same null sets in exponential coordinates**: for all small `r` there is an exponential chart of
`SU(n)`, `U ↦ arg U` on the special unitary matrices within `2` of `1` with argument of norm
`< r`, with inverse `X ↦ exp (i X)` on the ball of radius `r`, in which a set is `μ`-null if and
only if its image is `ν`-null, for every left-invariant `μ` positive on open sets and every Haar
measure `ν` of `tracelessSelfAdjoint n`. -/
theorem eventually_exists_expChart (μ : Measure (specialUnitaryGroup n ℂ)) [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure (tracelessSelfAdjoint n))
    [ν.IsAddHaarMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ e : OpenPartialHomeomorph (specialUnitaryGroup n ℂ)
        (tracelessSelfAdjoint n),
      e.source = {U : specialUnitaryGroup n ℂ | ‖(U : Matrix n n ℂ) - 1‖ < 2 ∧
        ‖Unitary.argSelfAdjoint (toUnitary U)‖ <
          r} ∧
      e.target = ball 0 r ∧
      (∀ U ∈ e.source, (e U : Matrix n n ℂ) =
        Unitary.argSelfAdjoint (toUnitary U)) ∧
      (∀ X, ((e.symm X : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        NormedSpace.exp (I • (X : Matrix n n ℂ))) ∧
      ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0 := by
  obtain ⟨r₀, hr₀, harg⟩ := exists_tracelessToSelfAdjoint_tracelessPart_argSelfAdjoint (n := n)
  filter_upwards [Unitary.eventually_measure_subgroupExpChart_source_inter_preimage_eq_zero_iff
    (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) toUnitary (tracelessToSelfAdjoint n)
    (tracelessPart n) isEmbedding_toUnitary tracelessPart_tracelessToSelfAdjoint
    expUnitary_mem_range_toUnitary μ ν,
    Ioc_mem_nhdsGT (lt_min Real.pi_pos hr₀)] with r h hr
  obtain ⟨-, hr⟩ := Set.mem_Ioc.1 hr
  have hrπ : r ≤ π := hr.trans (min_le_left _ _)
  have hr₀' : r ≤ r₀ := hr.trans (min_le_right _ _)
  have hr' := fun (g : specialUnitaryGroup n ℂ) (hg : ‖(g : Matrix n n ℂ) - 1‖ < r) ↦
    harg g (hg.trans_le hr₀')
  refine ⟨Unitary.subgroupExpChart (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) toUnitary
    (tracelessToSelfAdjoint n) (tracelessPart n) isEmbedding_toUnitary
    tracelessPart_tracelessToSelfAdjoint expUnitary_mem_range_toUnitary hrπ hr', ?_, ?_,
    fun U hU ↦ ?_, fun X ↦ ?_, ?_⟩
  · rfl
  · rfl
  · exact congrArg Subtype.val
      (Unitary.apply_subgroupExpChart_of_mem_source (A := Matrix n n ℂ)
        (G := specialUnitaryGroup n ℂ) toUnitary (tracelessToSelfAdjoint n) (tracelessPart n)
        isEmbedding_toUnitary tracelessPart_tracelessToSelfAdjoint expUnitary_mem_range_toUnitary
        hrπ hr' hU)
  · have := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ))
      (Unitary.expLift_spec (A := Matrix n n ℂ) (G := specialUnitaryGroup n ℂ) toUnitary
        (tracelessToSelfAdjoint n) expUnitary_mem_range_toUnitary X)
    rw [selfAdjoint.expUnitary_coe] at this
    exact this
  · exact h hrπ hr'

end specialUnitaryGroup

end Matrix
