/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.LocalLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMeanSL
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessUnitaryConj
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exponential and logarithmic charts of `SU(n)` near `1`

For the complex `n × n` matrices with the `L²` operator norm, the exponential chart
`X ↦ exp (i X)` of `SU(n)` on the traceless self-adjoint matrices
(`Matrix.specialUnitaryGroup.expTracelessPart` on `Matrix.tracelessSelfAdjoint n`) has the strict
derivative `X ↦ i X` at `0`, and the logarithmic chart `a ↦ (-i log a)₀`, the traceless
self-adjoint part of `-i` times the series logarithm, inverts it near `1` and has the strict
derivative `z ↦ (-i z)₀` at `1`.

* `Matrix.specialUnitaryGroup.hasStrictFDerivAt_coe_expTracelessPart_zero`;
* `Matrix.specialUnitaryGroup.expTracelessPart_selfAdjointPartL_seriesLog`:
  `exp (i (-i log g)₀) = g` within `min (2/5) (2/n)` of `1`;
* `Matrix.specialUnitaryGroup.eq_one_of_tracelessPart_selfAdjointPartL_seriesLog_eq_zero`;
* `Matrix.specialUnitaryGroup.hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one`;
* `Matrix.specialUnitaryGroup.hasStrictFDerivAt_coe_expTracelessPart_mul_zero`: the field chart;
* `Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul`: its logarithmic part
  `X ↦ (-i u⋆ (i X u))₀` is the adjoint action `Matrix.tracelessUnitaryConj (star u)`.
-/

@[expose] public section

open Complex NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `exp (i 0) = 1`. -/
@[simp]
theorem expTracelessPart_zero : expTracelessPart (0 : selfAdjoint (Matrix n n ℂ)) = 1 :=
  Subtype.ext (by simp [coe_expTracelessPart])

/-- The exponential chart on the traceless self-adjoint matrices is `X ↦ exp (i X)`. -/
theorem coe_expTracelessPart_tracelessToSelfAdjoint (X : tracelessSelfAdjoint n) :
    (expTracelessPart (tracelessToSelfAdjoint n X) : Matrix n n ℂ) =
      NormedSpace.exp (I • (X : Matrix n n ℂ)) := by
  rw [coe_expTracelessPart, tracelessPart_tracelessToSelfAdjoint]

/-- `exp (i X₀)` reads only the traceless part `X₀` of `X`. -/
theorem expTracelessPart_tracelessToSelfAdjoint_tracelessPart (X : selfAdjoint (Matrix n n ℂ)) :
    expTracelessPart (tracelessToSelfAdjoint n (tracelessPart n X)) = expTracelessPart X := by
  apply Subtype.ext
  rw [coe_expTracelessPart, coe_expTracelessPart, tracelessPart_tracelessToSelfAdjoint]

/-- **The exponential chart of `SU(n)` has the strict derivative `X ↦ i X` at `0`.** -/
theorem hasStrictFDerivAt_coe_expTracelessPart_zero :
    HasStrictFDerivAt (fun X : tracelessSelfAdjoint n ↦
        (expTracelessPart (tracelessToSelfAdjoint n X) : Matrix n n ℂ))
      (I • (tracelessSelfAdjoint n).subtypeL) 0 := by
  have he : HasStrictFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      ((1 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ).restrictScalars ℝ)
      (I • ((0 : tracelessSelfAdjoint n) : Matrix n n ℂ)) := by
    rw [Submodule.coe_zero, smul_zero]
    exact (hasStrictFDerivAt_exp_zero (𝕂 := ℂ)).restrictScalars ℝ
  have hL : HasStrictFDerivAt (fun X : tracelessSelfAdjoint n ↦ I • (X : Matrix n n ℂ))
      (I • (tracelessSelfAdjoint n).subtypeL) 0 :=
    (I • (tracelessSelfAdjoint n).subtypeL).hasStrictFDerivAt
  have hfun : (fun X : tracelessSelfAdjoint n ↦
      (expTracelessPart (tracelessToSelfAdjoint n X) : Matrix n n ℂ)) =
        NormedSpace.exp ∘ fun X : tracelessSelfAdjoint n ↦ I • (X : Matrix n n ℂ) :=
    funext coe_expTracelessPart_tracelessToSelfAdjoint
  rw [hfun]
  exact (he.comp (0 : tracelessSelfAdjoint n) hL).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **The logarithmic chart inverts the exponential chart near `1`**: for `g ∈ SU(n)` with
`‖g - 1‖ ≤ 2/5` and `n ‖g - 1‖ < 2`, `exp (i (-i log g)₀) = g`, since `log g = i arg g`
(`Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint`) and `arg g` is traceless
(`Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`). -/
theorem expTracelessPart_selfAdjointPartL_seriesLog {g : specialUnitaryGroup n ℂ}
    (h₁ : ‖(g : Matrix n n ℂ) - 1‖ ≤ 2 / 5)
    (h₂ : ‖(g : Matrix n n ℂ) - 1‖ * Fintype.card n < 2) :
    expTracelessPart (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (g : Matrix n n ℂ))) = g := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subtype.ext (Subsingleton.elim _ _)
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hlog : seriesLog ℂ (g : Matrix n n ℂ) =
      I • (Unitary.argSelfAdjoint (toUnitary g) : Matrix n n ℂ) :=
    Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint (u := toUnitary g) h₁
  have hsa : selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) • seriesLog ℂ (g : Matrix n n ℂ)) =
      Unitary.argSelfAdjoint (toUnitary g) := by
    rw [hlog, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    exact _root_.selfAdjointPartL_coe _
  rw [hsa]
  refine isEmbedding_toUnitary.injective ?_
  rw [toUnitary_expTracelessPart_of_trace_eq_zero (trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt
    (u := toUnitary g) g.2 ((lt_div_iff₀ hc).2 h₂))]
  exact expUnitary_argSelfAdjoint (h₁.trans_lt (by norm_num))

/-- **The logarithmic chart vanishes near `1` only at `1`**
(`expTracelessPart_selfAdjointPartL_seriesLog`). -/
theorem eq_one_of_tracelessPart_selfAdjointPartL_seriesLog_eq_zero
    {g : specialUnitaryGroup n ℂ} (h₁ : ‖(g : Matrix n n ℂ) - 1‖ ≤ 2 / 5)
    (h₂ : ‖(g : Matrix n n ℂ) - 1‖ * Fintype.card n < 2)
    (h : tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (g : Matrix n n ℂ))) = 0) :
    g = 1 := by
  refine (expTracelessPart_selfAdjointPartL_seriesLog h₁ h₂).symm.trans (Subtype.ext ?_)
  rw [coe_expTracelessPart, h, ZeroMemClass.coe_zero, smul_zero, NormedSpace.exp_zero]
  rfl

/-- **The logarithmic chart has the strict derivative `z ↦ (-i z)₀` at `1`**
(`NormedSpace.seriesLog_spec`: the series logarithm is analytic at `1` with derivative `id`). -/
theorem hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one :
    HasStrictFDerivAt (fun a : Matrix n n ℂ ↦
        tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) • seriesLog ℂ a)))
      ((tracelessPart n).comp ((selfAdjointPartL ℝ (Matrix n n ℂ)).comp
        ((-I) • ContinuousLinearMap.id ℝ (Matrix n n ℂ)))) 1 := by
  obtain ⟨han, -, hd, -, -⟩ := seriesLog_spec (B := Matrix n n ℂ)
  have hs : HasStrictFDerivAt (seriesLog ℂ (𝔸 := Matrix n n ℂ))
      (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 := by
    have h := han.hasStrictFDerivAt
    rwa [hd.fderiv] at h
  exact (((tracelessPart n).comp (selfAdjointPartL ℝ (Matrix n n ℂ))).hasStrictFDerivAt.comp 1
    ((hs.restrictScalars ℝ).const_smul (-I))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

omit [DecidableEq n] in
/-- Below `2 / (5 (|n| + 1))` both radius conditions of the logarithmic chart hold. -/
theorem le_two_div_five_and_mul_card_lt {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 2 / (5 * (Fintype.card n + 1))) : t ≤ 2 / 5 ∧ t * Fintype.card n < 2 := by
  have hc : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have h5 : (0 : ℝ) < 5 * (Fintype.card n + 1) := by positivity
  rw [lt_div_iff₀ h5] at ht
  constructor <;> nlinarith

/-- **The logarithmic chart at `u` inverts the exponential chart at `u`**: if
`‖w u⋆ - 1‖ < 2 / (5 (|n| + 1))`, then `exp (i (-i log (w u⋆))₀) u = w`. -/
theorem expTracelessPart_tracelessPart_seriesLog_mul_star_mul {u w : specialUnitaryGroup n ℂ}
    (h : ‖(w : Matrix n n ℂ) * star (u : Matrix n n ℂ) - 1‖ < 2 / (5 * (Fintype.card n + 1))) :
    expTracelessPart (tracelessToSelfAdjoint n (tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ ((w : Matrix n n ℂ) * star (u : Matrix n n ℂ)))))) * u = w := by
  obtain ⟨h₁, h₂⟩ := le_two_div_five_and_mul_card_lt (n := n) (norm_nonneg _) h
  have hg := expTracelessPart_selfAdjointPartL_seriesLog (g := w * u⁻¹) h₁ h₂
  rw [expTracelessPart_tracelessToSelfAdjoint_tracelessPart]
  exact (congrArg (· * u) hg).trans (inv_mul_cancel_right w u)

/-- **The logarithmic chart at `v` vanishes near `v` only at `v`**: if
`‖v⋆ d - 1‖ < 2 / (5 (|n| + 1))` and `(-i log (v⋆ d))₀ = 0`, then `d = v`. -/
theorem eq_of_tracelessPart_selfAdjointPartL_seriesLog_star_mul_eq_zero
    {v d : specialUnitaryGroup n ℂ}
    (h : ‖star (v : Matrix n n ℂ) * (d : Matrix n n ℂ) - 1‖ < 2 / (5 * (Fintype.card n + 1)))
    (h0 : tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (star (v : Matrix n n ℂ) * (d : Matrix n n ℂ)))) = 0) : d = v := by
  obtain ⟨h₁, h₂⟩ := le_two_div_five_and_mul_card_lt (n := n) (norm_nonneg _) h
  exact (inv_mul_eq_one.1
    (eq_one_of_tracelessPart_selfAdjointPartL_seriesLog_eq_zero (g := v⁻¹ * d) h₁ h₂ h0)).symm

/-- **The logarithmic chart at `v` along a strictly differentiable map**: if `D` has the strict
derivative `D₀` at `x₀` and `D x₀ = v ∈ SU(n)`, then `x ↦ (-i log (v⋆ D x))₀` has the strict
derivative `x ↦ (-i v⋆ D₀ x)₀` at `x₀`. -/
theorem _root_.HasStrictFDerivAt.tracelessPart_selfAdjointPartL_seriesLog_star_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E → Matrix n n ℂ} {D₀ : E →L[ℝ] Matrix n n ℂ}
    {x₀ : E} (hD : HasStrictFDerivAt D D₀ x₀) {v : specialUnitaryGroup n ℂ}
    (hv : D x₀ = v) :
    HasStrictFDerivAt (fun x ↦ tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
        ((-I) • seriesLog ℂ (star (v : Matrix n n ℂ) * D x))))
      ((tracelessPart n).comp ((selfAdjointPartL ℝ (Matrix n n ℂ)).comp ((-I) •
        (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (star (v : Matrix n n ℂ))).restrictScalars
          ℝ).comp D₀))) x₀ := by
  have h1 : star (v : Matrix n n ℂ) * D x₀ = 1 := by
    rw [hv]
    exact Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 v.2).1
  have hlog := hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one (n := n)
  rw [← h1] at hlog
  have hm : HasStrictFDerivAt (fun x ↦ star (v : Matrix n n ℂ) * D x)
      ((((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (star (v : Matrix n n ℂ))).restrictScalars
        ℝ).comp D₀) x₀ :=
    (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (star (v : Matrix n n ℂ))).restrictScalars
      ℝ).hasStrictFDerivAt.comp x₀ hD
  exact (hlog.comp x₀ hm).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- The logarithmic chart at `u`, `a ↦ (-i log (a u⋆))₀`, is differentiable at `u`. -/
theorem differentiableAt_tracelessPart_selfAdjointPartL_seriesLog_mul_star
    (u : specialUnitaryGroup n ℂ) :
    DifferentiableAt ℝ (fun a : Matrix n n ℂ ↦ tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (a * star (u : Matrix n n ℂ))))) u := by
  have h1 : (u : Matrix n n ℂ) * star (u : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 u.2).1
  have hlog :=
    (hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one (n := n)).differentiableAt
  rw [← h1] at hlog
  have hf : DifferentiableAt ℝ (fun a : Matrix n n ℂ ↦ a * star (u : Matrix n n ℂ)) u :=
    differentiableAt_id.mul_const _
  have h := hlog.comp (u : Matrix n n ℂ) hf
  exact h

/-- The exponential chart of `SU(n)`-valued fields at `U`, `x ↦ (exp (i x l) U l)_l`, is
differentiable at `0` in the matrix coordinates. -/
theorem differentiableAt_coe_expTracelessPart_mul_zero {Λ : Type*} [Finite Λ]
    (U : Λ → specialUnitaryGroup n ℂ) :
    DifferentiableAt ℝ (fun (x : Λ → tracelessSelfAdjoint n) (l : Λ) ↦
      ((expTracelessPart (tracelessToSelfAdjoint n (x l)) * U l : specialUnitaryGroup n ℂ) :
        Matrix n n ℂ)) 0 := by
  obtain ⟨_⟩ := nonempty_fintype Λ
  refine differentiableAt_pi.2 fun l ↦ ?_
  change DifferentiableAt ℝ (fun x : Λ → tracelessSelfAdjoint n ↦
    (expTracelessPart (tracelessToSelfAdjoint n (x l)) : Matrix n n ℂ) * (U l : Matrix n n ℂ)) 0
  have h0 : DifferentiableAt ℝ (fun X : tracelessSelfAdjoint n ↦
      (expTracelessPart (tracelessToSelfAdjoint n X) : Matrix n n ℂ))
      ((0 : Λ → tracelessSelfAdjoint n) l) :=
    hasStrictFDerivAt_coe_expTracelessPart_zero.differentiableAt
  have h1 := h0.comp (0 : Λ → tracelessSelfAdjoint n)
    (differentiableAt_apply (𝕜 := ℝ) l (0 : Λ → tracelessSelfAdjoint n))
  have h2 := h1.mul_const (U l : Matrix n n ℂ)
  exact h2

/-- **The logarithmic chart of `SU(n)`-valued data along a strictly differentiable map**: if
`D` has the strict derivative `D₀` at `x₀` and `D x₀ = V`, then `x ↦ ((-i log (V(b)⋆ D x b))₀)_b`
has a strict derivative `G₀` at `x₀`, with `G₀ x b = (-i V(b)⋆ D₀ x b)₀`. -/
theorem _root_.HasStrictFDerivAt.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi
    {E κ : Type*} {β : κ → Type*} [Finite κ] [∀ i, Finite (β i)] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : E → (i : κ) → β i → Matrix n n ℂ}
    {D₀ : E →L[ℝ] ((i : κ) → β i → Matrix n n ℂ)} {x₀ : E} (hD : HasStrictFDerivAt D D₀ x₀)
    {V : (i : κ) → β i → specialUnitaryGroup n ℂ} (hV : ∀ i b, D x₀ i b = V i b) :
    ∃ G₀ : E →L[ℝ] ((i : κ) → β i → tracelessSelfAdjoint n),
      (∀ x i b, G₀ x i b = tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
        ((-I) • (star (V i b : Matrix n n ℂ) * D₀ x i b)))) ∧
      HasStrictFDerivAt (fun x i b ↦ tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
        ((-I) • seriesLog ℂ (star (V i b : Matrix n n ℂ) * D x i b)))) G₀ x₀ := by
  have := Fintype.ofFinite κ
  have : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  refine ⟨ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦
    (tracelessPart n).comp ((selfAdjointPartL ℝ (Matrix n n ℂ)).comp ((-I) •
      (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)) (star (V i b : Matrix n n ℂ))).restrictScalars
        ℝ).comp ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.proj i).comp D₀)))),
    fun x i b ↦ ?_, ?_⟩
  · simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.proj_apply]
  · refine hasStrictFDerivAt_pi.2 fun i ↦ hasStrictFDerivAt_pi.2 fun b ↦ ?_
    have hc := hasStrictFDerivAt_pi'.1 (hasStrictFDerivAt_pi'.1 hD i) b
    exact hc.tracelessPart_selfAdjointPartL_seriesLog_star_mul (hV i b)

/-- **A local inverse of the exponential chart of `SU(n)`-valued fields at `U`**: the logarithmic
chart `a ↦ ((-i log (a l U(l)⋆))₀)_l` is differentiable at `U` and vanishes there, and on a
neighbourhood of `U` in the matrix coordinates it inverts `x ↦ (exp (i x l) U l)_l`. -/
theorem exists_localInverse_expTracelessPart_mul {Λ : Type*} [Finite Λ]
    (U : Λ → specialUnitaryGroup n ℂ) :
    ∃ ch : (Λ → Matrix n n ℂ) → Λ → tracelessSelfAdjoint n, ∃ O : Set (Λ → Matrix n n ℂ),
      DifferentiableAt ℝ ch (fun l ↦ (U l : Matrix n n ℂ)) ∧
      ch (fun l ↦ (U l : Matrix n n ℂ)) = 0 ∧ O ∈ 𝓝 (fun l ↦ (U l : Matrix n n ℂ)) ∧
      ∀ W : Λ → specialUnitaryGroup n ℂ, (fun l ↦ (W l : Matrix n n ℂ)) ∈ O →
        (fun l ↦ expTracelessPart (tracelessToSelfAdjoint n
          (ch (fun l ↦ (W l : Matrix n n ℂ)) l)) * U l) = W := by
  have := Fintype.ofFinite Λ
  have h1 : ∀ l, (U l : Matrix n n ℂ) * star (U l : Matrix n n ℂ) = 1 := fun l ↦
    Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 (U l).2).1
  refine ⟨fun a l ↦ tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • seriesLog ℂ (a l * star (U l : Matrix n n ℂ)))),
    {a | ∀ l, ‖a l * star (U l : Matrix n n ℂ) - 1‖ < 2 / (5 * (Fintype.card n + 1))}, ?_, ?_,
    ?_, fun W hW ↦ funext fun l ↦ expTracelessPart_tracelessPart_seriesLog_mul_star_mul (hW l)⟩
  · refine differentiableAt_pi.2 fun l ↦ ?_
    have h := (differentiableAt_tracelessPart_selfAdjointPartL_seriesLog_mul_star (U l)).comp
      (fun l ↦ (U l : Matrix n n ℂ))
      (differentiableAt_apply (𝕜 := ℝ) l (fun l ↦ (U l : Matrix n n ℂ)))
    exact h
  · funext l
    simp only [h1, seriesLog_one, smul_zero, map_zero, Pi.zero_apply]
  · refine Filter.eventually_all.2 fun l ↦ ?_
    have hc : ContinuousAt (fun a : Λ → Matrix n n ℂ ↦ ‖a l * star (U l : Matrix n n ℂ) - 1‖)
        (fun l ↦ (U l : Matrix n n ℂ)) :=
      (((continuous_apply l).mul continuous_const).sub continuous_const).norm.continuousAt
    have h0 : ‖(fun l ↦ (U l : Matrix n n ℂ)) l * star (U l : Matrix n n ℂ) - 1‖ <
        2 / (5 * (Fintype.card n + 1)) := by
      simp only [h1, sub_self, norm_zero]
      positivity
    exact hc.eventually (gt_mem_nhds h0)

/-- **The exponential chart of `SU(n)`-valued fields at `U` has the strict derivative
`x ↦ (i x l U(l))_l` at `0`.** -/
theorem hasStrictFDerivAt_coe_expTracelessPart_mul_zero {Λ : Type*} [Finite Λ]
    (U : Λ → specialUnitaryGroup n ℂ) :
    HasStrictFDerivAt (fun (x : Λ → tracelessSelfAdjoint n) (l : Λ) ↦
      ((expTracelessPart (tracelessToSelfAdjoint n (x l)) * U l : specialUnitaryGroup n ℂ) :
        Matrix n n ℂ))
      (ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip
        (U l : Matrix n n ℂ)).comp ((I • (tracelessSelfAdjoint n).subtypeL).comp
          (ContinuousLinearMap.proj l))) 0 := by
  obtain ⟨_⟩ := nonempty_fintype Λ
  refine hasStrictFDerivAt_pi.2 fun l ↦ ?_
  change HasStrictFDerivAt (fun x : Λ → tracelessSelfAdjoint n ↦
    (expTracelessPart (tracelessToSelfAdjoint n (x l)) : Matrix n n ℂ) * (U l : Matrix n n ℂ)) _ 0
  have h0 : HasStrictFDerivAt (fun X : tracelessSelfAdjoint n ↦
      (expTracelessPart (tracelessToSelfAdjoint n X) : Matrix n n ℂ))
      (I • (tracelessSelfAdjoint n).subtypeL) ((0 : Λ → tracelessSelfAdjoint n) l) :=
    hasStrictFDerivAt_coe_expTracelessPart_zero
  have h1 := h0.comp (0 : Λ → tracelessSelfAdjoint n)
    (hasStrictFDerivAt_apply (𝕜 := ℝ) l (0 : Λ → tracelessSelfAdjoint n))
  have h2 := h1.mul_const' (U l : Matrix n n ℂ)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **The logarithmic part of `X ↦ i X u` at a unitary `u` is the adjoint action of `u⋆`**:
`(-i u⋆ (i X u))₀ = u⋆ X u` for traceless self-adjoint `X`. -/
theorem _root_.Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul
    (u : unitary (Matrix n n ℂ)) (X : tracelessSelfAdjoint n) :
    tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • (star (u : Matrix n n ℂ) * ((I • (X : Matrix n n ℂ)) * u)))) =
        tracelessUnitaryConj (star u) X := by
  have h : (-I) • (star (u : Matrix n n ℂ) * ((I • (X : Matrix n n ℂ)) * u)) =
      ((tracelessToSelfAdjoint n (tracelessUnitaryConj (star u) X) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) := by
    rw [coe_tracelessToSelfAdjoint, coe_tracelessUnitaryConj_apply, Unitary.coe_star, star_star,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul,
      Matrix.mul_assoc]
  rw [h, selfAdjointPartL_coe, tracelessPart_tracelessToSelfAdjoint]

/-- **The exponential chart of `SU(n)`-valued fields is analytic on every link**:
`x ↦ exp (i x l) U(l)` at every point. -/
theorem analyticAt_coe_expTracelessPart_mul_apply {Λ : Type*} [Fintype Λ]
    (U : Λ → specialUnitaryGroup n ℂ) (l : Λ) (x₀ : Λ → tracelessSelfAdjoint n) :
    AnalyticAt ℝ (fun x : Λ → tracelessSelfAdjoint n ↦
      ((expTracelessPart (tracelessToSelfAdjoint n (x l)) * U l : specialUnitaryGroup n ℂ) :
        Matrix n n ℂ)) x₀ := by
  have h1 := ((I • (tracelessSelfAdjoint n).subtypeL).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ ↦ tracelessSelfAdjoint n) l)).analyticAt x₀
  have h2 := AnalyticAt.comp (g := NormedSpace.exp) (NormedSpace.exp_analytic (𝕂 := ℝ) _) h1
  refine (h2.mul (analyticAt_const (v := (U l : Matrix n n ℂ)))).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Submonoid.coe_mul, coe_expTracelessPart_tracelessToSelfAdjoint]
  rfl

/-- **A differentiable curve in `SU(n)` has the derivative `i X γ(0)`, `X` traceless
self-adjoint**: in the logarithmic chart at `γ 0` the curve is `exp (i ζ(t)) γ(0)` near `0`, with
`ζ` differentiable and `𝔰𝔲(n)`-valued. -/
theorem exists_eq_I_smul_mul_of_hasDerivAt {γ : ℝ → specialUnitaryGroup n ℂ}
    {D : Matrix n n ℂ} (hγ : HasDerivAt (fun t ↦ (γ t : Matrix n n ℂ)) D 0) :
    ∃ X : tracelessSelfAdjoint n, D = (I • (X : Matrix n n ℂ)) * (γ 0 : Matrix n n ℂ) := by
  have hu : (γ 0 : Matrix n n ℂ) * star (γ 0 : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 (γ 0).2).1
  have hlog := hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one (n := n)
  rw [← hu] at hlog
  have hζ := hlog.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hγ.mul_const (star (γ 0 : Matrix n n ℂ)))
  have hζ0 : tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) • seriesLog ℂ
      ((γ 0 : Matrix n n ℂ) * star (γ 0 : Matrix n n ℂ)))) = 0 := by
    rw [hu, (seriesLog_spec (B := Matrix n n ℂ)).2.1, smul_zero, map_zero, map_zero]
  have hE := hasStrictFDerivAt_coe_expTracelessPart_zero (n := n)
  rw [← hζ0] at hE
  have hc := (hE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζ).mul_const (γ 0 : Matrix n n ℂ)
  have h0 : ‖(γ 0 : Matrix n n ℂ) * star (γ 0 : Matrix n n ℂ) - 1‖ <
      2 / (5 * ((Fintype.card n : ℝ) + 1)) := by
    rw [hu, sub_self, norm_zero]
    positivity
  have hcont : ContinuousAt
      (fun t ↦ ‖(γ t : Matrix n n ℂ) * star (γ 0 : Matrix n n ℂ) - 1‖) 0 :=
    ((hγ.continuousAt.mul continuousAt_const).sub continuousAt_const).norm
  have hev := hcont.eventually_lt continuousAt_const h0
  refine ⟨tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
    ((-I) • (D * star (γ 0 : Matrix n n ℂ)))), (hγ.unique (hc.congr_of_eventuallyEq ?_)).trans rfl⟩
  filter_upwards [hev] with t ht
  have h := congrArg (fun g : specialUnitaryGroup n ℂ ↦ (g : Matrix n n ℂ))
    (expTracelessPart_tracelessPart_seriesLog_mul_star_mul ht)
  simp only [Submonoid.coe_mul] at h
  exact h.symm

/-- **The logarithmic part of the derivative of a curve in `SU(n)` vanishes only if the
derivative does**: `(-i γ(0)⋆ D)₀ = 0` forces `D = 0` (`exists_eq_I_smul_mul_of_hasDerivAt`). -/
theorem eq_zero_of_hasDerivAt_of_tracelessPart_eq_zero {γ : ℝ → specialUnitaryGroup n ℂ}
    {D : Matrix n n ℂ} (hγ : HasDerivAt (fun t ↦ (γ t : Matrix n n ℂ)) D 0)
    (h : tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ)
      ((-I) • (star (γ 0 : Matrix n n ℂ) * D))) = 0) : D = 0 := by
  obtain ⟨X, rfl⟩ := exists_eq_I_smul_mul_of_hasDerivAt hγ
  let u : unitary (Matrix n n ℂ) := ⟨γ 0, (mem_specialUnitaryGroup_iff.1 (γ 0).2).1⟩
  have h' := Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul u X
  have h'' : Matrix.tracelessUnitaryConj (star u) X = 0 := h'.symm.trans h
  have hX : X = 0 := by
    have h1 := Matrix.tracelessUnitaryConj_star_apply (star u) X
    rw [star_star, h'', map_zero] at h1
    exact h1.symm
  rw [hX, Submodule.coe_zero, smul_zero, Matrix.zero_mul]

end Matrix.specialUnitaryGroup


/-! ### Axiom guards -/

/-- info:
'Matrix.specialUnitaryGroup.expTracelessPart_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms expTracelessPart_zero

/-- info:
'Matrix.specialUnitaryGroup.coe_expTracelessPart_tracelessToSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms coe_expTracelessPart_tracelessToSelfAdjoint

/-- info:
'Matrix.specialUnitaryGroup.expTracelessPart_tracelessToSelfAdjoint_tracelessPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms expTracelessPart_tracelessToSelfAdjoint_tracelessPart

/-- info:
'Matrix.specialUnitaryGroup.hasStrictFDerivAt_coe_expTracelessPart_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms hasStrictFDerivAt_coe_expTracelessPart_zero

/-- info:
'Matrix.specialUnitaryGroup.expTracelessPart_selfAdjointPartL_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms expTracelessPart_selfAdjointPartL_seriesLog

/-- info:
'Matrix.specialUnitaryGroup.eq_one_of_tracelessPart_selfAdjointPartL_seriesLog_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms eq_one_of_tracelessPart_selfAdjointPartL_seriesLog_eq_zero

/-- info:
'Matrix.specialUnitaryGroup.hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms hasStrictFDerivAt_tracelessPart_selfAdjointPartL_seriesLog_one

/-- info:
'Matrix.specialUnitaryGroup.le_two_div_five_and_mul_card_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms le_two_div_five_and_mul_card_lt

/-- info:
'Matrix.specialUnitaryGroup.expTracelessPart_tracelessPart_seriesLog_mul_star_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms expTracelessPart_tracelessPart_seriesLog_mul_star_mul

/-- info:
'Matrix.specialUnitaryGroup.eq_of_tracelessPart_selfAdjointPartL_seriesLog_star_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms eq_of_tracelessPart_selfAdjointPartL_seriesLog_star_mul_eq_zero

/-- info:
'Matrix.specialUnitaryGroup.differentiableAt_tracelessPart_selfAdjointPartL_seriesLog_mul_star'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms differentiableAt_tracelessPart_selfAdjointPartL_seriesLog_mul_star

/-- info:
'Matrix.specialUnitaryGroup.differentiableAt_coe_expTracelessPart_mul_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms differentiableAt_coe_expTracelessPart_mul_zero

/-- info:
'HasStrictFDerivAt.tracelessPart_selfAdjointPartL_seriesLog_star_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.tracelessPart_selfAdjointPartL_seriesLog_star_mul

/-- info:
'Matrix.specialUnitaryGroup.exists_localInverse_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open Matrix.specialUnitaryGroup in
#print axioms exists_localInverse_expTracelessPart_mul

/-- info:
'HasStrictFDerivAt.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HasStrictFDerivAt.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi

/-- info:
'Matrix.specialUnitaryGroup.hasStrictFDerivAt_coe_expTracelessPart_mul_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.hasStrictFDerivAt_coe_expTracelessPart_mul_zero

/-- info:
'Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul

/-- info:
'Matrix.specialUnitaryGroup.analyticAt_coe_expTracelessPart_mul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.analyticAt_coe_expTracelessPart_mul_apply

/-- info:
'Matrix.specialUnitaryGroup.exists_eq_I_smul_mul_of_hasDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.exists_eq_I_smul_mul_of_hasDerivAt

/-- info:
'Matrix.specialUnitaryGroup.eq_zero_of_hasDerivAt_of_tracelessPart_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.specialUnitaryGroup.eq_zero_of_hasDerivAt_of_tracelessPart_eq_zero
