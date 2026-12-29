/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import GibbsMeasure.Mathlib.Analysis.Calculus.IteratedDeriv.SecondDifference

/-!
# The radial smooth transition

`Real.radialTransition a b t = θ((b - |t|) / (b - a))`, `θ = Real.smoothTransition`: the even
function which is `1` on `[-a, a]` (`radialTransition_eq_one`, `a < b`) and `0` off `(-b, b)`
(`radialTransition_eq_zero`, `a ≤ b`), with values in `[0, 1]`. For `0 < a` it is the base bump of
an inner product space at `ℝ`, rescaled by `a`:
`radialTransition a b t = (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun (b / a) (t / a)`
(`radialTransition_eq_toFun_ofInnerProductSpace`). Hence for `0 < a < b` it is smooth
(`contDiff_radialTransition`) with support exactly `(-b, b)` (`support_radialTransition`).

**Bounds.** Every derivative of `θ` is bounded (`smoothTransition.exists_abs_iteratedDeriv_le`:
the derivatives of positive order vanish off `[0, 1]`), with no explicit constant. Hence `θ` is
Lipschitz (`smoothTransition.exists_abs_sub_le`) and its mixed second differences are quadratic
(`smoothTransition.exists_abs_second_sub_le`). For `0 ≤ a < b`,
`radialTransition a b t = θ((b - t)/(b - a)) + θ((b + t)/(b - a)) - 1`
(`radialTransition_eq_add_sub_one`), so with one constant for all `a < b`
`|θ_{a,b}(t) - θ_{a,b}(u)| ≤ C |t - u| / (b - a)` (`exists_abs_radialTransition_sub_le`) and,
for `0 ≤ a`, the mixed second differences are at most `C |h| |h'| / (b - a)²`
(`exists_abs_radialTransition_second_le`).
-/

@[expose] public section

namespace Real

/-- **The radial smooth transition** from `1` on `[-a, a]` to `0` off `(-b, b)`:
`θ((b - |t|) / (b - a))`, `θ = Real.smoothTransition`. -/
noncomputable def radialTransition (a b t : ℝ) : ℝ :=
  smoothTransition ((b - |t|) / (b - a))

variable {a b t : ℝ}

theorem radialTransition_nonneg (a b t : ℝ) : 0 ≤ radialTransition a b t :=
  smoothTransition.nonneg _

theorem radialTransition_le_one (a b t : ℝ) : radialTransition a b t ≤ 1 :=
  smoothTransition.le_one _

theorem radialTransition_mem_Icc (a b t : ℝ) : radialTransition a b t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨radialTransition_nonneg a b t, radialTransition_le_one a b t⟩

@[simp]
theorem radialTransition_neg (a b t : ℝ) : radialTransition a b (-t) = radialTransition a b t := by
  simp [radialTransition, abs_neg]

theorem radialTransition_abs (a b t : ℝ) : radialTransition a b |t| = radialTransition a b t := by
  simp [radialTransition, abs_abs]

/-- **The plateau**: `1` on `[-a, a]`. -/
theorem radialTransition_eq_one (hab : a < b) (ht : |t| ≤ a) : radialTransition a b t = 1 :=
  smoothTransition.one_of_one_le <| (one_le_div (sub_pos.2 hab)).2 (by linarith)

/-- **The support** lies in `[-b, b]`: `0` for `|t| ≥ b`. -/
theorem radialTransition_eq_zero (hab : a ≤ b) (ht : b ≤ |t|) : radialTransition a b t = 0 :=
  smoothTransition.zero_of_nonpos <| div_nonpos_iff.2 <| Or.inr ⟨by linarith, by linarith⟩

/-- **The radial transition is the rescaled base bump of `ℝ`** as an inner product space. -/
theorem radialTransition_eq_toFun_ofInnerProductSpace (ha : 0 < a) (b t : ℝ) :
    radialTransition a b t = (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun (b / a) (t / a) := by
  change _ = smoothTransition ((b / a - ‖t / a‖) / (b / a - 1))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ha, ← sub_div, div_sub_one ha.ne',
    div_div_div_cancel_right₀ ha.ne', radialTransition]

/-- **The radial transition is smooth** for `0 < a < b`. -/
theorem contDiff_radialTransition {n : ℕ∞} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ n (radialTransition a b) := by
  have hf : ContDiff ℝ n fun t : ℝ ↦ (b / a, t / a) :=
    contDiff_const.prodMk (contDiff_id.div_const a)
  have h := ((ContDiffBumpBase.ofInnerProductSpace ℝ).smooth.of_le
    (by exact_mod_cast le_top)).comp_contDiff hf
    fun t ↦ ⟨(one_lt_div ha).2 hab, Set.mem_univ _⟩
  convert h using 1
  funext t
  exact radialTransition_eq_toFun_ofInnerProductSpace ha b t

/-- **The support of the radial transition** is `(-b, b)` for `0 < a < b`. -/
theorem support_radialTransition (ha : 0 < a) (hab : a < b) :
    Function.support (radialTransition a b) = Set.Ioo (-b) b := by
  ext t
  have h := (ContDiffBumpBase.ofInnerProductSpace ℝ).support (b / a) ((one_lt_div ha).2 hab)
  rw [Function.mem_support, radialTransition_eq_toFun_ofInnerProductSpace ha,
    ← Function.mem_support, h, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos ha, div_lt_div_iff_of_pos_right ha, Set.mem_Ioo, abs_lt]

namespace smoothTransition

/-- **Off `[0, 1]` the derivatives of positive order vanish**: `θ` is `0` on `(-∞, 0]` and `1`
on `[1, ∞)`. -/
theorem iteratedDeriv_succ_eq_zero {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    iteratedDeriv (n + 1) smoothTransition x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [(show smoothTransition =ᶠ[nhds x] fun _ ↦ (0 : ℝ) from
      (eventually_lt_nhds hx).mono fun y hy ↦ zero_of_nonpos hy.le).iteratedDeriv_eq,
      iteratedDeriv_const]
    simp
  · rw [(show smoothTransition =ᶠ[nhds x] fun _ ↦ (1 : ℝ) from
      (eventually_gt_nhds hx).mono fun y hy ↦ one_of_one_le hy.le).iteratedDeriv_eq,
      iteratedDeriv_const]
    simp

/-- **The derivatives of positive order have compact support**, in `[0, 1]`. -/
theorem hasCompactSupport_iteratedDeriv_succ (n : ℕ) :
    HasCompactSupport (iteratedDeriv (n + 1) smoothTransition) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦ iteratedDeriv_succ_eq_zero hx n

/-- **Every derivative of the smooth transition is bounded** (`θ`, `θ′`, `θ″`, …), with no
explicit constant. -/
theorem exists_abs_iteratedDeriv_le (n : ℕ) :
    ∃ C, ∀ x, |iteratedDeriv n smoothTransition x| ≤ C := by
  cases n with
  | zero => exact ⟨1, fun x ↦ by rw [iteratedDeriv_zero, abs_of_nonneg (nonneg x)]; exact le_one x⟩
  | succ n =>
    simpa only [Real.norm_eq_abs] using
      ((smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv (n + 1)
        (mod_cast le_top)).bounded_above_of_compact_support
        (hasCompactSupport_iteratedDeriv_succ n)

/-- **The smooth transition is Lipschitz**, with no explicit constant. -/
theorem exists_abs_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    |smoothTransition x - smoothTransition y| ≤ C * |x - y| := by
  obtain ⟨C, hC⟩ := exists_abs_iteratedDeriv_le 1
  refine ⟨C, (abs_nonneg _).trans (hC 0), fun x y ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := smoothTransition)
    (fun z _ ↦ (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero z)
    (fun z _ ↦ by rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hC z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- **The mixed second differences of the smooth transition are quadratic**, with no explicit
constant. -/
theorem exists_abs_second_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t h h' : ℝ,
    |smoothTransition (t + h + h') - smoothTransition (t + h) - smoothTransition (t + h') +
      smoothTransition t| ≤ C * |h| * |h'| := by
  obtain ⟨C, hC⟩ := exists_abs_iteratedDeriv_le 2
  exact ⟨C, (abs_nonneg _).trans (hC 0),
    abs_apply_add_add_sub_le_of_abs_iteratedDeriv_two_le smoothTransition.contDiff hC⟩

end smoothTransition

/-- **The radial transition as a sum of two transitions** (`0 ≤ a < b`): on `t ≥ 0` the second
term is `1`, on `t ≤ 0` the first. -/
theorem radialTransition_eq_add_sub_one (ha : 0 ≤ a) (hab : a < b) (t : ℝ) :
    radialTransition a b t =
      smoothTransition ((b - t) / (b - a)) + smoothTransition ((b + t) / (b - a)) - 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  rcases le_total 0 t with ht | ht
  · rw [radialTransition, abs_of_nonneg ht, smoothTransition.one_of_one_le
      (x := (b + t) / (b - a)) ((one_le_div hba).2 (by linarith))]
    ring
  · rw [radialTransition, abs_of_nonpos ht, sub_neg_eq_add, smoothTransition.one_of_one_le
      (x := (b - t) / (b - a)) ((one_le_div hba).2 (by linarith))]
    ring

/-- **The radial transitions are Lipschitz with constant `C / (b - a)`**, one `C` for all
`a < b`. -/
theorem exists_abs_radialTransition_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ t u : ℝ,
    |radialTransition a b t - radialTransition a b u| ≤ C * |t - u| / (b - a) := by
  obtain ⟨C, hC0, hC⟩ := smoothTransition.exists_abs_sub_le
  refine ⟨C, hC0, fun {a b} hab t u ↦ (hC _ _).trans ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  rw [← sub_div, abs_div, abs_of_pos hba, sub_sub_sub_cancel_left, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((abs_abs_sub_abs_le_abs_sub u t).trans_eq (abs_sub_comm u t)) hba.le) hC0

/-- **The mixed second differences of the radial transitions are at most
`C |h| |h'| / (b - a)²`**, one `C` for all `0 ≤ a < b`. -/
theorem exists_abs_radialTransition_second_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b →
    ∀ t h h' : ℝ, |radialTransition a b (t + h + h') - radialTransition a b (t + h) -
      radialTransition a b (t + h') + radialTransition a b t| ≤
        C * |h| * |h'| / (b - a) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := smoothTransition.exists_abs_second_sub_le
  refine ⟨2 * C, by positivity, fun {a b} ha hab t h h' ↦ ?_⟩
  simp only [radialTransition_eq_add_sub_one ha hab]
  have hba : 0 < b - a := sub_pos.2 hab
  set D := b - a with hD
  have e1 : (b - (t + h + h')) / D = (b - t) / D + -(h / D) + -(h' / D) := by ring
  have e2 : (b - (t + h)) / D = (b - t) / D + -(h / D) := by ring
  have e3 : (b - (t + h')) / D = (b - t) / D + -(h' / D) := by ring
  have f1 : (b + (t + h + h')) / D = (b + t) / D + h / D + h' / D := by ring
  have f2 : (b + (t + h)) / D = (b + t) / D + h / D := by ring
  have f3 : (b + (t + h')) / D = (b + t) / D + h' / D := by ring
  rw [e1, e2, e3, f1, f2, f3]
  have hsplit : ∀ A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : ℝ,
      A₁ + B₁ - 1 - (A₂ + B₂ - 1) - (A₃ + B₃ - 1) + (A₄ + B₄ - 1) =
        (A₁ - A₂ - A₃ + A₄) + (B₁ - B₂ - B₃ + B₄) := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add (hC ((b - t) / D) (-(h / D)) (-(h' / D)))
    (hC ((b + t) / D) (h / D) (h' / D))).trans_eq ?_)
  rw [abs_neg, abs_neg, abs_div, abs_div, abs_of_pos hba]
  ring_nf

end Real
