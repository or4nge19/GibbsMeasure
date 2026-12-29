/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents
public import GibbsMeasure.Mathlib.Analysis.Complex.VariableSetComponent
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Components by sets of variables: algebra, and the bound by one mixed derivative

For `f` on `ι → M` and a finite set `S` of coordinates, `Function.variableSetComponent f S` is
`f_S(z) = ∑_{T ⊆ S} (-1)^{|S \ T|} f(z^T)`, where `z^T` keeps the coordinates in `T` and sets the
others to zero: by definition, the alternating powerset sum of
`Finset.sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero` at the set function `T ↦ f(z^T)`.

* `Function.variableSetComponent_empty`: `f_∅(z) = f(0)`; `variableSetComponent_add`,
  `variableSetComponent_sub`: linearity in `f`; `variableSetComponent_const`: the components of a
  constant with a nonempty variable set vanish; `variableSetComponent_congr`: `f_S(z)` depends only
  on the values `f(z^T)`, `T ⊆ S`.
* `Function.variableSetComponent_eq_zero_of_update_eq`: a component vanishes when one of its
  variables is absent from `f`.
* `norm_fwdDiff_fwdDiff_smul_le`: a second forward difference `Δ_{b • v} Δ_{a • u} f (y)` is at most
  `C ‖a‖ ‖b‖` when `f`, `Df` are differentiable and `‖D²f (p) u v‖ ≤ C` at the points
  `p = y + α • u + β • v` with `‖α‖ ≤ ‖a‖`, `‖β‖ ≤ ‖b‖` (the mean value inequality along `v`, then
  along `u`).
* `Function.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul`: for distinct `i, j ∈ S` and
  `f`, `Df` differentiable at every point of the closed polydisc `|z|_∞ ≤ R`,
  `sup_{|z|_∞ ≤ R} ‖f_S(z)‖ ≤ 2^{|S|-2} R² sup_{|z|_∞ ≤ R} ‖∂_i ∂_j f(z)‖`, with
  `∂_i ∂_j f(z) = D²f (z) e_i e_j`;
  `AnalyticOnNhd.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul` for `f` analytic on a
  set containing the closed polydisc, the mixed derivative written
  `iteratedFDeriv ℂ 2 f z ![e_i, e_j]`.
-/

@[expose] public section

open Finset fwdDiff

namespace Function

section Algebra

variable {ι M E : Type*} [DecidableEq ι] [AddCommMonoid M] [NormedAddCommGroup E]

/-- The component with no variable is the value at `0`. -/
theorem variableSetComponent_empty (f : (ι → M) → E) (z : ι → M) :
    variableSetComponent f ∅ z = f 0 := by
  simp [variableSetComponent]

/-- The component of a sum is the sum of the components. -/
theorem variableSetComponent_add (f g : (ι → M) → E) (S : Finset ι) (z : ι → M) :
    variableSetComponent (f + g) S z = variableSetComponent f S z + variableSetComponent g S z := by
  simp only [variableSetComponent, Pi.add_apply, smul_add, sum_add_distrib]

/-- The component of a difference is the difference of the components. -/
theorem variableSetComponent_sub (f g : (ι → M) → E) (S : Finset ι) (z : ι → M) :
    variableSetComponent (f - g) S z = variableSetComponent f S z - variableSetComponent g S z := by
  simp only [variableSetComponent, Pi.sub_apply, smul_sub, sum_sub_distrib]

/-- The components of a constant with a nonempty variable set vanish. -/
theorem variableSetComponent_const (e : E) {S : Finset ι} (hS : S.Nonempty) (z : ι → M) :
    variableSetComponent (fun _ ↦ e) S z = 0 := by
  obtain ⟨i, hi⟩ := hS
  exact sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero hi (g := fun _ ↦ e) fun _ _ ↦ rfl

/-- A component depends only on the values of the function at the points `z^T`, `T ⊆ S`. -/
theorem variableSetComponent_congr {f g : (ι → M) → E} {S : Finset ι} {z : ι → M}
    (h : ∀ T ⊆ S, f (restrictCoordinates T z) = g (restrictCoordinates T z)) :
    variableSetComponent f S z = variableSetComponent g S z := by
  simp only [variableSetComponent]
  exact sum_congr rfl fun T hT ↦ by rw [h T (mem_powerset.1 hT)]

/-- **A component vanishes when one of its variables is absent**: if `i ∈ S` and `f` does not
depend on the coordinate `i`, then `f_S = 0`. -/
theorem variableSetComponent_eq_zero_of_update_eq {f : (ι → M) → E} {S : Finset ι} {i : ι}
    (hi : i ∈ S) (hf : ∀ x w, f (update x i w) = f x) (z : ι → M) :
    variableSetComponent f S z = 0 := by
  refine sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero hi
    (g := fun T ↦ f (restrictCoordinates T z)) fun T hT ↦ ?_
  have hiT : i ∉ T := fun h ↦ notMem_erase i S (hT h)
  have h : restrictCoordinates (insert i T) z = update (restrictCoordinates T z) i (z i) := by
    ext k
    by_cases hk : k = i
    · rw [hk]
      simp
    · simp [restrictCoordinates, hk]
  simp only [h, hf]

end Algebra

end Function

section SecondDifference

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **A second forward difference is bounded by one mixed second derivative**: if `f` and `Df`
are differentiable at the points `y + α • u + β • v` with `‖α‖ ≤ ‖a‖`, `‖β‖ ≤ ‖b‖`, and
`‖D²f (y + α • u + β • v) u v‖ ≤ C` there, then `‖Δ_{b • v} Δ_{a • u} f (y)‖ ≤ C ‖a‖ ‖b‖`. -/
theorem norm_fwdDiff_fwdDiff_smul_le {f : V → F} {y u v : V} {a b : ℂ} {C : ℝ}
    (hf : ∀ α β : ℂ, ‖α‖ ≤ ‖a‖ → ‖β‖ ≤ ‖b‖ → DifferentiableAt ℂ f (y + α • u + β • v))
    (hf' : ∀ α β : ℂ, ‖α‖ ≤ ‖a‖ → ‖β‖ ≤ ‖b‖ →
      DifferentiableAt ℂ (fderiv ℂ f) (y + α • u + β • v))
    (hC : ∀ α β : ℂ, ‖α‖ ≤ ‖a‖ → ‖β‖ ≤ ‖b‖ →
      ‖fderiv ℂ (fderiv ℂ f) (y + α • u + β • v) u v‖ ≤ C) :
    ‖Δ_[b • v] (Δ_[a • u] f) y‖ ≤ C * ‖a‖ * ‖b‖ := by
  -- the difference along `u` of the derivative along `v`
  have hinner : ∀ β : ℂ, ‖β‖ ≤ ‖b‖ →
      ‖fderiv ℂ f (y + a • u + β • v) v - fderiv ℂ f (y + β • v) v‖ ≤ C * ‖a‖ := by
    intro β hβ
    have hderiv : ∀ α ∈ Metric.closedBall (0 : ℂ) ‖a‖,
        HasDerivWithinAt (fun α : ℂ ↦ fderiv ℂ f (y + α • u + β • v) v)
          (fderiv ℂ (fderiv ℂ f) (y + α • u + β • v) u v)
          (Metric.closedBall (0 : ℂ) ‖a‖) α := by
      intro α hα
      have hα' : ‖α‖ ≤ ‖a‖ := mem_closedBall_zero_iff.1 hα
      have hℓ : HasDerivAt (fun α : ℂ ↦ y + α • u + β • v) u α := by
        simpa using HasDerivAt.add_const (β • v)
          (HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id α) u))
      have hD := (hf' α β hα' hβ).hasFDerivAt.comp_hasDerivAt α hℓ
      have hA := (ContinuousLinearMap.apply ℂ F v).hasFDerivAt.comp_hasDerivAt α hD
      have hψ : HasDerivAt (fun α : ℂ ↦ fderiv ℂ f (y + α • u + β • v) v)
          (fderiv ℂ (fderiv ℂ f) (y + α • u + β • v) u v) α := by
        simpa [Function.comp_def] using hA
      exact hψ.hasDerivWithinAt
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun α hα ↦ hC α β (mem_closedBall_zero_iff.1 hα) hβ) (convex_closedBall 0 ‖a‖)
      (Metric.mem_closedBall_self (norm_nonneg a)) (mem_closedBall_zero_iff.2 le_rfl)
    simpa using h
  have hderiv : ∀ β ∈ Metric.closedBall (0 : ℂ) ‖b‖,
      HasDerivWithinAt (fun β : ℂ ↦ f (y + a • u + β • v) - f (y + β • v))
        (fderiv ℂ f (y + a • u + β • v) v - fderiv ℂ f (y + β • v) v)
        (Metric.closedBall (0 : ℂ) ‖b‖) β := by
    intro β hβ
    have hβ' : ‖β‖ ≤ ‖b‖ := mem_closedBall_zero_iff.1 hβ
    have h1 : HasDerivAt (fun β : ℂ ↦ y + a • u + β • v) v β := by
      simpa using HasDerivAt.const_add (y + a • u) (HasDerivAt.smul_const (hasDerivAt_id β) v)
    have h2 : HasDerivAt (fun β : ℂ ↦ y + β • v) v β := by
      simpa using HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id β) v)
    have hf0 : DifferentiableAt ℂ f (y + β • v) := by
      simpa using hf 0 β (by simp) hβ'
    have hd1 := (hf a β le_rfl hβ').hasFDerivAt.comp_hasDerivAt β h1
    have hd2 := hf0.hasFDerivAt.comp_hasDerivAt β h2
    exact (hd1.sub hd2).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun β hβ ↦ hinner β (mem_closedBall_zero_iff.1 hβ)) (convex_closedBall 0 ‖b‖)
    (Metric.mem_closedBall_self (norm_nonneg b)) (mem_closedBall_zero_iff.2 le_rfl)
  have hΔ : Δ_[b • v] (Δ_[a • u] f) y =
      (f (y + a • u + b • v) - f (y + b • v)) - (f (y + a • u) - f y) := by
    simp only [fwdDiff]
    rw [add_right_comm y (b • v) (a • u)]
  rw [hΔ]
  simpa using h

end SecondDifference

namespace Function

section MixedDerivative

variable {ι F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A component with two marked variables is bounded by their mixed derivative**: for distinct
`i, j ∈ S`, if `f` and `Df` are differentiable on the closed polydisc `|t|_∞ ≤ R` and
`‖∂_i ∂_j f‖ = ‖D²f (t) e_i e_j‖ ≤ C` there, then `‖f_S(z)‖ ≤ 2^{|S|-2} R² C` on that polydisc.
Proof: the `2^{|S|-2}` step `norm_variableSetComponent_le_pow_card_sub_two_mul`, and the second
differences along `z_i e_i`, `z_j e_j` by `norm_fwdDiff_fwdDiff_smul_le`. -/
theorem norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul [Finite ι] {f : (ι → ℂ) → F}
    {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) {R C : ℝ}
    (hf : ∀ t : ι → ℂ, (∀ k, ‖t k‖ ≤ R) → DifferentiableAt ℂ f t)
    (hf' : ∀ t : ι → ℂ, (∀ k, ‖t k‖ ≤ R) → DifferentiableAt ℂ (fderiv ℂ f) t)
    (hC : ∀ t : ι → ℂ, (∀ k, ‖t k‖ ≤ R) →
      ‖fderiv ℂ (fderiv ℂ f) t (Pi.single i 1) (Pi.single j 1)‖ ≤ C)
    {z : ι → ℂ} (hz : ∀ k, ‖z k‖ ≤ R) :
    ‖variableSetComponent f S z‖ ≤ 2 ^ (S.card - 2) * R ^ 2 * C := by
  cases nonempty_fintype ι
  have hR : 0 ≤ R := (norm_nonneg _).trans (hz i)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z hz)
  have hsingle : ∀ k : ι, (Pi.single k (z k) : ι → ℂ) = z k • Pi.single k 1 := by
    intro k
    ext l
    by_cases hl : l = k
    · rw [hl]
      simp
    · simp [hl]
  rw [mul_assoc]
  refine norm_variableSetComponent_le_pow_card_sub_two_mul f hi hj hij z fun T hT ↦ ?_
  have hiT : i ∉ T := fun h ↦ (mem_erase.1 (mem_erase.1 (hT h)).2).1 rfl
  have hjT : j ∉ T := fun h ↦ (mem_erase.1 (hT h)).1 rfl
  have hy : ∑ k ∈ T, Pi.single k (z k) = restrictCoordinates T z := by
    simpa using zero_add_sum_single_eq_restrictCoordinates T z
  have hpt : ∀ α β : ℂ, ‖α‖ ≤ ‖z i‖ → ‖β‖ ≤ ‖z j‖ →
      ∀ k, ‖(restrictCoordinates T z + α • Pi.single i 1 + β • Pi.single j 1 : ι → ℂ) k‖ ≤ R := by
    intro α β hα hβ k
    have hval : (restrictCoordinates T z + α • Pi.single i 1 + β • Pi.single j 1 : ι → ℂ) k =
        (if k ∈ T then z k else 0) + (if k = i then α else 0) + (if k = j then β else 0) := by
      simp [Pi.single_apply]
    rw [hval]
    rcases eq_or_ne k i with rfl | hki
    · simpa [hiT, hij] using hα.trans (hz _)
    rcases eq_or_ne k j with rfl | hkj
    · simpa [hjT, hki] using hβ.trans (hz _)
    simp only [hki, hkj, ↓reduceIte, add_zero]
    split_ifs
    · exact hz k
    · simpa using hR
  rw [hy, hsingle i, hsingle j]
  refine (norm_fwdDiff_fwdDiff_smul_le (fun α β hα hβ ↦ hf _ (hpt α β hα hβ))
    (fun α β hα hβ ↦ hf' _ (hpt α β hα hβ)) (fun α β hα hβ ↦ hC _ (hpt α β hα hβ))).trans ?_
  calc C * ‖z i‖ * ‖z j‖ ≤ C * R * R :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hz i) hC0) (hz j) (norm_nonneg _)
          (mul_nonneg hC0 hR)
    _ = R ^ 2 * C := by ring

/-- **A component with two marked variables of an analytic function is bounded by their mixed
derivative**: `norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul` for `f` analytic on a
set `U` containing the closed polydisc `|t|_∞ ≤ R`, with `∂_i ∂_j f (t)` written
`iteratedFDeriv ℂ 2 f t ![e_i, e_j]`. -/
theorem _root_.AnalyticOnNhd.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul
    [Fintype ι] [CompleteSpace F] {f : (ι → ℂ) → F} {U : Set (ι → ℂ)} (hf : AnalyticOnNhd ℂ f U)
    {R C : ℝ}
    (hU : ∀ t : ι → ℂ, (∀ k, ‖t k‖ ≤ R) → t ∈ U) {S : Finset ι} {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (hij : i ≠ j)
    (hC : ∀ t : ι → ℂ, (∀ k, ‖t k‖ ≤ R) →
      ‖iteratedFDeriv ℂ 2 f t ![Pi.single i 1, Pi.single j 1]‖ ≤ C)
    {z : ι → ℂ} (hz : ∀ k, ‖z k‖ ≤ R) :
    ‖variableSetComponent f S z‖ ≤ 2 ^ (S.card - 2) * R ^ 2 * C :=
  Function.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul hi hj hij
    (fun t ht ↦ (hf t (hU t ht)).differentiableAt)
    (fun t ht ↦ (hf.fderiv t (hU t ht)).differentiableAt)
    (fun t ht ↦ by simpa [iteratedFDeriv_two_apply] using hC t ht) hz

end MixedDerivative

end Function
