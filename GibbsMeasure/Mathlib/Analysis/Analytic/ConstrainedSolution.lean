/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.QuadraticFixedPoint
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange
public import GibbsMeasure.Mathlib.Analysis.Analytic.ScaledComposition

/-!
# Solutions of a constrained variational equation by a linearising change

Let `Q : X →L[ℂ] C` be a linear constraint with two right inverses `H`, `H₁` (`Q H = Q H₁ = 1`),
`𝔊 : Y →L[ℂ] X` a Green operator with values in `ker Q` (`Q 𝔊 = 0`), `Cnl : X → C` a remainder of
the constraint, analytic, bounded by `M` on the ball of radius `ρ`, of second order at `0`, and
`W : X → Y` a nonlinearity, analytic with `‖W z‖ ≤ C₄ ‖z‖²` on the ball of radius `a`. For a
source `J : Y` and every `B` in the ball of radius `β` of `C`,

* `A₁(B)` is the unique solution with `‖A₁(B)‖ ≤ ε` of `A₁ = -𝔊 J - 𝔊 W(A₁ + H₁ B)`
  (`exists_analyticOnNhd_eq_sub_comp_add`), and `Q (A₁(B) + H₁ B) = B`;
* `D` is the linearising change of `Cnl` with right inverse `H` (`exists_linearizingChange`);
* the configuration `ℋ(B) = A₁(B) + H₁ B - H D(A₁(B) + H₁ B)` satisfies the nonlinear constraint
  `Q ℋ(B) + Cnl(ℋ(B)) = B`,

and `A₁`, `ℋ` are analytic on the ball of radius `β`, under explicit smallness conditions on
`ε`, `β` in terms of `‖H‖, ‖H₁‖, ‖𝔊‖ ≤ B₀`, `C₄`, `M`, `ρ`, `a`
(`exists_analyticOnNhd_constrainedSolution`). Nothing depends on the spaces beyond these
constants: with scaled supremum norms on lattice fields they are independent of the volume and of
the depth.

**The constraint remainder** (`constraintRemainder_of_norm_le`). For a constraint map `F`
analytic and bounded by `Λ ‖x‖` on the ball of radius `ρ`, the remainder `Cnl = F - F′(0)` has all
the properties required of it, with `M = 3 Λ ρ`, and is quadratic, `‖Cnl z‖ ≤ 8 Λ / ρ ‖z‖²`
(CMP 98 (1985), 17, Proposition 4, (134)–(135)); then the configuration `ℋ(B)` satisfies
`F(ℋ(B)) = B` (`exists_analyticOnNhd_constrainedSolution_of_constraint`). For the averages of
all levels on nested domains, the linear bound of `F` with constants uniform in the depth is
`analyticOnNhd_pi_iterSteps`, from one-step bounds with summable defects.

This is the construction of T. Bałaban, CMP 102 (1985), 277, Sects. C–E and G: the linearising
transformation (47)–(55) (Proposition 3), the variational equation (111) and its solution
(Proposition 6), and the representation (174)–(175) of the critical configuration in the Landau
gauge, `ℋ = 𝒜₁ + H₁ B - H D(𝒜₁ + H₁ B)`, with `Cnl` the remainder `C_j` of the averaged
constraint and `W` the functional derivative `δV/δA′` of the nonlinear part of the action.

Intended home: `Mathlib/Analysis/Analytic/`.
-/

@[expose] public section

open Metric Set

variable {X Y C : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup C] [NormedSpace ℂ C]
  [CompleteSpace C]

/-- **The solution of a constrained variational equation by a linearising change**: see the
module documentation. The conclusion lists, for `B` in the ball of radius `β`: the equation and
the bound of `A₁(B)` and its uniqueness, the linear constraint of `A₁(B) + H₁ B`, the equation of
`D`, the nonlinear constraint of `ℋ(B)`, and the quadratic bound of `D`. -/
theorem exists_analyticOnNhd_constrainedSolution (Q : X →L[ℂ] C) (H H₁ : C →L[ℂ] X)
    (𝔊 : Y →L[ℂ] X) (hQH : ∀ q, Q (H q) = q) (hQH₁ : ∀ q, Q (H₁ q) = q)
    (hQ𝔊 : ∀ f, Q (𝔊 f) = 0) {Cnl : X → C} {ρ M : ℝ} (hρ : 0 < ρ)
    (hCan : AnalyticOnNhd ℂ Cnl (ball 0 ρ)) (hCM : ∀ z ∈ ball (0 : X) ρ, ‖Cnl z‖ ≤ M)
    (hC0 : Cnl 0 = 0) (hC1 : fderiv ℂ Cnl 0 = 0) {W : X → Y} {a C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hWan : AnalyticOnNhd ℂ W (ball 0 a)) (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C₄ * ‖z‖ ^ 2)
    (J : Y) {B₀ ε β : ℝ} (hB₀ : 0 < B₀) (hH : ‖H‖ ≤ B₀) (hH₁ : ‖H₁‖ ≤ B₀) (h𝔊 : ‖𝔊‖ ≤ B₀)
    (hε : 0 ≤ ε) (hβ : 0 < β) (ha : 2 * (ε + B₀ * β) < a)
    (hmaps : B₀ * ‖J‖ + B₀ * C₄ * (ε + B₀ * β) ^ 2 ≤ ε)
    (hlip : 4 * B₀ * C₄ * (ε + B₀ * β) ≤ 1 / 2)
    (hρD : ε + B₀ * β < min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * B₀ + 1))) :
    ∃ (A₁ : C → X) (D : X → C), AnalyticOnNhd ℂ A₁ (ball 0 β) ∧
      AnalyticOnNhd ℂ (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B))) (ball 0 β) ∧
      ∀ B ∈ ball (0 : C) β,
        A₁ B = -𝔊 J - 𝔊 (W (A₁ B + H₁ B)) ∧ ‖A₁ B‖ ≤ ε ∧
        (∀ A' : X, ‖A'‖ ≤ ε → A' = -𝔊 J - 𝔊 (W (A' + H₁ B)) → A' = A₁ B) ∧
        Q (A₁ B + H₁ B) = B ∧
        D (A₁ B + H₁ B) = Cnl (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) ∧
        Q (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) +
          Cnl (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) = B ∧
        ‖A₁ B + H₁ B‖ ≤ ε + B₀ * ‖B‖ ∧
        ‖D (A₁ B + H₁ B)‖ ≤ 2 * (8 * M / ρ ^ 2) * ‖A₁ B + H₁ B‖ ^ 2 := by
  have hB₀β : 0 < B₀ * β := mul_pos hB₀ hβ
  -- the variational equation
  have hK : ‖𝔊‖ * C₄ ≤ B₀ * C₄ := mul_le_mul_of_nonneg_right h𝔊 hC₄
  have hj : ‖-𝔊 J‖ ≤ B₀ * ‖J‖ := by
    rw [norm_neg]
    exact (𝔊.le_opNorm J).trans (mul_le_mul_of_nonneg_right h𝔊 (norm_nonneg J))
  have hsq : 0 ≤ (ε + B₀ * β) ^ 2 := sq_nonneg _
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_eq_sub_comp_add 𝔊 (-𝔊 J) hε hB₀β hC₄ hWan hWb
    ha (by nlinarith) (by nlinarith)
  -- the linearising change
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange Q H hQH hρ hCan hCM hC0 hC1 hH
  have hH₁B : ∀ B ∈ ball (0 : C) β, H₁ B ∈ ball (0 : X) (B₀ * β) := fun B hB ↦ by
    rw [mem_ball_zero_iff] at hB ⊢
    calc ‖H₁ B‖ ≤ ‖H₁‖ * ‖B‖ := H₁.le_opNorm B
      _ ≤ B₀ * ‖B‖ := mul_le_mul_of_nonneg_right hH₁ (norm_nonneg B)
      _ < B₀ * β := mul_lt_mul_of_pos_left hB hB₀
  set A₁ : C → X := fun B ↦ ξ (H₁ B) with hA₁
  have hA₁an : AnalyticOnNhd ℂ A₁ (ball 0 β) :=
    hξan.comp (H₁.analyticOnNhd _) fun B hB ↦ hH₁B B hB
  have hA'norm : ∀ B ∈ ball (0 : C) β, ‖A₁ B + H₁ B‖ ≤ ε + B₀ * ‖B‖ := fun B hB ↦ by
    have h1 := (hξ (H₁ B) (hH₁B B hB)).1
    calc ‖A₁ B + H₁ B‖ ≤ ‖A₁ B‖ + ‖H₁ B‖ := norm_add_le _ _
      _ ≤ ε + B₀ * ‖B‖ := add_le_add h1
          ((H₁.le_opNorm B).trans (mul_le_mul_of_nonneg_right hH₁ (norm_nonneg B)))
  have hA'mem : ∀ B ∈ ball (0 : C) β,
      A₁ B + H₁ B ∈ ball (0 : X) (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * B₀ + 1))) :=
    fun B hB ↦ by
      rw [mem_ball_zero_iff]
      have h1 := hA'norm B hB
      have h2 : B₀ * ‖B‖ < B₀ * β := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hB) hB₀
      linarith
  have hA'an : AnalyticOnNhd ℂ (fun B ↦ A₁ B + H₁ B) (ball 0 β) :=
    hA₁an.add (H₁.analyticOnNhd _)
  refine ⟨A₁, D, hA₁an, ?_, fun B hB ↦ ?_⟩
  · refine hA'an.sub ?_
    exact (H.analyticOnNhd _).comp (hDan.comp hA'an hA'mem) (fun _ _ ↦ mem_univ _)
  · obtain ⟨hξb, hξeq, hξu⟩ := hξ (H₁ B) (hH₁B B hB)
    obtain ⟨hDeq, hDlin, hDb, -, -⟩ := hD _ (hA'mem B hB)
    have hQA : Q (A₁ B + H₁ B) = B := by
      rw [map_add, hQH₁]
      change Q (ξ (H₁ B)) + B = B
      rw [hξeq, map_sub, map_neg, hQ𝔊, hQ𝔊, neg_zero, sub_zero, zero_add]
    refine ⟨hξeq, hξb, fun A' hA' heq ↦ hξu A' hA' heq, hQA, hDeq, ?_, hA'norm B hB, hDb⟩
    rw [hDlin, hQA]

/-- **The radius of the constrained solution**:
`t = min (a / 4) (min (1 / (8 B₀ C₄ + 1)) (r_D / 2))`, with
`r_D = min (ρ / 8) (1 / (4 (8 M / ρ²) B₀ + 1))` the radius of the linearising change. It depends
only on the constants of the data. -/
noncomputable def constrainedRadius (B₀ C₄ ρ M a : ℝ) : ℝ :=
  min (a / 4) (min (1 / (8 * B₀ * C₄ + 1)) (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * B₀ + 1)) / 2))

theorem constrainedRadius_pos {B₀ C₄ ρ M a : ℝ} (hB₀ : 0 ≤ B₀) (hC₄ : 0 ≤ C₄) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (ha : 0 < a) : 0 < constrainedRadius B₀ C₄ ρ M a := by
  unfold constrainedRadius
  refine lt_min (by positivity) (lt_min (by positivity) (half_pos (lt_min (by positivity) ?_)))
  positivity

/-- **The constrained solution with constants chosen first** (the quantifier order of
T. Bałaban, CMP 102 (1985), 277, Theorem 1): with `t = constrainedRadius B₀ C₄ ρ M a`, if
`B₀ ‖J‖ ≤ t / 4` then on the ball of radius `β = t / (4 B₀)` the solution of
`exists_analyticOnNhd_constrainedSolution` exists with `‖A₁(B)‖ ≤ 3 t / 4`; the radius depends
only on `B₀, C₄, ρ, M, a`, not on the spaces. -/
theorem exists_analyticOnNhd_constrainedSolution_of_small (Q : X →L[ℂ] C) (H H₁ : C →L[ℂ] X)
    (𝔊 : Y →L[ℂ] X) (hQH : ∀ q, Q (H q) = q) (hQH₁ : ∀ q, Q (H₁ q) = q)
    (hQ𝔊 : ∀ f, Q (𝔊 f) = 0) {Cnl : X → C} {ρ M : ℝ} (hρ : 0 < ρ)
    (hCan : AnalyticOnNhd ℂ Cnl (ball 0 ρ)) (hCM : ∀ z ∈ ball (0 : X) ρ, ‖Cnl z‖ ≤ M)
    (hC0 : Cnl 0 = 0) (hC1 : fderiv ℂ Cnl 0 = 0) {W : X → Y} {a C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (ha : 0 < a) (hWan : AnalyticOnNhd ℂ W (ball 0 a))
    (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C₄ * ‖z‖ ^ 2) (J : Y) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (hH : ‖H‖ ≤ B₀) (hH₁ : ‖H₁‖ ≤ B₀) (h𝔊 : ‖𝔊‖ ≤ B₀)
    (hJ : B₀ * ‖J‖ ≤ constrainedRadius B₀ C₄ ρ M a / 4) :
    ∃ (A₁ : C → X) (D : X → C),
      AnalyticOnNhd ℂ A₁ (ball 0 (constrainedRadius B₀ C₄ ρ M a / (4 * B₀))) ∧
      AnalyticOnNhd ℂ (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B)))
        (ball 0 (constrainedRadius B₀ C₄ ρ M a / (4 * B₀))) ∧
      ∀ B ∈ ball (0 : C) (constrainedRadius B₀ C₄ ρ M a / (4 * B₀)),
        A₁ B = -𝔊 J - 𝔊 (W (A₁ B + H₁ B)) ∧ ‖A₁ B‖ ≤ 3 * constrainedRadius B₀ C₄ ρ M a / 4 ∧
        (∀ A' : X, ‖A'‖ ≤ 3 * constrainedRadius B₀ C₄ ρ M a / 4 →
          A' = -𝔊 J - 𝔊 (W (A' + H₁ B)) → A' = A₁ B) ∧
        Q (A₁ B + H₁ B) = B ∧
        D (A₁ B + H₁ B) = Cnl (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) ∧
        Q (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) +
          Cnl (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) = B ∧
        ‖A₁ B + H₁ B‖ ≤ 3 * constrainedRadius B₀ C₄ ρ M a / 4 + B₀ * ‖B‖ ∧
        ‖D (A₁ B + H₁ B)‖ ≤ 2 * (8 * M / ρ ^ 2) * ‖A₁ B + H₁ B‖ ^ 2 := by
  have hM : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hCM
  set t := constrainedRadius B₀ C₄ ρ M a with ht
  have ht0 : 0 < t := constrainedRadius_pos hB₀.le hC₄ hρ hM ha
  have hta : t ≤ a / 4 := min_le_left _ _
  have htC : t ≤ 1 / (8 * B₀ * C₄ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have htD : t ≤ min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * B₀ + 1)) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hD0 : 0 < min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * B₀ + 1)) :=
    lt_min (by positivity) (by positivity)
  have hBC : B₀ * C₄ * t ≤ 1 / 8 := by
    have h1 : t * (8 * B₀ * C₄ + 1) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at htC
    nlinarith [mul_nonneg (mul_nonneg hB₀.le hC₄) ht0.le]
  have hβε : 3 * t / 4 + B₀ * (t / (4 * B₀)) = t := by field_simp; ring
  have h := exists_analyticOnNhd_constrainedSolution Q H H₁ 𝔊 hQH hQH₁ hQ𝔊 hρ hCan hCM hC0 hC1
    hC₄ hWan hWb J (ε := 3 * t / 4) (β := t / (4 * B₀)) hB₀ hH hH₁ h𝔊 (by positivity)
    (by positivity) (by rw [hβε]; linarith) (by rw [hβε]; nlinarith) (by rw [hβε]; linarith)
    (by rw [hβε]; linarith)
  exact h

omit [CompleteSpace X] in
/-- **The remainder of a linearly bounded analytic constraint** (T. Bałaban, CMP 98 (1985), 17,
Proposition 4, (134)–(135), for any constraint map): if `F` is analytic on the ball of radius `ρ`
with `‖F x‖ ≤ B ‖x‖` there, its remainder `C_F = F - F′(0)` is analytic on the ball, bounded there
by `3 B ρ`, vanishes with its derivative at `0`, and is quadratic,
`‖C_F z‖ ≤ 8 B / ρ ‖z‖²` for `‖z‖ ≤ ρ / 4`. These are the hypotheses on `Cnl` of
`exists_analyticOnNhd_constrainedSolution`, with `Q = F′(0)`. -/
theorem constraintRemainder_of_norm_le {F : X → C} {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hFb : ∀ x ∈ ball (0 : X) ρ, ‖F x‖ ≤ B * ‖x‖) :
    AnalyticOnNhd ℂ (fun x ↦ F x - fderiv ℂ F 0 x) (ball 0 ρ) ∧
      (∀ z ∈ ball (0 : X) ρ, ‖F z - fderiv ℂ F 0 z‖ ≤ 3 * B * ρ) ∧
      F 0 - fderiv ℂ F 0 0 = 0 ∧
      fderiv ℂ (fun x ↦ F x - fderiv ℂ F 0 x) 0 = 0 ∧
      ∀ z : X, ‖z‖ ≤ ρ / 4 → ‖F z - fderiv ℂ F 0 z‖ ≤ 8 * B / ρ * ‖z‖ ^ 2 := by
  have h0 : F 0 = 0 := by
    have h := hFb 0 (mem_ball_self hρ)
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hM : ∀ z ∈ ball (0 : X) ρ, ‖F z‖ ≤ B * ρ := fun z hz ↦
    (hFb z hz).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hB)
  have hd : ‖fderiv ℂ F 0‖ ≤ 2 * B := by
    have h := norm_fderiv_le_of_ball_zero hρ hF.differentiableOn hM
      (by rw [norm_zero]; linarith : ‖(0 : X)‖ ≤ ρ / 2)
    rwa [mul_div_assoc, mul_div_cancel_right₀ _ hρ.ne'] at h
  refine ⟨hF.sub ((fderiv ℂ F 0).analyticOnNhd _), fun z hz ↦ ?_, by rw [h0, map_zero, sub_zero],
    ?_, fun z hz ↦ ?_⟩
  · have hz' := (mem_ball_zero_iff.1 hz).le
    calc ‖F z - fderiv ℂ F 0 z‖ ≤ ‖F z‖ + ‖fderiv ℂ F 0‖ * ‖z‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl ((fderiv ℂ F 0).le_opNorm z))
      _ ≤ B * ρ + 2 * B * ρ := add_le_add (hM z hz) (mul_le_mul hd hz' (norm_nonneg _)
          (by positivity))
      _ = 3 * B * ρ := by ring
  · have h : HasFDerivAt (fun x ↦ F x - fderiv ℂ F 0 x) (fderiv ℂ F 0 - fderiv ℂ F 0) 0 :=
      ((hF 0 (mem_ball_self hρ)).differentiableAt.hasFDerivAt).sub (fderiv ℂ F 0).hasFDerivAt
    rw [h.fderiv, sub_self]
  · have h := norm_sub_sub_fderiv_zero_le hρ hF hM (ρ := ‖z‖) hz le_rfl
      (by rw [norm_zero]; exact norm_nonneg z)
    rw [h0, sub_zero, sub_zero] at h
    refine h.trans (le_of_eq ?_)
    field_simp

/-- **The constrained solution for an analytic constraint map** (T. Bałaban, CMP 102 (1985), 277,
Theorem 1, with the constraint of CMP 98 Proposition 4): for a constraint map `F`, analytic and
bounded by `Λ ‖x‖` on the ball of radius `ρ` (for the averages of all levels on nested domains:
`analyticOnNhd_pi_iterSteps`), with linear part `Q = F′(0)` and remainder `F - Q`
(`constraintRemainder_of_norm_le`), the conclusion of
`exists_analyticOnNhd_constrainedSolution_of_small` holds with `M = 3 Λ ρ`, and the configuration
`ℋ(B)` satisfies the constraint `F(ℋ(B)) = B`. -/
theorem exists_analyticOnNhd_constrainedSolution_of_constraint {F : X → C} {ρ Λ : ℝ}
    (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ))
    (hFb : ∀ x ∈ ball (0 : X) ρ, ‖F x‖ ≤ Λ * ‖x‖) (H H₁ : C →L[ℂ] X) (𝔊 : Y →L[ℂ] X)
    (hQH : ∀ q, fderiv ℂ F 0 (H q) = q) (hQH₁ : ∀ q, fderiv ℂ F 0 (H₁ q) = q)
    (hQ𝔊 : ∀ f, fderiv ℂ F 0 (𝔊 f) = 0) {W : X → Y} {a C₄ : ℝ} (hC₄ : 0 ≤ C₄) (ha : 0 < a)
    (hWan : AnalyticOnNhd ℂ W (ball 0 a)) (hWb : ∀ z ∈ ball (0 : X) a, ‖W z‖ ≤ C₄ * ‖z‖ ^ 2)
    (J : Y) {B₀ : ℝ} (hB₀ : 0 < B₀) (hH : ‖H‖ ≤ B₀) (hH₁ : ‖H₁‖ ≤ B₀) (h𝔊 : ‖𝔊‖ ≤ B₀)
    (hJ : B₀ * ‖J‖ ≤ constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / 4) :
    ∃ (A₁ : C → X) (D : X → C),
      AnalyticOnNhd ℂ A₁ (ball 0 (constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / (4 * B₀))) ∧
      AnalyticOnNhd ℂ (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B)))
        (ball 0 (constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / (4 * B₀))) ∧
      ∀ B ∈ ball (0 : C) (constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / (4 * B₀)),
        A₁ B = -𝔊 J - 𝔊 (W (A₁ B + H₁ B)) ∧
        ‖A₁ B‖ ≤ 3 * constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / 4 ∧
        (∀ A' : X, ‖A'‖ ≤ 3 * constrainedRadius B₀ C₄ ρ (3 * Λ * ρ) a / 4 →
          A' = -𝔊 J - 𝔊 (W (A' + H₁ B)) → A' = A₁ B) ∧
        F (A₁ B + H₁ B - H (D (A₁ B + H₁ B))) = B := by
  obtain ⟨hCan, hCM, -, hC1, -⟩ := constraintRemainder_of_norm_le hρ hΛ hF hFb
  have hC0 : F 0 - fderiv ℂ F 0 0 = 0 := by
    have h := hFb 0 (mem_ball_self hρ)
    rw [norm_zero, mul_zero] at h
    rw [norm_le_zero_iff.1 h, map_zero, sub_zero]
  obtain ⟨A₁, D, hA₁, hℋ, hsol⟩ := exists_analyticOnNhd_constrainedSolution_of_small
    (fderiv ℂ F 0) H H₁ 𝔊 hQH hQH₁ hQ𝔊 (Cnl := fun x ↦ F x - fderiv ℂ F 0 x) hρ hCan hCM hC0 hC1
    hC₄ ha hWan hWb J hB₀ hH hH₁ h𝔊 hJ
  refine ⟨A₁, D, hA₁, hℋ, fun B hB ↦ ?_⟩
  obtain ⟨h1, h2, h3, -, -, h6, -⟩ := hsol B hB
  exact ⟨h1, h2, h3, (add_sub_cancel _ _).symm.trans h6⟩

omit [CompleteSpace X] [CompleteSpace C] in
/-- **The linearised variational equation** (T. Bałaban, CMP 102 (1985), 277, (183)–(184) for
`Δ^{(2)} = 0`): if `A₁` is differentiable on an open set `U` and solves
`A₁ B = j - 𝔊 W(A₁ B + H₁ B)` there, then at `Z = A₁ B + H₁ B`,
`(1 + 𝔊 W′(Z)) A₁′(B) = -𝔊 W′(Z) H₁`. -/
theorem one_add_comp_comp_fderiv_eq_of_eq_sub (𝔊 : Y →L[ℂ] X) (H₁ : C →L[ℂ] X) (j : X)
    {W : X → Y} {A₁ : C → X} {U : Set C} (hU : IsOpen U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (heq : ∀ B ∈ U, A₁ B = j - 𝔊 (W (A₁ B + H₁ B))) {B : C} (hB : B ∈ U)
    (hW : DifferentiableAt ℂ W (A₁ B + H₁ B)) :
    (1 + 𝔊 ∘L fderiv ℂ W (A₁ B + H₁ B)) ∘L fderiv ℂ A₁ B =
      -(𝔊 ∘L fderiv ℂ W (A₁ B + H₁ B) ∘L H₁) := by
  have hAB : DifferentiableAt ℂ A₁ B := (hA₁ B hB).differentiableAt (hU.mem_nhds hB)
  have hZ : HasFDerivAt (fun B ↦ A₁ B + H₁ B) (fderiv ℂ A₁ B + H₁) B :=
    hAB.hasFDerivAt.add H₁.hasFDerivAt
  have hR : HasFDerivAt (fun B ↦ j - 𝔊 (W (A₁ B + H₁ B)))
      (-(𝔊 ∘L fderiv ℂ W (A₁ B + H₁ B) ∘L (fderiv ℂ A₁ B + H₁))) B := by
    have := (𝔊.hasFDerivAt.comp B (hW.hasFDerivAt.comp B hZ)).const_sub j
    simpa [ContinuousLinearMap.comp_assoc] using this
  have hev : A₁ =ᶠ[nhds B] fun B ↦ j - 𝔊 (W (A₁ B + H₁ B)) := by
    filter_upwards [hU.mem_nhds hB] with B' hB'
    exact heq B' hB'
  have hfd : fderiv ℂ A₁ B = -(𝔊 ∘L fderiv ℂ W (A₁ B + H₁ B) ∘L (fderiv ℂ A₁ B + H₁)) :=
    hev.fderiv_eq.trans hR.fderiv
  ext1 v
  have hv := congrArg (fun T : C →L[ℂ] X ↦ T v) hfd
  set a := fderiv ℂ A₁ B v with ha
  set b := 𝔊 (fderiv ℂ W (A₁ B + H₁ B) a) with hb
  set c := 𝔊 (fderiv ℂ W (A₁ B + H₁ B) (H₁ v)) with hc
  have hv' : a = -(b + c) := by
    simpa only [neg_apply, ContinuousLinearMap.comp_apply, add_apply, map_add] using hv
  change a + b = -c
  rw [hv']
  abel

omit [CompleteSpace X] [CompleteSpace C] in
/-- **The critical configuration differs from `H B` by a quadratic amount** (the algebra of
T. Bałaban, CMP 102 (1985), 277, (165) from (158)–(159), F.md:93–149; rs28 `l6.md` §5,
(L6-165-first)): if `A₁ + 𝔊 W(A₁ + b) = 0` ((158) at the flat background, `b = H B`,
`W = δV/δA′`), `‖𝔊‖ ≤ B₀`, `‖H‖ ≤ B₀`, `‖W z‖ ≤ C₄ ‖z‖²` and `‖D z‖ ≤ 4 C₂ ‖z‖²` ((55)) at
`z = A₁ + b` with `‖z‖ ≤ S`, then `‖A₁‖ ≤ B₀ C₄ S²` and the configuration
`A = A₁ + b - H D(A₁ + b)` ((159)) has `‖A - b‖ ≤ B₀ (C₄ + 4 C₂) S²`. In the norm of the four
quantities of (152) (value, gradient, `∂*∂`, `Δ`) this is the second and third terms of (165) with
`S = 36 d L² B₁ M ε₀`. Reduction only: the bounds of `𝔊`, `H` in that norm, the bound `C₄` of
`δV/δA′` (Divergences CMP102b-P4-C4) and the multiscale (55) are owed. -/
theorem norm_sub_le_of_add_comp_eq_zero (𝔊 : Y →L[ℂ] X) (H : C →L[ℂ] X) {W : X → Y}
    {D : X → C} {A₁ b : X} {B₀ C₂ C₄ S : ℝ} (h𝔊 : ‖𝔊‖ ≤ B₀) (hH : ‖H‖ ≤ B₀) (hC₂ : 0 ≤ C₂)
    (hC₄ : 0 ≤ C₄) (hW : ‖W (A₁ + b)‖ ≤ C₄ * ‖A₁ + b‖ ^ 2)
    (hD : ‖D (A₁ + b)‖ ≤ 4 * C₂ * ‖A₁ + b‖ ^ 2) (h158 : A₁ + 𝔊 (W (A₁ + b)) = 0)
    (hS : ‖A₁ + b‖ ≤ S) :
    ‖A₁‖ ≤ B₀ * C₄ * S ^ 2 ∧ ‖A₁ + b - H (D (A₁ + b)) - b‖ ≤ B₀ * (C₄ + 4 * C₂) * S ^ 2 := by
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans h𝔊
  have hz2 : ‖A₁ + b‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS 2
  have hA₁ : ‖A₁‖ ≤ B₀ * C₄ * S ^ 2 := by
    rw [eq_neg_of_add_eq_zero_left h158, norm_neg]
    calc ‖𝔊 (W (A₁ + b))‖ ≤ ‖𝔊‖ * ‖W (A₁ + b)‖ := 𝔊.le_opNorm _
      _ ≤ B₀ * (C₄ * ‖A₁ + b‖ ^ 2) := mul_le_mul h𝔊 hW (norm_nonneg _) hB₀
      _ ≤ B₀ * (C₄ * S ^ 2) := by gcongr
      _ = B₀ * C₄ * S ^ 2 := by ring
  have hHD : ‖H (D (A₁ + b))‖ ≤ B₀ * (4 * C₂) * S ^ 2 := by
    calc ‖H (D (A₁ + b))‖ ≤ ‖H‖ * ‖D (A₁ + b)‖ := H.le_opNorm _
      _ ≤ B₀ * (4 * C₂ * ‖A₁ + b‖ ^ 2) := mul_le_mul hH hD (norm_nonneg _) hB₀
      _ ≤ B₀ * (4 * C₂ * S ^ 2) := by gcongr
      _ = B₀ * (4 * C₂) * S ^ 2 := by ring
  refine ⟨hA₁, ?_⟩
  rw [show A₁ + b - H (D (A₁ + b)) - b = A₁ - H (D (A₁ + b)) by abel]
  calc ‖A₁ - H (D (A₁ + b))‖ ≤ ‖A₁‖ + ‖H (D (A₁ + b))‖ := norm_sub_le _ _
    _ ≤ B₀ * C₄ * S ^ 2 + B₀ * (4 * C₂) * S ^ 2 := add_le_add hA₁ hHD
    _ = B₀ * (C₄ + 4 * C₂) * S ^ 2 := by ring

omit [CompleteSpace X] [CompleteSpace C] in
/-- **Witness of the hypotheses of `norm_sub_le_of_add_comp_eq_zero`**: the zero maps at
`A₁ = b = 0`, all constants `0`. -/
theorem norm_sub_le_of_add_comp_eq_zero_hypotheses_zero :
    ‖(0 : Y →L[ℂ] X)‖ ≤ 0 ∧ ‖(0 : C →L[ℂ] X)‖ ≤ 0 ∧
      ‖(0 : X → Y) ((0 : X) + 0)‖ ≤ 0 * ‖(0 : X) + 0‖ ^ 2 ∧
      ‖(0 : X → C) ((0 : X) + 0)‖ ≤ 4 * 0 * ‖(0 : X) + 0‖ ^ 2 ∧
      (0 : X) + (0 : Y →L[ℂ] X) ((0 : X → Y) ((0 : X) + 0)) = 0 ∧ ‖(0 : X) + 0‖ ≤ 0 := by
  simp
