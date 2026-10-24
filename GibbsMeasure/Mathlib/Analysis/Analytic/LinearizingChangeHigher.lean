/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# Higher derivatives of the linearising change

The linearising change `D` solves `D(B) = C(B′)`, `B′ = B - h D(B)`, on an open set
(`GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange`), with first derivative
`D′ = C′(B′) P′`, `P′ = 1 - h D′` (`fderiv_linearizingChange`). Differentiating once and twice
more, every derivative solves the same linear equation `(1 + C′(B′) h) X = ⋯`
(the research note RS6 (4.9)):

* `fderiv_fderiv_linearizingChange_apply`:
  `D″ X W + C′(B′) h D″ X W = C″(B′) (P′ X) (P′ W)`;
* `fderiv_fderiv_fderiv_linearizingChange_apply`:
  `D‴ Z X W + C′(B′) h D‴ Z X W = C‴(B′) (P′ Z) (P′ X) (P′ W) - C″(B′) (h D″ Z X) (P′ W)
    - C″(B′) (P′ X) (h D″ Z W) - C″(B′) (P′ Z) (h D″ X W)`.

With `‖C′(B′)‖ ≤ γ₁`, `‖h‖ ≤ b`, `γ₁ b < 1` and `R = (1 - γ₁ b)⁻¹` this gives the bounds (4.7)–(4.8)
of RS6 in operator norms: `‖D′‖ ≤ R γ₁ =: d₁` (`norm_fderiv_linearizingChange_le`), with
`p₁ = 1 + b d₁` and `‖C″(B′)‖ ≤ c₂`, `‖D″‖ ≤ R c₂ p₁² =: d₂`
(`norm_fderiv_fderiv_linearizingChange_le`), and with `‖C‴(B′)‖ ≤ c₃`,
`‖D‴‖ ≤ R (c₃ p₁³ + 3 c₂ b d₂ p₁)` (`norm_fderiv_fderiv_fderiv_linearizingChange_le`). The bounds
in kernel norms solve the same equations with `Matrix.IsKernelBounded.of_measuredMul_one_add_eq`.

These are the localized second and third derivatives absent from CMP 102b (68)–(73).

## References

* T. Bałaban, CMP 102 (1985), 277, (49), (68)–(73).
-/

@[expose] public section

open ContinuousLinearMap Filter

variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section Identities

variable (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E}

/-- **The derivative in a fixed direction near a point**: `D′(A) W = C′(A′) (W - h D′(A) W)` for
`A` near `B`. -/
theorem fderiv_linearizingChange_apply_eventuallyEq (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    {B : E} (hB : B ∈ s) (W : E) :
    (fun A ↦ fderiv 𝕜 D A W) =ᶠ[nhds B]
      fun A ↦ fderiv 𝕜 C (A - h (D A)) (W - h (fderiv 𝕜 D A W)) := by
  filter_upwards [hs.mem_nhds hB] with A hA
  have e := congrArg (fun T : E →L[𝕜] Y ↦ T W)
    (fderiv_linearizingChange h hs hD hfix hA (hC A hA))
  simpa using e

/-- **The second derivative of the linearising change** (RS6 (4.9)):
`D″(B) X W + C′(B′) h D″(B) X W = C″(B′) (P′ X) (P′ W)`, `P′ = 1 - h D′(B)`. -/
theorem fderiv_fderiv_linearizingChange_apply (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    {B : E} (hB : B ∈ s) (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) B)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) (X W : E) :
    fderiv 𝕜 (fderiv 𝕜 D) B X W + fderiv 𝕜 C (B - h (D B)) (h (fderiv 𝕜 (fderiv 𝕜 D) B X W)) =
      fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) (X - h (fderiv 𝕜 D B X))
        (W - h (fderiv 𝕜 D B W)) := by
  have hDB : DifferentiableAt 𝕜 D B := (hD B hB).differentiableAt (hs.mem_nhds hB)
  have hp : HasFDerivAt (fun A ↦ A - h (D A)) (1 - h ∘L fderiv 𝕜 D B) B :=
    (hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)
  have hL : HasFDerivAt (fun A ↦ fderiv 𝕜 D A W) ((fderiv 𝕜 (fderiv 𝕜 D) B).flip W) B := by
    simpa using hD₂.hasFDerivAt.clm_apply (hasFDerivAt_const W B)
  have hv := (hasFDerivAt_const W B).sub (h.hasFDerivAt.comp B hL)
  have hR := (hC₂.hasFDerivAt.comp B hp).clm_apply hv
  have heq := fderiv_linearizingChange_apply_eventuallyEq h hs hD hfix hC hB W
  have e := congrArg (fun T : E →L[𝕜] Y ↦ T X) ((hR.congr_of_eventuallyEq heq).unique hL)
  simp only [add_apply, coe_comp, Function.comp_apply, sub_apply, one_apply_eq_self, flip_apply,
    zero_sub, map_neg, neg_apply, Pi.sub_apply] at e
  nth_rw 1 [← e]
  abel

/-- **The third derivative of the linearising change** (RS6 (4.9)): with `P′ = 1 - h D′(B)`,
`D‴ Z X W + C′(B′) h D‴ Z X W = C‴(B′) (P′ Z) (P′ X) (P′ W) - C″(B′) (h D″ Z X) (P′ W)
  - C″(B′) (P′ X) (h D″ Z W) - C″(B′) (P′ Z) (h D″ X W)`. -/
theorem fderiv_fderiv_fderiv_linearizingChange_apply (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    (hD₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) B)
    (hC₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) {B : E} (hB : B ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B))) (Z X W : E) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B Z X W +
        fderiv 𝕜 C (B - h (D B)) (h (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B Z X W)) =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B)) (Z - h (fderiv 𝕜 D B Z))
          (X - h (fderiv 𝕜 D B X)) (W - h (fderiv 𝕜 D B W)) -
        fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) (h (fderiv 𝕜 (fderiv 𝕜 D) B Z X))
          (W - h (fderiv 𝕜 D B W)) -
        fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) (X - h (fderiv 𝕜 D B X))
          (h (fderiv 𝕜 (fderiv 𝕜 D) B Z W)) -
        fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) (Z - h (fderiv 𝕜 D B Z))
          (h (fderiv 𝕜 (fderiv 𝕜 D) B X W)) := by
  have hDB : DifferentiableAt 𝕜 D B := (hD B hB).differentiableAt (hs.mem_nhds hB)
  have hp : HasFDerivAt (fun A ↦ A - h (D A)) (1 - h ∘L fderiv 𝕜 D B) B :=
    (hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)
  -- the second derivative in the directions `X, W`, near `B`
  have heq : (fun A ↦ fderiv 𝕜 (fderiv 𝕜 D) A X W) =ᶠ[nhds B] fun A ↦
      fderiv 𝕜 (fderiv 𝕜 C) (A - h (D A)) (X - h (fderiv 𝕜 D A X))
        (W - h (fderiv 𝕜 D A W)) -
      fderiv 𝕜 C (A - h (D A)) (h (fderiv 𝕜 (fderiv 𝕜 D) A X W)) := by
    filter_upwards [hs.mem_nhds hB] with A hA
    rw [← fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hA (hD₂ A hA) (hC₂ A hA)]
    abel
  have hL : HasFDerivAt (fun A ↦ fderiv 𝕜 (fderiv 𝕜 D) A X W)
      (((fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B).flip X).flip W) B := by
    simpa using (hD₃.hasFDerivAt.clm_apply (hasFDerivAt_const X B)).clm_apply
      (hasFDerivAt_const W B)
  have hD₁ : ∀ V : E, HasFDerivAt (fun A ↦ fderiv 𝕜 D A V)
      ((fderiv 𝕜 (fderiv 𝕜 D) B).flip V) B := fun V ↦ by
    simpa using (hD₂ B hB).hasFDerivAt.clm_apply (hasFDerivAt_const V B)
  have ha := (hasFDerivAt_const X B).sub (h.hasFDerivAt.comp B (hD₁ X))
  have hb := (hasFDerivAt_const W B).sub (h.hasFDerivAt.comp B (hD₁ W))
  have hc₃ := HasFDerivAt.comp (g := fderiv 𝕜 (fderiv 𝕜 C)) B hC₃.hasFDerivAt hp
  have hc₂ := HasFDerivAt.comp (g := fderiv 𝕜 C) B (hC₂ B hB).hasFDerivAt hp
  have h₁' := hc₃.clm_apply ha
  have h₁ := h₁'.clm_apply hb
  have h₂ := hc₂.clm_apply (h.hasFDerivAt.comp B hL)
  have e := congrArg (fun T : E →L[𝕜] Y ↦ T Z) (((h₁.sub h₂).congr_of_eventuallyEq heq).unique hL)
  simp only [add_apply, sub_apply, coe_comp, Function.comp_apply, one_apply_eq_self, flip_apply,
    zero_sub, map_neg, neg_apply, Pi.sub_apply] at e
  nth_rw 1 [← e]
  abel

end Identities

/-! ### The bounds (RS6 (4.7)–(4.8)) -/

section Bounds

variable (h : Y →L[𝕜] E) {C D : E → Y} {s : Set E}

theorem le_inv_one_sub_mul_of_le_add_mul {x a q : ℝ} (hq : q < 1) (hx : x ≤ a + q * x) :
    x ≤ (1 - q)⁻¹ * a := by
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  linarith

/-- **The first derivative** (RS6 (4.8)): `‖D′(B)‖ ≤ (1 - γ₁ b)⁻¹ γ₁` for `‖C′(B′)‖ ≤ γ₁`,
`‖h‖ ≤ b`, `γ₁ b < 1`. -/
theorem norm_fderiv_linearizingChange_le (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) {B : E} (hB : B ∈ s)
    (hC : DifferentiableAt 𝕜 C (B - h (D B))) {γ₁ b : ℝ}
    (hC₁ : ‖fderiv 𝕜 C (B - h (D B))‖ ≤ γ₁) (hh : ‖h‖ ≤ b) (hq : γ₁ * b < 1) :
    ‖fderiv 𝕜 D B‖ ≤ (1 - γ₁ * b)⁻¹ * γ₁ := by
  have hγ : 0 ≤ γ₁ := (norm_nonneg _).trans hC₁
  have hb : 0 ≤ b := (norm_nonneg _).trans hh
  have e := one_add_comp_comp_fderiv_linearizingChange h hs hD hfix hB hC
  refine ContinuousLinearMap.opNorm_le_bound (fderiv 𝕜 D B)
    (mul_nonneg (inv_nonneg.2 (by linarith)) hγ) fun W ↦ ?_
  have eW : fderiv 𝕜 D B W = fderiv 𝕜 C (B - h (D B)) W -
      fderiv 𝕜 C (B - h (D B)) (h (fderiv 𝕜 D B W)) := by
    have := congrArg (fun T : E →L[𝕜] Y ↦ T W) e
    simp only [coe_comp, Function.comp_apply, add_apply, one_apply_eq_self] at this
    rw [← this]
    abel
  rw [mul_assoc]
  refine le_inv_one_sub_mul_of_le_add_mul hq ?_
  calc ‖fderiv 𝕜 D B W‖ ≤ ‖fderiv 𝕜 C (B - h (D B)) W‖ +
        ‖fderiv 𝕜 C (B - h (D B)) (h (fderiv 𝕜 D B W))‖ :=
          (congrArg norm eW).le.trans (norm_sub_le _ _)
    _ ≤ γ₁ * ‖W‖ + γ₁ * b * ‖fderiv 𝕜 D B W‖ := by
        gcongr
        · exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))
        · calc _ ≤ γ₁ * ‖h (fderiv 𝕜 D B W)‖ :=
                (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))
            _ ≤ γ₁ * (b * ‖fderiv 𝕜 D B W‖) := by
                gcongr
                exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
            _ = _ := by ring

omit [NormedSpace 𝕜 E] in
/-- `‖V - h D′ V‖ ≤ (1 + b d₁) ‖V‖` for `‖h‖ ≤ b`, `‖D′‖ ≤ d₁`. -/
theorem norm_sub_map_map_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : Y →L[𝕜] E) {D' : E →L[𝕜] Y} {b d₁ : ℝ} (hh : ‖h‖ ≤ b) (hd₁ : ‖D'‖ ≤ d₁) (V : E) :
    ‖V - h (D' V)‖ ≤ (1 + b * d₁) * ‖V‖ := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hh
  calc ‖V - h (D' V)‖ ≤ ‖V‖ + ‖h (D' V)‖ := norm_sub_le _ _
    _ ≤ ‖V‖ + b * (d₁ * ‖V‖) := by
        gcongr
        refine (le_opNorm _ _).trans ?_
        gcongr
        exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd₁ (norm_nonneg _))
    _ = (1 + b * d₁) * ‖V‖ := by ring

/-- **The second derivative** (RS6 (4.7)–(4.8)): for `‖C′(B′)‖ ≤ γ₁`, `‖C″(B′)‖ ≤ c₂`,
`‖h‖ ≤ b`, `γ₁ b < 1` and `‖D′(B)‖ ≤ d₁`, `‖D″(B)‖ ≤ (1 - γ₁ b)⁻¹ c₂ (1 + b d₁)²`. -/
theorem norm_fderiv_fderiv_linearizingChange_le (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    {B : E} (hB : B ∈ s) (hD₂ : DifferentiableAt 𝕜 (fderiv 𝕜 D) B)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) {γ₁ c₂ b d₁ : ℝ}
    (hC₁ : ‖fderiv 𝕜 C (B - h (D B))‖ ≤ γ₁)
    (hC₂n : ‖fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B))‖ ≤ c₂) (hh : ‖h‖ ≤ b) (hq : γ₁ * b < 1)
    (hd₁ : ‖fderiv 𝕜 D B‖ ≤ d₁) :
    ‖fderiv 𝕜 (fderiv 𝕜 D) B‖ ≤ (1 - γ₁ * b)⁻¹ * (c₂ * (1 + b * d₁) ^ 2) := by
  have hγ : 0 ≤ γ₁ := (norm_nonneg _).trans hC₁
  have hc : 0 ≤ c₂ := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)))).trans hC₂n
  have hb : 0 ≤ b := (norm_nonneg _).trans hh
  have hd : 0 ≤ d₁ := (norm_nonneg _).trans hd₁
  have hR : 0 ≤ (1 - γ₁ * b)⁻¹ := inv_nonneg.2 (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound₂ (fderiv 𝕜 (fderiv 𝕜 D) B) (by positivity)
    fun X W ↦ ?_
  have e := eq_sub_of_add_eq (fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hB hD₂ hC₂ X W)
  set x := fderiv 𝕜 (fderiv 𝕜 D) B X W
  have h₁ := le_of_opNorm₂_le_of_le _ hC₂n (norm_sub_map_map_le h hh hd₁ X)
    (norm_sub_map_map_le h hh hd₁ W)
  have h₂ : ‖fderiv 𝕜 C (B - h (D B)) (h x)‖ ≤ γ₁ * b * ‖x‖ := by
    rw [mul_assoc]
    exact le_of_opNorm_le_of_le _ hC₁ (le_of_opNorm_le _ hh _)
  have key : ‖x‖ ≤ c₂ * (1 + b * d₁) ^ 2 * (‖X‖ * ‖W‖) + γ₁ * b * ‖x‖ := by
    calc ‖x‖ ≤ _ := (congrArg norm e).le.trans (norm_sub_le _ _)
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by ring
  calc ‖x‖ ≤ (1 - γ₁ * b)⁻¹ * (c₂ * (1 + b * d₁) ^ 2 * (‖X‖ * ‖W‖)) :=
        le_inv_one_sub_mul_of_le_add_mul hq key
    _ = _ := by ring

/-- **The third derivative** (RS6 (4.7)–(4.8)): with also `‖C‴(B′) U‖ ≤ c₃ ‖U‖` and
`‖D″(B)‖ ≤ d₂`, `‖D‴(B) Z‖ ≤ (1 - γ₁ b)⁻¹ (c₃ p₁³ + 3 c₂ b d₂ p₁) ‖Z‖`, `p₁ = 1 + b d₁` (the
trilinear operator norm, curried once). -/
theorem norm_fderiv_fderiv_fderiv_linearizingChange_le (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    (hD₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) B)
    (hC₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) {B : E} (hB : B ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B))) {γ₁ c₂ c₃ b d₁ d₂ : ℝ}
    (hC₁ : ‖fderiv 𝕜 C (B - h (D B))‖ ≤ γ₁)
    (hC₂n : ‖fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B))‖ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hC₃n : ∀ U, ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B)) U‖ ≤ c₃ * ‖U‖)
    (hh : ‖h‖ ≤ b) (hq : γ₁ * b < 1) (hd₁ : ‖fderiv 𝕜 D B‖ ≤ d₁)
    (hd₂ : ‖fderiv 𝕜 (fderiv 𝕜 D) B‖ ≤ d₂) (Z : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B Z‖ ≤
      (1 - γ₁ * b)⁻¹ * (c₃ * (1 + b * d₁) ^ 3 + 3 * c₂ * b * d₂ * (1 + b * d₁)) * ‖Z‖ := by
  have hγ : 0 ≤ γ₁ := (norm_nonneg _).trans hC₁
  have hc : 0 ≤ c₂ := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)))).trans hC₂n
  have hb : 0 ≤ b := (norm_nonneg _).trans hh
  have hd : 0 ≤ d₁ := (norm_nonneg _).trans hd₁
  have hd' : 0 ≤ d₂ := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 D) B)).trans hd₂
  have hR : 0 ≤ (1 - γ₁ * b)⁻¹ := inv_nonneg.2 (by linarith)
  set p := 1 + b * d₁
  have hp : 0 ≤ p := by positivity
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun X W ↦ ?_
  have e := eq_sub_of_add_eq (fderiv_fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hD₂
    hC₂ hB hD₃ hC₃ Z X W)
  set x := fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B Z X W
  have hP := norm_sub_map_map_le h hh hd₁
  have hH : ∀ U V : E, ‖h (fderiv 𝕜 (fderiv 𝕜 D) B U V)‖ ≤ b * (d₂ * ‖U‖ * ‖V‖) := fun U V ↦
    le_of_opNorm_le_of_le _ hh (le_of_opNorm₂_le_of_le _ hd₂ le_rfl le_rfl)
  have t₁ := le_of_opNorm₂_le_of_le _ ((hC₃n _).trans (mul_le_mul_of_nonneg_left (hP Z) hc₃))
    (hP X) (hP W)
  have t₂ := le_of_opNorm₂_le_of_le _ hC₂n (hH Z X) (hP W)
  have t₃ := le_of_opNorm₂_le_of_le _ hC₂n (hP X) (hH Z W)
  have t₄ := le_of_opNorm₂_le_of_le _ hC₂n (hP Z) (hH X W)
  have t₅ : ‖fderiv 𝕜 C (B - h (D B)) (h x)‖ ≤ γ₁ * b * ‖x‖ := by
    rw [mul_assoc]
    exact le_of_opNorm_le_of_le _ hC₁ (le_of_opNorm_le _ hh _)
  have key : ‖x‖ ≤ (c₃ * p ^ 3 + 3 * c₂ * b * d₂ * p) * (‖Z‖ * ‖X‖ * ‖W‖) +
      γ₁ * b * ‖x‖ := by
    refine (congrArg (fun v : Y ↦ ‖v‖) e).le.trans ?_
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le (E := Y) _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le (E := Y) _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le (E := Y) _ _) le_rfl) le_rfl)
      le_rfl).trans ?_
    linarith
  calc ‖x‖ ≤ (1 - γ₁ * b)⁻¹ * ((c₃ * p ^ 3 + 3 * c₂ * b * d₂ * p) * (‖Z‖ * ‖X‖ * ‖W‖)) :=
        le_inv_one_sub_mul_of_le_add_mul hq key
    _ = _ := by ring

end Bounds
