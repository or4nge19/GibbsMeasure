/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.BilinearHessian
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Mathlib.Analysis.Calculus.TaylorFDeriv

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
    - C″(B′) (P′ X) (h D″ Z W) - C″(B′) (P′ Z) (h D″ X W)`;
* `fderiv_fderiv_linearizingChange_zero`: at a flat point (`D 0 = 0`, `C′(0) = 0`),
  `D″(0) = C″(0)`.

With `‖C′(B′)‖ ≤ γ₁`, `‖h‖ ≤ b`, `γ₁ b < 1` and `R = (1 - γ₁ b)⁻¹` this gives the bounds (4.7)–(4.8)
of RS6 in operator norms: `‖D′‖ ≤ R γ₁ =: d₁` (`norm_fderiv_linearizingChange_le`), with
`p₁ = 1 + b d₁` and `‖C″(B′)‖ ≤ c₂`, `‖D″‖ ≤ R c₂ p₁² =: d₂`
(`norm_fderiv_fderiv_linearizingChange_le`), and with `‖C‴(B′)‖ ≤ c₃`,
`‖D‴‖ ≤ R (c₃ p₁³ + 3 c₂ b d₂ p₁)` (`norm_fderiv_fderiv_fderiv_linearizingChange_le`). The bounds
in kernel norms solve the same equations with `Matrix.IsKernelBounded.of_measuredMul_one_add_eq`.

These are the localized second and third derivatives absent from CMP 102b (68)–(73).

**The cubic part** (`norm_linearizingChange_sub_quadratic_le`, rs19 (R5-17) as printed): at a
flat point (`D 0 = 0`, `C′(0) = 0`), on the radius `γ₁ b ≤ 3/8` and along a segment `[0, x]`,
`D₃ = D - D₂`, `D₂(x) = C″(0) x x / 2`, obeys `‖D₃″(x)‖ ≤ K_D ‖x‖`, `‖D₃′(x)‖ ≤ K_D ‖x‖² / 2`,
`‖D₃(x)‖ ≤ K_D ‖x‖³ / 6`, `K_D = 7 c₃ + 32 b c₂²`. It rests on the Taylor form
`norm_linearizingChange_sub_taylor_le` (`norm_taylor_three_le_of_norm_fderiv_fderiv_fderiv_le`)
and on the symmetry of `C″(0)` (`fderiv_fderiv_linearizingChange_zero_symm`).

**The constrained Hessian** (`fderiv_fderiv_comp_linearizingChange_apply`, rs19 (R4-19)): where
`C′(B′) = 0`, an action `S` in the chart `Φ(A) = A - h D(A)` has
`(S ∘ Φ)″ = S″(B′) - S′(B′) h C″(B′)`.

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

/-- **The constrained Hessian** (rs19 (R4-19); CMP 99b (3.127)–(3.128)): where the nonlinear
part of the constraint is critical, `C′(B′) = 0` with `B′ = B - h D(B)`, the second derivative of
an action `S` in the linearising chart `Φ(A) = A - h D(A)` is
`(S ∘ Φ)″(B) X W = S″(B′) X W - λ (C″(B′) X W)` with the multiplier `λ = S′(B′) ∘ h`: the
nonlinear constraint `Q + C` corrects the Hessian by `- λ ∘ (Q + C)″`. No criticality of `S`
is assumed (the version at an arbitrary base, with its full linear force). -/
theorem fderiv_fderiv_comp_linearizingChange_apply {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    {B : E} (hB : B ∈ s) (hD₂ : ContDiffAt 𝕜 2 D B)
    (hC₂ : DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) (hC₀ : fderiv 𝕜 C (B - h (D B)) = 0)
    {S : E → G} (hS : ContDiffAt 𝕜 2 S (B - h (D B))) (X W : E) :
    fderiv 𝕜 (fderiv 𝕜 (S ∘ fun A ↦ A - h (D A))) B X W =
      fderiv 𝕜 (fderiv 𝕜 S) (B - h (D B)) X W -
        fderiv 𝕜 S (B - h (D B)) (h (fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) X W)) := by
  have hΦ : ContDiffAt 𝕜 2 (fun A ↦ A - h (D A)) B :=
    contDiffAt_id.sub (h.contDiff.contDiffAt.comp B hD₂)
  have hDd : DifferentiableAt 𝕜 (fderiv 𝕜 D) B :=
    (hD₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hD1 : fderiv 𝕜 D B = 0 := by
    have e := one_add_comp_comp_fderiv_linearizingChange h hs hD hfix hB (hC B hB)
    rw [hC₀] at e
    simpa [ContinuousLinearMap.one_def] using e
  have hΦ1 : fderiv 𝕜 (fun A ↦ A - h (D A)) B = 1 := by
    have hDB := (hD B hB).differentiableAt (hs.mem_nhds hB)
    have hd : HasFDerivAt (fun A ↦ A - h (D A)) (1 - h ∘L fderiv 𝕜 D B) B :=
      (hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hDB.hasFDerivAt)
    rw [hd.fderiv, hD1]
    simp
  have hΦ2 : fderiv 𝕜 (fderiv 𝕜 (fun A ↦ A - h (D A))) B X W =
      -h (fderiv 𝕜 (fderiv 𝕜 D) B X W) := by
    have heq : fderiv 𝕜 (fun A ↦ A - h (D A)) =ᶠ[nhds B] fun A ↦ 1 - h ∘L fderiv 𝕜 D A := by
      filter_upwards [hs.mem_nhds hB] with A hA
      have hd : HasFDerivAt (fun A ↦ A - h (D A)) (1 - h ∘L fderiv 𝕜 D A) A :=
        (hasFDerivAt_id A).sub (h.hasFDerivAt.comp A
          ((hD A hA).differentiableAt (hs.mem_nhds hA)).hasFDerivAt)
      exact hd.fderiv
    have := (hasFDerivAt_const (1 : E →L[𝕜] E) B).sub
      ((hasFDerivAt_const h B).clm_comp hDd.hasFDerivAt)
    rw [heq.fderiv_eq, HasFDerivAt.fderiv (f := fun A ↦ 1 - h ∘L fderiv 𝕜 D A) this]
    simp
  have hD2 : fderiv 𝕜 (fderiv 𝕜 D) B X W = fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)) X W := by
    have e := fderiv_fderiv_linearizingChange_apply h hs hD hfix hC hB hDd hC₂ X W
    simpa [hC₀, hD1] using e
  rw [fderiv_fderiv_comp_apply_of_contDiffAt (g := fun A ↦ A - h (D A)) (x := B) hS hΦ, hΦ1,
    hΦ2, hD2]
  simp [sub_eq_add_neg]

/-- **The second derivative at a flat point**: if `D 0 = 0` and `C′(0) = 0`, then `D′(0) = 0`,
`P′ = 1`, and `D″(0) = C″(0)` (`fderiv_fderiv_linearizingChange_apply`). -/
theorem fderiv_fderiv_linearizingChange_zero (hs : IsOpen s) (hD : DifferentiableOn 𝕜 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    (h0 : (0 : E) ∈ s) (hD₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 D) 0)
    (hC₂0 : DifferentiableAt 𝕜 (fderiv 𝕜 C) 0) (hD0 : D 0 = 0) (hC0 : fderiv 𝕜 C 0 = 0) :
    fderiv 𝕜 (fderiv 𝕜 D) 0 = fderiv 𝕜 (fderiv 𝕜 C) 0 := by
  have hB0 : (0 : E) - h (D 0) = 0 := by simp [hD0]
  have hD'0 : fderiv 𝕜 D 0 = 0 := by
    rw [fderiv_linearizingChange h hs hD hfix h0 (hC 0 h0), hB0, hC0, zero_comp]
  ext X W
  have e := fderiv_fderiv_linearizingChange_apply h hs hD hfix hC h0 hD₂0
    (by rw [hB0]; exact hC₂0) X W
  rw [hB0, hC0, hD'0] at e
  simpa using e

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

/-- **The third derivative on the radius `γ₁ b ≤ 3/8`** (research note rs19 (R5-16)): there
`(1 - γ₁ b)⁻¹ ≤ 8/5`, `1 + b ‖D′‖ ≤ 8/5` and `‖D″‖ ≤ (8/5)³ c₂`
(`norm_fderiv_linearizingChange_le`, `norm_fderiv_fderiv_linearizingChange_le`), so
`‖D‴(B) Z‖ ≤ ((8/5)⁴ c₃ + 3 (8/5)⁵ b c₂²) ‖Z‖ ≤ (7 c₃ + 32 b c₂²) ‖Z‖`. -/
theorem norm_fderiv_fderiv_fderiv_linearizingChange_le_of_le (hs : IsOpen s)
    (hD : DifferentiableOn 𝕜 D s) (hfix : ∀ B ∈ s, D B = C (B - h (D B)))
    (hC : ∀ B ∈ s, DifferentiableAt 𝕜 C (B - h (D B)))
    (hD₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 D) B)
    (hC₂ : ∀ B ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 C) (B - h (D B))) {B : E} (hB : B ∈ s)
    (hD₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B)
    (hC₃ : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B))) {γ₁ c₂ c₃ b : ℝ}
    (hC₁ : ‖fderiv 𝕜 C (B - h (D B))‖ ≤ γ₁)
    (hC₂n : ‖fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B))‖ ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hC₃n : ∀ U, ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 C)) (B - h (D B)) U‖ ≤ c₃ * ‖U‖)
    (hh : ‖h‖ ≤ b) (hq : γ₁ * b ≤ 3 / 8) (Z : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 D)) B Z‖ ≤ (7 * c₃ + 32 * b * c₂ ^ 2) * ‖Z‖ := by
  have hγ : 0 ≤ γ₁ := (norm_nonneg _).trans hC₁
  have hb : 0 ≤ b := (norm_nonneg _).trans hh
  have hc : 0 ≤ c₂ := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 C) (B - h (D B)))).trans hC₂n
  have hq' : γ₁ * b < 1 := by linarith
  have hR : (1 - γ₁ * b)⁻¹ ≤ 8 / 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hR0 : 0 ≤ (1 - γ₁ * b)⁻¹ := inv_nonneg.2 (by linarith)
  have hd₁ := norm_fderiv_linearizingChange_le h hs hD hfix hB (hC B hB) hC₁ hh hq'
  set d₁ := (1 - γ₁ * b)⁻¹ * γ₁ with hd₁def
  have hp : 1 + b * d₁ ≤ 8 / 5 := by
    have : b * d₁ ≤ 8 / 5 * (3 / 8) := by
      calc b * d₁ = (1 - γ₁ * b)⁻¹ * (γ₁ * b) := by rw [hd₁def]; ring
        _ ≤ 8 / 5 * (3 / 8) := mul_le_mul hR hq (by positivity) (by norm_num)
    linarith
  have hp0 : 0 ≤ 1 + b * d₁ := by positivity
  have hd₂ := norm_fderiv_fderiv_linearizingChange_le h hs hD hfix hC hB (hD₂ B hB) (hC₂ B hB)
    hC₁ hC₂n hh hq' hd₁
  set d₂ := (1 - γ₁ * b)⁻¹ * (c₂ * (1 + b * d₁) ^ 2) with hd₂def
  have hd₂0 : 0 ≤ d₂ := mul_nonneg hR0 (mul_nonneg hc (sq_nonneg _))
  have hd₂' : d₂ ≤ 8 / 5 * (c₂ * (8 / 5) ^ 2) :=
    mul_le_mul hR (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp 2) hc)
      (mul_nonneg hc (sq_nonneg _)) (by norm_num)
  have h3 := norm_fderiv_fderiv_fderiv_linearizingChange_le h hs hD hfix hC hD₂ hC₂ hB hD₃ hC₃
    hC₁ hC₂n hc₃ hC₃n hh hq' hd₁ hd₂ Z
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hin : c₃ * (1 + b * d₁) ^ 3 + 3 * c₂ * b * d₂ * (1 + b * d₁) ≤
      c₃ * (8 / 5) ^ 3 + 3 * c₂ * b * (8 / 5 * (c₂ * (8 / 5) ^ 2)) * (8 / 5) :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp 3) hc₃)
      (mul_le_mul (mul_le_mul_of_nonneg_left hd₂' (by positivity)) hp hp0 (by positivity))
  calc (1 - γ₁ * b)⁻¹ * (c₃ * (1 + b * d₁) ^ 3 + 3 * c₂ * b * d₂ * (1 + b * d₁))
      ≤ 8 / 5 * (c₃ * (8 / 5) ^ 3 + 3 * c₂ * b * (8 / 5 * (c₂ * (8 / 5) ^ 2)) * (8 / 5)) :=
        mul_le_mul hR hin (by positivity) (by norm_num)
    _ ≤ 7 * c₃ + 32 * b * c₂ ^ 2 := by nlinarith [mul_nonneg hb (sq_nonneg c₂)]

end Bounds

section Taylor

variable {𝕂 F G : Type*} [RCLike 𝕂] [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  [NormedAddCommGroup G] [NormedSpace 𝕂 G] (h : G →L[𝕂] F) {C D : F → G} {s : Set F}

/-- **The cubic remainder of the linearising change, Taylor form** (from which rs19 (R5-17) is
derived): at a flat point (`D 0 = 0`, `C′(0) = 0`, so `D′(0) = 0` and `D″(0) = C″(0)` by
`fderiv_fderiv_linearizingChange_zero`), with the hypotheses of
(R5-16) (`norm_fderiv_fderiv_fderiv_linearizingChange_le_of_le`) on `s` and the segment `[0, x]`
in `s`, integration along the segment (`norm_taylor_three_le_of_norm_fderiv_fderiv_fderiv_le`)
gives, with `K_D = 7 c₃ + 32 b c₂²`,
`‖D″(x) - C″(0)‖ ≤ K_D ‖x‖`, `‖D′(x) - C″(0) x‖ ≤ K_D ‖x‖² / 2` and
`‖D(x) - C″(0) x x / 2‖ ≤ K_D ‖x‖³ / 6`. The last is (R5-17) for `D₃ = D - D₂`,
`D₂(x) = C″(0) x x / 2`; the first two bound `D″(x) - D″(0)` and `D′(x) - D″(0) x`, which are
`D₃″(x)` and `D₃′(x)` since `C″(0)` is symmetric: (R5-17) as printed is
`norm_linearizingChange_sub_quadratic_le`. -/
theorem norm_linearizingChange_sub_taylor_le (hs : IsOpen s) (hD : DifferentiableOn 𝕂 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕂 C (B - h (D B)))
    (hD₂ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 D) B)
    (hC₂ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 C) (B - h (D B)))
    (hD₃ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 (fderiv 𝕂 D)) B)
    (hC₃ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 (fderiv 𝕂 C)) (B - h (D B)))
    {γ₁ c₂ c₃ b : ℝ} (hC₁n : ∀ B ∈ s, ‖fderiv 𝕂 C (B - h (D B))‖ ≤ γ₁)
    (hC₂n : ∀ B ∈ s, ‖fderiv 𝕂 (fderiv 𝕂 C) (B - h (D B))‖ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hC₃n : ∀ B ∈ s, ∀ U, ‖fderiv 𝕂 (fderiv 𝕂 (fderiv 𝕂 C)) (B - h (D B)) U‖ ≤ c₃ * ‖U‖)
    (hh : ‖h‖ ≤ b) (hq : γ₁ * b ≤ 3 / 8) (h0 : (0 : F) ∈ s) (hD0 : D 0 = 0)
    (hC0 : fderiv 𝕂 C 0 = 0) {x : F} (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : 𝕂) • x ∈ s) :
    ‖fderiv 𝕂 (fderiv 𝕂 D) x - fderiv 𝕂 (fderiv 𝕂 C) 0‖ ≤ (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ∧
      ‖fderiv 𝕂 D x - fderiv 𝕂 (fderiv 𝕂 C) 0 x‖ ≤
        (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ^ 2 / 2 ∧
      ‖D x - (2 : 𝕂)⁻¹ • fderiv 𝕂 (fderiv 𝕂 C) 0 x x‖ ≤
        (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ^ 3 / 6 := by
  have hB0 : (0 : F) - h (D 0) = 0 := by simp [hD0]
  have hD'0 : fderiv 𝕂 D 0 = 0 := by
    rw [fderiv_linearizingChange h hs hD hfix h0 (hC 0 h0), hB0, hC0, zero_comp]
  have hD''0 := fderiv_fderiv_linearizingChange_zero h hs hD hfix hC h0 (hD₂ 0 h0)
    (by have h2 := hC₂ 0 h0; rwa [hB0] at h2) hD0 hC0
  have hT := norm_taylor_three_le_of_norm_fderiv_fderiv_fderiv_le (f := D) (x := x)
    (K := 7 * c₃ + 32 * b * c₂ ^ 2)
    (fun t ht ↦ (hD _ (hx t ht)).differentiableAt (hs.mem_nhds (hx t ht)))
    (fun t ht ↦ hD₂ _ (hx t ht)) (fun t ht ↦ hD₃ _ (hx t ht))
    (fun t ht U ↦ norm_fderiv_fderiv_fderiv_linearizingChange_le_of_le h hs hD hfix hC hD₂ hC₂
      (hx t ht) (hD₃ _ (hx t ht)) (hC₃ _ (hx t ht)) (hC₁n _ (hx t ht)) (hC₂n _ (hx t ht)) hc₃
      (hC₃n _ (hx t ht)) hh hq U)
  rw [hD''0, hD'0, hD0] at hT
  simpa using hT

/-- **The quadratic part of the linearising change is symmetric**: at a flat point
(`D 0 = 0`, `C′(0) = 0`), `C″(0) = D″(0)` (`fderiv_fderiv_linearizingChange_zero`) and `D″(0)`
is symmetric (`second_derivative_symmetric_of_eventually`). -/
theorem fderiv_fderiv_linearizingChange_zero_symm (hs : IsOpen s) (hD : DifferentiableOn 𝕂 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕂 C (B - h (D B)))
    (h0 : (0 : F) ∈ s) (hD₂0 : DifferentiableAt 𝕂 (fderiv 𝕂 D) 0)
    (hC₂0 : DifferentiableAt 𝕂 (fderiv 𝕂 C) 0) (hD0 : D 0 = 0) (hC0 : fderiv 𝕂 C 0 = 0)
    (v w : F) : fderiv 𝕂 (fderiv 𝕂 C) 0 v w = fderiv 𝕂 (fderiv 𝕂 C) 0 w v := by
  rw [← fderiv_fderiv_linearizingChange_zero h hs hD hfix hC h0 hD₂0 hC₂0 hD0 hC0]
  exact second_derivative_symmetric_of_eventually
    (Filter.eventually_of_mem (hs.mem_nhds h0) fun y hy ↦
      ((hD y hy).differentiableAt (hs.mem_nhds hy)).hasFDerivAt) hD₂0.hasFDerivAt v w

/-- **The cubic part of the linearising change** (research note rs19 (R5-17), as printed): at a
flat point (`D 0 = 0`, `C′(0) = 0`), with `D₂(x) = C″(0) x x / 2` and `D₃ = D - D₂`, under the
hypotheses of (R5-16) (`norm_fderiv_fderiv_fderiv_linearizingChange_le_of_le`) on `s` and with
the segment `[0, x]` in `s`, `K_D = 7 c₃ + 32 b c₂²`:
`‖D₃″(x)‖ ≤ K_D ‖x‖`, `‖D₃′(x)‖ ≤ K_D ‖x‖² / 2`, `‖D₃(x)‖ ≤ K_D ‖x‖³ / 6`.
`C″(0)` is symmetric (`fderiv_fderiv_linearizingChange_zero_symm`), so `D₂′(x) = C″(0) x` and
`D₂″ = C″(0)` (`ContinuousLinearMap.fderiv_inv_two_smul_apply_self`), and the three bounds are
those of the Taylor form `norm_linearizingChange_sub_taylor_le`. -/
theorem norm_linearizingChange_sub_quadratic_le (hs : IsOpen s) (hD : DifferentiableOn 𝕂 D s)
    (hfix : ∀ B ∈ s, D B = C (B - h (D B))) (hC : ∀ B ∈ s, DifferentiableAt 𝕂 C (B - h (D B)))
    (hD₂ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 D) B)
    (hC₂ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 C) (B - h (D B)))
    (hD₃ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 (fderiv 𝕂 D)) B)
    (hC₃ : ∀ B ∈ s, DifferentiableAt 𝕂 (fderiv 𝕂 (fderiv 𝕂 C)) (B - h (D B)))
    {γ₁ c₂ c₃ b : ℝ} (hC₁n : ∀ B ∈ s, ‖fderiv 𝕂 C (B - h (D B))‖ ≤ γ₁)
    (hC₂n : ∀ B ∈ s, ‖fderiv 𝕂 (fderiv 𝕂 C) (B - h (D B))‖ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hC₃n : ∀ B ∈ s, ∀ U, ‖fderiv 𝕂 (fderiv 𝕂 (fderiv 𝕂 C)) (B - h (D B)) U‖ ≤ c₃ * ‖U‖)
    (hh : ‖h‖ ≤ b) (hq : γ₁ * b ≤ 3 / 8) (h0 : (0 : F) ∈ s) (hD0 : D 0 = 0)
    (hC0 : fderiv 𝕂 C 0 = 0) {x : F} (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : 𝕂) • x ∈ s) :
    ‖fderiv 𝕂 (fderiv 𝕂 fun B ↦ D B - (2 : 𝕂)⁻¹ • fderiv 𝕂 (fderiv 𝕂 C) 0 B B) x‖ ≤
        (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ∧
      ‖fderiv 𝕂 (fun B ↦ D B - (2 : 𝕂)⁻¹ • fderiv 𝕂 (fderiv 𝕂 C) 0 B B) x‖ ≤
        (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ^ 2 / 2 ∧
      ‖D x - (2 : 𝕂)⁻¹ • fderiv 𝕂 (fderiv 𝕂 C) 0 x x‖ ≤
        (7 * c₃ + 32 * b * c₂ ^ 2) * ‖x‖ ^ 3 / 6 := by
  obtain ⟨t₂, t₁, t₀⟩ := norm_linearizingChange_sub_taylor_le h hs hD hfix hC hD₂ hC₂ hD₃ hC₃
    hC₁n hC₂n hc₃ hC₃n hh hq h0 hD0 hC0 hx
  have hB0 : (0 : F) - h (D 0) = 0 := by simp [hD0]
  set Q := fderiv 𝕂 (fderiv 𝕂 C) 0 with hQ
  have hsym : ∀ v w, Q v w = Q w v :=
    fderiv_fderiv_linearizingChange_zero_symm h hs hD hfix hC h0 (hD₂ 0 h0)
      (hB0 ▸ hC₂ 0 h0) hD0 hC0
  have hDd (y : F) (hy : y ∈ s) : DifferentiableAt 𝕂 D y := (hD y hy).differentiableAt
    (hs.mem_nhds hy)
  have hq' (y : F) : DifferentiableAt 𝕂 (fun B ↦ (2 : 𝕂)⁻¹ • Q B B) y :=
    (Q.hasFDerivAt_inv_two_smul_apply_self hsym y).differentiableAt
  have hxs : x ∈ s := by simpa using hx 1 (by simp)
  have hd1 : ∀ y ∈ s, fderiv 𝕂 (fun B ↦ D B - (2 : 𝕂)⁻¹ • Q B B) y = fderiv 𝕂 D y - Q y :=
    fun y hy ↦ by rw [fderiv_fun_sub (hDd y hy) (hq' y), Q.fderiv_inv_two_smul_apply_self hsym]
  have hd2 : fderiv 𝕂 (fderiv 𝕂 fun B ↦ D B - (2 : 𝕂)⁻¹ • Q B B) x =
      fderiv 𝕂 (fderiv 𝕂 D) x - Q := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hs.mem_nhds hxs) hd1),
      fderiv_fun_sub (hD₂ x hxs) Q.differentiableAt, Q.fderiv]
  refine ⟨hd2 ▸ t₂, ?_, t₀⟩
  rw [hd1 x hxs]
  exact t₁

end Taylor
