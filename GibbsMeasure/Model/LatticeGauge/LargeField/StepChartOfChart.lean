/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNewAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningKernel
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorant
public import GibbsMeasure.Mathlib.Algebra.Order.Field.MulDivAddOne

/-!
# The one-step bundle from a chart family

T. Bałaban, CMP 98 (1985) 17, §D, (120)–(125) (the step, its chart `C(V₀, A)` at `V₀ = 1`, and the
hypotheses of Propositions 3–5 on it), read backwards: a step is BUILT from a family of charts.
This is O2 of review RV95, Ruling 6: a construction theorem with no print counterpart, the
generic half of the route by which a member of `IsBlockAverage` — a rule on `SU(n)` fields known
near the flat field only through its germ — enters the one-step bundle `IsStepChart`; at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed.

* `stepOfChart T M W c` — **the step built from a chart family** `T`: `exp (i T M ẑ c)` at the cut
  logarithmic field `ẑ l = -i log W l` on the double block of `c`, `0` off it. A construction, not
  a printed object. It reads `W` on the double block only, for every `T` (`stepOfChart_congr`).
* `isStepChart_stepOfChart_of_localLog` — for a chart family that is holomorphic and bounded by `B`
  on the ball of radius `r`, `0` at `0`, with the line sums as linear part, and reading only the
  double block on that ball, the built step satisfies every field of `IsStepChart` on the explicit
  ball of radius `min (r / 2) (ρ₁ / (2 B / r + 1))` (`ρ₁` a radius on which `log` inverts `exp`),
  uniformly over the tori, with the same bound `B`; on that ball its chart is `T` and the step at
  `exp (i z)` is `exp (i T M z)`. `exists_isStepChart_stepOfChart`, `IsStepChart.of_chart`: the
  same with the radius existential. The smallness of `T` on the ball comes from the bound alone
  (`norm_sub_le_of_ball_zero`); the linear part is used for (s2) only.
* Witnesses. `IsStepChart.isStepChart_stepOfChart_stepChart_of_localLog`: for every step chart `S`
  the step built from its own chart is again a step chart and EQUALS `S` at every `exp (i z)` of the
  ball; at the new average of (0.4) (`exists_isStepChart_stepOfChart_stepNewAverageUnits`) the
  built step agrees with it on a uniform ball. `exists_isStepChart_stepOfChart_lineSum`: the line
  sums themselves (zero remainder), with `r = 1`, `B = L`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The step built from a chart family -/

section Def

omit [Fintype ι] in
/-- **The step built from a chart family** (review RV95 F11 (iii), Ruling 6 O2; a CONSTRUCTION, not
a printed object: the print defines the chart from the step, CMP 98 (120)–(121); at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): on the coarse
link `c` of `(ℤ/M)^d`, `exp (i T M ẑ c)` where `ẑ l = -i log W l` on the links of the double block
of `c` (the defining predicate of `LargeField.doubleBlockLinks`, written out so that the formula is
total in `M`; `stepOfChart_eq` for `M ≠ 0`) and `ẑ l = 0` off it. No hypothesis on `T` enters. It
reads `W` on the double block only, for every `T` (`stepOfChart_congr`): near the flat field its
logarithmic chart at `c` is `z ↦ T M (cut_c z) c`, which is `T M · c` when `T M · c` reads only the
double block on the ball (`isStepChart_stepOfChart_of_localLog`). Where `log` does not invert
`exp`, or `T M` is evaluated outside its ball, the value is junk and is read only through that
locality. For a step chart `S` the step built from `stepChart S` agrees with `S` at `exp (i z)` on
a uniform ball; no agreement is claimed elsewhere. -/
noncomputable def stepOfChart {L : ℕ}
    (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A)
    (M : ℕ) (W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (c : LatticeLink (ι → ZMod M) ι) : Aˣ :=
  expUnit (I • T M (Set.indicator {l : LatticeLink (ι → ZMod (L * M)) ι |
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) ∧
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)}
    fun l ↦ -(I • localLog ℂ A (W l : A))) c)

variable {L : ℕ} [NeZero L]
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A)

/-- **The cut of `stepOfChart` is the double block**: on a torus `M ≠ 0` the built step is
`exp (i T M ẑ c)` with `ẑ` the cut of `-i log W` to `LargeField.doubleBlockLinks L M c`. -/
theorem stepOfChart_eq {M : ℕ} [NeZero M] (W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι) :
    stepOfChart T M W c = expUnit (I • T M
      ((↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        fun l ↦ -(I • localLog ℂ A (W l : A))) c) := by
  have hs : {l : LatticeLink (ι → ZMod (L * M)) ι |
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) ∧
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)} =
      ↑(LargeField.doubleBlockLinks L M c) := by
    ext l
    rw [Set.mem_ofPred_eq, Finset.mem_coe, LargeField.mem_doubleBlockLinks]
  rw [stepOfChart, hs]

/-- **(s3) for every chart family**: the built step on `c` reads the field on the double block of
`c` only (no hypothesis on `T`). -/
theorem stepOfChart_congr {M : ℕ} [NeZero M] {W W' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ}
    {c : LatticeLink (ι → ZMod M) ι} (hW : ∀ l ∈ LargeField.doubleBlockLinks L M c, W l = W' l) :
    stepOfChart T M W c = stepOfChart T M W' c := by
  have hf :
      (↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        (fun l ↦ -(I • localLog ℂ A (W l : A))) =
      (↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        (fun l ↦ -(I • localLog ℂ A (W' l : A))) :=
    Set.indicator_congr fun l hl ↦ by simp only [hW l (Finset.mem_coe.1 hl)]
  rw [stepOfChart_eq, stepOfChart_eq, hf]

/-- **On the ball of the local inverse the cut logarithmic field of `exp (i z)` is the cut of
`z`**: if `log (exp x) = x` for `‖x‖ < ρ₁` and `‖z‖ < ρ₁`, the built step at `exp (i z)` is
`exp (i T M ẑ c)` with `ẑ` the cut of `z` to the double block of `c`. -/
theorem stepOfChart_expField_of_norm_lt {ρ₁ : ℝ}
    (hρ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x) {M : ℕ} [NeZero M]
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} (hz : ‖z‖ < ρ₁) (c : LatticeLink (ι → ZMod M) ι) :
    stepOfChart T M (expField z) c = expUnit (I • T M
      ((↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        z) c) := by
  have hf :
      (↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        (fun l ↦ -(I • localLog ℂ A (expField z l : A))) =
      (↑(LargeField.doubleBlockLinks L M c) : Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator
        z :=
    Set.indicator_congr fun l _ ↦ by
      have hl : ‖I • z l‖ < ρ₁ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (norm_le_pi_norm z l).trans_lt hz
      simp only [coe_expField, hρ _ hl, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [stepOfChart_eq, hf]

end Def

/-! ### A chart family gives a step chart -/

section OfChart

variable {L M₀ : ℕ} [NeZero L]
  {T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A}
  {r B ρ₁ : ℝ}

/-- **A chart family gives a step chart, on an explicit ball** (CMP 98 (120)–(125) read backwards;
review RV95 F11 (iii); O2 of Ruling 6, a construction theorem with no print counterpart, at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed). Let
`log (exp x) = x` for `‖x‖ < ρ₁`. If on every torus `M ≥ M₀` the chart `T M` is holomorphic and
bounded by `B` on the ball of radius `r` of the fine fields (sup norm), `T M 0 = 0`, `T M′(0)` is
the line sums, and `T M z c` reads `z` on the double block of `c` for `z` in the ball, then the
built step `stepOfChart T` satisfies every field of `IsStepChart` with the bound `B` on the ball of
radius `r′ = min (r / 2) (ρ₁ / (2 B / r + 1))`, which depends on `r`, `B` and `ρ₁` only; on that
ball the step at `exp (i z)` is `exp (i T M z)` and its chart is `T M`. Smallness of `T` there:
`‖T M z‖ ≤ (2 B / r) ‖z‖` for `‖z‖ ≤ r / 2` (`norm_sub_le_of_ball_zero`). -/
theorem isStepChart_stepOfChart_of_localLog (hρ₀ : 0 < ρ₁)
    (hρ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x) (hr : 0 < r)
    (han : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → AnalyticOnNhd ℂ (T M) (ball 0 r))
    (hB : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r, ‖T M z‖ ≤ B)
    (h0 : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → T M 0 = 0)
    (hlin : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
        fderiv ℂ (T M) 0 z c =
          ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩)
    (hloc : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ∀ z' ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          ∀ c : LatticeLink (ι → ZMod M) ι,
            (∀ l ∈ LargeField.doubleBlockLinks L M c, z l = z' l) → T M z c = T M z' c) :
    IsStepChart L M₀ (stepOfChart T) (min (r / 2) (ρ₁ / (2 * B / r + 1))) B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A)
        (min (r / 2) (ρ₁ / (2 * B / r + 1))),
          stepOfChart T M (expField z) = expField (T M z) ∧
            stepChart (stepOfChart T) M z = T M z := by
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB (M₀ + 1) (Nat.le_succ M₀) 0 (mem_ball_self hr))
  have hk : 0 ≤ 2 * B / r := div_nonneg (by linarith) hr.le
  have hr' : 0 < min (r / 2) (ρ₁ / (2 * B / r + 1)) :=
    lt_min (by linarith) (div_pos hρ₀ (by linarith))
  have hr'r : min (r / 2) (ρ₁ / (2 * B / r + 1)) ≤ r / 2 := min_le_left _ _
  have hr'ρ : min (r / 2) (ρ₁ / (2 * B / r + 1)) ≤ ρ₁ / (2 * B / r + 1) := min_le_right _ _
  have hρle : ρ₁ / (2 * B / r + 1) ≤ ρ₁ := div_le_self hρ₀.le (by linarith)
  have key : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A)
        (min (r / 2) (ρ₁ / (2 * B / r + 1))), ∀ c : LatticeLink (ι → ZMod M) ι,
          stepOfChart T M (expField z) c = expUnit (I • T M z c) ∧ ‖I • T M z c‖ < ρ₁ := by
    intro M _ hM z hz c
    have hzn : ‖z‖ < min (r / 2) (ρ₁ / (2 * B / r + 1)) := mem_ball_zero_iff.1 hz
    have hzr : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
      mem_ball_zero_iff.2 (by linarith)
    have hcut : ‖(↑(LargeField.doubleBlockLinks L M c) :
        Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator z‖ ≤ ‖z‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦
        (norm_indicator_le_norm_self z l).trans (norm_le_pi_norm z l)
    have hcutr : (↑(LargeField.doubleBlockLinks L M c) :
        Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator z ∈
          ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
      mem_ball_zero_iff.2 (by linarith)
    have hloc' : T M ((↑(LargeField.doubleBlockLinks L M c) :
        Set (LatticeLink (ι → ZMod (L * M)) ι)).indicator z) c = T M z c :=
      hloc M hM _ hcutr z hzr c fun l hl ↦ Set.indicator_of_mem (Finset.mem_coe.2 hl) z
    have hT : ‖T M z‖ ≤ 2 * B / r * ‖z‖ := by
      have h := norm_sub_le_of_ball_zero hr (han M hM) (hB M hM) (x := z) (y := 0)
        (by linarith) (by rw [norm_zero]; linarith)
      rwa [h0 M hM, sub_zero, sub_zero] at h
    refine ⟨?_, ?_⟩
    · rw [stepOfChart_expField_of_norm_lt T hρ (z := z) (by linarith) c, hloc']
    · rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖T M z c‖ ≤ ‖T M z‖ := norm_le_pi_norm (T M z) c
        _ ≤ 2 * B / r * ‖z‖ := hT
        _ ≤ 2 * B / r * (ρ₁ / (2 * B / r + 1)) := by gcongr; linarith
        _ < ρ₁ := mul_div_add_one_lt_self hk hρ₀
  have hchart : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A)
        (min (r / 2) (ρ₁ / (2 * B / r + 1))),
          stepOfChart T M (expField z) = expField (T M z) ∧
            stepChart (stepOfChart T) M z = T M z := by
    intro M _ hM z hz
    refine ⟨funext fun c ↦ (key M hM z hz c).1, funext fun c ↦ ?_⟩
    obtain ⟨h1, h2⟩ := key M hM z hz c
    rw [stepChart, h1, coe_expUnit, hρ _ h2, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  refine ⟨⟨hr', fun M _ hM ↦ ?_, fun M _ hM z hz ↦ ?_, fun M _ hM ↦ ?_,
    fun M _ hM z hz c ↦ ?_, fun M _ hM z c ↦ ?_, fun M _ hM W W' c hW ↦ stepOfChart_congr T hW⟩,
    hchart⟩
  · exact ((han M hM).mono (ball_subset_ball (by linarith))).congr isOpen_ball
      fun z hz ↦ (hchart M hM z hz).2.symm
  · change ‖stepChart (stepOfChart T) M z‖ ≤ B
    rw [(hchart M hM z hz).2]
    exact hB M hM z (ball_subset_ball (by linarith) hz)
  · change stepChart (stepOfChart T) M 0 = 0
    rw [(hchart M hM 0 (mem_ball_self hr')).2, h0 M hM]
  · obtain ⟨h1, h2⟩ := key M hM z hz c
    rw [h1, coe_expUnit, hρ _ h2]
  · change fderiv ℂ (stepChart (stepOfChart T) M) 0 z c = _
    have hev : stepChart (stepOfChart T) M =ᶠ[nhds 0] T M :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hr') fun w hw ↦ (hchart M hM w hw).2
    rw [hev.fderiv_eq]
    exact hlin M hM z c

omit [Fintype ι] [LinearOrder ι] in
/-- The local inverse radius: `log (exp x) = x` for `‖x‖ < ρ₁` (`localLog_spec`). -/
theorem exists_localLog_exp_eq_of_norm_lt :
    ∃ ρ₁ > 0, ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x := by
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  exact ⟨ρ, hρ, fun x hx ↦ h x (by rwa [Metric.mem_ball, dist_zero_right])⟩

/-- **A chart family gives a step chart** (`isStepChart_stepOfChart_of_localLog` with the radius
existential, `r′ ≤ r`): the built step satisfies every field of `IsStepChart` with the bound `B`,
and on the ball its step at `exp (i z)` is `exp (i T M z)` and its chart is `T M`. -/
theorem exists_isStepChart_stepOfChart (hr : 0 < r)
    (han : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → AnalyticOnNhd ℂ (T M) (ball 0 r))
    (hB : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r, ‖T M z‖ ≤ B)
    (h0 : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → T M 0 = 0)
    (hlin : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
        fderiv ℂ (T M) 0 z c =
          ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩)
    (hloc : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ∀ z' ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          ∀ c : LatticeLink (ι → ZMod M) ι,
            (∀ l ∈ LargeField.doubleBlockLinks L M c, z l = z' l) → T M z c = T M z' c) :
    ∃ r' > 0, r' ≤ r ∧ IsStepChart L M₀ (stepOfChart T) r' B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r',
        stepOfChart T M (expField z) = expField (T M z) ∧
          stepChart (stepOfChart T) M z = T M z := by
  obtain ⟨ρ₁, hρ₀, hρ⟩ := exists_localLog_exp_eq_of_norm_lt (A := A)
  obtain ⟨hS, hT⟩ := isStepChart_stepOfChart_of_localLog hρ₀ hρ hr han hB h0 hlin hloc
  exact ⟨_, hS.pos, (min_le_left _ _).trans (by linarith), hS, hT⟩

/-- **`IsStepChart.of_chart`** (O2 of review RV95, Ruling 6, a construction theorem with no print
counterpart; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form
is owed): a chart family that is holomorphic and bounded on a ball uniform over the tori, `0` at
`0`, with the line sums as linear part (CMP 98 (125)) and reading only the double block on the ball,
gives the step chart `stepOfChart T` on a smaller uniform ball with the same bound, and on that ball
the built step at `exp (i z)` is `exp (i T M z)` and its chart is `T M` (the tie; it is what makes
`hloc` a forced hypothesis). -/
theorem IsStepChart.of_chart (hr : 0 < r)
    (han : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → AnalyticOnNhd ℂ (T M) (ball 0 r))
    (hB : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r, ‖T M z‖ ≤ B)
    (h0 : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → T M 0 = 0)
    (hlin : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
        fderiv ℂ (T M) 0 z c =
          ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩)
    (hloc : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ∀ z' ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          ∀ c : LatticeLink (ι → ZMod M) ι,
            (∀ l ∈ LargeField.doubleBlockLinks L M c, z l = z' l) → T M z c = T M z' c) :
    ∃ r' > 0, IsStepChart L M₀ (stepOfChart T) r' B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r',
        stepOfChart T M (expField z) = expField (T M z) ∧
          stepChart (stepOfChart T) M z = T M z := by
  obtain ⟨r', hr', -, hS, hT⟩ := exists_isStepChart_stepOfChart hr han hB h0 hlin hloc
  exact ⟨r', hr', hS, hT⟩

end OfChart

/-! ### Witnesses -/

section Witness

variable {L M₀ : ℕ} [NeZero L] {r B ρ₁ : ℝ}

/-- **Witness: every step chart is built from its own chart** (O2 at `T = stepChart S`): for a step
chart `S` with radius `r` and bound `B` and a radius `ρ₁` of the local inverse of `exp`, the step
built from the chart of `S` is a step chart on the ball of radius `min (r / 2) (ρ₁ / (2 B / r + 1))`
with the same bound, and it EQUALS `S` at every `exp (i z)` of that ball (`apply_expField`). -/
theorem IsStepChart.isStepChart_stepOfChart_stepChart_of_localLog
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    (hS : IsStepChart L M₀ S r B) (hρ₀ : 0 < ρ₁)
    (hρ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (NormedSpace.exp x) = x) :
    IsStepChart L M₀ (stepOfChart (stepChart S)) (min (r / 2) (ρ₁ / (2 * B / r + 1))) B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A)
        (min (r / 2) (ρ₁ / (2 * B / r + 1))),
          stepOfChart (stepChart S) M (expField z) = S M (expField z) := by
  have hloc : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ∀ z' ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          ∀ c : LatticeLink (ι → ZMod M) ι,
            (∀ l ∈ LargeField.doubleBlockLinks L M c, z l = z' l) →
              stepChart S M z c = stepChart S M z' c := by
    intro M _ hM z _ z' _ c h
    rw [stepChart, stepChart, hS.congr M hM (expField z) (expField z') c fun l hl ↦ by
      change expUnit (I • z l) = expUnit (I • z' l)
      rw [h l hl]]
  obtain ⟨hS', hT⟩ := isStepChart_stepOfChart_of_localLog (T := stepChart S) hρ₀ hρ hS.pos
    (fun M _ hM ↦ hS.analyticOnNhd M hM) (fun M _ hM ↦ hS.norm_le M hM)
    (fun M _ hM ↦ hS.map_zero M hM) (fun M _ hM ↦ hS.fderiv_zero M hM) hloc
  refine ⟨hS', fun M _ hM z hz ↦ ?_⟩
  have hzr : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    ball_subset_ball ((min_le_left _ _).trans (by linarith [hS.pos])) hz
  rw [(hT M hM z hz).1, hS.apply_expField hM hzr]

/-- **Witness: every step chart is built from its own chart** (radius existential). -/
theorem IsStepChart.exists_stepOfChart_stepChart
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    (hS : IsStepChart L M₀ S r B) :
    ∃ r' > 0, r' ≤ r ∧ IsStepChart L M₀ (stepOfChart (stepChart S)) r' B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r',
        stepOfChart (stepChart S) M (expField z) = S M (expField z) := by
  obtain ⟨ρ₁, hρ₀, hρ⟩ := exists_localLog_exp_eq_of_norm_lt (A := A)
  obtain ⟨hS', hT⟩ := hS.isStepChart_stepOfChart_stepChart_of_localLog hρ₀ hρ
  exact ⟨_, hS'.pos, (min_le_left _ _).trans (by linarith [hS.pos]), hS', hT⟩

variable (A L) in
/-- **Witness at (0.4)** (CMP 98 (63), (89), (105), (121)–(125); CMP 109 (0.4)): with the radius
`r > 0` and the bound `B ≥ 0` depending on `d`, `L ≥ 2` and `A` only, for every threshold `M₀` with
`2 (R + 1) ≤ L M₀` the step built from the chart of the new average of one step at the flat
background, `stepNewAverageUnits contourFamily L M 1`, is a step chart, and it equals that new
average at every `exp (i z)` with `‖z‖ < r`. Off that ball no agreement is claimed. -/
theorem exists_isStepChart_stepOfChart_stepNewAverageUnits [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      IsStepChart (ι := ι) (A := A) L M₀
        (stepOfChart (stepChart fun M ↦ stepNewAverageUnits contourFamily L M 1)) r B ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        stepOfChart (stepChart fun M ↦ stepNewAverageUnits contourFamily L M 1) M (expField z) =
          stepNewAverageUnits contourFamily L M 1 (expField z) := by
  obtain ⟨r, hr, B, hB, H⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₀, hρ⟩ := exists_localLog_exp_eq_of_norm_lt (A := A)
  have hk : 0 ≤ 2 * B / r := div_nonneg (by linarith) hr.le
  exact ⟨_, lt_min (by linarith) (div_pos hρ₀ (by linarith)), B, hB, fun M₀ hM₀ ↦
    (H M₀ hM₀).isStepChart_stepOfChart_stepChart_of_localLog hρ₀ hρ⟩

omit [CStarAlgebra A] in
/-- **The lines of a block lie in the double block**: for `x` in the block of `c₋` and `t < L`,
the fine link `(x + t e_μ, μ)`, `μ` the direction of `c`, is a link of `B(c₋) ∪ B(c₊)`. -/
theorem lineLink_mem_doubleBlockLinks {M : ℕ} [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
    {x : ι → ZMod (L * M)} (hx : torusBlockIndex L M x = c.site) {t : ℕ} (ht : t < L) :
    (⟨x + t • Pi.single c.dir 1, c.dir⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈
      LargeField.doubleBlockLinks L M c := by
  rw [LargeField.mem_doubleBlockLinks]
  refine ⟨?_, ?_⟩
  · rw [← hx]
    exact torusBlockIndex_add_nsmul_single_eq_or x c.dir ht.le
  · have h := torusBlockIndex_add_nsmul_single_eq_or (L := L) (M := M) x c.dir (t := t + 1) ht
    rw [add_nsmul, one_nsmul, ← add_assoc, hx] at h
    exact h

omit [LinearOrder ι] in
/-- **The line sums as a continuous linear map** (CMP 98 (125)): on a torus `M ≠ 0`,
`z ↦ (c ↦ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} z(x + t e_μ, μ))`. -/
theorem exists_continuousLinearMap_lineSum [DecidableEq ι] (M : ℕ) [NeZero M] :
    ∃ Λ : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod M) ι → A),
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
        Λ z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩ :=
  ⟨ContinuousLinearMap.pi fun c ↦ ((L : ℂ) ^ Fintype.card ι)⁻¹ •
      ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
        ∑ t ∈ range L, ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ A) ⟨x + t • Pi.single c.dir 1, c.dir⟩,
    fun z c ↦ by simp⟩

/-- **Witness: the line sums** (CMP 98 (125); zero remainder): a chart family equal to the line
sums on every torus `M ≥ M₀` gives a step chart with the bound `L` (radius `1` for the chart), and
the built step at `exp (i z)` on the ball is `exp (i T M z)`. -/
theorem isStepChart_stepOfChart_of_eq_lineSum
    {T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A}
    (hT : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
        T M z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩) :
    ∃ r' > 0, IsStepChart L M₀ (stepOfChart T) r' L ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r',
        stepOfChart T M (expField z) = expField (T M z) := by
  have hΛ : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∃ Λ : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod M) ι → A),
        T M = Λ := by
    intro M _ hM
    obtain ⟨Λ, hΛ⟩ := exists_continuousLinearMap_lineSum (A := A) (L := L) (ι := ι) M
    exact ⟨Λ, funext fun z ↦ funext fun c ↦ (hT M hM z c).trans (hΛ z c).symm⟩
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  obtain ⟨r', hr', -, hS, hT'⟩ := exists_isStepChart_stepOfChart (T := T) (M₀ := M₀) (B := L)
    one_pos (fun M _ hM ↦ by
      obtain ⟨Λ, h⟩ := hΛ M hM
      rw [h]
      exact Λ.analyticOnNhd _)
    (fun M _ hM z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)).2 fun c ↦ ?_
      rw [hT M hM z c, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
      calc ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ‖∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖
          ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, (1 : ℝ) := by
            gcongr
            exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans
              (sum_le_sum fun t _ ↦ (norm_le_pi_norm z _).trans hz1.le))
        _ = L := by
            rw [sum_const, sum_const, card_range,
              LargeField.card_filter_torusBlockIndex_eq_pow L c.site]
            simp only [nsmul_eq_mul, mul_one, Nat.cast_pow]
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL0), one_mul])
    (fun M _ hM ↦ by
      obtain ⟨Λ, h⟩ := hΛ M hM
      rw [h, map_zero])
    (fun M _ hM z c ↦ by
      obtain ⟨Λ, h⟩ := hΛ M hM
      rw [h, Λ.fderiv, ← h]
      exact hT M hM z c)
    (fun M _ hM z _ z' _ c h ↦ by
      rw [hT M hM z c, hT M hM z' c]
      congr 1
      exact sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦
        h _ (lineLink_mem_doubleBlockLinks c (mem_filter.1 hx).2 (mem_range.1 ht)))
  exact ⟨r', hr', hS, fun M _ hM z hz ↦ (hT' M hM z hz).1⟩

variable (ι A L) in
/-- **Witness: a chart family equal to the line sums exists** (total in `M`; `0` on the torus of
side `0`) and its built step is a step chart with zero remainder: the hypotheses of
`IsStepChart.of_chart` are satisfiable by a nonzero chart. -/
theorem exists_isStepChart_stepOfChart_lineSum (M₀ : ℕ) :
    ∃ T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A,
      (∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c : LatticeLink (ι → ZMod M) ι),
        T M z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩) ∧
      ∃ r' > 0, IsStepChart L M₀ (stepOfChart T) r' L ∧
        ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r',
          stepOfChart T M (expField z) = expField (T M z) := by
  have hT : ∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → A)
      (c : LatticeLink (ι → ZMod M) ι),
      (fun (M : ℕ) (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
        if h : M = 0 then (0 : A) else
          haveI : NeZero M := ⟨h⟩
          ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩) M z c =
        ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩ :=
    fun M _ z c ↦ dite_eq_right (NeZero.ne M)
  exact ⟨_, hT, isStepChart_stepOfChart_of_eq_lineSum fun M _ _ z c ↦ hT M z c⟩

end Witness

end LatticeGauge
