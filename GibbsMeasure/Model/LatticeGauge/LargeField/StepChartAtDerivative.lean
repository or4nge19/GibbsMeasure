/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverage

/-!
# The one-step bound (148) at a link-small background, localised to the double block

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (148) (extract D l.323):
`|⟨δC(V₀, A)/δA, δA⟩| ≤ C₁″ |A| Q″|δA|`, "following easily from general properties of the function
`C(V₀, A)`", for a step with the one-step hypotheses at link-small backgrounds (`IsStepChartAt`,
D3) and at the step of CMP 109 (0.4). The first statement of the remainder half of T2′ (CMP 102b
(72) at a background). The derivative of the remainder `C`
of (122) at `A` minus its derivative at `0` is the derivative of the chart at `A` minus its linear
part, which is what is bounded here.

* `IsStepChartAt.stepChartAt_apply_congr` — the chart at `c` reads the background and the field
  only on the double block `B(c₋) ∪ B(c₊)` (field `congr`, 98/D first paragraph).
* `IsStepChartAt.fderiv_stepChartAt_apply` — on the ball of (s1), the derivative of the chart read
  at `c` is the `c`-component of the derivative of the chart.
* `IsStepChartAt.norm_fderiv_stepChartAt_sub_fderiv_zero_apply_le` — **(148) at the background,
  localised**: only the links of the background and of the field on the double block enter.
* `IsStepChartAt.norm_fderiv_stepChartAt_sub_apply_le` — (148) for the whole chart at a field
  small on the whole torus (T2-2 at the background).
* `exists_norm_fderiv_stepChartAt_stepNewAverageUnits_sub_fderiv_zero_apply_le` — the instance at
  the step of (0.4), constants before the threshold.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B r₀ C₁' : ℝ}

/-- **The chart at `c` reads the background and the field only on the double block** (AT
LINK-SMALL BACKGROUNDS ONLY: the field `congr` of the bundle; CMP 98 §D, first paragraph): if
`Y = Y′` and `z = z′` on `B(c₋) ∪ B(c₊)`, then `stepChartAt S M Y z c = stepChartAt S M Y′ z′ c`
on every torus `M ≥ M₀`. -/
theorem stepChartAt_apply_congr (hS : IsStepChartAt L M₀ S r B r₀ C₁') {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) {Y Y' z z' : LatticeLink (ι → ZMod (L * M)) ι → A}
    {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l ∈ LargeField.doubleBlockLinks L M c, Y l = Y' l ∧ z l = z' l) :
    stepChartAt S M Y z c = stepChartAt S M Y' z' c := by
  have hexp : ∀ (Y₁ Y₂ : LatticeLink (ι → ZMod (L * M)) ι → A)
      (l : LatticeLink (ι → ZMod (L * M)) ι), Y₁ l = Y₂ l → expField Y₁ l = expField Y₂ l :=
    fun Y₁ Y₂ l h ↦ Units.ext (by rw [coe_expField, coe_expField, h])
  unfold stepChartAt
  rw [hS.congr M hM (expField Y) (expField Y') (expField z * expField Y)
      (expField z' * expField Y') c fun l hl ↦ ⟨hexp _ _ l (h l hl).1, by
        rw [Pi.mul_apply, Pi.mul_apply, hexp _ _ l (h l hl).1, hexp _ _ l (h l hl).2]⟩,
    hS.congr M hM (expField Y) (expField Y') (expField Y) (expField Y') c
      fun l hl ↦ ⟨hexp _ _ l (h l hl).1, hexp _ _ l (h l hl).1⟩]

/-- **The derivative of the chart read at one coarse link** (AT LINK-SMALL BACKGROUNDS ONLY): at a
Hermitian background with `‖Y‖ ≤ r₀` on a torus `M ≥ M₀`, on the ball of (s1) the derivative of
`w ↦ stepChartAt S M Y w c` is the `c`-component of the derivative of the chart. -/
theorem fderiv_stepChartAt_apply (hS : IsStepChartAt L M₀ S r B r₀ C₁') {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) {Y : LatticeLink (ι → ZMod (L * M)) ι → A} (hY : fieldStar Y = Y)
    (hYr : ‖Y‖ ≤ r₀) {z : LatticeLink (ι → ZMod (L * M)) ι → A} (hz : z ∈ ball 0 r)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (stepChartAt S M Y) z w c = fderiv ℂ (fun w' ↦ stepChartAt S M Y w' c) z w := by
  have hT : HasFDerivAt (stepChartAt S M Y) (fderiv ℂ (stepChartAt S M Y) z) z :=
    (hS.analyticOnNhd M hM Y hY hYr z hz).differentiableAt.hasFDerivAt
  have h : HasFDerivAt (fun w' ↦ stepChartAt S M Y w' c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
        c).comp (fderiv ℂ (stepChartAt S M Y) z)) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
      c).hasFDerivAt.comp z hT
  rw [h.fderiv]
  rfl

/-- **CMP 98 (148) at a link-small background, localised to the double block** (T2-2 at the
background; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the
print's backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is
owed). WEAKER THAN THE PRINT: the print's `C₁″ |A|` is `(8 B / r²) s` with `s` a bound of the links
of the field on the double block (unit scale), and the factor `L^{-d}` of `Q″` (140) is absorbed in
the constant; `r`, `B` are the parameters of the bundle (at the witness they depend on the algebra:
a READING of "depend on d and L only"). LOCALISED: only the links of `Y` and of `z` on
`B(c₋) ∪ B(c₊)` enter (the background is Hermitian; its links on the double block are at most
`r₀`). For a step with the bundle, a torus `M ≥ M₀`, a coarse link `c` and `0 ≤ s ≤ r / 4` with
`‖z l‖ ≤ s` on the double block,
`‖(D_z − D_0) δ‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖δ l‖`, `D_z` the derivative at `z` of
`w ↦ stepChartAt S M Y w c`. Proof: by `congr` the chart at `c` is the chart of the background and
the field cut to the double block; Cauchy's estimate `norm_fderiv_sub_fderiv_le_of_ball_zero` on the
ball of (s1) at the cut background. -/
theorem norm_fderiv_stepChartAt_sub_fderiv_zero_apply_le (hS : IsStepChartAt L M₀ S r B r₀ C₁')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M) (c : LatticeLink (ι → ZMod M) ι)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → A} (hY : fieldStar Y = Y)
    (hYr : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ r₀)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hzs : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s)
    (δ : LatticeLink (ι → ZMod (L * M)) ι → A) :
    ‖fderiv ℂ (fun w ↦ stepChartAt S M Y w c) z δ -
        fderiv ℂ (fun w ↦ stepChartAt S M Y w c) 0 δ‖ ≤
      8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ := by
  classical
  set D := LargeField.doubleBlockLinks L M c with hD
  set P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦ if l ∈ D then ContinuousLinearMap.proj l else 0 with hPdef
  have hP (w : LatticeLink (ι → ZMod (L * M)) ι → A) (l : LatticeLink (ι → ZMod (L * M)) ι) :
      P w l = if l ∈ D then w l else 0 := by
    rw [hPdef, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hPl : ∀ (v : LatticeLink (ι → ZMod (L * M)) ι → A), ∀ l ∈ D, v l = P v l :=
    fun v l hl ↦ by rw [hP, ite_eq_left hl]
  have hr₀ : 0 ≤ r₀ := hS.pos_r₀.le
  have hPY : fieldStar (P Y) = P Y := by
    funext l
    rw [fieldStar_apply, hP]
    split_ifs with h
    · have h' := congrFun hY l
      rwa [fieldStar_apply] at h'
    · exact star_zero _
  have hPYr : ‖P Y‖ ≤ r₀ := (pi_norm_le_iff_of_nonneg hr₀).2 fun l ↦ by
    rw [hP]
    split_ifs with h
    · exact hYr l h
    · simpa using hr₀
  set G := stepChartAt S M (P Y) with hG
  set g := fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦ stepChartAt S M Y w c with hg
  have hgP : g = (fun w ↦ G w c) ∘ P := by
    funext w
    simp only [hg, hG, Function.comp_apply]
    exact hS.stepChartAt_apply_congr hM fun l hl ↦ ⟨hPl Y l hl, hPl w l hl⟩
  have hr := hS.flat.pos
  have hGan := hS.analyticOnNhd M hM (P Y) hPY hPYr
  have hGB := hS.norm_le M hM (P Y) hPY hPYr
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hGB
  have hPz : ‖P z‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ by
    rw [hP]
    split_ifs with h
    · exact hzs l h
    · simpa using hs0
  have hPδ : ‖P δ‖ ≤ ∑ l ∈ D, ‖δ l‖ :=
    (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun l ↦ by
      rw [hP]
      split_ifs with h
      · exact single_le_sum (f := fun l ↦ ‖δ l‖) (fun _ _ ↦ norm_nonneg _) h
      · simpa using sum_nonneg fun l _ ↦ norm_nonneg (δ l)
  have hgd (w : LatticeLink (ι → ZMod (L * M)) ι → A) (hw : w ∈ ball 0 r) :
      HasFDerivAt (fun w ↦ G w c) ((ContinuousLinearMap.proj c).comp (fderiv ℂ G w)) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
      c).hasFDerivAt.comp w (hGan w hw).differentiableAt.hasFDerivAt
  have hPzb : P z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (hPz.trans_lt (by linarith))
  have hP0 : P 0 = 0 := _root_.map_zero P
  have hz : fderiv ℂ g z = ((ContinuousLinearMap.proj c).comp (fderiv ℂ G (P z))).comp P := by
    rw [hgP]
    exact ((hgd (P z) hPzb).comp z P.hasFDerivAt).fderiv
  have h0 : fderiv ℂ g 0 = ((ContinuousLinearMap.proj c).comp (fderiv ℂ G 0)).comp P := by
    rw [hgP]
    have h := (hgd (P 0) (by rw [hP0]; exact mem_ball_self hr)).comp 0 P.hasFDerivAt
    rw [hP0] at h
    exact h.fderiv
  have hcs := norm_fderiv_sub_fderiv_le_of_ball_zero hr hGan hGB (x := P z) (y := 0)
    (by linarith) (by rw [norm_zero]; linarith)
  rw [hz, h0]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  calc ‖fderiv ℂ G (P z) (P δ) c - fderiv ℂ G 0 (P δ) c‖
      = ‖(fderiv ℂ G (P z) - fderiv ℂ G 0) (P δ) c‖ := by
        rw [_root_.sub_apply, Pi.sub_apply]
    _ ≤ ‖(fderiv ℂ G (P z) - fderiv ℂ G 0) (P δ)‖ := norm_le_pi_norm _ c
    _ ≤ ‖fderiv ℂ G (P z) - fderiv ℂ G 0‖ * ‖P δ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 8 * B / r ^ 2 * ‖P z - 0‖ * ‖P δ‖ := by gcongr
    _ ≤ 8 * B / r ^ 2 * s * ∑ l ∈ D, ‖δ l‖ := by
        rw [sub_zero]
        gcongr

/-- **CMP 98 (148) for the whole chart at a link-small background** (T2-2 at the background; AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed; weaker than the
print as `norm_fderiv_stepChartAt_sub_fderiv_zero_apply_le`): for a torus `M ≥ M₀`, a Hermitian
`Y` with `‖Y‖ ≤ r₀` and `‖z‖ ≤ s ≤ r / 4`,
`‖(T′(z) − T′(0)) w c‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖w l‖` at every coarse link `c`,
`T = stepChartAt S M Y`. -/
theorem norm_fderiv_stepChartAt_sub_apply_le (hS : IsStepChartAt L M₀ S r B r₀ C₁') {M : ℕ}
    [NeZero M] (hM : M₀ ≤ M) {Y : LatticeLink (ι → ZMod (L * M)) ι → A} (hY : fieldStar Y = Y)
    (hYr : ‖Y‖ ≤ r₀) {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ r / 4) (hz : ‖z‖ ≤ s) (w : LatticeLink (ι → ZMod (L * M)) ι → A)
    (c : LatticeLink (ι → ZMod M) ι) :
    ‖(fderiv ℂ (stepChartAt S M Y) z - fderiv ℂ (stepChartAt S M Y) 0) w c‖ ≤
      8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
  have hr := hS.flat.pos
  have hzb : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (by linarith)
  rw [_root_.sub_apply, Pi.sub_apply, hS.fderiv_stepChartAt_apply hM hY hYr hzb,
    hS.fderiv_stepChartAt_apply hM hY hYr (mem_ball_self hr)]
  exact hS.norm_fderiv_stepChartAt_sub_fderiv_zero_apply_le hM c hY
    (fun l _ ↦ (norm_le_pi_norm Y l).trans hYr) hs0 hs
    (fun l _ ↦ (norm_le_pi_norm z l).trans hz) w

end IsStepChartAt

variable (A) in
/-- **CMP 98 (148) at a link-small background for the step of (0.4), localised, constants before
the threshold** (on the print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS
ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT: the constants
`r`, `B`, `r₀` depend on `d`, `L` and the algebra `A` (a READING of "depend on d and L only",
extract D l.325); the coarse side is `M ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; `C₁″ |A|` is
`(8 B / r²) s`, `s` a bound of the links of the field on the double block, and `L^{-d}` of (140)
is absorbed. For `2 ≤ L` and finite-dimensional `A` there are `r > 0`, `B ≥ 0`, `r₀ > 0` such
that for every threshold `M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`, every torus `M ≥ M₀`, every coarse link
`c`, every Hermitian `Y` whose links on the double block are at most `r₀` and every `z` whose links
there are at most `s ≤ r / 4`,
`‖(D_z − D_0) δ‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖δ l‖` for the pair chart of `c` (from
`isStepChartAt_stepNewAverageUnits`). The premises are norm bounds: every Hermitian `Y` with
`‖Y‖ ≤ r₀` meets them, and `Y = 0` is the flat (148). -/
theorem exists_norm_fderiv_stepChartAt_stepNewAverageUnits_sub_fderiv_zero_apply_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (Y : LatticeLink (ι → ZMod (L * M)) ι → A), fieldStar Y = Y →
        (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ r₀) →
        ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ r / 4 →
        (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s) →
        ∀ δ : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun w ↦ stepChartAt (stepNewAverageUnits contourFamily L) M Y w c) z δ -
              fderiv ℂ (fun w ↦ stepChartAt (stepNewAverageUnits contourFamily L) M Y w c) 0 δ‖ ≤
            8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', -, H⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  exact ⟨r, hr, B, hB, r₀, hr₀, fun M₀ hM₀ hM₀4 M _ hM c Y hY hYr z s hs0 hs hzs δ ↦
    (H M₀ hM₀ hM₀4).norm_fderiv_stepChartAt_sub_fderiv_zero_apply_le hM c hY hYr hs0 hs hzs δ⟩

end LatticeGauge
