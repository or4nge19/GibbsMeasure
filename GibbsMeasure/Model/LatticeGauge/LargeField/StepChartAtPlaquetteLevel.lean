/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtTower

/-!
# One level of CMP 98 Proposition 5 at a level background with the plaquette bound (109)

AT A BACKGROUND WITH THE PLAQUETTE BOUND (109): T. Bałaban, CMP 98 (1985) 17, the proof of
Proposition 5, (139)–(155), PDF pp. 39–41, consumes at every level `j` ONE STEP at the ROOT average
`Ū₀ʲ` (single bar), whose plaquette bound (109) Proposition 2 supplies (PDF p. 37). This file has
what one level of that proof uses, for a step with the one-step hypotheses
`IsStepChartAtPlaquette`, and the bridge (150) at a unitary level background:

* `IsStepChartAtPlaquette.norm_fderiv_pairChart_sub_fderiv_zero_apply_le` — (148) (PDF p. 40),
  derived from the bundle by Cauchy, localised to the double block.
* `IsStepChartAtPlaquette.analyticOnNhd_pairChart`, `IsStepChartAtPlaquette.fderiv_pairChart_apply`
  — the chart of all coarse links is holomorphic on the ball when (109) holds on the whole level
  torus, and its derivative read at one link is the derivative of that link's chart.
* `IsStepChartAtPlaquette.norm_pairChart_sub_fderiv_le` — one level of (128), (132): growth and
  closeness.
* `IsStepChartAtPlaquette.sum_norm_fderiv_pairChart_comp_sub_comp_apply_le` — one level of the
  chain rule (153) with (148) and (139) inserted, in column sums (not (154)).
* `towerNewCoordC_eq_pairChart_levelFieldN_of_lt` — THE BRIDGE (150) AT A UNITARY LEVEL BACKGROUND:
  the continued chart of level `i` is the chart of one step at the root average
  `levelFieldN U (i + 1)` read at the continued chart of level `i + 1`; no logarithm of the
  background, no smallness; with the premises `h0` and `hexp`.

What these do not give yet: the composites (131), (149)–(155) along the levels and (156), (157).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B α₀ C₁' : ℝ}

/-- **CMP 98 (148) at a background with the plaquette bound (109), derived from the bundle**
(PDF p. 40: "|⟨δC(V₀, A)/δA, δA⟩| ≤ C₁″|A|Q″|δA| following easily from general properties of the
function C(V₀, A)"; (109), PDF p. 34; (121), PDF p. 36). ON THE PRINT'S ROUTE: the one-step bound
of (153)–(154) at a level background `V₀ = Ū₀ʲ`. WEAKER THAN THE PRINT, said first: `C₁″ |A|` is
`(8 B / r²) s` with `s` a bound of the field on the double block, `B`, `r` the parameters of the
bundle; the factor `L^{-d}` of `Q″` (140) is absorbed. For a step with the bundle, a torus
`M ≥ M₀`, a unitary background `V₀` whose plaquettes with all corners in `B(c₋) ∪ B(c₊)` are within
`α₀` of `1`, and `0 ≤ s ≤ r / 4` with `‖z l‖ ≤ s` on the double block,
`‖(D_z − D_0) Q(V₀, ·, c) δ‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖δ l‖`. Proof: by (s3) the chart
at `c` reads the field only on the double block (the background is not cut); Cauchy's estimate
`norm_fderiv_sub_fderiv_le_of_ball_zero` on the ball of (s1). -/
theorem norm_fderiv_pairChart_sub_fderiv_zero_apply_le
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hzs : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s)
    (δ : LatticeLink (ι → ZMod (L * M)) ι → A) :
    ‖fderiv ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField w * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z δ -
      fderiv ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField w * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 δ‖ ≤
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
  set g := fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField w * (Unitary.toUnits ∘ V₀)) c *
      (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) with hg
  have hgP : g = g ∘ P := by
    funext w
    simp only [hg, Function.comp_apply]
    have hew : ∀ l ∈ D, (expField w * (Unitary.toUnits ∘ V₀)) l =
        (expField (P w) * (Unitary.toUnits ∘ V₀)) l := fun l hl ↦ by
      have he : expField w l = expField (P w) l :=
        Units.ext (by rw [coe_expField, coe_expField, ← hPl w l hl])
      rw [Pi.mul_apply, Pi.mul_apply, he]
    rw [hS.congr M hM (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀)
      (expField w * (Unitary.toUnits ∘ V₀)) (expField (P w) * (Unitary.toUnits ∘ V₀)) c
      fun l hl ↦ ⟨rfl, hew l hl⟩]
  have hr := hS.flat.pos
  have hgan : AnalyticOnNhd ℂ g (ball 0 r) := hS.analyticOnNhd M hM V₀ c hp
  have hgB : ∀ w ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r, ‖g w‖ ≤ B :=
    hS.norm_le M hM V₀ c hp
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr hgB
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
  have hPzb : P z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (hPz.trans_lt (by linarith))
  have hP0 : P 0 = 0 := _root_.map_zero P
  have hz : fderiv ℂ g z = (fderiv ℂ g (P z)).comp P := by
    have h := (hgan (P z) hPzb).differentiableAt.hasFDerivAt.comp z P.hasFDerivAt
    rw [← hgP] at h
    exact h.fderiv
  have h0 : fderiv ℂ g 0 = (fderiv ℂ g 0).comp P := by
    have h := (hgan (P 0) (by rw [hP0]; exact mem_ball_self hr)).differentiableAt.hasFDerivAt.comp
      0 P.hasFDerivAt
    rw [← hgP, hP0] at h
    exact h.fderiv
  have hcs := norm_fderiv_sub_fderiv_le_of_ball_zero hr hgan hgB (x := P z) (y := 0)
    (by linarith) (by rw [norm_zero]; linarith)
  rw [hz, h0]
  simp only [ContinuousLinearMap.comp_apply]
  calc ‖fderiv ℂ g (P z) (P δ) - fderiv ℂ g 0 (P δ)‖
      = ‖(fderiv ℂ g (P z) - fderiv ℂ g 0) (P δ)‖ := by rw [_root_.sub_apply]
    _ ≤ ‖fderiv ℂ g (P z) - fderiv ℂ g 0‖ * ‖P δ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 8 * B / r ^ 2 * ‖P z - 0‖ * ‖P δ‖ := by gcongr
    _ ≤ 8 * B / r ^ 2 * s * ∑ l ∈ D, ‖δ l‖ := by
        rw [sub_zero]
        gcongr

/-- **The chart of all coarse links at a level background with the plaquette bound (109) is
holomorphic on the ball** (CMP 98 Proposition 3 at `V₀`, PDF p. 36; (109) on the whole level
torus, the premise one level of the proof of Proposition 5 supplies from Proposition 2): for a
step with the bundle, a torus `M ≥ M₀` and a unitary `V₀` whose plaquettes are all within
`α ≤ α₀` of `1`, `z ↦ (c ↦ Q(V₀, z, c))` is holomorphic on the ball of radius `r`
(componentwise, `AnalyticOnNhd.pi`). -/
theorem analyticOnNhd_pairChart (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') {M : ℕ}
    [NeZero M] (hM : M₀ ≤ M) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ}
    (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) :
    AnalyticOnNhd ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
        (c : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) (ball 0 r) := by
  have h := AnalyticOnNhd.pi (𝕜 := ℂ) (s := ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r)
    (f := fun (c : LatticeLink (ι → ZMod M) ι) (z : LatticeLink (ι → ZMod (L * M)) ι → A) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)))
    fun c ↦ hS.analyticOnNhd M hM V₀ c fun p _ ↦ (hp p).trans hαα₀
  exact h

/-- **The derivative of the chart of all coarse links, read at one link** (at a level background
with the plaquette bound (109) on the whole level torus): on the ball of (s1) the `c`-component of
the derivative of `z ↦ (c′ ↦ Q(V₀, z, c′))` is the derivative of `z ↦ Q(V₀, z, c)`. -/
theorem fderiv_pairChart_apply (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') {M : ℕ}
    [NeZero M] (hM : M₀ ≤ M) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ}
    (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A}
    (hz : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r)
    (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
        (c' : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c' *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) z w c =
      fderiv ℂ (fun z' : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z w := by
  have hT := (hS.analyticOnNhd_pairChart hM V₀ hαα₀ hp z hz).differentiableAt.hasFDerivAt
  have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
    c).hasFDerivAt.comp z hT
  have h : HasFDerivAt (fun z' : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A) c).comp
        (fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
            (c' : LatticeLink (ι → ZMod M) ι) ↦
          -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
            (expField z' * (Unitary.toUnits ∘ V₀)) c' *
            (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) z)) z := h0
  rw [h.fderiv]
  rfl

/-- **One level of (128), (132) at a level background with the plaquette bound (109)** (CMP 98,
PDF pp. 37–38; the per-level step of (130)–(131) along the bridge (150)). WEAKER THAN THE PRINT,
said first: the print's `C₁ (L|A|)²` of (123)/(128) is `(8 B / r²) x²` (Cauchy on the ball of
(s1)); the plaquette premise is on the whole level torus (what a level of the proof supplies from
Proposition 2). For a step with the bundle and `0 ≤ C₁′`, a torus `M ≥ M₀`, a unitary `V₀` whose
plaquettes are within `0 ≤ α ≤ α₀` of `1`, and `‖a‖ ≤ x ≤ r / 4`,
`‖T a − T′(0) b‖ ≤ (L + 2 d C₁′ α) ‖a − b‖ + (8 B / r²) x²`, `T z = (c ↦ Q(V₀, z, c))`
(`norm_sub_le_of_lineSumKernelBound` at `ε = C₁′ α`, the kernel bound from `norm_fderiv_le`). -/
theorem norm_pairChart_sub_fderiv_le (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁')
    (hC : 0 ≤ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α) (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    {a b : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖(fun c : LatticeLink (ι → ZMod M) ι ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField a * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) -
      fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 b‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * ‖a - b‖ + 8 * B / r ^ 2 * x ^ 2 := by
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le M hM)
  have hT0 : (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 = 0 := by
    funext c
    simp only [expField_zero, one_mul, mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1,
      smul_zero, neg_zero, Pi.zero_apply]
  have hTB : ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ‖(fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
          (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z‖ ≤ B :=
    fun z hz ↦ (pi_norm_le_iff_of_nonneg hB0).2 fun c ↦
      hS.norm_le M hM V₀ c (fun p _ ↦ (hp p).trans hαα₀) z hz
  have h := norm_sub_le_of_lineSumKernelBound (b := b) hr
    (hS.analyticOnNhd_pairChart hM V₀ hαα₀ hp) hTB hT0 (mul_nonneg hC hα) (fun w c ↦ by
      rw [hS.fderiv_pairChart_apply hM V₀ hαα₀ hp (mem_ball_self hr) w c]
      exact hS.norm_fderiv_le M hM V₀ c α hα hαα₀ (fun p _ ↦ hp p) w) ha hx
  exact h

/-- One level of the chain rule (153) of CMP 98 (PDF p. 41) with the one-step bounds (148) and (139)
inserted, at a level background with the plaquette bound (109), in column sums. It is not (154):
(154) inserts in addition (143), the induction hypothesis (149) and the bound of `C_j` of
Proposition 4, none of which is here. COLUMN SUMS AGAINST THE PRINT: the print bounds each coarse
link `c` by `Q″_{j+1}|δA|` at `c`; here the sum over the coarse links is bounded by sums over the
fine links. A column bound gives the entry bounds of (156), (157) with the same constant (a
direction carried by one link); it gives the print's domination by `Q″_{j+1}|δA|` only together with
the locality of the composite, and it follows from that domination with a factor `2d`.

WEAKER THAN THE PRINT, said first: in the column-sum form, not the
pointwise domination by `Q″_{j+1}|δA|` of (154); the (148) constant `C₁″ |A|` is
`κ = (8 B / r²) s`, `s` a bound of the field (unit scale); the plaquette premise is on the whole
level torus. For a step with the bundle and `0 ≤ C₁′`, a torus `M ≥ M₀`, a unitary `V₀` whose
plaquettes are within `0 ≤ α ≤ α₀` of `1`, a field `‖z‖ ≤ s ≤ r / 4` and linear maps `Dz`, `D0`
into the fine fields,
`∑_c ‖(T′(z) Dz − T′(0) D0) δ (c)‖ ≤ 2 d κ (∑ ‖D0 δ‖ + ∑ ‖(Dz − D0) δ‖)
  + L^{-d} (L + 2 d C₁′ α) ∑ ‖(Dz − D0) δ‖`, `T z = (c ↦ Q(V₀, z, c))`
(`sum_norm_comp_sub_comp_apply_le`, with (148) from
`norm_fderiv_pairChart_sub_fderiv_zero_apply_le` and (139) from `norm_fderiv_le`). -/
theorem sum_norm_fderiv_pairChart_comp_sub_comp_apply_le
    (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁') (hC : 0 ≤ C₁') {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hz : ‖z‖ ≤ s) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)) (δ : V) :
    ∑ c, ‖(((fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c' *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) z).comp Dz -
      (fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c' *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) 0).comp D0) δ) c‖ ≤
      2 * Fintype.card ι * (8 * B / r ^ 2 * s) * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * (C₁' * α)) *
          ∑ l, ‖(Dz - D0) δ l‖ := by
  have hr := hS.flat.pos
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le M hM)
  have hzb : z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (by linarith)
  have hκ : 0 ≤ 8 * B / r ^ 2 * s := mul_nonneg (div_nonneg (by linarith) (by positivity)) hs0
  have h := sum_norm_comp_sub_comp_apply_le (κ := 8 * B / r ^ 2 * s) (ε := C₁' * α)
    (Pz := fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
        (c' : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c' *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) z)
    (P0 := fderiv ℂ (fun (z' : LatticeLink (ι → ZMod (L * M)) ι → A)
        (c' : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z' * (Unitary.toUnits ∘ V₀)) c' *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c')⁻¹ : Aˣ) : A))) 0)
    (Dz := Dz) (D0 := D0) hκ (mul_nonneg hC hα)
    (fun w c ↦ by
      rw [_root_.sub_apply, Pi.sub_apply, hS.fderiv_pairChart_apply hM V₀ hαα₀ hp hzb w c,
        hS.fderiv_pairChart_apply hM V₀ hαα₀ hp (mem_ball_self hr) w c]
      exact hS.norm_fderiv_pairChart_sub_fderiv_zero_apply_le hM V₀ c
        (fun p _ ↦ (hp p).trans hαα₀) hs0 hs (fun l _ ↦ (norm_le_pi_norm z l).trans hz) w)
    (fun w c ↦ by
      rw [hS.fderiv_pairChart_apply hM V₀ hαα₀ hp (mem_ball_self hr) w c]
      exact hS.norm_fderiv_le M hM V₀ c α hα hαα₀ (fun p _ ↦ hp p) w) δ
  exact h

end IsStepChartAtPlaquette

/-- A THEOREM WITH TWO PREMISES, named first: `h0` — on the levels `j ≥ i` the new averages of `U`
taken at the background `U` are its root averages — and `hexp` — `exp ∘ log = id` at the values of
level `i + 1`. In the print (150) has no premise: it holds by the definition of `Q_j` ('Its
definition implies that … is a composition of the functions Q(U₀, ·), Q(Ū₀, ·), …', CMP 98 PDF p.
37; 'From the definition of the functions Q_j(U₀, ηA) we have', PDF p. 40). Here the tower takes its
backgrounds from the new averages of `U`; `h0` identifies them with the root averages `levelFieldN U
j`, and is not shown here to hold at any `U`.

**THE BRIDGE (150) AT A UNITARY LEVEL BACKGROUND** (CMP 98 (127), (150), PDF pp. 37, 40:
`Q_{j+1}(U₀, ηA) = Q(Ū₀ʲ, Q_j(U₀, ηA))`, `Ū₀ʲ` the ROOT average, single bar). No logarithm of the
background and no smallness of its links: the background is `V₀ = levelFieldN U (i + 1)` itself.
WEAKER THAN THE PRINT, said first: the new average is the carrier's reading (the root average CMP
109 (0.4) with the mean over its contour family, where CMP 98 has (15) and one contour per block
point); the premises `h0` (the new averages of `U` itself are its root averages on the levels
`j ≥ i`) and `hexp` (`exp ∘ log = id` at the values of level `i + 1`) are the hypotheses of the
link-small bridge `towerNewCoordC_eq_stepChartAt_of_lt` without its `hY`. For a level `i < K`,
`towerNewCoordC F U i Z = (c ↦ −i log (S(V₀, e^{i z} V₀)_c S(V₀, V₀)_c⁻¹))`, `z` the continued chart
of level `i + 1`, `S M = stepNewAverageUnits F L M`. -/
theorem towerNewCoordC_eq_pairChart_levelFieldN_of_lt {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    (h0 : ∀ j, i ≤ j → j ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) j =
      Unitary.toUnits ∘ levelFieldN A L N K U j)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A)) :
    towerNewCoordC F U i Z = fun c ↦
      -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (expField (towerNewCoordC F U (i + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) c *
        (stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c)⁻¹ : Aˣ) : A)) := by
  have hW : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) =
      expField (towerNewCoordC F U (i + 1) Z) *
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) := by
    funext l
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    rw [Pi.mul_apply, Units.val_mul, Function.comp_apply, Unitary.val_toUnits_apply,
      coe_expField, hz, hexp l, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, mul_one]
  have hS0 : stepNewAverageUnits F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) =
      Unitary.toUnits ∘ levelFieldN A L N K U i := by
    rw [← h0 i le_rfl hi.le, towerNewAverageUnits_of_lt F U _ hi, h0 (i + 1) (Nat.le_succ i) hi]
    rfl
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i =
      stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
        (expField (towerNewCoordC F U (i + 1) Z) *
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) := by
    rw [towerNewAverageUnits_of_lt F U _ hi, hW]
  funext c
  have key : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
      (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      ((stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (expField (towerNewCoordC F U (i + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) c *
        (stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c)⁻¹ : Aˣ) : A) := by
    rw [hS1, hS0, Units.val_mul, Function.comp_apply, ← map_inv (Unitary.toUnits (R := A)),
      Unitary.val_toUnits_apply]
  exact congrArg (fun a ↦ -(I • localLog ℂ A a)) key

end LatticeGauge
