/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# Second derivatives bounded through a Lipschitz bound on the first derivative

* `norm_fderiv_fderiv_apply_le_of_eventually`: if near `x` the first derivative of `g` in a fixed
  direction `δ` moves by at most `C · p (z - x) · Q` (`p` a seminorm), and the first derivative is
  differentiable at `x`, then `‖g″(x)(u, δ)‖ ≤ C · p u · Q`. The seminorm may see only part of the
  variable: a first derivative that moves only with a restriction of `z` gives a second derivative
  bounded by the same restriction of `u`.
* `analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp`: the same for a composite `g ∘ T` with a
  continuous linear map, `g` complex differentiable on the region where the bound is known, with
  analyticity at `0` (finite dimension, Osgood).
-/

@[expose] public section

open Filter Topology

/-- **A bound on the second derivative from a Lipschitz-type bound on the first.** Let
`fderiv 𝕜 g` be differentiable at `x`, and near `x` let the first derivative move, in the direction
`δ`, by at most `C · p (z - x) · Q` for a seminorm `p` (`C, Q ≥ 0`). Then the second derivative at
`x` satisfies `‖g″(x)(u, δ)‖ ≤ C · p u · Q` for every `u`. Proof: along the line `t ↦ x + t u`, the
map `t ↦ g′(x + t u) δ` has derivative `g″(x)(u, δ)` at `0` and is Lipschitz at `0` with constant
`C · p u · Q` (`HasDerivAt.le_of_lip'`). -/
theorem norm_fderiv_fderiv_apply_le_of_eventually {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {x : E} (hg : DifferentiableAt 𝕜 (fderiv 𝕜 g) x) (p : Seminorm 𝕜 E) {C Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) {δ : E}
    (h : ∀ᶠ z in 𝓝 x, ‖(fderiv 𝕜 g z - fderiv 𝕜 g x) δ‖ ≤ C * p (z - x) * Q) (u : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 g) x u δ‖ ≤ C * p u * Q := by
  have hd : HasDerivAt (fun t : 𝕜 ↦ fderiv 𝕜 g (x + t • u) δ)
      (fderiv 𝕜 (fderiv 𝕜 g) x u δ) 0 := by
    have h1 : HasDerivAt (fun t : 𝕜 ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const u).const_add x
    have h2 : HasFDerivAt (fderiv 𝕜 g) (fderiv 𝕜 (fderiv 𝕜 g) x) (x + (0 : 𝕜) • u) := by
      simpa using hg.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : 𝕜) h1
    exact (ContinuousLinearMap.apply 𝕜 F δ).hasFDerivAt.comp_hasDerivAt (0 : 𝕜) h3
  have ht : Tendsto (fun t : 𝕜 ↦ x + t • u) (𝓝 0) (𝓝 x) := by
    have h0 : Tendsto (fun t : 𝕜 ↦ x + t • u) (𝓝 0) (𝓝 (x + (0 : 𝕜) • u)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : 𝕜)
    rwa [zero_smul, add_zero] at h0
  have hlip : ∀ᶠ t in 𝓝 (0 : 𝕜), ‖fderiv 𝕜 g (x + t • u) δ - fderiv 𝕜 g (x + (0 : 𝕜) • u) δ‖ ≤
      C * p u * Q * ‖t - 0‖ := by
    filter_upwards [ht.eventually h] with t ht'
    rw [zero_smul, add_zero, sub_zero, ← _root_.sub_apply]
    calc _ ≤ C * p (x + t • u - x) * Q := ht'
      _ = C * p u * Q * ‖t‖ := by
        rw [add_sub_cancel_left, map_smul_eq_mul]
        ring
  exact hd.le_of_lip' (by have := apply_nonneg p u; positivity) hlip

/-- **Analyticity and the second derivative of a composite with a linear map, from a bound on
the first derivative.** Let `E` be finite dimensional, `T : E →L[ℂ] E'`, `P`, `P'` continuous
linear maps with `‖P' (T z)‖ ≤ ‖P z‖`, and let `g` be complex differentiable wherever
`‖P' z'‖ < e`, with `‖(g′(z') - g′(0)) (T δ)‖ ≤ C · ‖P' z'‖ · Q` there. Then `g ∘ T` is analytic at
`0` and `‖(g ∘ T)″(0)(u, δ)‖ ≤ C · ‖P u‖ · Q` for every `u`. Proof: `g ∘ T` is complex
differentiable on the open set `{‖P z‖ < e}` (Osgood:
`DifferentiableOn.analyticAt_of_finiteDimensional`), its first derivative is `g′(T z) ∘ T`, and
`norm_fderiv_fderiv_apply_le_of_eventually` applies with the seminorm `‖P ·‖`. -/
theorem analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {g : E' → F} (T : E →L[ℂ] E') (P : E →L[ℂ] E) (P' : E' →L[ℂ] E')
    {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C) (hPT : ∀ z, ‖P' (T z)‖ ≤ ‖P z‖)
    (hd : ∀ z', ‖P' z'‖ < e → DifferentiableAt ℂ g z') {δ : E} {Q : ℝ} (hQ : 0 ≤ Q)
    (hb : ∀ z', ‖P' z'‖ < e → ‖(fderiv ℂ g z' - fderiv ℂ g 0) (T δ)‖ ≤ C * ‖P' z'‖ * Q) :
    AnalyticAt ℂ (g ∘ T) 0 ∧ ∀ u, ‖fderiv ℂ (fderiv ℂ (g ∘ T)) 0 u δ‖ ≤ C * ‖P u‖ * Q := by
  have hS : IsOpen {z : E | ‖P z‖ < e} := isOpen_lt (continuous_norm.comp P.continuous)
    continuous_const
  have h0S : (0 : E) ∈ {z : E | ‖P z‖ < e} := by simpa using he
  have hSn : {z : E | ‖P z‖ < e} ∈ 𝓝 (0 : E) := hS.mem_nhds h0S
  have hdz : ∀ z : E, ‖P z‖ < e → HasFDerivAt (g ∘ T) ((fderiv ℂ g (T z)).comp T) z :=
    fun z hz ↦ (hd (T z) ((hPT z).trans_lt hz)).hasFDerivAt.comp z T.hasFDerivAt
  have han : AnalyticAt ℂ (g ∘ T) 0 :=
    DifferentiableOn.analyticAt_of_finiteDimensional
      (fun z hz ↦ (hdz z hz).differentiableAt.differentiableWithinAt) hSn
  refine ⟨han, fun u ↦ ?_⟩
  have hb' : ∀ᶠ z in 𝓝 (0 : E), ‖(fderiv ℂ (g ∘ T) z - fderiv ℂ (g ∘ T) 0) δ‖ ≤
      C * ((normSeminorm ℂ E).comp P.toLinearMap) (z - 0) * Q := by
    filter_upwards [hSn] with z hz
    have e1 := (hdz z hz).fderiv
    have e0 := (hdz 0 h0S).fderiv
    rw [e1, e0, map_zero, sub_zero, Seminorm.comp_apply, coe_normSeminorm,
      ContinuousLinearMap.coe_coe]
    have k := hb (T z) ((hPT z).trans_lt hz)
    have k' : (fderiv ℂ g (T z)).comp T δ - (fderiv ℂ g 0).comp T δ =
        (fderiv ℂ g (T z) - fderiv ℂ g 0) (T δ) := by
      simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply]
    rw [_root_.sub_apply, k']
    calc _ ≤ C * ‖P' (T z)‖ * Q := k
      _ ≤ C * ‖P z‖ * Q := by gcongr; exact hPT z
  have h := norm_fderiv_fderiv_apply_le_of_eventually han.fderiv.differentiableAt
    ((normSeminorm ℂ E).comp P.toLinearMap) hC hQ hb' u
  simpa only [Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe] using h

/-! ### Axiom guards -/

/-- info:
'norm_fderiv_fderiv_apply_le_of_eventually' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_fderiv_apply_le_of_eventually

/-- info:
'analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp
