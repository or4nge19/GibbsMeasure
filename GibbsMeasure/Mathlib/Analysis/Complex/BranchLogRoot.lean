/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Continuous logarithms: uniqueness, normalization and holomorphy

Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` gives, on an open simply connected set `U`
of a locally path connected space, a continuous logarithm `g` of a continuous nonvanishing `f`:
`exp ∘ g = f` on `U`. This file adds what turns it into *the* logarithm of a holomorphic function
normalized at a point.

## Main results

* `StarConvex.isSimplyConnected`, `Convex.isSimplyConnected`: a nonempty (star) convex set in a
  real topological vector space is simply connected.
* `Complex.eqOn_of_exp_comp_eqOn`: **uniqueness**: two continuous logarithms of the same function
  on a preconnected set that agree at one point agree on the set.
* `Complex.exists_continuousOn_eqOn_exp_comp_of_exp_eq`: **normalized existence**: the
  logarithm can be chosen with any prescribed value `w₀` at `x₀`, `exp w₀ = f x₀`.
* `Complex.eventually_eq_add_log_div_of_exp_comp`: a logarithm `g` continuous at `x` is
  `g x + log (f z / f x)` near `x`; hence `Complex.analyticAt_of_exp_comp` and
  `Complex.differentiableAt_of_exp_comp`: **a continuous logarithm of an analytic
  (differentiable) function is analytic (differentiable)**, on any complex normed space;
  `Complex.analyticOnNhd_of_exp_comp_eqOn`, `Complex.differentiableOn_of_exp_comp_eqOn` on open
  sets.
* `Complex.exists_analyticOnNhd_eqOn_exp_comp_of_isSimplyConnected` and its convex form
  `Complex.exists_analyticOnNhd_eqOn_exp_comp_of_convex`: for `f` analytic and nonvanishing on an
  open simply connected (convex) set `U` of a complex normed space with `f x₀ = 1`, there is a
  continuous logarithm `g` with `g x₀ = 0`; it is analytic on `U` and every continuous logarithm
  vanishing at `x₀` equals it on `U`; `Complex.exists_analyticOnNhd_eqOn_exp_comp_ball` on a ball
  (a polydisc in the sup norm of `ι → ℂ`).

Searched (pin d13f23b7): `IsSimplyConnected` occurs only in
`Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean`,
`Mathlib/Analysis/Complex/BranchLogRoot.lean` and `Mathlib/Analysis/Complex/RiemannMapping.lean`;
convex sets are only `ContractibleSpace` (`Convex.contractibleSpace`,
`Mathlib/Analysis/Convex/Contractible.lean`), with `SimplyConnectedSpace.ofContractible` an
instance, and no `Convex.isSimplyConnected`. No uniqueness or normalization of continuous
logarithms (`exists_continuousOn_eqOn_exp_comp` and `exists_continuousOn_pow_eq` are existence
only); uniqueness is the lift uniqueness `IsCoveringMap.eqOn_of_comp_eqOn` for
`Complex.isCoveringMap_exp`. No regularity of continuous logarithms (`DifferentiableAt.clog`,
`AnalyticAt.clog` need values in `slitPlane`). The carrier `GibbsMeasure/Mathlib` has no
`IsSimplyConnected`, `ContractibleSpace` or continuous-logarithm API.

## References

* [RR1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`),
  Prop. 6.1 (`prop:interacting-factor`): the logarithm `𝒢` of the terminal ratio on the polydisc
  is the unique continuous logarithm vanishing at zero, and it is analytic.
-/

@[expose] public section

open Set Filter Topology

section SimplyConnected

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E} {x : E}

/-- A nonempty star convex set in a real topological vector space is simply connected. -/
protected theorem StarConvex.isSimplyConnected (h : StarConvex ℝ x s) (hne : s.Nonempty) :
    IsSimplyConnected s :=
  have := h.contractibleSpace hne
  SimplyConnectedSpace.ofContractible s

/-- A nonempty convex set in a real topological vector space is simply connected. -/
protected theorem Convex.isSimplyConnected (hs : Convex ℝ s) (hne : s.Nonempty) :
    IsSimplyConnected s :=
  have := hs.contractibleSpace hne
  SimplyConnectedSpace.ofContractible s

end SimplyConnected

namespace Complex

section Topological

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- **Uniqueness of continuous logarithms**: two functions continuous on a preconnected set `U`
with the same exponential on `U` that agree at one point of `U` agree on `U`. -/
theorem eqOn_of_exp_comp_eqOn (hU : IsPreconnected U) {g₁ g₂ : X → ℂ} (h₁ : ContinuousOn g₁ U)
    (h₂ : ContinuousOn g₂ U) (he : EqOn (exp ∘ g₁) (exp ∘ g₂) U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (h₀ : g₁ x₀ = g₂ x₀) : EqOn g₁ g₂ U :=
  isCoveringMap_exp.eqOn_of_comp_eqOn hU h₁ h₂ (fun _ hx ↦ Subtype.ext (he hx)) hx₀ h₀

/-- **Normalized continuous logarithm**: if `f` is continuous and nonvanishing on an open simply
connected set `U` of a locally path connected space, `x₀ ∈ U` and `exp w₀ = f x₀`, then `f` has
a continuous logarithm on `U` taking the value `w₀` at `x₀`. -/
theorem exists_continuousOn_eqOn_exp_comp_of_exp_eq [LocallyPathConnectedSpace X]
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) {f : X → ℂ} (hfc : ContinuousOn f U)
    (hU₀ : 0 ∉ f '' U) {x₀ : X} (hx₀ : x₀ ∈ U) {w₀ : ℂ} (hw₀ : exp w₀ = f x₀) :
    ∃ g : X → ℂ, ContinuousOn g U ∧ EqOn (exp ∘ g) f U ∧ g x₀ = w₀ := by
  obtain ⟨g, hgc, hg⟩ := exists_continuousOn_eqOn_exp_comp hUc hUo hfc hU₀
  have hf₀ : f x₀ ≠ 0 := fun h ↦ hU₀ ⟨x₀, hx₀, h⟩
  refine ⟨fun x ↦ g x + (w₀ - g x₀), hgc.add continuousOn_const, fun x hx ↦ ?_, by ring⟩
  have h1 : exp (g x) = f x := hg hx
  have h2 : exp (g x₀) = f x₀ := hg hx₀
  simp only [Function.comp_apply, exp_add, exp_sub, h1, h2, hw₀, div_self hf₀, mul_one]

/-- Near a point `x` at which it is continuous, a logarithm `g` of `f` is
`g x + log (f z / f x)`. -/
theorem eventually_eq_add_log_div_of_exp_comp {f g : X → ℂ} {x : X} (hg : ContinuousAt g x)
    (hfg : ∀ᶠ z in 𝓝 x, exp (g z) = f z) : ∀ᶠ z in 𝓝 x, g z = g x + log (f z / f x) := by
  have hball : ∀ᶠ z in 𝓝 x, g z ∈ Metric.ball (g x) Real.pi :=
    hg.preimage_mem_nhds (Metric.ball_mem_nhds _ Real.pi_pos)
  filter_upwards [hfg, hball] with z hz hzb
  have hx : exp (g x) = f x := hfg.self_of_nhds
  rw [Metric.mem_ball, dist_eq] at hzb
  have him := abs_lt.1 ((abs_im_le_norm (g z - g x)).trans_lt hzb)
  rw [← hz, ← hx, ← exp_sub, log_exp him.1 him.2.le]
  ring

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {x : E} {U : Set E}

/-- **A continuous logarithm of an analytic function is analytic**: if `exp ∘ g = f` near `x`,
`f` is analytic at `x` and `g` is continuous at `x`, then `g` is analytic at `x`. -/
theorem analyticAt_of_exp_comp (hf : AnalyticAt ℂ f x) (hg : ContinuousAt g x)
    (hfg : ∀ᶠ z in 𝓝 x, exp (g z) = f z) : AnalyticAt ℂ g x := by
  have hfx : f x ≠ 0 := hfg.self_of_nhds ▸ exp_ne_zero _
  have h1 : f x / f x ∈ slitPlane := by rw [div_self hfx]; exact one_mem_slitPlane
  have he : (fun z ↦ g x + log (f z / f x)) =ᶠ[𝓝 x] g :=
    (eventually_eq_add_log_div_of_exp_comp hg hfg).mono fun _ hz ↦ hz.symm
  exact (analyticAt_const.add ((hf.div analyticAt_const hfx).clog h1)).congr he

/-- **A continuous logarithm of a differentiable function is differentiable**: if
`exp ∘ g = f` near `x`, `f` is complex differentiable at `x` and `g` is continuous at `x`, then
`g` is complex differentiable at `x`. -/
theorem differentiableAt_of_exp_comp (hf : DifferentiableAt ℂ f x) (hg : ContinuousAt g x)
    (hfg : ∀ᶠ z in 𝓝 x, exp (g z) = f z) : DifferentiableAt ℂ g x := by
  have hfx : f x ≠ 0 := hfg.self_of_nhds ▸ exp_ne_zero _
  have h1 : f x / f x ∈ slitPlane := by rw [div_self hfx]; exact one_mem_slitPlane
  have hq : DifferentiableAt ℂ (fun z ↦ f z / f x) x := by
    simpa only [div_eq_mul_inv] using hf.mul_const (f x)⁻¹
  have hd : DifferentiableAt ℂ (fun z ↦ g x + log (f z / f x)) x :=
    (differentiableAt_const _).add (hq.clog h1)
  exact hd.congr_of_eventuallyEq (eventually_eq_add_log_div_of_exp_comp hg hfg)

/-- A continuous logarithm on an open set of a function analytic there is analytic there. -/
theorem analyticOnNhd_of_exp_comp_eqOn (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hg : ContinuousOn g U) (hfg : EqOn (exp ∘ g) f U) : AnalyticOnNhd ℂ g U := fun x hx ↦
  analyticAt_of_exp_comp (hf x hx) (hg.continuousAt (hU.mem_nhds hx))
    (eventually_of_mem (hU.mem_nhds hx) fun _ hz ↦ hfg hz)

/-- A continuous logarithm on an open set of a function complex differentiable there is complex
differentiable there. -/
theorem differentiableOn_of_exp_comp_eqOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hg : ContinuousOn g U) (hfg : EqOn (exp ∘ g) f U) : DifferentiableOn ℂ g U := fun _ hx ↦
  (differentiableAt_of_exp_comp (hf.differentiableAt (hU.mem_nhds hx))
    (hg.continuousAt (hU.mem_nhds hx))
    (eventually_of_mem (hU.mem_nhds hx) fun _ hz ↦ hfg hz)).differentiableWithinAt

/-- **The logarithm normalized at a point**: if `f` is analytic and nonvanishing on an open simply
connected set `U` of a complex normed space and `f x₀ = 1` at `x₀ ∈ U`, then `f` has a continuous
logarithm `g` on `U` with `g x₀ = 0`; it is analytic on `U`, and every continuous logarithm of `f`
on `U` vanishing at `x₀` equals `g` on `U`. -/
theorem exists_analyticOnNhd_eqOn_exp_comp_of_isSimplyConnected (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hf₀ : ∀ x ∈ U, f x ≠ 0) {x₀ : E}
    (hx₀ : x₀ ∈ U) (hf₁ : f x₀ = 1) :
    ∃ g : E → ℂ, ContinuousOn g U ∧ AnalyticOnNhd ℂ g U ∧ EqOn (exp ∘ g) f U ∧ g x₀ = 0 ∧
      ∀ g' : E → ℂ, ContinuousOn g' U → EqOn (exp ∘ g') f U → g' x₀ = 0 → EqOn g' g U := by
  obtain ⟨g, hgc, hg, hg₀⟩ := exists_continuousOn_eqOn_exp_comp_of_exp_eq hUc hUo
    hf.continuousOn (fun ⟨x, hx, h⟩ ↦ hf₀ x hx h) hx₀ (w₀ := 0) (by rw [exp_zero, hf₁])
  refine ⟨g, hgc, analyticOnNhd_of_exp_comp_eqOn hUo hf hgc hg, hg, hg₀,
    fun g' hg'c hg' hg'₀ ↦ ?_⟩
  exact eqOn_of_exp_comp_eqOn hUc.isPathConnected.isConnected.isPreconnected hg'c hgc
    (fun x hx ↦ (hg' hx).trans (hg hx).symm) hx₀ (hg'₀.trans hg₀.symm)

/-- **The logarithm normalized at a point, convex domains**: if `f` is analytic and nonvanishing
on an open convex set `U` of a complex normed space and `f x₀ = 1` at `x₀ ∈ U`, then `f` has a
continuous logarithm `g` on `U` with `g x₀ = 0`; it is analytic on `U`, and every continuous
logarithm of `f` on `U` vanishing at `x₀` equals `g` on `U`. -/
theorem exists_analyticOnNhd_eqOn_exp_comp_of_convex (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hf₀ : ∀ x ∈ U, f x ≠ 0) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hf₁ : f x₀ = 1) :
    ∃ g : E → ℂ, ContinuousOn g U ∧ AnalyticOnNhd ℂ g U ∧ EqOn (exp ∘ g) f U ∧ g x₀ = 0 ∧
      ∀ g' : E → ℂ, ContinuousOn g' U → EqOn (exp ∘ g') f U → g' x₀ = 0 → EqOn g' g U :=
  exists_analyticOnNhd_eqOn_exp_comp_of_isSimplyConnected (hUc.isSimplyConnected ⟨x₀, hx₀⟩) hUo
    hf hf₀ hx₀ hf₁

/-- **The logarithm normalized at the centre of a ball** (e.g. a polydisc `|t_c| < r` of
`ι → ℂ` in the sup norm): a function analytic and nonvanishing on the ball `‖x - x₀‖ < r`, equal
to `1` at `x₀`, has a unique continuous logarithm on the ball vanishing at `x₀`, and it is
analytic. -/
theorem exists_analyticOnNhd_eqOn_exp_comp_ball {x₀ : E} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball x₀ r)) (hf₀ : ∀ x ∈ Metric.ball x₀ r, f x ≠ 0)
    (hr : 0 < r) (hf₁ : f x₀ = 1) :
    ∃ g : E → ℂ, ContinuousOn g (Metric.ball x₀ r) ∧ AnalyticOnNhd ℂ g (Metric.ball x₀ r) ∧
      EqOn (exp ∘ g) f (Metric.ball x₀ r) ∧ g x₀ = 0 ∧
      ∀ g' : E → ℂ, ContinuousOn g' (Metric.ball x₀ r) → EqOn (exp ∘ g') f (Metric.ball x₀ r) →
        g' x₀ = 0 → EqOn g' g (Metric.ball x₀ r) :=
  exists_analyticOnNhd_eqOn_exp_comp_of_convex (convex_ball x₀ r) Metric.isOpen_ball hf hf₀
    (Metric.mem_ball_self hr) hf₁

end Normed

end Complex
