/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Basic

/-!
# The identity theorem along a complex line through real points

A map complex differentiable on a convex open subset `U` of a complex normed space, which
vanishes at the points `x + t • y ∈ U` with `t` real, vanishes at every point `x + z • y ∈ U`
(`DifferentiableOn.eq_zero_of_forall_real_line`), provided `x ∈ U`: on the line `z ↦ x + z • y`
it is a holomorphic function of one variable on a convex (hence preconnected) open set, and it
vanishes on the real points near `0`, which accumulate at `0`
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`).
`DifferentiableOn.eqOn_of_forall_real_line` is the form for two maps.

Searched (pin `d13f23b7`, carrier `GibbsMeasure/Mathlib`): Mathlib's identity theorems need
agreement on a neighbourhood or are one-variable; the carrier's `RealSlice` is stated for analytic
maps on `Fin m → ℂ` from the real points of `ℝ^m`, `RealBoxIdentityDifferentiable` on products of
planar sets; neither gives the line form on a convex domain of a general space.
-/

@[expose] public section

open Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- **The identity theorem along a line through real points**: a map complex differentiable on a
convex open set `U ∋ x`, vanishing at the points `x + t • y ∈ U` for real `t`, vanishes at every
point `x + z • y ∈ U`. -/
theorem DifferentiableOn.eq_zero_of_forall_real_line {f : E → F} {U : Set E}
    (hf : DifferentiableOn ℂ f U) (hUo : IsOpen U) (hUc : Convex ℝ U) {x y : E} (hx : x ∈ U)
    (hr : ∀ t : ℝ, x + (t : ℂ) • y ∈ U → f (x + (t : ℂ) • y) = 0) {z : ℂ}
    (hz : x + z • y ∈ U) : f (x + z • y) = 0 := by
  have hline : Differentiable ℂ fun w : ℂ ↦ x + w • y :=
    (differentiable_const x).add (differentiable_id.smul_const y)
  have hSo : IsOpen ((fun w : ℂ ↦ x + w • y) ⁻¹' U) := hUo.preimage hline.continuous
  have hSc : Convex ℝ ((fun w : ℂ ↦ x + w • y) ⁻¹' U) :=
    (hUc.translate_preimage_right x).linear_preimage
      ((LinearMap.toSpanSingleton ℂ E y).restrictScalars ℝ)
  have hg : DifferentiableOn ℂ (fun w : ℂ ↦ f (x + w • y)) ((fun w : ℂ ↦ x + w • y) ⁻¹' U) :=
    hf.comp hline.differentiableOn fun _ hw ↦ hw
  have h0 : (0 : ℂ) ∈ (fun w : ℂ ↦ x + w • y) ⁻¹' U := by simpa using hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f (x + w • y) = 0 := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun t ht h ↦ ht (Complex.ofReal_eq_zero.1 h)
    refine ht.frequently (Filter.Eventually.frequently ?_)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ (fun w : ℂ ↦ x + w • y) ⁻¹' U :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (by simpa using hSo.mem_nhds h0)
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ hr t ht
  exact (hg.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hSc.isPreconnected h0 hfreq hz

/-- **The identity theorem along a line through real points, for two maps.** -/
theorem DifferentiableOn.eqOn_of_forall_real_line {f g : E → F} {U : Set E}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (hUo : IsOpen U)
    (hUc : Convex ℝ U) {x y : E} (hx : x ∈ U)
    (hr : ∀ t : ℝ, x + (t : ℂ) • y ∈ U → f (x + (t : ℂ) • y) = g (x + (t : ℂ) • y)) {z : ℂ}
    (hz : x + z • y ∈ U) : f (x + z • y) = g (x + z • y) :=
  sub_eq_zero.1 ((hf.sub hg).eq_zero_of_forall_real_line hUo hUc hx
    (fun t ht ↦ sub_eq_zero.2 (hr t ht)) hz)
