/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Group.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts along a measure-preserving flow, with integrable derivatives

Let `ϕ : ℝ → α → α` be a one-parameter group of maps (`ϕ (s + t) = ϕ s ∘ ϕ t`) preserving an
s-finite measure `μ`, jointly measurable in `(t, x)`. If `f` and `f'` are integrable and
`t ↦ f (ϕ t x)` has derivative `f' x` at `0` for every `x`, then `∫ f' dμ = 0`
(`MeasureTheory.integral_eq_zero_of_hasDerivAt_flow_of_integrable`). Neither finiteness of `μ`
nor a bound on `f'` nor a dominating function is assumed. By the group law `t ↦ f (ϕ t x)` has
derivative `f' (ϕ t x)` at every time, so for almost every `x` the fundamental theorem of
calculus gives `∫₀¹ f' (ϕ t x) dt = f (ϕ 1 x) - f (ϕ 0 x)`; the skew product
`(t, x) ↦ (t, ϕ t x)` preserves `dt ⊗ μ` on `(0, 1] × α`, so Fubini exchanges the integrals,
and `∫ f ∘ ϕ t dμ = ∫ f dμ` gives the claim. The product form `∫ f' g dμ = -∫ f g' dμ`
(`MeasureTheory.integral_deriv_mul_eq_neg_of_hasDerivAt_flow_of_integrable`) needs only the
integrability of `f g`, `f' g` and `f g'`.

This drops the finiteness of `μ` and the bound on `f'` of
`MeasureTheory.integral_eq_zero_of_hasDerivAt_flow`
(`GibbsMeasure/Mathlib/MeasureTheory/Group/IntegrationByParts`), at the price of the joint
measurability of the flow and the integrability of `f'`. The translation-invariant measure
`∑_z ∫ dA` on the configurations of an abelian lattice gauge field, translated by
`t ↦ [t u, 0]` (`AbelianGauge.realShift`), is such a flow; its total mass is infinite.

Searched (Mathlib `d13f23b7`, all files using both `MeasurePreserving` and `HasDerivAt`):
`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` is the case of an additive
Haar measure on a finite-dimensional real vector space translated along a line, and
`integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable` the case of `ℝ`; there is no
statement for a measure-preserving flow on a measure space.
-/

@[expose] public section

open Filter Topology Set

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **The generator of a measure-preserving flow integrates to zero**, for integrable `f` and
`f'`: if `ϕ (s + t) = ϕ s ∘ ϕ t`, every `ϕ t` preserves the s-finite measure `μ`,
`(t, x) ↦ ϕ t x` is measurable, and `t ↦ f (ϕ t x)` has derivative `f' x` at `0` for every `x`,
then `∫ f' dμ = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_flow_of_integrable [SFinite μ] {ϕ : ℝ → α → α}
    (hϕ : ∀ s t x, ϕ (s + t) x = ϕ s (ϕ t x)) (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ)
    (hϕm : Measurable fun p : ℝ × α ↦ ϕ p.1 p.2) {f f' : α → E} (hf : Integrable f μ)
    (hf'i : Integrable f' μ) (hf' : ∀ x, HasDerivAt (fun t ↦ f (ϕ t x)) (f' x) 0) :
    ∫ x, f' x ∂μ = 0 := by
  have hcomp (t : ℝ) {g : α → E} (hg : AEStronglyMeasurable g μ) :
      ∫ x, g (ϕ t x) ∂μ = ∫ x, g x ∂μ := by
    have hg' : AEStronglyMeasurable g (Measure.map (ϕ t) μ) := by rwa [(hμ t).map_eq]
    rw [← integral_map (hμ t).measurable.aemeasurable hg', (hμ t).map_eq]
  have hd (x : α) (t : ℝ) : HasDerivAt (fun s ↦ f (ϕ s x)) (f' (ϕ t x)) t := by
    have h := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hf' (ϕ t x))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [← hϕ, sub_add_cancel]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hΨ : MeasurePreserving (fun p : ℝ × α ↦ (p.1, ϕ p.1 p.2))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    have h := (MeasurePreserving.id (volume.restrict (Set.uIoc (0 : ℝ) 1))).skew_product
      (g := ϕ) hϕm (ae_of_all _ fun t ↦ (hμ t).map_eq)
    exact h
  have hint : Integrable (Function.uncurry fun t x ↦ f' (ϕ t x))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    have h := hΨ.integrable_comp_of_integrable
      (hf'i.comp_snd (volume.restrict (Set.uIoc (0 : ℝ) 1)))
    exact h
  have hc : ∀ t, ∫ x, f' (ϕ t x) ∂μ = ∫ x, f' x ∂μ := fun t ↦
    hcomp t hf'i.aestronglyMeasurable
  have hleft : ∫ t in (0 : ℝ)..1, ∫ x, f' (ϕ t x) ∂μ = ∫ x, f' x ∂μ := by
    simp only [hc, intervalIntegral.integral_const, sub_zero, one_smul]
  have hright : ∫ x, (∫ t in (0 : ℝ)..1, f' (ϕ t x)) ∂μ =
      ∫ x, (f (ϕ 1 x) - f (ϕ 0 x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hint.prod_left_ae] with x hx
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ f (ϕ s x))
      (f' := fun t ↦ f' (ϕ t x)) (fun t _ ↦ hd x t) (intervalIntegrable_iff.2 hx)
  have h1 : Integrable (fun x ↦ f (ϕ 1 x)) μ := (hμ 1).integrable_comp_of_integrable hf
  have h0 : Integrable (fun x ↦ f (ϕ 0 x)) μ := (hμ 0).integrable_comp_of_integrable hf
  rw [← hleft, intervalIntegral_integral_swap hint, hright, integral_sub h1 h0,
    hcomp 1 hf.aestronglyMeasurable, hcomp 0 hf.aestronglyMeasurable, sub_self]

/-- **Antisymmetry of the generator of a measure-preserving flow**, for integrable products: if
`ϕ 0 = id`, the flow is as in `integral_eq_zero_of_hasDerivAt_flow_of_integrable`, and `f g`,
`f' g`, `f g'` are integrable, then `∫ f' g dμ = -∫ f g' dμ`. -/
theorem integral_deriv_mul_eq_neg_of_hasDerivAt_flow_of_integrable [SFinite μ] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {ϕ : ℝ → α → α}
    (hϕ : ∀ s t x, ϕ (s + t) x = ϕ s (ϕ t x)) (hϕ₀ : ∀ x, ϕ 0 x = x)
    (hμ : ∀ t, MeasurePreserving (ϕ t) μ μ) (hϕm : Measurable fun p : ℝ × α ↦ ϕ p.1 p.2)
    {f f' g g' : α → 𝔸} (hf' : ∀ x, HasDerivAt (fun t ↦ f (ϕ t x)) (f' x) 0)
    (hg' : ∀ x, HasDerivAt (fun t ↦ g (ϕ t x)) (g' x) 0)
    (hfg : Integrable (fun x ↦ f x * g x) μ) (hf'g : Integrable (fun x ↦ f' x * g x) μ)
    (hfg' : Integrable (fun x ↦ f x * g' x) μ) :
    ∫ x, f' x * g x ∂μ = -∫ x, f x * g' x ∂μ := by
  have h := integral_eq_zero_of_hasDerivAt_flow_of_integrable hϕ hμ hϕm
    (f := fun x ↦ f x * g x) (f' := fun x ↦ f' x * g x + f x * g' x) hfg (hf'g.add hfg')
    (fun x ↦ by simpa only [hϕ₀] using (hf' x).fun_mul (hg' x))
  rw [integral_add hf'g hfg'] at h
  exact eq_neg_of_add_eq_zero_left h

end MeasureTheory
