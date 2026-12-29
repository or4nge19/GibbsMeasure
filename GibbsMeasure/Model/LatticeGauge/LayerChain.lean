/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LayerTransfer
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.AveragedFeatureChain

/-!
# The layered lattice as a chain of gauge-averaged time-step kernels

On the layered lattice `Fin (n + 2) × S` (`LatticeGauge.layerGlue`, time direction `0`), a gauge
field is a family of spatial fields `u t` of the layers and time-like fields `v t` from the layer
`t` to `t + 1`. For an integrand of the form

  `F(layerGlue (u, v)) = ∏_t m_t(u_t) W_t(u_t, v_t, u_{t+1})`

with bounded measurable `m_t`, `W_t`, the product Haar integral is
`∫ ∏_t m_t(u_t) ∫ W_t(u_t, v, u_{t+1}) dν^S(v) du` (`LatticeGauge.integral_eq_integral_prod_layer`):
the time-like fields of distinct steps are independent. When the time-step weight depends on the
upper field only through its gauge transform by the time-like field,
`W_t(u, v, u') = K_t(u, v · u')` (`gaugeTransform`, the transport of the upper array to the lower
layer, YM4/LP L758–764 and L775–777), this is the chain integral of gauge-averaged kernels
(`MeasureTheory.averagedChainIntegral`, `LatticeGauge.integral_eq_averagedChainIntegral`).

This generalises the kernel form of [Y] (6.4) (`LatticeGauge.integral_prod_plaquette_eq_integral_
layer`, plaquette weights) to the time-step weights of YM4/LP (eq:lp-transfer-perturbation)
L767–779, which are not products over plaquettes.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LatticeGauge

variable {S : Type*} [AddCommGroup S] [Fintype S] {k n : ℕ} {G : Type*} [Group G]
  [MeasurableSpace G]

omit [AddCommGroup S] [Group G] in
/-- **The layered integral of a product of layer and time-step weights** is the iterated integral
in which every time-like field is integrated against its own time step. -/
theorem integral_eq_integral_prod_layer (ν : Measure G) [IsProbabilityMeasure ν]
    {F : (LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) → G) → ℝ} (hFm : Measurable F)
    (m : Fin (n + 2) → (LatticeLink S (Fin k) → G) → ℝ)
    (W : Fin (n + 2) → (LatticeLink S (Fin k) → G) → (S → G) → (LatticeLink S (Fin k) → G) → ℝ)
    (hm : ∀ t, Measurable (m t))
    (hW : ∀ t, Measurable fun q : (LatticeLink S (Fin k) → G) × (S → G) ×
      (LatticeLink S (Fin k) → G) ↦ W t q.1 q.2.1 q.2.2)
    {Cm CW : ℝ} (hmb : ∀ t u, |m t u| ≤ Cm) (hWb : ∀ t u v u', |W t u v u'| ≤ CW)
    (hF : ∀ p, F (layerGlue p) = ∏ t, m t (p.1 t) * W t (p.1 t) (p.2 t) (p.1 (t + 1))) :
    ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
      ∫ u, ∏ t, m t (u t) * ∫ v, W t (u t) v (u (t + 1)) ∂(Measure.pi fun _ : S ↦ ν)
        ∂(Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) := by
  set μu := Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν
  set μv := Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : S ↦ ν
  have hmp := measurePreserving_layerGlue (S := S) (k := k) (n := n) ν
  -- the integrand on the layered fields
  have hP : Measurable fun p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G) ↦
      ∏ t, m t (p.1 t) * W t (p.1 t) (p.2 t) (p.1 (t + 1)) := by
    refine Finset.measurable_prod _ fun t _ ↦ ((hm t).comp ((measurable_pi_apply t).comp
      measurable_fst)).mul ?_
    have hg : Measurable fun p : (Fin (n + 2) → LatticeLink S (Fin k) → G) ×
        (Fin (n + 2) → S → G) ↦ (p.1 t, p.2 t, p.1 (t + 1)) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        (((measurable_pi_apply t).comp measurable_snd).prodMk
          ((measurable_pi_apply (t + 1)).comp measurable_fst))
    exact (hW t).comp hg
  have hbd : ∀ p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G),
      ‖∏ t, m t (p.1 t) * W t (p.1 t) (p.2 t) (p.1 (t + 1))‖ ≤ ∏ _t : Fin (n + 2), |Cm| * |CW| :=
    fun p ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul ((hmb _ _).trans (le_abs_self _)) ((hWb _ _ _ _).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
  have hint : Integrable (fun p ↦ ∏ t, m t (p.1 t) * W t (p.1 t) (p.2 t) (p.1 (t + 1)))
      (μu.prod μv) :=
    Integrable.of_bound hP.aestronglyMeasurable _ (ae_of_all _ hbd)
  rw [← hmp.map_eq, integral_map measurable_layerGlue.aemeasurable hFm.aestronglyMeasurable,
    integral_congr_ae (ae_of_all _ hF), integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  beta_reduce
  rw [integral_fintype_prod_eq_prod (f := fun t w ↦ m t (u t) * W t (u t) w (u (t + 1)))]
  exact Finset.prod_congr rfl fun t _ ↦ integral_const_mul _ _

/-- **The layered integral as a chain of gauge-averaged kernels**: if the time-step weight sees
the upper spatial field only through its transport to the lower layer by the time-like field,
`W_t(u, v, u') = K_t(u, v · u')`, and the layer weights are all `M`, the layered integral is the
chain integral `Z(K) = ∫ ∏_t M(u_t) ∫ K_t(u_t, g · u_{t+1}) dν^S(g) du`. -/
theorem integral_eq_averagedChainIntegral (es : Fin k → S) (ν : Measure G)
    [IsProbabilityMeasure ν] [MeasurableMul₂ G] [MeasurableInv G]
    {F : (LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) → G) → ℝ} (hFm : Measurable F)
    (M : (LatticeLink S (Fin k) → G) → ℝ)
    (K : Fin (n + 2) → (LatticeLink S (Fin k) → G) → (LatticeLink S (Fin k) → G) → ℝ)
    (hM : Measurable M) (hK : ∀ t, Measurable (Function.uncurry (K t))) {CM CK : ℝ}
    (hMb : ∀ u, |M u| ≤ CM) (hKb : ∀ t u u', |K t u u'| ≤ CK)
    (hF : ∀ p, F (layerGlue p) = ∏ t, M (p.1 t) *
      K t (p.1 t) (gaugeTransform LatticeLink.site (LatticeLink.target es) (p.2 t) (p.1 (t + 1)))) :
    ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
      averagedChainIntegral (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)
        (Measure.pi fun _ : S ↦ ν) (gaugeTransform LatticeLink.site (LatticeLink.target es))
        M K := by
  have hact : Measurable fun q : (S → G) × (LatticeLink S (Fin k) → G) ↦
      gaugeTransform LatticeLink.site (LatticeLink.target es) q.1 q.2 := by
    refine Measurable.of_eval (X := fun _ : LatticeLink S (Fin k) ↦ G) fun l ↦ ?_
    simp only [gaugeTransform_apply]
    fun_prop
  rw [integral_eq_integral_prod_layer ν hFm (fun _ ↦ M)
    (fun t u v u' ↦ K t u (gaugeTransform LatticeLink.site (LatticeLink.target es) v u'))
    (fun _ ↦ hM) (fun t ↦ (hK t).comp (measurable_fst.prodMk (hact.comp
      (measurable_snd.fst.prodMk measurable_snd.snd)))) (fun _ ↦ hMb)
    (fun t u _ _ ↦ hKb t u _) hF, averagedChainIntegral]
  refine integral_congr_ae (ae_of_all _ fun u ↦ Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [finRotate_apply]

end LatticeGauge
