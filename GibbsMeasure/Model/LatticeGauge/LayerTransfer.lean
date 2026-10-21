/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FaceTransfer
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace
public import GibbsMeasure.Model.LatticeGauge.Basic

/-!
# The layer decomposition of a lattice gauge field and the transfer representation

The **layered lattice** `ℤ/(n+2) × S` has the time direction `0`, with unit vector `(1, 0)`, and
the spatial directions `j.succ`, with unit vectors `(0, e_j)` of a lattice `S` (the spatial
cross-section; `ℤ/(n+2)` is `Fin (n + 2)`). A link is either a spatial link `b` of the layer `t` or
the time-like link over the site `x` of `t`; a gauge field is therefore a pair of families
`u t : links of S → G` and `v t : S → G` (`LatticeGauge.layerGlue`), and the product Haar measure on
the links is the product of the product Haar measures of the layers and of the time-like links
(`measurePreserving_layerGlue`). A plaquette is either a spatial plaquette `q` of a layer `t`, with
the holonomy of `u t` (`plaquetteHolonomy_layerGlue_spatial`), or the time-like plaquette over a
spatial link `b` between the layers `t` and `t + 1`, with the holonomy
`v_t(b₋) u_{t+1}(b) v_t(b₊)⁻¹ u_t(b)⁻¹` (`plaquetteHolonomy_layerGlue_time`).

Hence, for plaquette weights `f p : G → ℂ`, measurable and bounded:

* `integral_prod_plaquette_eq_integral_layer` ([Y] (6.4), the kernel form): the partition
  function `∫ ∏ₚ f p (U_p) dU` is `∫ ∏_t m_t(u_t) k_t(u_t, u_{t+1}) du`, with the layer weights
  `m_t(u) = ∏_q f (t, q) (u_q)` (`layerWeight`) and the transfer kernels
  `k_t(u, u') = ∫ ∏_b f (t, b) (v(b₋) u'(b) v(b₊)⁻¹ u(b)⁻¹) dv` (`layerKernel`, [Y] (6.3));
* `integral_prod_plaquette_eq_tsum_inner` (**[Y] (6.4)**): for operators `K_t` with the kernels
  `k_t` and the multiplication operators `M_t` by `m_t`, `Z = Tr (M₀ K₀ M₁ K₁ ⋯ M_{n+1} K_{n+1})`,
  by the cyclic trace formula `MeasureTheory.tsum_inner_list_prod_mul_apply_eq_integral`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, (6.3), (6.4).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace LatticeGauge

variable {S : Type*} [AddCommGroup S] {k n : ℕ}

/-- The unit vectors of the layered lattice `Fin (n + 2) × S`: time `0 ↦ (1, 0)`, space
`j.succ ↦ (0, e_j)`. -/
def layerUnit (es : Fin k → S) : Fin (k + 1) → Fin (n + 2) × S :=
  Fin.cases (1, 0) fun j ↦ (0, es j)

@[simp] theorem layerUnit_zero (es : Fin k → S) : layerUnit (n := n) es 0 = (1, 0) := rfl

@[simp] theorem layerUnit_succ (es : Fin k → S) (j : Fin k) :
    layerUnit (n := n) es j.succ = (0, es j) := rfl

/-- The spatial plaquette `q` of the layer `t`. -/
def spatialPlaquette (t : Fin (n + 2)) (q : LatticePlaquette S (Fin k)) :
    LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) :=
  ⟨(t, q.site), q.dir1.succ, q.dir2.succ, Fin.succ_lt_succ_iff.2 q.dir1_lt_dir2⟩

/-- The time-like plaquette over the spatial link `b` between the layers `t` and `t + 1`. -/
def timePlaquette (t : Fin (n + 2)) (b : LatticeLink S (Fin k)) :
    LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) :=
  ⟨(t, b.site), 0, b.dir.succ, Fin.succ_pos _⟩

/-- **The layer decomposition of the plaquettes.** -/
def layerPlaquetteEquiv :
    Fin (n + 2) × (LatticePlaquette S (Fin k) ⊕ LatticeLink S (Fin k)) ≃
      LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) where
  toFun q := Sum.elim (spatialPlaquette q.1) (timePlaquette q.1) q.2
  invFun p := if h : p.dir1 = 0 then
      (p.site.1, .inr ⟨p.site.2, p.dir2.pred (h ▸ p.dir1_lt_dir2).ne'⟩)
    else (p.site.1, .inl ⟨p.site.2, p.dir1.pred h,
      p.dir2.pred (fun h' ↦ absurd (h' ▸ p.dir1_lt_dir2) (Fin.not_lt_zero _)),
      Fin.pred_lt_pred_iff.2 p.dir1_lt_dir2⟩)
  left_inv := by
    rintro ⟨t, q | b⟩
    · have : (q.dir1.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero _
      simp only [Sum.elim_inl, spatialPlaquette, this, ↓reduceDIte, Fin.pred_succ]
    · simp [timePlaquette]
  right_inv := by
    rintro ⟨⟨t, x⟩, i, j, hij⟩
    by_cases h : i = 0
    · subst h
      simp [timePlaquette]
    · simp [h, spatialPlaquette]

/-- The layer decomposition of the links. -/
def layerLinkEquiv :
    (Fin (n + 2) × LatticeLink S (Fin k)) ⊕ (Fin (n + 2) × S) ≃
      LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) where
  toFun := Sum.elim (fun q ↦ ⟨(q.1, q.2.site), q.2.dir.succ⟩) fun q ↦ ⟨q, 0⟩
  invFun l := if h : l.dir = 0 then .inr l.site else .inl (l.site.1, ⟨l.site.2, l.dir.pred h⟩)
  left_inv := by
    rintro (⟨t, b⟩ | ⟨t, x⟩)
    · simp [Fin.succ_ne_zero]
    · simp
  right_inv := by
    rintro ⟨⟨t, x⟩, i⟩
    by_cases h : i = 0
    · subst h; simp
    · simp [h]

variable {G : Type*} [Group G]

/-- **A gauge field of the layered lattice glued from its layers**: the spatial fields `u t` of the
layers and the time-like fields `v t` from the layer `t` to `t + 1`. -/
def layerGlue (p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G)) :
    LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) → G :=
  fun l ↦ if h : l.dir = 0 then p.2 l.site.1 l.site.2 else p.1 l.site.1 ⟨l.site.2, l.dir.pred h⟩

omit [AddCommGroup S] [Group G] in
theorem layerGlue_layerLinkEquiv
    (p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G))
    (q : (Fin (n + 2) × LatticeLink S (Fin k)) ⊕ (Fin (n + 2) × S)) :
    layerGlue p (layerLinkEquiv q) = Sum.elim (fun q ↦ p.1 q.1 q.2) (fun q ↦ p.2 q.1 q.2) q := by
  rcases q with ⟨t, b⟩ | ⟨t, x⟩
  · simp [layerGlue, layerLinkEquiv, Fin.succ_ne_zero]
  · simp [layerGlue, layerLinkEquiv]

/-- **The holonomy of a spatial plaquette** is that of the spatial field of its layer. -/
theorem plaquetteHolonomy_layerGlue_spatial (es : Fin k → S)
    (p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G)) (t : Fin (n + 2))
    (q : LatticePlaquette S (Fin k)) :
    plaquetteHolonomy (layerUnit es) (layerGlue p) (spatialPlaquette t q) =
      plaquetteHolonomy es (p.1 t) q := by
  simp [plaquetteHolonomy, squareHolonomy, spatialPlaquette, layerGlue, Fin.succ_ne_zero]

/-- **The holonomy of a time-like plaquette** over the spatial link `b` between the layers `t` and
`t + 1`: `v_t(b₋) u_{t+1}(b) v_t(b₊)⁻¹ u_t(b)⁻¹`. -/
theorem plaquetteHolonomy_layerGlue_time (es : Fin k → S)
    (p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G)) (t : Fin (n + 2))
    (b : LatticeLink S (Fin k)) :
    plaquetteHolonomy (layerUnit es) (layerGlue p) (timePlaquette t b) =
      p.2 t b.site * p.1 (t + 1) b * (p.2 t (b.site + es b.dir))⁻¹ * (p.1 t b)⁻¹ := by
  simp [plaquetteHolonomy, squareHolonomy, timePlaquette, layerGlue, Fin.succ_ne_zero]

variable [MeasurableSpace G]

omit [AddCommGroup S] [Group G] in
theorem measurable_layerGlue :
    Measurable (layerGlue (G := G) (S := S) (k := k) (n := n)) := by
  refine measurable_pi_iff.2 fun l ↦ ?_
  unfold layerGlue
  split_ifs
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)

variable [Fintype S]

omit [AddCommGroup S] [Group G] in
/-- **The product Haar measure in layers**: gluing the layers carries the product of the product
measures of the spatial and of the time-like fields to the product measure on the links. -/
theorem measurePreserving_layerGlue (ν : Measure G) [SigmaFinite ν] :
    MeasurePreserving (layerGlue (G := G) (S := S) (k := k) (n := n))
      ((Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν).prod
        (Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : S ↦ ν))
      (Measure.pi fun _ : LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) ↦ ν) := by
  refine ⟨measurable_layerGlue, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_layerGlue (MeasurableSet.univ_pi hs)]
  have hpre : layerGlue ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun t ↦ Set.univ.pi fun b ↦ s (layerLinkEquiv (.inl (t, b)))) ×ˢ
        (Set.univ.pi fun t ↦ Set.univ.pi fun x ↦ s (layerLinkEquiv (.inr (t, x)))) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun t b ↦ ?_, fun t x ↦ ?_⟩
      · have := h (layerLinkEquiv (.inl (t, b)))
        rwa [layerGlue_layerLinkEquiv] at this
      · have := h (layerLinkEquiv (.inr (t, x)))
        rwa [layerGlue_layerLinkEquiv] at this
    · rintro ⟨h1, h2⟩ l
      obtain ⟨q, rfl⟩ := layerLinkEquiv.surjective l
      rw [layerGlue_layerLinkEquiv]
      rcases q with ⟨t, b⟩ | ⟨t, x⟩
      · exact h1 t b
      · exact h2 t x
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_equiv layerLinkEquiv (fun q ↦ ν (s (layerLinkEquiv q)))
    (fun l ↦ ν (s l)) fun _ ↦ rfl, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type]

/-! ### The partition function in layers -/

variable [MeasurableMul₂ G] [MeasurableInv G] (es : Fin k → S)

/-- **The weight of the spatial plaquettes of the layer `t`**: `m_t(u) = ∏_q f (t, q) (u_q)`. -/
def layerWeight (f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ) (t : Fin (n + 2))
    (u : LatticeLink S (Fin k) → G) : ℂ :=
  ∏ q : LatticePlaquette S (Fin k), f (spatialPlaquette t q) (plaquetteHolonomy es u q)

/-- The weight of the time-like plaquettes between the layers `t` and `t + 1`, with the spatial
fields `u`, `u'` and the time-like field `v`. -/
def layerTimeWeight (f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ)
    (t : Fin (n + 2)) (u : LatticeLink S (Fin k) → G) (v : S → G)
    (u' : LatticeLink S (Fin k) → G) : ℂ :=
  ∏ b : LatticeLink S (Fin k),
    f (timePlaquette t b) (v b.site * u' b * (v (b.site + es b.dir))⁻¹ * (u b)⁻¹)

/-- **The transfer kernel** between the layers `t` and `t + 1` ([Y] (6.3)): the weight of the
time-like plaquettes integrated over the time-like links. -/
def layerKernel (ν : Measure G) (f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ)
    (t : Fin (n + 2)) (q : (LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) : ℂ :=
  ∫ v, layerTimeWeight es f t q.1 v q.2 ∂Measure.pi fun _ : S ↦ ν

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The plaquette product in layers.** -/
theorem prod_plaquette_layerGlue (f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ)
    (p : (Fin (n + 2) → LatticeLink S (Fin k) → G) × (Fin (n + 2) → S → G)) :
    ∏ P, f P (plaquetteHolonomy (layerUnit es) (layerGlue p) P) =
      ∏ t, layerWeight es f t (p.1 t) * layerTimeWeight es f t (p.1 t) (p.2 t) (p.1 (t + 1)) := by
  rw [← Fintype.prod_equiv layerPlaquetteEquiv
    (fun q ↦ f (layerPlaquetteEquiv q) (plaquetteHolonomy (layerUnit es) (layerGlue p)
      (layerPlaquetteEquiv q))) _ fun _ ↦ rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Fintype.prod_sum_type]
  simp only [layerPlaquetteEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    plaquetteHolonomy_layerGlue_spatial, plaquetteHolonomy_layerGlue_time]
  rfl

theorem measurable_prod_plaquette {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    (hf : ∀ P, Measurable (f P)) :
    Measurable fun U : LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) → G ↦
      ∏ P, f P (plaquetteHolonomy (layerUnit es) U P) :=
  Finset.measurable_prod _ fun P _ ↦ (hf P).comp (measurable_plaquetteHolonomy _ P)

theorem measurable_layerTimeWeight
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    (t : Fin (n + 2)) :
    Measurable fun q : ((LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) × (S → G) ↦
      layerTimeWeight es f t q.1.1 q.2 q.1.2 := by
  refine Finset.measurable_prod _ fun b _ ↦ (hf _).comp ?_
  have h1 : Measurable fun q : ((LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) ×
      (S → G) ↦ q.2 b.site := (measurable_pi_apply _).comp measurable_snd
  have h2 : Measurable fun q : ((LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) ×
      (S → G) ↦ q.1.2 b := (measurable_pi_apply _).comp measurable_fst.snd
  have h3 : Measurable fun q : ((LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) ×
      (S → G) ↦ q.2 (b.site + es b.dir) := (measurable_pi_apply _).comp measurable_snd
  have h4 : Measurable fun q : ((LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) ×
      (S → G) ↦ q.1.1 b := (measurable_pi_apply _).comp measurable_fst.fst
  exact ((h1.mul h2).mul h3.inv).mul h4.inv

theorem stronglyMeasurable_layerKernel (ν : Measure G) [SigmaFinite ν]
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    (t : Fin (n + 2)) : StronglyMeasurable (layerKernel es ν f t) :=
  (measurable_layerTimeWeight es hf t).stronglyMeasurable.integral_prod_right'

theorem measurable_layerWeight
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    (t : Fin (n + 2)) : Measurable (layerWeight es f t) :=
  Finset.measurable_prod _ fun q _ ↦ (hf _).comp (measurable_plaquetteHolonomy _ q)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem norm_layerWeight_le {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C) (t : Fin (n + 2))
    (u : LatticeLink S (Fin k) → G) :
    ‖layerWeight es f t u‖ ≤ C ^ Fintype.card (LatticePlaquette S (Fin k)) := by
  rw [layerWeight, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ hC _ _

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem norm_layerTimeWeight_le {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C) (t : Fin (n + 2))
    (u : LatticeLink S (Fin k) → G) (v : S → G) (u' : LatticeLink S (Fin k) → G) :
    ‖layerTimeWeight es f t u v u'‖ ≤ C ^ Fintype.card (LatticeLink S (Fin k)) := by
  rw [layerTimeWeight, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ hC _ _

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem norm_layerKernel_le (ν : Measure G) [IsProbabilityMeasure ν]
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ}
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C) (t : Fin (n + 2))
    (q : (LatticeLink S (Fin k) → G) × (LatticeLink S (Fin k) → G)) :
    ‖layerKernel es ν f t q‖ ≤ C ^ Fintype.card (LatticeLink S (Fin k)) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
    (ae_of_all _ fun v ↦ norm_layerTimeWeight_le es hC t q.1 v q.2)).trans ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **[Y] (6.4), the kernel form**: the partition function of the layered lattice with plaquette
weights `f`, measurable and bounded, is `∫ ∏_t m_t(u_t) k_t(u_t, u_{t+1}) du`. -/
theorem integral_prod_plaquette_eq_integral_layer (ν : Measure G) [IsProbabilityMeasure ν]
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C) :
    ∫ U, ∏ P, f P (plaquetteHolonomy (layerUnit es) U P) ∂(Measure.pi fun _ ↦ ν) =
      ∫ u, ∏ t, layerWeight es f t (u t) * layerKernel es ν f t (u t, u (t + 1))
        ∂(Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) := by
  set μu := Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν
  set μv := Measure.pi fun _ : Fin (n + 2) ↦ Measure.pi fun _ : S ↦ ν
  have hmp := measurePreserving_layerGlue (S := S) (k := k) (n := n) ν
  have hF := measurable_prod_plaquette es hf
  rw [← hmp.map_eq, integral_map measurable_layerGlue.aemeasurable hF.aestronglyMeasurable]
  -- the integrand is bounded and measurable
  have hbd : ∀ U : LatticeLink (Fin (n + 2) × S) (Fin (k + 1)) → G,
      ‖∏ P, f P (plaquetteHolonomy (layerUnit es) U P)‖ ≤
        C ^ Fintype.card (LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1))) := fun U ↦ by
    rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ hC _ _
  have hint : Integrable (fun p ↦ ∏ P, f P (plaquetteHolonomy (layerUnit es) (layerGlue p) P))
      (μu.prod μv) :=
    Integrable.of_bound (hF.comp measurable_layerGlue).aestronglyMeasurable _
      (ae_of_all _ fun p ↦ hbd _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [prod_plaquette_layerGlue]
  rw [integral_fintype_prod_eq_prod (f := fun t w ↦
    layerWeight es f t (u t) * layerTimeWeight es f t (u t) w (u (t + 1)))]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul]
  rfl

/-- **[Y] (6.4), the transfer representation**: for operators `K_t` on `L²` of the spatial fields
with the transfer kernels `k_t` and multiplication operators `M_t` by the layer weights `m_t`, the
partition function of the layered lattice is the trace `Tr (M₀ K₀ M₁ K₁ ⋯ M_{n+1} K_{n+1})` in
every countable Hilbert basis. -/
theorem integral_prod_plaquette_eq_tsum_inner (ν : Measure G) [IsProbabilityMeasure ν]
    {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
    {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C)
    (K M : Fin (n + 2) → Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν))
    (hK : ∀ t, HasL2Kernel (K t) (layerKernel es ν f t))
    (hM : ∀ t g, (M t g : (LatticeLink S (Fin k) → G) → ℂ) =ᵐ[Measure.pi fun _ ↦ ν]
      fun x ↦ layerWeight es f t x * g x)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν))) :
    ∫ U, ∏ P, f P (plaquetteHolonomy (layerUnit es) U P) ∂(Measure.pi fun _ ↦ ν) =
      ∑' j, ⟪b j, (List.ofFn fun t ↦ M t ∘L K t).prod (b j)⟫_ℂ := by
  rw [integral_prod_plaquette_eq_integral_layer es ν hf hC,
    tsum_inner_list_prod_mul_apply_eq_integral K M (layerKernel es ν f) (layerWeight es f) hK hM
      (fun t ↦ MemLp.of_bound (stronglyMeasurable_layerKernel es ν hf t).aestronglyMeasurable _
        (ae_of_all _ fun q ↦ norm_layerKernel_le es ν hC t q))
      (stronglyMeasurable_layerKernel es ν hf)
      (fun t ↦ (measurable_layerWeight es hf t).stronglyMeasurable)
      (fun t u ↦ norm_layerWeight_le es hC t u) b]
  refine integral_congr_ae (ae_of_all _ fun u ↦ Finset.prod_congr rfl fun t _ ↦ ?_)
  rw [finRotate_apply]

end LatticeGauge
