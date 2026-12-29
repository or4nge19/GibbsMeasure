/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic functions on a box

Let `f : (L → ℝ) → E` be periodic of period `r` in every coordinate, `f (a + r n) = f a` for
`n : L → ℤ`, and let `B = (t, t + r]^L` be a period box. Through the quotient map onto the torus
`(ℝ ⧸ rℤ)^L`, measure preserving from `B` (`AddCircle.measurePreserving_mk`), translation
invariance of the Haar measure of the torus gives:

* `setIntegral_pi_Ioc_sub_of_periodic`: `∫_B f (a - b) da = ∫_B f`, for every `b`;
* `setIntegral_pi_Ioc_eq_of_periodic`: the integral over a period box does not depend on the box;
* `integral_prod_sub_of_periodic`: `∫_{B × B} f (a - b) = r^{#L} ∫_B f`.

The second is the "midpoint split" of a lattice gauge field across a reflection plane: the
variable `a` of a link cut by the plane, uniformly distributed on a period, is the difference
`a₊ - a₋` of two independent uniform variables, one in each half.
-/

@[expose] public section

open MeasureTheory Set

variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

/-- **A periodic function has the same integral over every translate of a period box**: for
`f` invariant under `a ↦ a + r n`, `n : L → ℤ`, `∫_{(t, t + r]^L} f (a - b) da = ∫_{(t, t + r]^L} f`
for every `b`. -/
theorem setIntegral_pi_Ioc_sub_of_periodic (hr : 0 < r) (t : ℝ) {f : (L → ℝ) → E}
    (hfm : StronglyMeasurable f) (hf : ∀ a (n : L → ℤ), f (a + fun i ↦ r * n i) = f a)
    (b : L → ℝ) :
    ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f (a - b) =
      ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f a := by
  have : Fact (0 < r) := ⟨hr⟩
  -- the quotient map onto the torus and a measurable section
  set π : (L → ℝ) → L → AddCircle r := fun a i ↦ (a i : AddCircle r)
  have hπ : MeasurePreserving π (volume.restrict (univ.pi fun _ ↦ Ioc t (t + r)))
      (Measure.pi fun _ ↦ volume) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun _ ↦ AddCircle.measurePreserving_mk r t
  set s : (L → AddCircle r) → L → ℝ := fun u i ↦ (AddCircle.measurableEquivIco r 0 (u i) : ℝ)
  have hs : Measurable s := Measurable.of_eval fun i ↦ measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco r 0).measurable.comp (measurable_pi_apply i))
  set F : (L → AddCircle r) → E := fun u ↦ f (s u)
  have hF : StronglyMeasurable F := hfm.comp_measurable hs
  have hfF (a : L → ℝ) : f a = F (π a) := by
    have h (i : L) : ∃ n : ℤ, s (π a) i = a i + r * n := by
      have hc : ((s (π a) i : ℝ) : AddCircle r) = (a i : AddCircle r) := AddCircle.coe_equivIco
      have h0 : ((s (π a) i - a i : ℝ) : AddCircle r) = 0 := by
        rw [AddCircle.coe_sub, hc, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff r).1 h0
      exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩
    choose n hn using h
    change f a = f (s (π a))
    rw [show s (π a) = a + fun i ↦ r * n i from funext hn, hf]
  have hπs (a b : L → ℝ) : π (a - b) = π a - π b := funext fun i ↦ by simp [π]
  have hmap := hπ.map_eq
  calc ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f (a - b)
      = ∫ a in univ.pi fun _ ↦ Ioc t (t + r), F (π a - π b) := by
        simp_rw [hfF, hπs]
    _ = ∫ u, F (u - π b) ∂Measure.pi fun _ ↦ volume := by
        rw [← hmap, integral_map hπ.measurable.aemeasurable]
        rw [hmap]
        exact (hF.comp_measurable (measurable_id.sub_const _)).aestronglyMeasurable
    _ = ∫ u, F u ∂Measure.pi fun _ ↦ volume := integral_sub_right_eq_self F (π b)
    _ = ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f a := by
        rw [← hmap, integral_map hπ.measurable.aemeasurable (by rw [hmap]; exact
          hF.aestronglyMeasurable)]
        simp_rw [hfF]

/-- **A periodic function has the same integral over every period box**:
`∫_{(t', t' + r]^L} f = ∫_{(t, t + r]^L} f`, translating by `t' - t` (`integral_add_right_eq_self`)
and back (`setIntegral_pi_Ioc_sub_of_periodic`). -/
theorem setIntegral_pi_Ioc_eq_of_periodic (hr : 0 < r) (t t' : ℝ) {f : (L → ℝ) → E}
    (hfm : StronglyMeasurable f) (hf : ∀ a (n : L → ℤ), f (a + fun i ↦ r * n i) = f a) :
    ∫ a in univ.pi fun _ ↦ Ioc t' (t' + r), f a = ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f a := by
  set c : L → ℝ := fun _ ↦ t' - t
  have hB (u : ℝ) : MeasurableSet (univ.pi fun _ : L ↦ Ioc u (u + r)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hset (a : L → ℝ) : a + c ∈ univ.pi (fun _ : L ↦ Ioc t' (t' + r)) ↔
      a ∈ univ.pi (fun _ : L ↦ Ioc t (t + r)) := by
    simp only [mem_univ_pi, mem_Ioc, Pi.add_apply, c]
    exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  calc ∫ a in univ.pi fun _ ↦ Ioc t' (t' + r), f a
      = ∫ a, (univ.pi fun _ : L ↦ Ioc t' (t' + r)).indicator f a :=
        (integral_indicator (hB t')).symm
    _ = ∫ a, (univ.pi fun _ : L ↦ Ioc t' (t' + r)).indicator f (a + c) :=
        (integral_add_right_eq_self _ c).symm
    _ = ∫ a, (univ.pi fun _ : L ↦ Ioc t (t + r)).indicator (fun a ↦ f (a + c)) a := by
        congr 1
        funext a
        by_cases ha : a ∈ univ.pi fun _ : L ↦ Ioc t (t + r)
        · rw [indicator_of_mem ((hset a).2 ha), indicator_of_mem ha]
        · rw [indicator_of_notMem (mt (hset a).1 ha), indicator_of_notMem ha]
    _ = ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f (a - -c) := by
        rw [integral_indicator (hB t)]
        simp only [sub_neg_eq_add]
    _ = ∫ a in univ.pi fun _ ↦ Ioc t (t + r), f a :=
        setIntegral_pi_Ioc_sub_of_periodic hr t hfm hf _

/-- **The midpoint split of a periodic function**: for `f` bounded, strongly measurable and
periodic of period `r` in every coordinate, `∫_{B × B} f (a - b) = r^{#L} ∫_B f` on the period box
`B = (t, t + r]^L`. -/
theorem integral_prod_sub_of_periodic [CompleteSpace E] (hr : 0 < r) (t : ℝ) {f : (L → ℝ) → E}
    (hfm : StronglyMeasurable f) (hf : ∀ a (n : L → ℤ), f (a + fun i ↦ r * n i) = f a)
    {C : ℝ} (hC : ∀ a, ‖f a‖ ≤ C) :
    ∫ p, f (p.1 - p.2) ∂(volume.restrict (univ.pi fun _ : L ↦ Ioc t (t + r))).prod
      (volume.restrict (univ.pi fun _ : L ↦ Ioc t (t + r))) =
      (r ^ Fintype.card L) • ∫ a in univ.pi fun _ : L ↦ Ioc t (t + r), f a := by
  set ν := volume.restrict (univ.pi fun _ : L ↦ Ioc t (t + r))
  have hν : ν univ = ENNReal.ofReal (r ^ Fintype.card L) := by
    rw [Measure.restrict_apply_univ, Real.volume_pi_Ioc, ENNReal.ofReal_pow hr.le]
    simp [Finset.prod_const]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun p : (L → ℝ) × (L → ℝ) ↦ f (p.1 - p.2)) (ν.prod ν) :=
    (integrable_const C).mono' (hfm.comp_measurable
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable (ae_of_all _ fun p ↦ hC _)
  rw [integral_prod_symm _ hint]
  have h (b : L → ℝ) : ∫ a, f (a - b) ∂ν = ∫ a, f a ∂ν :=
    setIntegral_pi_Ioc_sub_of_periodic hr t hfm hf b
  simp only [h]
  rw [integral_const, measureReal_def, hν, ENNReal.toReal_ofReal (by positivity)]
