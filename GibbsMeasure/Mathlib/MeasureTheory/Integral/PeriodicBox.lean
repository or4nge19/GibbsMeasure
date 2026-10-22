/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrals of periodic functions over a box

Let `F : (V → ℝ) → E` be periodic with period `r > 0` in every coordinate, `V` finite. Its
integral over the box `[0, r)^V` is the integral of the induced function on the torus
`V → AddCircle r` (`integral_box_eq_integral_torus`). Hence it is invariant under the translations
and the reflection of the box (`integral_box_comp_add_of_periodic`,
`integral_box_comp_neg_of_periodic`): the Haar measure of the torus is invariant under both.

## Main results

* `integral_box_eq_integral_torus`.
* `integral_box_comp_add_of_periodic`: `∫_{[0, r)^V} F(a + a') da = ∫_{[0, r)^V} F(a) da`.
* `integral_box_comp_neg_of_periodic`: `∫_{[0, r)^V} F(-a) da = ∫_{[0, r)^V} F(a) da`.
-/

@[expose] public section

open MeasureTheory Set

variable {V : Type*} {r : ℝ}

/-- Periodicity in each coordinate gives invariance under all integer translations. -/
theorem periodic_box_zsmul [Finite V] [DecidableEq V] {E : Type*} {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) (a : V → ℝ) (m : V → ℤ) :
    F (a + fun v ↦ (m v : ℝ) * r) = F a := by
  have := Fintype.ofFinite V
  have h1 : ∀ (v : V) (j : ℤ) (a : V → ℝ), F (a + Pi.single v ((j : ℝ) * r)) = F a := by
    intro v j a
    have hg : Function.Periodic (fun t ↦ F (a + Pi.single v t)) r := fun t ↦ by
      simp only [Pi.single_add, ← add_assoc, hF]
    simpa using hg.int_mul j 0
  have hsum : (fun v ↦ (m v : ℝ) * r) = ∑ v, Pi.single v ((m v : ℝ) * r) := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  induction (Finset.univ : Finset V) using Finset.induction_on generalizing a with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.sum_insert hv, add_comm (Pi.single _ _), ← add_assoc, h1, ih]

variable (r) in
/-- The representative in `[0, r)` of a point of the torus `V → AddCircle r`. -/
noncomputable def torusRep [Fact (0 < r)] (θ : V → AddCircle r) : V → ℝ :=
  fun v ↦ (AddCircle.equivIco r 0 (θ v) : ℝ)

theorem measurable_torusRep [Fact (0 < r)] : Measurable (torusRep (V := V) r) :=
  measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco r 0).measurable.comp (measurable_pi_apply v))

theorem periodic_torusRep_mk [Finite V] [DecidableEq V] [Fact (0 < r)] {E : Type*}
    {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) (a : V → ℝ) :
    F (torusRep r fun v ↦ (a v : AddCircle r)) = F a := by
  have hr : 0 < r := Fact.out
  have h : torusRep r (fun v ↦ (a v : AddCircle r)) =
      a + fun v ↦ ((-⌊a v / r⌋ : ℤ) : ℝ) * r := by
    funext v
    simp only [torusRep, AddCircle.coe_equivIco_mk_apply, Pi.add_apply, Int.cast_neg, neg_mul]
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ hr.ne']
    ring
  rw [h, periodic_box_zsmul hF]

theorem measurePreserving_torus_mk [Fintype V] [Fact (0 < r)] :
    MeasurePreserving (fun (a : V → ℝ) (v : V) ↦ (a v : AddCircle r))
      (Measure.pi fun _ ↦ volume.restrict (Ico 0 r)) volume := by
  have hr : 0 < r := Fact.out
  have h : (volume.restrict (Ico (0 : ℝ) r)) = volume.restrict (Ioc 0 (0 + r)) := by
    rw [zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [h]
  exact measurePreserving_pi _ _ fun _ ↦ AddCircle.measurePreserving_mk r 0

/-- A coordinatewise `r`-periodic function only depends on the image in the torus. -/
theorem periodic_eq_of_coe_eq [Finite V] [DecidableEq V] {E : Type*} {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) {x y : V → ℝ}
    (h : ∀ v, (x v : AddCircle r) = (y v : AddCircle r)) : F x = F y := by
  choose m hm using fun v ↦ (AddCircle.coe_eq_zero_iff (p := r)).1
    (by rw [AddCircle.coe_sub, h v, sub_self] : ((y v - x v : ℝ) : AddCircle r) = 0)
  have : y = x + fun v ↦ (m v : ℝ) * r := by
    funext v
    have := hm v
    simp only [zsmul_eq_mul] at this
    simp only [Pi.add_apply, this]
    ring
  rw [this, periodic_box_zsmul hF]

variable [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The box integral of a periodic function is a torus integral.** -/
theorem integral_box_eq_integral_torus [Fact (0 < r)] {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) (hFm : StronglyMeasurable F) :
    ∫ a in univ.pi fun _ ↦ Ico 0 r, F a = ∫ θ : V → AddCircle r, F (torusRep r θ) := by
  rw [volume_pi, Measure.restrict_pi_pi, ← (measurePreserving_torus_mk (V := V)).map_eq,
    integral_map (f := fun θ ↦ F (torusRep r θ))
      (measurePreserving_torus_mk (V := V)).measurable.aemeasurable
      (hFm.comp_measurable measurable_torusRep).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (periodic_torusRep_mk hF a).symm)

/-- **Translation invariance** of the box integral of a periodic function. -/
theorem integral_box_comp_add_of_periodic (hr : 0 < r) {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) (hFm : StronglyMeasurable F)
    (a' : V → ℝ) :
    ∫ a in univ.pi fun _ ↦ Ico 0 r, F (a + a') = ∫ a in univ.pi fun _ ↦ Ico 0 r, F a := by
  have : Fact (0 < r) := ⟨hr⟩
  have hF' : ∀ a (v : V), F (a + Pi.single v r + a') = F (a + a') := fun a v ↦ by
    rw [add_right_comm, hF]
  rw [integral_box_eq_integral_torus (F := fun a ↦ F (a + a')) hF'
      (hFm.comp_measurable (measurable_add_const a')),
    integral_box_eq_integral_torus hF hFm,
    ← integral_add_right_eq_self (fun θ ↦ F (torusRep r θ)) (fun v ↦ (a' v : AddCircle r))]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ periodic_eq_of_coe_eq hF fun v ↦ ?_)
  simp [torusRep]

/-- **Reflection invariance** of the box integral of a periodic function. -/
theorem integral_box_comp_neg_of_periodic (hr : 0 < r) {F : (V → ℝ) → E}
    (hF : ∀ a (v : V), F (a + Pi.single v r) = F a) (hFm : StronglyMeasurable F) :
    ∫ a in univ.pi fun _ ↦ Ico 0 r, F (-a) = ∫ a in univ.pi fun _ ↦ Ico 0 r, F a := by
  have : Fact (0 < r) := ⟨hr⟩
  have hF' : ∀ a (v : V), F (-(a + Pi.single v r)) = F (-a) := fun a v ↦ by
    have := hF (-a - (Pi.single v r : V → ℝ)) v
    rw [sub_add_cancel] at this
    rw [neg_add, ← sub_eq_add_neg]
    exact this.symm
  rw [integral_box_eq_integral_torus (F := fun a ↦ F (-a)) hF'
      (hFm.comp_measurable measurable_neg),
    integral_box_eq_integral_torus hF hFm,
    ← integral_neg_eq_self (fun θ ↦ F (torusRep r θ))]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ periodic_eq_of_coe_eq hF fun v ↦ ?_)
  simp [torusRep]

end
