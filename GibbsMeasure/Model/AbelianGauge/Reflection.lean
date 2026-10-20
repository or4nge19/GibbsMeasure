/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Symmetry
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection

/-!
# Reflections of the configurations of an abelian lattice gauge field

A lattice reflection `θ` (`CubicalCochain.LatticeReflection`: an involutive cubical map, e.g. the
reflection of [Q]'s torus in a mirror `Π`) acts on the configurations `(A, z)` of
`AbelianGauge.Configuration` by the oriented pullback of cochains,
`θ (A, z) = (θ* A, θ* z)`, `(θ* u) c = ±u (θ c)` ([Q] §2.4: "pullback permutes cochain coordinates
up to signs"). It maps closed fluxes to closed fluxes and integer shifts to integer shifts, since
`d θ* = θ* d`, so it descends to the configurations (`reflect`). This file owns that action:

* `reflect_reflect`: it is an involution;
* `measurePreserving_reflect`: it preserves the configuration measure (the coordinates are permuted
  up to signs, and the box `[0, r)^{cells}` pulls back to another fundamental domain);
* `fieldStrength_reflect`, `phase_reflect`: `F (θ c) = θ* F (c)`, and the phases transform the same
  way; so `exp (-‖F‖²/2)` is invariant (`sum_sq_fieldStrength_reflect`).
-/

@[expose] public section

open MeasureTheory CubicalCochain Set

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ}
  {k : ℕ} (θ : LatticeReflection e)

/-- The reflection of a closed integer cochain is closed. -/
def reflectCocycle (k : ℕ) (z : cocycles ℤ e (k + 1)) : cocycles ℤ e (k + 1) :=
  ⟨pullback θ.toFun θ.dirs θ.sign e (k + 1) (z : CubicalCell X ι (k + 1) → ℤ), by
    rw [mem_cocycles_iff, θ.coboundary_pullback, mem_cocycles_iff.1 z.2, map_zero]⟩

@[simp]
theorem coe_reflectCocycle (z : cocycles ℤ e (k + 1)) :
    (reflectCocycle θ k z : CubicalCell X ι (k + 1) → ℤ) =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (z : CubicalCell X ι (k + 1) → ℤ) :=
  rfl

@[simp]
theorem reflectCocycle_reflectCocycle (z : cocycles ℤ e (k + 1)) :
    reflectCocycle θ k (reflectCocycle θ k z) = z :=
  Subtype.ext (θ.pullback_pullback _)

/-- **The reflection of the representatives**: `(A, z) ↦ (θ* A, θ* z)`. -/
def reflectRep (k : ℕ) :
    ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) ≃+
      ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) where
  toFun q := (pullback θ.toFun θ.dirs θ.sign e k q.1, reflectCocycle θ k q.2)
  invFun q := (pullback θ.toFun θ.dirs θ.sign e k q.1, reflectCocycle θ k q.2)
  left_inv _ := Prod.ext (θ.pullback_pullback _) (reflectCocycle_reflectCocycle θ _)
  right_inv _ := Prod.ext (θ.pullback_pullback _) (reflectCocycle_reflectCocycle θ _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (Subtype.ext (map_add _ _ _))

@[simp]
theorem reflectRep_apply (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    reflectRep θ k q = (pullback θ.toFun θ.dirs θ.sign e k q.1, reflectCocycle θ k q.2) :=
  rfl

omit [Fintype ι] in
/-- The pullback of the real image of an integer cochain is the real image of its pullback. -/
theorem pullback_intCast {n : ℕ} (u : CubicalCell X ι n → ℤ) :
    pullback θ.toFun θ.dirs θ.sign e n (fun b ↦ (u b : ℝ)) =
      fun b ↦ ((pullback θ.toFun θ.dirs θ.sign e n u b : ℤ) : ℝ) := by
  ext b
  rw [θ.pullback_eq, θ.pullback_eq, Int.cast_mul, θ.intCast_orientation]

theorem reflectRep_integerShift (n : CubicalCell X ι k → ℤ) :
    reflectRep θ k (integerShift e r k n) =
      integerShift e r k (pullback θ.toFun θ.dirs θ.sign e k n) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext b
    have h := congrFun (pullback_intCast θ n) b
    simp only [reflectRep_apply, integerShift_apply, θ.pullback_eq] at h ⊢
    rw [← h]
    ring
  · simp only [reflectRep_apply, integerShift_apply, coe_reflectCocycle, NegMemClass.coe_neg,
      map_neg, θ.coboundary_pullback]

theorem reflectRep_mem_range_iff (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    reflectRep θ k q ∈ (integerShift e r k).range ↔ q ∈ (integerShift e r k).range := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨pullback θ.toFun θ.dirs θ.sign e k n, ?_⟩
    rw [← reflectRep_integerShift, hn]
    exact (reflectRep θ k).left_inv q
  · rintro ⟨n, rfl⟩
    exact ⟨_, (reflectRep_integerShift θ n).symm⟩

/-- **The reflection of the configurations** `(A, z) ↦ (θ* A, θ* z)`. -/
def reflect (r : ℝ) (k : ℕ) : Configuration e r k →+ Configuration e r k :=
  QuotientAddGroup.map _ _ (reflectRep θ k).toAddMonoidHom fun q hq ↦
    (reflectRep_mem_range_iff θ q).2 hq

@[simp]
theorem reflect_mk (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    reflect θ r k (q : Configuration e r k) = (reflectRep θ k q : Configuration e r k) :=
  rfl

/-- **The reflection of the configurations is an involution.** -/
@[simp]
theorem reflect_reflect (c : Configuration e r k) : reflect θ r k (reflect θ r k c) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H q => exact congrArg _ ((reflectRep θ k).left_inv q)

/-- **`F (θ c) = θ* F (c)`.** -/
theorem fieldStrength_reflect (c : Configuration e r k) :
    fieldStrength e r k (reflect θ r k c) =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (fieldStrength e r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [reflect_mk, fieldStrength_mk, fieldStrength_mk, map_add, reflectRep_apply,
      θ.coboundary_pullback]
    congr 1
    ext σ
    have h := congrFun (pullback_intCast θ (q.2 : CubicalCell X ι (k + 1) → ℤ)) σ
    simp only [coe_reflectCocycle, θ.pullback_eq] at h ⊢
    rw [← h]
    ring

/-- **The phases of `θ c`** are the pulled-back phases, `±` the phase of the image cell. -/
theorem phase_reflect (c : Configuration e r k) (b : CubicalCell X ι k) :
    phase e r k (reflect θ r k c) b =
      orientation (R := ℤ) θ.dirs θ.sign (b.dirs : Finset ι) • phase e r k c (θ.cellMap b) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    change ((pullback θ.toFun θ.dirs θ.sign e k q.1 b : ℝ) : AddCircle r) =
      orientation (R := ℤ) θ.dirs θ.sign (b.dirs : Finset ι) • ((q.1 (θ.cellMap b) : ℝ) :
        AddCircle r)
    rw [θ.pullback_eq, ← θ.intCast_orientation, ← zsmul_eq_mul]
    exact AddCircle.coe_zsmul (p := r)

/-- **The Gaussian weight is reflection invariant**: `‖F (θ c)‖² = ‖F (c)‖²`. -/
theorem sum_sq_fieldStrength_reflect [Fintype X] (c : Configuration e r k) :
    ∑ σ, fieldStrength e r k (reflect θ r k c) σ ^ 2 = ∑ σ, fieldStrength e r k c σ ^ 2 := by
  rw [fieldStrength_reflect]
  have h := sum_pullback_mul_pullback (φ := θ.toFun) (σ := θ.dirs) (s := θ.sign) (e' := e)
    (Function.Involutive.bijective θ.toFun_toFun) (fieldStrength e r k c)
      (fieldStrength e r k c)
  simpa only [sq] using h

/-! ### Measure preservation -/

/-- **The pullback preserves Lebesgue measure**: it permutes the coordinates (`cellEquiv`) and
changes some signs. -/
theorem measurePreserving_pullback [Fintype X] :
    MeasurePreserving (pullback θ.toFun θ.dirs θ.sign e k : (CubicalCell X ι k → ℝ) → _)
      volume volume := by
  have hT : MeasurePreserving
      (fun (A : CubicalCell X ι k → ℝ) (c : CubicalCell X ι k) ↦ A (θ.cellMap c))
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : CubicalCell X ι k ↦ ℝ)
      (θ.cellEquiv k)).congr (Measurable.of_eval fun c ↦ measurable_pi_apply _)
      (ae_of_all _ fun A ↦ funext fun c ↦ by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
          LatticeReflection.cellEquiv])
  have hs : MeasurePreserving (fun (B : CubicalCell X ι k → ℝ) (c : CubicalCell X ι k) ↦
      orientation (R := ℝ) θ.dirs θ.sign (c.dirs : Finset ι) * B c) volume volume := by
    refine measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun c ↦ ?_
    rcases θ.orientation_eq_one_or (c.dirs : Finset ι) with h | h
    · rw [← θ.intCast_orientation, h, Int.cast_one]
      convert MeasurePreserving.id (volume : Measure ℝ) using 1
      ext t
      simp
    · rw [← θ.intCast_orientation, h, Int.cast_neg, Int.cast_one]
      convert Measure.measurePreserving_neg (volume : Measure ℝ) using 1
      ext t
      simp
  convert hs.comp hT using 1
  ext A c
  simp [θ.pullback_eq]

/-- **The reflection preserves the configuration measure.** -/
theorem measurePreserving_reflect [Fintype X] (hr : 0 < r) :
    MeasurePreserving (reflect θ r k) volume volume :=
  measurePreserving_of_mk_eq hr (reflectRep θ k) ((measurePreserving_pullback θ).prod
    (MeasurableEquiv.mk ⟨reflectCocycle θ k, reflectCocycle θ k,
      reflectCocycle_reflectCocycle θ, reflectCocycle_reflectCocycle θ⟩
        Measurable.of_discrete Measurable.of_discrete).measurePreserving_count)
    (reflectRep_mem_range_iff θ) 0 fun q ↦ by simp

end AbelianGauge
