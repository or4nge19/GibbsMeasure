/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Reflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry

/-!
# Lattice isometries of the configurations of an abelian lattice gauge field

A lattice isometry `φ : X ≃ Y` (`CubicalCochain.LatticeIsometry`) pulls the configurations of `Y`
back to those of `X`, `(A, z) ↦ (φ* A, φ* z)` (`pullbackConfig`): the pullback maps closed fluxes
to closed fluxes (`pullbackCocycle`) and integer shifts to integer shifts
(`pullbackRep_integerShift`, `pullbackRep_mem_range_iff`). It preserves the configuration
measure (`measurePreserving_pullbackConfig`: the coordinates are permuted up to signs,
`measurePreserving_pullback`, and one fundamental domain pulls back to another,
`measurePreserving_of_mk_eq'`), and `F (φ* c) = φ* F (c)` (`fieldStrength_pullbackConfig`), so
`exp (-‖F‖²/2)` is invariant (`sum_sq_fieldStrength_pullbackConfig`). For a lattice reflection it
is `reflect` (`pullbackConfig_toLatticeIsometry`).

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set

namespace CubicalCochain.LatticeIsometry

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [Fintype ι]
  [LinearOrder ι'] [Fintype ι'] {e : ι → X} {e' : ι' → Y} {k : ℕ} (φ : LatticeIsometry e e')

/-- **The pullback preserves Lebesgue measure**: it permutes the coordinates (`cellEquiv`) and
changes some signs. -/
theorem measurePreserving_pullback [Fintype X] [Fintype Y] :
    MeasurePreserving (pullback φ.toFun φ.dirs φ.sign e' k : (CubicalCell Y ι' k → ℝ) → _)
      volume volume := by
  have hT : MeasurePreserving
      (fun (A : CubicalCell Y ι' k → ℝ) (c : CubicalCell X ι k) ↦ A (φ.cellMap c))
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : CubicalCell X ι k ↦ ℝ)
      (φ.cellEquiv k).symm).congr (Measurable.of_eval fun c ↦ measurable_pi_apply _)
      (ae_of_all _ fun A ↦ funext fun c ↦ by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast])
  have hs : MeasurePreserving (fun (B : CubicalCell X ι k → ℝ) (c : CubicalCell X ι k) ↦
      orientation (R := ℝ) φ.dirs φ.sign (c.dirs : Finset ι) * B c) volume volume := by
    refine measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun c ↦ ?_
    rcases φ.orientation_eq_one_or (c.dirs : Finset ι) with h | h
    · rw [← φ.intCast_orientation, h, Int.cast_one]
      convert MeasurePreserving.id (volume : Measure ℝ) using 1
      ext t
      simp
    · rw [← φ.intCast_orientation, h, Int.cast_neg, Int.cast_one]
      convert Measure.measurePreserving_neg (volume : Measure ℝ) using 1
      ext t
      simp
  convert hs.comp hT using 1
  ext A c
  exact φ.pullback_eq A c

end CubicalCochain.LatticeIsometry

namespace AbelianGauge

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [Fintype ι]
  [LinearOrder ι'] [Fintype ι'] {e : ι → X} {e' : ι' → Y} {r : ℝ} {k : ℕ}
  (φ : LatticeIsometry e e')

/-- **The pullback of the closed integer cochains** `z ↦ φ* z`: closed since `d φ* = φ* d`, with
inverse `(φ*)⁻¹`. -/
def pullbackCocycle (k : ℕ) : cocycles ℤ e' (k + 1) ≃+ cocycles ℤ e (k + 1) where
  toFun z := ⟨pullback φ.toFun φ.dirs φ.sign e' (k + 1) (z : CubicalCell Y ι' (k + 1) → ℤ), by
    rw [mem_cocycles_iff, φ.coboundary_pullback, mem_cocycles_iff.1 z.2, map_zero]⟩
  invFun z := ⟨(φ.pullbackEquiv ℤ (k + 1)).symm (z : CubicalCell X ι (k + 1) → ℤ), by
    rw [mem_cocycles_iff, φ.coboundary_pullbackEquiv_symm, mem_cocycles_iff.1 z.2, map_zero]⟩
  left_inv z := Subtype.ext ((φ.pullbackEquiv ℤ (k + 1)).symm_apply_apply _)
  right_inv z := Subtype.ext ((φ.pullbackEquiv ℤ (k + 1)).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The pullback of a closed integer cochain, as a cochain. -/
@[simp]
theorem coe_pullbackCocycle (z : cocycles ℤ e' (k + 1)) :
    (pullbackCocycle φ k z : CubicalCell X ι (k + 1) → ℤ) =
      pullback φ.toFun φ.dirs φ.sign e' (k + 1) (z : CubicalCell Y ι' (k + 1) → ℤ) :=
  rfl

/-- **The pullback of the representatives** `(A, z) ↦ (φ* A, φ* z)`. -/
def pullbackRep (k : ℕ) :
    ((CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1)) ≃+
      ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) where
  toFun q := (pullback φ.toFun φ.dirs φ.sign e' k q.1, pullbackCocycle φ k q.2)
  invFun q := ((φ.pullbackEquiv ℝ k).symm q.1, (pullbackCocycle φ k).symm q.2)
  left_inv _ := Prod.ext ((φ.pullbackEquiv ℝ k).symm_apply_apply _)
    ((pullbackCocycle φ k).symm_apply_apply _)
  right_inv _ := Prod.ext ((φ.pullbackEquiv ℝ k).apply_symm_apply _)
    ((pullbackCocycle φ k).apply_symm_apply _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

@[simp]
theorem pullbackRep_apply (q : (CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1)) :
    pullbackRep φ k q = (pullback φ.toFun φ.dirs φ.sign e' k q.1,
      ⟨pullback φ.toFun φ.dirs φ.sign e' (k + 1) (q.2 : CubicalCell Y ι' (k + 1) → ℤ), by
        rw [mem_cocycles_iff, φ.coboundary_pullback, mem_cocycles_iff.1 q.2.2, map_zero]⟩) :=
  rfl

/-- The pullback of an integer shift is the integer shift of the pullback. -/
theorem pullbackRep_integerShift (n : CubicalCell Y ι' k → ℤ) :
    pullbackRep φ k (integerShift e' r k n) =
      integerShift e r k (pullback φ.toFun φ.dirs φ.sign e' k n) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext b
    simp only [pullbackRep_apply, integerShift_apply, φ.pullback_eq, Int.cast_mul,
      φ.intCast_orientation]
    ring
  · simp only [pullbackRep_apply, integerShift_apply, Submodule.coe_mk, NegMemClass.coe_neg,
      map_neg, φ.coboundary_pullback]

/-- **The pullback maps the integer shifts of `Y` onto those of `X`.** -/
theorem pullbackRep_mem_range_iff (q : (CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1)) :
    pullbackRep φ k q ∈ (integerShift e r k).range ↔ q ∈ (integerShift e' r k).range := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(φ.pullbackEquiv ℤ k).symm n, (pullbackRep φ k).injective ?_⟩
    rw [pullbackRep_integerShift]
    exact (congrArg (integerShift e r k) ((φ.pullbackEquiv ℤ k).apply_symm_apply n)).trans hn
  · rintro ⟨n, rfl⟩
    exact ⟨_, (pullbackRep_integerShift φ n).symm⟩

/-- **The pullback of the configurations** along a lattice isometry. -/
def pullbackConfig (r : ℝ) (k : ℕ) : Configuration e' r k →+ Configuration e r k :=
  QuotientAddGroup.map _ _ (pullbackRep φ k).toAddMonoidHom fun q hq ↦
    (pullbackRep_mem_range_iff φ q).2 hq

@[simp]
theorem pullbackConfig_mk (q : (CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1)) :
    pullbackConfig φ r k (q : Configuration e' r k) =
      (pullbackRep φ k q : Configuration e r k) :=
  rfl

/-- **`F (φ* c) = φ* F (c)`.** -/
theorem fieldStrength_pullbackConfig (c : Configuration e' r k) :
    fieldStrength e r k (pullbackConfig φ r k c) =
      pullback φ.toFun φ.dirs φ.sign e' (k + 1) (fieldStrength e' r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [pullbackConfig_mk, fieldStrength_mk, fieldStrength_mk, map_add, pullbackRep_apply,
      φ.coboundary_pullback]
    congr 1
    ext σ
    simp only [φ.pullback_eq, Int.cast_mul, φ.intCast_orientation]
    ring

/-- **The phases of `φ* c`** are the pulled-back phases. -/
theorem phase_pullbackConfig (c : Configuration e' r k) (b : CubicalCell X ι k) :
    phase e r k (pullbackConfig φ r k c) b =
      orientation (R := ℤ) φ.dirs φ.sign (b.dirs : Finset ι) • phase e' r k c (φ.cellMap b) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    change ((pullback φ.toFun φ.dirs φ.sign e' k q.1 b : ℝ) : AddCircle r) =
      orientation (R := ℤ) φ.dirs φ.sign (b.dirs : Finset ι) • ((q.1 (φ.cellMap b) : ℝ) :
        AddCircle r)
    rw [φ.pullback_eq, ← φ.intCast_orientation, ← zsmul_eq_mul]
    exact AddCircle.coe_zsmul (p := r)

/-- **The Gaussian weight is invariant**: `‖F (φ* c)‖² = ‖F (c)‖²`. -/
theorem sum_sq_fieldStrength_pullbackConfig [Fintype X] [Fintype Y] (c : Configuration e' r k) :
    ∑ σ, fieldStrength e r k (pullbackConfig φ r k c) σ ^ 2 =
      ∑ σ, fieldStrength e' r k c σ ^ 2 := by
  rw [fieldStrength_pullbackConfig]
  simpa only [sq] using
    φ.sum_pullback_mul_pullback (fieldStrength e' r k c) (fieldStrength e' r k c)

/-! ### Measure preservation -/

/-- **Additive equivalences of the representatives of two lattices descend to measure-preserving
maps of the configurations**: if `L` is an additive equivalence from the representatives of `Y`
to those of `X`, carrying `ν = Lebesgue × counting` to `ν` and the integer shifts of `Y` onto those
of `X`, then any map `f` of the configurations with `f (A, z) = L (A, z) + v` preserves the
configuration measure: the preimage of the box `[0, r)^{cells} × univ` of `X` under
`q ↦ L q + v` is a fundamental domain of the shifts of `Y`. -/
theorem measurePreserving_of_mk_eq' [Fintype X] [Fintype Y] (hr : 0 < r)
    (L : ((CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1)) ≃+
      ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)))
    (hLν : MeasurePreserving L ((volume : Measure (CubicalCell Y ι' k → ℝ)).prod Measure.count)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod Measure.count))
    (hL : ∀ q, L q ∈ (integerShift e r k).range ↔ q ∈ (integerShift e' r k).range)
    (v : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1))
    {f : Configuration e' r k → Configuration e r k}
    (hf : ∀ q : (CubicalCell Y ι' k → ℝ) × cocycles ℤ e' (k + 1),
      f q = ((L q + v : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)) :
    MeasurePreserving f volume volume := by
  set ν := (volume : Measure (CubicalCell X ι k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e (k + 1)))
  set ν' := (volume : Measure (CubicalCell Y ι' k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e' (k + 1)))
  have : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  have hφ : MeasurePreserving (fun q ↦ L q + v) ν' ν :=
    (MeasureTheory.measurePreserving_add_right ν v).comp hLν
  set t := (univ.pi fun _ : CubicalCell X ι k ↦ Ico 0 r) ×ˢ (univ : Set (cocycles ℤ e (k + 1)))
  have ht : MeasurableSet t := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).prod .univ
  have hmem : ∀ g : (integerShift e r k).range.op,
      AddOpposite.op (L.symm (AddOpposite.unop (g : _))) ∈ (integerShift e' r k).range.op :=
    fun g ↦ AddSubgroup.mem_op.2 (by
      rw [AddOpposite.unop_op, ← hL, AddEquiv.apply_symm_apply]
      exact AddSubgroup.mem_op.1 g.2)
  have hmem' : ∀ g : (integerShift e' r k).range.op,
      AddOpposite.op (L (AddOpposite.unop (g : _))) ∈ (integerShift e r k).range.op :=
    fun g ↦ AddSubgroup.mem_op.2 (by rw [AddOpposite.unop_op, hL]; exact AddSubgroup.mem_op.1 g.2)
  have ht' : IsAddFundamentalDomain (integerShift e' r k).range.op ((fun q ↦ L q + v) ⁻¹' t)
      ν' := by
    refine (isAddFundamentalDomain hr).preimage_of_equiv hφ.quasiMeasurePreserving
      (e := fun g ↦ ⟨_, hmem g⟩) ⟨fun g g' h ↦ Subtype.ext ?_, fun g ↦ ⟨⟨_, hmem' g⟩, ?_⟩⟩
      fun g q ↦ ?_
    · have h' := congrArg
        (fun x : (integerShift e' r k).range.op ↦ L (AddOpposite.unop (x : _))) h
      simp only [AddOpposite.unop_op, AddEquiv.apply_symm_apply] at h'
      exact AddOpposite.unop_injective h'
    · exact Subtype.ext (by simp)
    · change L (q + L.symm (AddOpposite.unop (g : _))) + v = L q + v + AddOpposite.unop (g : _)
      rw [map_add, AddEquiv.apply_symm_apply, add_right_comm]
  have hfφ : f ∘ QuotientAddGroup.mk = QuotientAddGroup.mk ∘ fun q ↦ L q + v := funext hf
  have hmeas : Measurable f := measurable_from_quotient.2 (by
    change Measurable (f ∘ QuotientAddGroup.mk)
    rw [hfφ]
    exact measurable_mk.comp hφ.measurable)
  refine ⟨hmeas, ?_⟩
  calc (volume : Measure (Configuration e' r k)).map f
      = (ν'.restrict ((fun q ↦ L q + v) ⁻¹' t)).map (f ∘ QuotientAddGroup.mk) := by
        rw [volume_eq_map_restrict hr ht', Measure.map_map hmeas measurable_mk]
    _ = (ν.restrict t).map QuotientAddGroup.mk := by
        rw [hfφ, ← Measure.map_map measurable_mk hφ.measurable,
          ← Measure.restrict_map hφ.measurable ht, hφ.map_eq]
    _ = volume := (volume_eq_map_restrict hr (isAddFundamentalDomain hr)).symm

/-- **Lattice isometries preserve the configuration measure.** -/
theorem measurePreserving_pullbackConfig [Fintype X] [Fintype Y] (hr : 0 < r) :
    MeasurePreserving (pullbackConfig φ r k) volume volume :=
  measurePreserving_of_mk_eq' hr (pullbackRep φ k) (φ.measurePreserving_pullback.prod
    (MeasurableEquiv.mk (pullbackCocycle φ k).toEquiv Measurable.of_discrete
      Measurable.of_discrete).measurePreserving_count)
    (pullbackRep_mem_range_iff φ) 0 fun q ↦ by simp

/-- For a lattice reflection the pullback of the configurations is `reflect`. -/
theorem pullbackConfig_toLatticeIsometry (θ : LatticeReflection e) :
    pullbackConfig θ.toLatticeIsometry r k = reflect θ r k := by
  refine AddMonoidHom.ext fun c ↦ ?_
  induction c using QuotientAddGroup.induction_on with
  | H q => rfl

end AbelianGauge
