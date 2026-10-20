/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Measure
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback

/-!
# Symmetries of the configuration measure of an abelian lattice gauge field

The measure on the configurations `Configuration e r k` (`AbelianGauge.Measure`, [Q] (2.4)) is
the quotient of `ν = Lebesgue × counting` on the representatives `(A, z)` by the integer shifts.
A map of the representatives that is `ν`-preserving and affine over an additive automorphism
preserving the shifts descends to a measure-preserving map of the configurations
(`measurePreserving_of_mk_eq`): `[0, r)^{k-cells} × univ` pulls back to another fundamental
domain, and [Q] (2.4) holds for any measurable fundamental domain. This file owns the three
instances used by the finite-volume laws:

* **gauge shifts** `c ↦ c + c₀` (`measurePreserving_add_right`, `isAddRightInvariant_volume`),
  in particular the real gauge transformations `A ↦ A + d χ` (`c₀ = (d χ, 0)`);
* **charge conjugation** `(A, z) ↦ (-A, -z)`, `F ↦ -F` (`measurePreserving_neg`);
* **the translations of the lattice** `(A, z) ↦ (A ∘ τ_a, z ∘ τ_a)`, `τ_a (x + [0,1]^I) =
  x + a + [0,1]^I` (`translate`, `measurePreserving_translate`), with
  `F ∘ τ_a` (`fieldStrength_translate`) and the translated phases (`phase_translate`).

[Q] §2.4: "The configuration measure is preserved because pullback permutes cochain coordinates
up to signs and maps one fundamental domain to another"; "the substitution `(A, z) ↦ (-A, -z)`
preserves the configuration measure and sends `F` to `-F`."
-/

@[expose] public section

open MeasureTheory CubicalCochain Set

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-- **Affine maps of the representatives descend to measure-preserving maps of the
configurations**: if `L` is a `ν`-preserving additive automorphism of the representatives
mapping the integer shifts onto themselves, `ν = Lebesgue × counting`, then any map `f` of the
configurations with `f (A, z) = L (A, z) + v` preserves the configuration measure. -/
theorem measurePreserving_of_mk_eq (hr : 0 < r)
    (L : ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) ≃+
      ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)))
    (hLν : MeasurePreserving L ((volume : Measure (CubicalCell X ι k → ℝ)).prod Measure.count)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod Measure.count))
    (hL : ∀ q, L q ∈ (integerShift e r k).range ↔ q ∈ (integerShift e r k).range)
    (v : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1))
    {f : Configuration e r k → Configuration e r k}
    (hf : ∀ q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1),
      f q = ((L q + v : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k)) :
    MeasurePreserving f volume volume := by
  set ν := (volume : Measure (CubicalCell X ι k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e (k + 1)))
  have : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  have hφ : MeasurePreserving (fun q ↦ L q + v) ν ν := (measurePreserving_add_right ν v).comp hLν
  set t := (univ.pi fun _ : CubicalCell X ι k ↦ Ico 0 r) ×ˢ (univ : Set (cocycles ℤ e (k + 1)))
  have ht : MeasurableSet t := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).prod .univ
  have hmem : ∀ g : (integerShift e r k).range.op,
      AddOpposite.op (L.symm (AddOpposite.unop (g : _))) ∈ (integerShift e r k).range.op :=
    fun g ↦ AddSubgroup.mem_op.2 (by
      rw [AddOpposite.unop_op, ← hL, AddEquiv.apply_symm_apply]
      exact AddSubgroup.mem_op.1 g.2)
  have hmem' : ∀ g : (integerShift e r k).range.op,
      AddOpposite.op (L (AddOpposite.unop (g : _))) ∈ (integerShift e r k).range.op :=
    fun g ↦ AddSubgroup.mem_op.2 (by rw [AddOpposite.unop_op, hL]; exact AddSubgroup.mem_op.1 g.2)
  have ht' : IsAddFundamentalDomain (integerShift e r k).range.op ((fun q ↦ L q + v) ⁻¹' t) ν := by
    refine (isAddFundamentalDomain hr).preimage_of_equiv hφ.quasiMeasurePreserving
      (e := fun g ↦ ⟨_, hmem g⟩) ⟨fun g g' h ↦ Subtype.ext ?_, fun g ↦ ⟨⟨_, hmem' g⟩, ?_⟩⟩
      fun g q ↦ ?_
    · have h' := congrArg
        (fun x : (integerShift e r k).range.op ↦ L (AddOpposite.unop (x : _))) h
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
  calc (volume : Measure (Configuration e r k)).map f
      = (ν.restrict ((fun q ↦ L q + v) ⁻¹' t)).map (f ∘ QuotientAddGroup.mk) := by
        rw [volume_eq_map_restrict hr ht', Measure.map_map hmeas measurable_mk]
    _ = (ν.restrict t).map QuotientAddGroup.mk := by
        rw [hfφ, ← Measure.map_map measurable_mk hφ.measurable,
          ← Measure.restrict_map hφ.measurable ht, hφ.map_eq]
    _ = volume := (volume_eq_map_restrict hr (isAddFundamentalDomain hr)).symm

/-- **The configuration measure is invariant under the gauge shifts** `c ↦ c + c₀`; with
`c₀ = (d χ, 0)` these are the real gauge transformations `A ↦ A + d χ`. -/
theorem measurePreserving_add_right (hr : 0 < r) (c₀ : Configuration e r k) :
    MeasurePreserving (· + c₀) volume volume := by
  induction c₀ using QuotientAddGroup.induction_on with
  | H v =>
    exact measurePreserving_of_mk_eq hr (AddEquiv.refl _) (MeasurePreserving.id _)
      (fun _ ↦ Iff.rfl) v fun _ ↦ rfl

/-- The configuration measure is invariant under the gauge shifts. -/
theorem isAddRightInvariant_volume (hr : 0 < r) :
    (volume : Measure (Configuration e r k)).IsAddRightInvariant :=
  ⟨fun c₀ ↦ (measurePreserving_add_right hr c₀).map_eq⟩

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
/-- A bijection of a countable discrete space preserves counting measure. -/
theorem measurePreserving_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {g : α → α} (hg : Measurable g) (hbij : Function.Bijective g) :
    MeasurePreserving g Measure.count Measure.count := by
  refine ⟨hg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hg hs]
  change Measure.count ((Equiv.ofBijective g hbij) ⁻¹' s) = _
  rw [← (Equiv.ofBijective g hbij).image_symm_eq_preimage,
    Measure.count_injective_image (Equiv.injective _)]

/-! ### Charge conjugation -/

/-- **Charge conjugation preserves the configuration measure**: `(A, z) ↦ (-A, -z)`, under which
`F ↦ -F` (`map_neg`) and the phases invert. -/
theorem measurePreserving_neg (hr : 0 < r) :
    MeasurePreserving (Neg.neg : Configuration e r k → Configuration e r k) volume volume := by
  refine measurePreserving_of_mk_eq hr (AddEquiv.neg _) ?_ (fun q ↦ neg_mem_iff) 0
    fun q ↦ by simp
  exact (Measure.measurePreserving_neg _).prod
    (measurePreserving_count (Measurable.of_discrete) neg_involutive.bijective)

/-! ### Translations of the lattice -/

omit [Fintype X] in
/-- **`d` commutes with the translations** `τ_a (x + [0,1]^I) = x + a + [0,1]^I` of the cells. -/
theorem coboundary_translate {R : Type*} [CommRing R] (a : X) (u : CubicalCell X ι k → R) :
    coboundary e k (fun c ↦ u ⟨c.site + a, c.dirs⟩) =
      fun c ↦ coboundary e k u ⟨c.site + a, c.dirs⟩ :=
  coboundary_comp (φ := fun x ↦ x + a) (fun x i ↦ add_right_comm x (e i) a) u

variable (e k) in
/-- The translate `z ∘ τ_a` of a closed integer cochain: closed by `coboundary_translate`. -/
def translateCocycle (a : X) (z : cocycles ℤ e (k + 1)) : cocycles ℤ e (k + 1) :=
  ⟨fun c ↦ (z : CubicalCell X ι (k + 1) → ℤ) ⟨c.site + a, c.dirs⟩, by
    rw [mem_cocycles_iff, coboundary_translate, mem_cocycles_iff.1 z.2]
    rfl⟩

omit [Fintype X] in
@[simp]
theorem coe_translateCocycle_apply (a : X) (z : cocycles ℤ e (k + 1))
    (c : CubicalCell X ι (k + 1)) :
    (translateCocycle e k a z : CubicalCell X ι (k + 1) → ℤ) c =
      (z : CubicalCell X ι (k + 1) → ℤ) ⟨c.site + a, c.dirs⟩ :=
  rfl

omit [Fintype X] in
@[simp]
theorem translateCocycle_neg_translateCocycle (a : X) (z : cocycles ℤ e (k + 1)) :
    translateCocycle e k (-a) (translateCocycle e k a z) = z :=
  Subtype.ext (funext fun c ↦ by simp)

omit [Fintype X] in
@[simp]
theorem translateCocycle_translateCocycle_neg (a : X) (z : cocycles ℤ e (k + 1)) :
    translateCocycle e k a (translateCocycle e k (-a) z) = z :=
  Subtype.ext (funext fun c ↦ by simp)

variable (e k) in
/-- **The translation by `a`** of the representatives: `(A, z) ↦ (A ∘ τ_a, z ∘ τ_a)`, `τ_a` the
translation `x + [0,1]^I ↦ x + a + [0,1]^I` of the cells. -/
def translateRep (a : X) :
    ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) ≃+
      ((CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) where
  toFun q := (fun c ↦ q.1 ⟨c.site + a, c.dirs⟩, translateCocycle e k a q.2)
  invFun q := (fun c ↦ q.1 ⟨c.site + -a, c.dirs⟩, translateCocycle e k (-a) q.2)
  left_inv q := Prod.ext (funext fun c ↦ by simp) (by simp)
  right_inv q := Prod.ext (funext fun c ↦ by simp) (by simp)
  map_add' _ _ := Prod.ext rfl (Subtype.ext rfl)

omit [Fintype X] in
@[simp]
theorem translateRep_apply (a : X) (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    translateRep e k a q = (fun c ↦ q.1 ⟨c.site + a, c.dirs⟩, translateCocycle e k a q.2) :=
  rfl

omit [Fintype X] in
@[simp]
theorem translateRep_symm (a : X) : (translateRep e k a).symm = translateRep e k (-a) :=
  AddEquiv.ext fun _ ↦ rfl

omit [Fintype X] in
/-- The translate of an integer shift is the integer shift of the translate. -/
theorem translateRep_integerShift (a : X) (n : CubicalCell X ι k → ℤ) :
    translateRep e k a (integerShift e r k n) =
      integerShift e r k fun c ↦ n ⟨c.site + a, c.dirs⟩ := by
  refine Prod.ext (funext fun c ↦ by simp) (Subtype.ext (funext fun c ↦ ?_))
  simp only [translateRep_apply, coe_translateCocycle_apply, integerShift_apply,
    NegMemClass.coe_neg, Pi.neg_apply, coboundary_translate]

omit [Fintype X] in
theorem translateRep_mem_range_iff (a : X) (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    translateRep e k a q ∈ (integerShift e r k).range ↔ q ∈ (integerShift e r k).range := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun c ↦ n ⟨c.site + -a, c.dirs⟩, ?_⟩
    rw [← (translateRep e k a).symm_apply_apply q, ← hn, translateRep_symm,
      translateRep_integerShift]
  · rintro ⟨n, rfl⟩
    exact ⟨_, (translateRep_integerShift a n).symm⟩

/-- **The translations preserve Lebesgue × counting measure**: they permute the cochain
coordinates. -/
theorem measurePreserving_translateRep (a : X) :
    MeasurePreserving (translateRep e k a)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod Measure.count)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod Measure.count) := by
  let T : CubicalCell X ι k ≃ CubicalCell X ι k :=
    ⟨fun c ↦ ⟨c.site + -a, c.dirs⟩, fun c ↦ ⟨c.site + a, c.dirs⟩, fun c ↦ by simp,
      fun c ↦ by simp⟩
  have hA : MeasurePreserving
      (fun (A : CubicalCell X ι k → ℝ) (c : CubicalCell X ι k) ↦ A ⟨c.site + a, c.dirs⟩)
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : CubicalCell X ι k ↦ ℝ) T).congr
      (continuous_pi fun c ↦ continuous_apply _).measurable (ae_of_all _ fun A ↦ funext fun c ↦ by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, T])
  have hz : Function.Bijective (translateCocycle e k a) :=
    ⟨Function.LeftInverse.injective (translateCocycle_neg_translateCocycle a),
      Function.RightInverse.surjective (translateCocycle_translateCocycle_neg a)⟩
  exact hA.prod (measurePreserving_count Measurable.of_discrete hz)

omit [Fintype X] in
variable (e r k) in
/-- **The translation by `a`** of the configurations: `(A, z) ↦ (A ∘ τ_a, z ∘ τ_a)`. -/
def translate (a : X) : Configuration e r k →+ Configuration e r k :=
  QuotientAddGroup.map _ _ (translateRep e k a).toAddMonoidHom fun q hq ↦
    (translateRep_mem_range_iff a q).2 hq

omit [Fintype X] in
@[simp]
theorem translate_mk (a : X) (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    translate e r k a (q : Configuration e r k) = (translateRep e k a q : Configuration e r k) :=
  rfl

omit [Fintype X] in
/-- **The field strength of a translate is the translate of the field strength.** -/
theorem fieldStrength_translate (a : X) (c : Configuration e r k) :
    fieldStrength e r k (translate e r k a c) =
      fun σ ↦ fieldStrength e r k c ⟨σ.site + a, σ.dirs⟩ := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [translate_mk, fieldStrength_mk, fieldStrength_mk,
      show (translateRep e k a q).1 = fun c ↦ q.1 ⟨c.site + a, c.dirs⟩ from rfl,
      coboundary_translate]
    rfl

omit [Fintype X] in
/-- The phases of a translate are the translated phases. -/
theorem phase_translate (a : X) (c : Configuration e r k) :
    phase e r k (translate e r k a c) = fun b ↦ phase e r k c ⟨b.site + a, b.dirs⟩ := by
  induction c using QuotientAddGroup.induction_on with
  | H q => rfl

/-- **The translations of the lattice preserve the configuration measure.** -/
theorem measurePreserving_translate (hr : 0 < r) (a : X) :
    MeasurePreserving (translate e r k a) volume volume :=
  measurePreserving_of_mk_eq hr (translateRep e k a) (measurePreserving_translateRep a)
    (translateRep_mem_range_iff a) 0 fun q ↦ by simp

end AbelianGauge
