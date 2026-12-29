/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FluxSector
public import GibbsMeasure.Model.AbelianGauge.ZeroFlux
public import GibbsMeasure.Model.AbelianGauge.FibreDensity
public import GibbsMeasure.Model.AbelianGauge.SliceOperator
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompMeasurableEquiv

/-!
# The flux-sector splitting of the configurations of a product torus

On the product torus `∏ ℤ/nᵢ` the configurations `Configuration e r k` (real `k`-cochains and
closed integer `(k + 1)`-cochains modulo the integer shifts) split into their flux sectors
(`fluxSector`, the periods of the integer flux) and, inside each sector, the real cochains modulo
the **closed shifts** `r Z^k(ℤ)`. A section `s` of the sectors (closed integer cochains with
prescribed periods; the seam cochains `seamSection`, or `k 1_{σ₀}` for one cell `σ₀` in top
degree) makes this a group isomorphism

`(P → ℤ) × (C^k(ℝ) ⧸ r Z^k(ℤ)) ≃ Configuration`, `(w, [A]) ↦ [A, s w]` (`sectorEquiv`),

with field strength `d A + r s(w)` (`fieldStrength_sectorEquiv`) and flux sector `w`
(`fluxSector_sectorEquiv`). In degree `1` on a time slice `Σ` of `C(n₁, n₂, n₃)` this is the
σ₀-unfolded slice of [LP1, §5.1]: `A₀ ∈ ℝ^{Σ¹}/Γ_s`, `Γ_s = r_q(ℤ^{Σ¹} ∩ ker d_s)`, flux
`k ∈ ℤ`, magnetic curvature `d_s A₀ + r_q k 1_{σ₀}` ([LP1, eq:slab-unfolded-curvatures]).

## Main definitions

* `AbelianGauge.closedShifts e r k`: the closed shifts `r Z^k(ℤ)` as a subgroup of the real
  `k`-cochains; `AbelianGauge.ClosedShiftQuotient e r k` the quotient, with the measure induced by
  Lebesgue measure (`volume`, from the unfolded fundamental domain of `ZeroFlux`).
* `AbelianGauge.seamSection n k`: the seam cochains as a section of the flux sectors;
  `AbelianGauge.cellSection n hι σ₀`: in top degree, the multiples of one cell `σ₀` (LP1's
  `k 1_{σ₀}`, for any `σ₀`, e.g. a plaquette of a free column).
* `AbelianGauge.sectorMeasurableEquiv s hs`: the splitting as a measurable equivalence;
  `AbelianGauge.sectorL2Equiv s hs I hr`: the induced unitary between the slice Hilbert space
  `L²(Configuration × I)` and LP1's σ₀-unfolded `L²(((P → ℤ) × C^k(ℝ)/r Z^k(ℤ)) × I)`.
* `AbelianGauge.sectorEquiv s hs`: the splitting.

## Main results

* `AbelianGauge.realShift_eq_zero_iff`: the real translations vanish exactly on the closed
  shifts.
* `AbelianGauge.isAddFundamentalDomain_closedShifts`,
  `AbelianGauge.addQuotientMeasureEqMeasurePreimage_closedShifts`: the measure of the quotient
  is the quotient of Lebesgue measure, for every fundamental domain.
* `AbelianGauge.sectorEquiv_apply_mk`, `AbelianGauge.fieldStrength_sectorEquiv`,
  `AbelianGauge.fluxSector_sectorEquiv`.
* `AbelianGauge.measurePreserving_sectorEquiv`: counting measure on the sectors times the quotient
  measure goes to the measure of the configurations (`lintegral_eq_tsum` reindexed by
  `cocycleSplit`, and the unfolded fundamental domain).
* `AbelianGauge.periods_seamSection`, `AbelianGauge.periods_cellSection`: the witnesses of the
  section hypothesis.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 (subsec:slab-coordinate-trace), eq:slab-unfolded-curvatures.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped Pointwise

namespace AbelianGauge

/-! ### The closed shifts and their quotient -/

section Closed

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

variable (e r k) in
/-- **The closed shifts** `r Z^k(ℤ)`: the shifts `r m` of the real `k`-cochains with `d (r m) = 0`,
as a subgroup of the real `k`-cochains. -/
def closedShifts : AddSubgroup (CubicalCell X ι k → ℝ) :=
  (closedShiftLattice e r k).map (shiftLattice X ι r k).subtype

omit [Fintype X] in
theorem mem_closedShifts {A : CubicalCell X ι k → ℝ} :
    A ∈ closedShifts e r k ↔ A ∈ shiftLattice X ι r k ∧ coboundary e k A = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.2, hg⟩
  · rintro ⟨hA, hd⟩
    exact ⟨⟨A, hA⟩, hd, rfl⟩

omit [Fintype X] in
/-- **The real translations vanish exactly on the closed shifts**: `[A, 0] = 0` if and only if
`A = r m` with `d m = 0`. -/
theorem realShift_eq_zero_iff {A : CubicalCell X ι k → ℝ} :
    realShift e r k A = 0 ↔ A ∈ closedShifts e r k := by
  rw [realShift_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, mem_closedShifts,
    mem_shiftLattice]
  constructor
  · rintro ⟨m, hm⟩
    have h1 := congrArg Prod.fst hm
    have h2 := congrArg (fun p ↦ ((p.2 : cocycles ℤ e (k + 1)) :
      CubicalCell X ι (k + 1) → ℤ)) hm
    simp only [integerShift_apply, NegMemClass.coe_neg, neg_eq_zero, ZeroMemClass.coe_zero]
      at h1 h2
    refine ⟨⟨m, h1⟩, ?_⟩
    rw [← h1, coboundary_mul_intCast, h2]
    funext σ
    simp
  · rintro ⟨⟨m, rfl⟩, hd⟩
    rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨0, Prod.ext (by simp [integerShift_apply])
        (Subtype.ext (by simp [integerShift_apply]))⟩
    · refine ⟨m, Prod.ext rfl (Subtype.ext ?_)⟩
      rw [coboundary_mul_intCast] at hd
      have hm : coboundary e k m = 0 := funext fun σ ↦ by
        have := congrFun hd σ
        simp only [Pi.zero_apply, mul_eq_zero, hr, false_or, Int.cast_eq_zero] at this
        exact this
      simp [integerShift_apply, hm]

variable (e r k) in
/-- **The real cochains modulo the closed shifts**, `C^k(ℝ) ⧸ r Z^k(ℤ)`: the configurations of the
trivial flux sector (`sectorEquiv`); in degree `1` on a time slice, LP1's `ℝ^{Σ¹}/Γ_s`. -/
abbrev ClosedShiftQuotient := (CubicalCell X ι k → ℝ) ⧸ closedShifts e r k

variable (e r k) in
/-- The unfolded fundamental domain `⋃_z ([0, r)^{k-cells} + r k_z)` of the closed shifts
(`isAddFundamentalDomain_iUnion_exactFluxRep`). -/
def closedShiftDomain : Set (CubicalCell X ι k → ℝ) :=
  ⋃ z, exactFluxRep e r k z +ᵥ univ.pi fun _ : CubicalCell X ι k ↦ Ico 0 r

/-- The measure of the quotient by the closed shifts: Lebesgue measure on the unfolded fundamental
domain, carried to the quotient. By `addQuotientMeasureEqMeasurePreimage_closedShifts` it is the
quotient of Lebesgue measure for every fundamental domain. -/
noncomputable instance : MeasureSpace (ClosedShiftQuotient e r k) where
  volume := (volume.restrict (closedShiftDomain e r k)).map QuotientAddGroup.mk

theorem volume_closedShiftQuotient_eq :
    (volume : Measure (ClosedShiftQuotient e r k)) =
      (volume.restrict (closedShiftDomain e r k)).map QuotientAddGroup.mk :=
  rfl

instance : SFinite (volume : Measure (ClosedShiftQuotient e r k)) := by
  rw [volume_closedShiftQuotient_eq]
  infer_instance

/-- **The unfolded domain is a fundamental domain of the closed shifts**, acting by translation. -/
theorem isAddFundamentalDomain_closedShifts (hr : 0 < r) :
    IsAddFundamentalDomain (closedShifts e r k).op (closedShiftDomain e r k) := by
  have h := isAddFundamentalDomain_iUnion_exactFluxRep (e := e) (k := k) hr
  set φ : closedShiftLattice e r k → (closedShifts e r k).op := fun g ↦
    ⟨AddOpposite.op ((g : shiftLattice X ι r k) : CubicalCell X ι k → ℝ),
      AddSubgroup.mem_op.2 ⟨g, g.2, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun g g' hgg ↦ ?_, fun g ↦ ?_⟩
    · have := congrArg (fun x : (closedShifts e r k).op ↦
        AddOpposite.unop (x : (CubicalCell X ι k → ℝ)ᵃᵒᵖ)) hgg
      exact Subtype.ext (Subtype.ext this)
    · obtain ⟨g', hg', hgg'⟩ := AddSubgroup.mem_op.1 g.2
      refine ⟨⟨g', hg'⟩, Subtype.ext ?_⟩
      change AddOpposite.op ((g' : shiftLattice X ι r k) : CubicalCell X ι k → ℝ) = (g : _)
      rw [← AddOpposite.op_unop (g : (CubicalCell X ι k → ℝ)ᵃᵒᵖ), ← hgg']
      rfl
  have h' := h.preimage_of_equiv (f := id) (Measure.QuasiMeasurePreserving.id _) hφ
    fun g x ↦ by
      change x + ((g : shiftLattice X ι r k) : CubicalCell X ι k → ℝ) =
        ((g : shiftLattice X ι r k) : CubicalCell X ι k → ℝ) + x
      exact add_comm _ _
  rwa [Set.preimage_id] at h'

omit [Fintype X] in
instance instCountableClosedShifts [Finite X] : Countable (closedShifts e r k) := by
  have : Countable (closedShiftLattice e r k) := Subtype.countable
  exact Function.Surjective.countable (f := fun g : closedShiftLattice e r k ↦
    (⟨g, g, g.2, rfl⟩ : closedShifts e r k)) fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩

/-- **The measure of the quotient is the quotient of Lebesgue measure**, for every fundamental
domain of the closed shifts. -/
theorem addQuotientMeasureEqMeasurePreimage_closedShifts (hr : 0 < r) :
    AddQuotientMeasureEqMeasurePreimage (volume : Measure (CubicalCell X ι k → ℝ))
      (volume : Measure (ClosedShiftQuotient e r k)) := by
  have : Countable (closedShifts e r k).op :=
    Function.Surjective.countable (f := fun g : closedShifts e r k ↦
      (⟨AddOpposite.op (g : CubicalCell X ι k → ℝ), AddSubgroup.mem_op.2 g.2⟩ :
        (closedShifts e r k).op))
      fun g ↦ ⟨⟨AddOpposite.unop (g : _), AddSubgroup.mem_op.1 g.2⟩, Subtype.ext rfl⟩
  exact (isAddFundamentalDomain_closedShifts hr).addQuotientMeasureEqMeasurePreimage rfl

end Closed

/-! ### The splitting by flux sectors -/

section Sector

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}

variable (n k) in
/-- **The seam section of the flux sectors**: the seam cochain of `w`, closed with periods `w`
(`periods_seamSection`). -/
def seamSection : (Set.powersetCard ι (k + 1) → ℤ) →+
    cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) where
  toFun w := ⟨seam w, mem_cocycles_iff.2 (coboundary_seam w)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem periods_seamSection (w : Set.powersetCard ι (k + 1) → ℤ) :
    periods 0 ((seamSection n k w : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))
      (k + 1)) : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w :=
  periods_seam 0 w

variable (r) in
/-- The splitting map `(w, [A]) ↦ [A, s w]`. -/
def sectorHom (s : (Set.powersetCard ι (k + 1) → ℤ) →+
      cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)) :
    (Set.powersetCard ι (k + 1) → ℤ) ×
        ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k →+
      Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k :=
  AddMonoidHom.coprod (P := Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)
    ((QuotientAddGroup.mk' (integerShift (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r
      k).range).comp ((AddMonoidHom.inr _ _).comp s))
    (QuotientAddGroup.lift (closedShifts (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)
      (realShift (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) fun _ hA ↦ by
        exact AddMonoidHom.mem_ker.2 (realShift_eq_zero_iff.2 hA))

variable (s : (Set.powersetCard ι (k + 1) → ℤ) →+
    cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1))

omit [∀ i, NeZero (n i)] in
theorem sectorHom_apply_mk (w : Set.powersetCard ι (k + 1) → ℤ)
    (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    sectorHom r s (w, (A : ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))
      r k)) = ((A, s w) : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) := by
  change ((((0 : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ), s w) :
    Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)) +
      realShift (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k A = _
  rw [realShift_apply, ← QuotientAddGroup.mk_add]
  congr 1
  exact Prod.ext (zero_add A) (add_zero _)

variable (hs : ∀ w, periods 0 ((s w : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i)))
    (k + 1)) : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w)

include hs in
/-- **A closed integer cochain is an exact one plus the section of its periods.** -/
theorem exists_eq_coboundary_add_section
    (z : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)) :
    ∃ v : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ,
      (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) =
        coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k v +
          (s (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)) :
            CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) := by
  set w := periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)
  have hc : (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) -
      (s w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) ∈
        cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1) :=
    sub_mem z.2 (s w).2
  have hp : periods 0 ((z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) -
      (s w : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)) = 0 := by
    rw [map_sub, hs, sub_self]
  obtain ⟨v, hv⟩ := LinearMap.mem_range.1 ((mem_coboundaries_iff_periods_eq_zero hc).2 hp)
  simp only [coboundaryₗ_apply] at hv
  exact ⟨v, by rw [hv, sub_add_cancel]⟩

include hs in
theorem bijective_sectorHom : Function.Bijective (sectorHom r s) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨w, q⟩ hq ↦ ?_, fun c ↦ ?_⟩
  · induction q using QuotientAddGroup.induction_on with
    | H A =>
      rw [sectorHom_apply_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at hq
      obtain ⟨m, hm⟩ := hq
      have h1 := congrArg Prod.fst hm
      have h2 := congrArg (fun p ↦ ((p.2 : cocycles ℤ (fun i : ι ↦
        (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)) : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) →
          ℤ)) hm
      simp only [integerShift_apply, NegMemClass.coe_neg] at h1 h2
      have hw : w = 0 := by
        rw [← hs w, ← h2, map_neg, periods_coboundary, neg_zero]
      subst hw
      have hm0 : coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k m = 0 := by
        rw [map_zero, ZeroMemClass.coe_zero, neg_eq_zero] at h2
        exact h2
      refine Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 (mem_closedShifts.2
        ⟨mem_shiftLattice.2 ⟨m, h1⟩, ?_⟩))
      rw [← h1, coboundary_mul_intCast, hm0]
      funext σ
      simp
  · induction c using QuotientAddGroup.induction_on with
    | H p =>
      obtain ⟨A, z⟩ := p
      obtain ⟨v, hv⟩ := exists_eq_coboundary_add_section s hs z
      set w := periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)
      refine ⟨(w, ((A + fun b ↦ r * (v b : ℝ) : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
          ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k)), ?_⟩
      rw [sectorHom_apply_mk, QuotientAddGroup.eq]
      refine ⟨-v, Prod.ext ?_ (Subtype.ext ?_)⟩
      · funext b
        simp only [integerShift_apply, Pi.neg_apply, Int.cast_neg, Prod.fst_add, Prod.fst_neg,
          Pi.add_apply]
        ring
      · funext σ
        have hσ := congrFun hv σ
        simp only [integerShift_apply, map_neg, neg_neg, Prod.snd_add, Prod.snd_neg,
          Submodule.coe_add, NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply] at hσ ⊢
        rw [hσ]
        ring

/-- **The splitting of the configurations by flux sectors**: `(w, [A]) ↦ [A, s w]`, for a section
`s` of the sectors, the σ₀-unfolded slice configurations of [LP1, §5.1]. -/
def sectorEquiv : (Set.powersetCard ι (k + 1) → ℤ) ×
      ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k ≃+
    Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k :=
  AddEquiv.ofBijective (sectorHom r s) (bijective_sectorHom s hs)

theorem sectorEquiv_apply_mk (w : Set.powersetCard ι (k + 1) → ℤ)
    (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    sectorEquiv s hs (w, (A : ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 :
      ∀ i, ZMod (n i))) r k)) =
      ((A, s w) : Configuration (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :=
  sectorHom_apply_mk s w A

/-- **The field strength of the split configurations** ([LP1, eq:slab-unfolded-curvatures], the
magnetic part in degree `1`): `F = d A + r s(w)`. -/
theorem fieldStrength_sectorEquiv (w : Set.powersetCard ι (k + 1) → ℤ)
    (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    fieldStrength _ r k (sectorEquiv s hs (w, (A : ClosedShiftQuotient (fun i : ι ↦
      (Pi.single i 1 : ∀ i, ZMod (n i))) r k))) =
      coboundary (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) k A + fun σ ↦
        r * ((s w : cocycles ℤ (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) (k + 1)) :
          CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) σ := by
  rw [sectorEquiv_apply_mk, fieldStrength_mk]

/-- **The split configuration of `(w, q)` has flux sector `w`.** -/
theorem fluxSector_sectorEquiv (p : (Set.powersetCard ι (k + 1) → ℤ) ×
    ClosedShiftQuotient (fun i : ι ↦ (Pi.single i 1 : ∀ i, ZMod (n i))) r k) :
    fluxSector n r k (sectorEquiv s hs p) = p.1 := by
  obtain ⟨w, q⟩ := p
  induction q using QuotientAddGroup.induction_on with
  | H A => rw [sectorEquiv_apply_mk, fluxSector_mk, hs]

end Sector

/-! ### The measure of the splitting -/

section Measure

variable (n) in
/-- The unit steps `eᵢ = Pi.single i 1` of the product torus `∏ ℤ/nᵢ`. -/
abbrev torusSteps {ι : Type*} [DecidableEq ι] (n : ι → ℕ) : ι → ∀ i, ZMod (n i) :=
  fun i ↦ Pi.single i 1

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}

variable (s : (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w)

/-- The inverse of the splitting on a representative `(A, z)` with `z = d v + s(periods z)`. -/
theorem sectorEquiv_symm_mk (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ)
    (z : cocycles ℤ (torusSteps n) (k + 1)) {v : CubicalCell (∀ i, ZMod (n i)) ι k → ℤ}
    (hv : (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = coboundary (torusSteps n) k v +
      (s (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)) :
        CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)) :
    (sectorEquiv s hs).symm ((A, z) : Configuration (torusSteps n) r k) =
      (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ),
        ((A + fun b ↦ r * (v b : ℝ) : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
          ClosedShiftQuotient (torusSteps n) r k)) := by
  rw [AddEquiv.symm_apply_eq, sectorEquiv_apply_mk, QuotientAddGroup.eq]
  refine ⟨v, Prod.ext ?_ (Subtype.ext ?_)⟩
  · funext b
    simp only [integerShift_apply, Prod.fst_add, Prod.fst_neg, Pi.add_apply, Pi.neg_apply]
    ring
  · funext σ
    have hσ := congrFun hv σ
    simp only [integerShift_apply, Prod.snd_add, Prod.snd_neg, Submodule.coe_add,
      NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply] at hσ ⊢
    rw [hσ]
    ring

theorem measurable_sectorEquiv : Measurable (sectorEquiv (r := r) s hs) := by
  refine measurable_from_prod_countable_right fun w ↦ measurable_from_quotient.2 ?_
  have h : (fun q : ClosedShiftQuotient (torusSteps n) r k ↦ sectorEquiv s hs (w, q)) ∘
      Quotient.mk'' =
      fun A ↦ ((A, s w) : Configuration (torusSteps n) r k) :=
    funext fun A ↦ sectorEquiv_apply_mk s hs w A
  rw [h]
  exact measurable_mk.comp (measurable_id.prodMk measurable_const)

theorem measurable_sectorEquiv_symm : Measurable (sectorEquiv (r := r) s hs).symm := by
  refine measurable_from_quotient.2 (measurable_from_prod_countable_left fun z ↦ ?_)
  obtain ⟨v, hv⟩ := exists_eq_coboundary_add_section s hs z
  have h : (fun A ↦ ((sectorEquiv (r := r) s hs).symm ∘ Quotient.mk'') (A, z)) =
      fun A ↦ (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ),
        ((A + fun b ↦ r * (v b : ℝ) : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
          ClosedShiftQuotient (torusSteps n) r k)) :=
    funext fun A ↦ sectorEquiv_symm_mk s hs A z hv
  rw [h]
  exact measurable_const.prodMk (measurable_quotient_mk''.comp (measurable_id.add_const _))

variable (r) in
/-- **The σ₀-unfolded representative of a configuration**: for `c = [A, z]` in its box
representative and `z = d v + s(periods z)`, the real cochain `A + r v`, so that
`c = [A + r v, s(w)]` with `w = periods z` (`sectorEquiv_symm_eq_sectorRep`). It is measurable
(`measurable_sectorRep`), a measurable lift of the σ₀-unfolded slices on which the insertions are
read ([LP1, proof of prop:diag-coordinate-insertions]). -/
noncomputable def sectorRep (c : Configuration (torusSteps n) r k) :
    CubicalCell (∀ i, ZMod (n i)) ι k → ℝ :=
  (boxRep (torusSteps n) r k c).1 + fun b ↦
    r * (Classical.choose (exists_eq_coboundary_add_section s hs (boxRep (torusSteps n) r k c).2)
      b : ℝ)

/-- **The σ₀-unfolded representative splits the configuration**:
`(sectorEquiv s).symm c = (periods z, [sectorRep c])`. -/
theorem sectorEquiv_symm_eq_sectorRep (c : Configuration (torusSteps n) r k) :
    (sectorEquiv s hs).symm c = (periods 0 ((boxRep (torusSteps n) r k c).2 :
      CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ),
      (sectorRep r s hs c : ClosedShiftQuotient (torusSteps n) r k)) := by
  conv_lhs => rw [← mk_boxRep (e := torusSteps n) (r := r) (k := k) c]
  exact sectorEquiv_symm_mk s hs _ _
    (Classical.choose_spec (exists_eq_coboundary_add_section s hs (boxRep _ r k c).2))

theorem measurable_sectorRep (hr : r ≠ 0) : Measurable (sectorRep r s hs) := by
  have hb := measurable_boxRep (e := torusSteps n) (k := k) hr
  refine (measurable_fst.comp hb).add (measurable_pi_iff.2 fun b ↦ measurable_const.mul ?_)
  exact (measurable_of_countable (fun z : cocycles ℤ (torusSteps n) (k + 1) ↦
    ((Classical.choose (exists_eq_coboundary_add_section s hs z) b : ℤ) : ℝ))).comp
      (measurable_snd.comp hb)

/-- **The splitting as a measurable equivalence.** -/
def sectorMeasurableEquiv :
    (Set.powersetCard ι (k + 1) → ℤ) × ClosedShiftQuotient (torusSteps n) r k ≃ᵐ
    Configuration (torusSteps n) r k where
  toEquiv := (sectorEquiv s hs).toEquiv
  measurable_toFun := measurable_sectorEquiv s hs
  measurable_invFun := measurable_sectorEquiv_symm s hs

omit [∀ i, NeZero (n i)] in
/-- A shifted box `r k_b +ᵥ A` with flux `z` is the box point `A` with flux `z + b`. -/
theorem mk_exactFluxRep_vadd (b : coboundaries ℤ (torusSteps n) (k + 1))
    (A : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) (z : cocycles ℤ (torusSteps n) (k + 1)) :
    ((exactFluxRep (torusSteps n) r k b +ᵥ A, z) : Configuration (torusSteps n) r k) =
      ((A, z + ⟨b, coboundaries_le_cocycles b.2⟩) : Configuration (torusSteps n) r k) := by
  rw [QuotientAddGroup.eq]
  refine ⟨-(exists_coboundary_eq b).choose, Prod.ext ?_ (Subtype.ext ?_)⟩
  · funext x
    change r * ((-(exists_coboundary_eq b).choose x : ℤ) : ℝ) =
      -(((exactFluxRep (torusSteps n) r k b :
      shiftLattice _ ι r k) : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) x + A x) + A x
    simp only [exactFluxRep, Int.cast_neg]
    ring
  · have hb := (exists_coboundary_eq b).choose_spec
    simp only [integerShift_apply, map_neg, neg_neg, Prod.snd_add, Prod.snd_neg,
      Submodule.coe_add, NegMemClass.coe_neg, hb]
    abel

/-- **The closed integer cochains split as sectors plus exact ones**: `z ↦ (periods z, z - s(periods
z))`, with inverse `(w, b) ↦ s w + b`. -/
def cocycleSplit : cocycles ℤ (torusSteps n) (k + 1) ≃ (Set.powersetCard ι (k + 1) → ℤ) ×
    coboundaries ℤ (torusSteps n) (k + 1) where
  toFun z := (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ),
    ⟨(z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) -
      (s (periods 0 (z : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)) :
        CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ),
      (mem_coboundaries_iff_periods_eq_zero (sub_mem z.2 (s _).2)).2
        (by rw [map_sub, hs, sub_self])⟩)
  invFun p := s p.1 + ⟨p.2, coboundaries_le_cocycles p.2.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv p := by
    obtain ⟨w, b⟩ := p
    have hw : periods 0 (((s w + ⟨b, coboundaries_le_cocycles b.2⟩ :
        cocycles ℤ (torusSteps n) (k + 1))) :
        CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w := by
      rw [Submodule.coe_add, map_add, hs, periods_eq_zero_of_mem_coboundaries 0 b.2, add_zero]
    refine Prod.ext hw (Subtype.ext ?_)
    simp only [hw]
    simp

/-- **The splitting preserves the measures**: counting measure on the sectors times the quotient
measure on `C^k(ℝ) ⧸ r Z^k(ℤ)` goes to the measure of the configurations. -/
theorem measurePreserving_sectorEquiv (hr : 0 < r) :
    MeasurePreserving (sectorEquiv (r := r) s hs) (Measure.count.prod volume) volume := by
  refine ⟨measurable_sectorEquiv s hs, Measure.ext_of_lintegral _ fun Φ hΦ ↦ ?_⟩
  have hm : Measurable (Φ ∘ sectorEquiv (r := r) s hs) := hΦ.comp (measurable_sectorEquiv s hs)
  rw [lintegral_map hΦ (measurable_sectorEquiv s hs), lintegral_eq_tsum hΦ,
    lintegral_prod (fun p ↦ Φ (sectorEquiv s hs p)) hm.aemeasurable, lintegral_count,
    ← (cocycleSplit s hs).symm.tsum_eq, ENNReal.tsum_prod']
  have hq : Measurable (QuotientAddGroup.mk : (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) →
      ClosedShiftQuotient (torusSteps n) r k) := measurable_quotient_mk''
  refine tsum_congr fun w ↦ ?_
  rw [volume_closedShiftQuotient_eq, lintegral_map (f := fun y ↦ Φ (sectorEquiv s hs (w, y)))
      (hm.comp measurable_prodMk_left) hq, closedShiftDomain,
    (isAddFundamentalDomain_shiftLattice hr).setLIntegral_iUnion_vadd_eq_tsum
      (IsAddFundamentalDomain.injective_of_existsUnique_sub_mem
        (existsUnique_sub_exactFluxRep_mem hr.ne'))]
  refine tsum_congr fun b ↦ setLIntegral_congr_fun_ae ?_ (ae_of_all _ fun A _ ↦ ?_)
  · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  · change Φ (sectorEquiv s hs (w, ((exactFluxRep (torusSteps n) r k b +ᵥ A :
      CubicalCell _ ι k → ℝ) :
      ClosedShiftQuotient (torusSteps n) r k))) = _
    rw [sectorEquiv_apply_mk, mk_exactFluxRep_vadd]
    rfl

/-! ### The slice Hilbert spaces -/

variable (n r k) in
/-- **The measure of the σ₀-unfolded slice space** `H = ⊕_w L²(C^k(ℝ) ⧸ r Z^k(ℤ); ℂ^I)`
([LP1, §5.1], `H^l` for the link-plane modes `I`): counting measure on the flux sectors, the
quotient measure, and counting measure on the modes. -/
abbrev sectorSliceMeasure (I : Type*) [MeasurableSpace I] :
    Measure (((Set.powersetCard ι (k + 1) → ℤ) × ClosedShiftQuotient (torusSteps n) r k) × I) :=
  ((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
    (volume : Measure (ClosedShiftQuotient (torusSteps n) r k))).prod (Measure.count : Measure I)

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- **The σ₀-unfolded slice Hilbert space and the slice Hilbert space are unitarily equivalent**:
`L²(Configuration × I) ≃ L²(((P → ℤ) × C^k(ℝ)/r Z^k(ℤ)) × I)`, `Φ ↦ Φ ∘ (sectorEquiv × id)`; in
degree `1` on a time slice, LP1's `H = ⊕_k L²(ℝ^{Σ¹}/Γ_s; F)` with `F` the functions on the modes
`I`. -/
noncomputable def sectorL2Equiv (hr : 0 < r) :
    Lp ℂ 2 (sliceMeasure (torusSteps n) r k I) ≃ₗᵢ[ℂ] Lp ℂ 2 (sectorSliceMeasure n r k I) :=
  Lp.compMeasurableEquivₗᵢ ℂ ((sectorMeasurableEquiv s hs).prodCongr (MeasurableEquiv.refl I))
    ((measurePreserving_sectorEquiv s hs hr).prod (MeasurePreserving.id _))

omit [MeasurableSingletonClass I] in
theorem coeFn_sectorL2Equiv (hr : 0 < r) (f : Lp ℂ 2 (sliceMeasure (torusSteps n) r k I)) :
    sectorL2Equiv s hs I hr f =ᵐ[sectorSliceMeasure n r k I]
      fun p ↦ f (sectorEquiv s hs p.1, p.2) :=
  Lp.coeFn_compMeasurableEquivₗᵢ ℂ _ _ f

end Measure

/-! ### One cell in top degree -/

section Cell

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

omit [LinearOrder ι] in
/-- In top degree the only set of directions is the whole index set. -/
theorem powersetCard_coe_eq_univ (hι : Fintype.card ι = k + 1)
    (I : Set.powersetCard ι (k + 1)) : (I : Finset ι) = Finset.univ :=
  Finset.eq_univ_of_card _ ((Set.powersetCard.card_eq I).trans hι.symm)

omit [∀ i, NeZero (n i)] in
/-- **In top degree every cochain is closed.** -/
theorem coboundary_eq_zero_of_card_eq (hι : Fintype.card ι = k + 1)
    (u : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) :
    coboundary (torusSteps n) (k + 1) u = 0 := by
  funext c
  have h1 := Set.powersetCard.card_eq c.dirs
  have h2 := Finset.card_le_univ (c.dirs : Finset ι)
  omega

variable (n) in
/-- **The multiples of one cell `σ₀` in top degree** (`card ι = k + 1`), a section of the flux
sectors: `w ↦ w(σ₀.dirs) 1_{σ₀}`, LP1's `k 1_{σ₀}` (`periods_cellSection`). -/
def cellSection (hι : Fintype.card ι = k + 1) (σ₀ : CubicalCell (∀ i, ZMod (n i)) ι (k + 1)) :
    (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1) where
  toFun w := ⟨Pi.single σ₀ (w σ₀.dirs),
    mem_cocycles_iff.2 (coboundary_eq_zero_of_card_eq hι _)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp [Pi.single_add])

theorem periods_cellSection (hι : Fintype.card ι = k + 1)
    (σ₀ : CubicalCell (∀ i, ZMod (n i)) ι (k + 1)) (w : Set.powersetCard ι (k + 1) → ℤ) :
    periods 0 ((cellSection n hι σ₀ w : cocycles ℤ (torusSteps n) (k + 1)) :
      CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w := by
  funext I
  have hI : I = σ₀.dirs := Subtype.ext ((powersetCard_coe_eq_univ hι I).trans
    (powersetCard_coe_eq_univ hι σ₀.dirs).symm)
  rw [periods_apply, Finset.sum_eq_single_of_mem σ₀.site
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi ↦
      absurd (powersetCard_coe_eq_univ hι I ▸ Finset.mem_univ i) hi⟩)]
  · change (Pi.single σ₀ (w σ₀.dirs) : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ)
      ⟨σ₀.site, I⟩ = w I
    rw [hI]
    exact Pi.single_eq_same (M := fun _ ↦ ℤ) σ₀ (w σ₀.dirs)
  · intro y _ hy
    change (Pi.single σ₀ (w σ₀.dirs) : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) ⟨y, I⟩ = 0
    exact Pi.single_eq_of_ne (fun h ↦ hy (congrArg CubicalCell.site h)) _

omit [∀ i, NeZero (n i)] in
/-- **The cell section vanishes off `σ₀`**: a family of insertions whose boxes avoid `σ₀` reads
the σ₀-unfolded slices at their representatives (the free column of [LP1,
prop:diag-coordinate-insertions], `liftRead_latticeInsKernel_eq_sectorEquiv`). -/
theorem cellSection_apply_of_ne (hι : Fintype.card ι = k + 1)
    {σ₀ σ : CubicalCell (∀ i, ZMod (n i)) ι (k + 1)} (h : σ ≠ σ₀)
    (w : Set.powersetCard ι (k + 1) → ℤ) :
    ((cellSection n hι σ₀ w : cocycles ℤ (torusSteps n) (k + 1)) :
      CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) σ = 0 :=
  Pi.single_eq_of_ne h _

end Cell

end AbelianGauge
