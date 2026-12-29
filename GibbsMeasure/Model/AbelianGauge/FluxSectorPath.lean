/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FluxSectorSplitting
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.CountEmbedding

/-!
# The σ₀-unfolded slice paths

On the product torus the electric fibre density between consecutive slices of a path of
configurations (`fibreDensity`, LP1's periodized electric kernel) vanishes when the two slices lie
in different flux sectors (`fibreDensity_eq_zero_of_fluxSector_ne_zero`): a slice path stays in one
flux sector. In the trivial sector it is the periodization over the closed shifts
`Γ_s = r Z^k(ℤ)`, `h^♯[x, 0] = ∑_{γ ∈ Γ_s} h(x + γ)` (`fibreDensity_realShift`). With a section `s`
of the sectors (`cellSection`: the multiples `w 1_{σ₀}` of one cell) the path integral of
`SlicePath` therefore runs over the **σ₀-unfolded paths** of [LP1, §5.1]: a flux sector `w`
(counting measure) and a path `t ↦ [A_t]` in `C^k(ℝ) ⧸ Γ_s`, with slices `[A_t, s(w)]`
(`sectorPath`), magnetic curvature `d A_t + r s(w)` and electric arguments
`A_{t+τ} - A_t - d a_t` periodized over `Γ_s` ([LP1, eq:slab-unfolded-curvatures]).

## Main definitions

* `AbelianGauge.quotientRealShift`: the trivial sector `C^k(ℝ) ⧸ r Z^k(ℤ) → Configuration`.
* `AbelianGauge.sectorPath`: the σ₀-unfolded paths `(w, t ↦ [A_t]) ↦ (t ↦ [A_t, s(w)])`;
  `AbelianGauge.sectorPathEquiv` the splitting of every slice of a path.

## Main results

* `fibreDensity_realShift`, `fibreDensity_quotientRealShift_sub` (and the complex forms): the
  trivial sector.
* `fibreDensity_eq_zero_of_fluxSector_ne_zero`, `exists_fluxSector_ne_of_notMem`,
  `prod_fibreDensity_eq_zero_of_notMem`: paths leaving their flux sector carry no weight.
* `sigmaFinite_volume_closedShiftQuotient`, `measurePreserving_sectorPathEquiv`,
  `restrict_range_sectorPath`: on the paths of one sector the path measure is the image of counting
  measure on the sectors times the quotient path measure.
* `lintegral_slicePath_eq_lintegral_sectorPath`, `integral_slicePath_eq_integral_sectorPath`, and
  on `T × ∏ ℤ/mᵢ` in degree `1`, `lintegral_eq_lintegral_sectorPath_slice`,
  `integral_eq_integral_sectorPath_slice`: **the configuration integral is the integral over the
  σ₀-unfolded paths** (Tonelli, Fubini).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 (subsec:slab-coordinate-trace), eq:slab-unfolded-curvatures.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

/-! ### The trivial flux sector -/

section Trivial

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

variable (e r k) in
/-- **The trivial flux sector** `C^k(ℝ) ⧸ r Z^k(ℤ) → Configuration`, `[A] ↦ [A, 0]`: the real
translations modulo their kernel, the closed shifts (`realShift_eq_zero_iff`). -/
def quotientRealShift : ClosedShiftQuotient e r k →+ Configuration e r k :=
  QuotientAddGroup.lift (closedShifts e r k) (realShift e r k) fun _ hA ↦
    AddMonoidHom.mem_ker.2 (realShift_eq_zero_iff.2 hA)

omit [Fintype X] in
@[simp]
theorem quotientRealShift_mk (A : CubicalCell X ι k → ℝ) :
    quotientRealShift e r k (A : ClosedShiftQuotient e r k) = realShift e r k A :=
  rfl

omit [Fintype X] in
theorem quotientRealShift_injective : Function.Injective (quotientRealShift e r k) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  induction q using QuotientAddGroup.induction_on with
  | H A => exact (QuotientAddGroup.eq_zero_iff A).2 (realShift_eq_zero_iff.1 hq)

variable (e r k) in
/-- The closed integer cochains parametrize the closed shifts, `m ↦ r m`, for `r ≠ 0`. -/
def closedShiftsEquiv (hr : r ≠ 0) :
    {m : CubicalCell X ι k → ℤ // coboundary e k m = 0} ≃ closedShifts e r k :=
  Equiv.ofBijective (fun m ↦ ⟨fun b ↦ r * (m.1 b : ℝ), mem_closedShifts.2
      ⟨mem_shiftLattice.2 ⟨m.1, rfl⟩, by rw [coboundary_mul_intCast, m.2]; funext σ; simp⟩⟩)
    ⟨fun m m' h ↦ Subtype.ext (funext fun b ↦ by
        have := congrFun (congrArg Subtype.val h) b
        exact_mod_cast mul_left_cancel₀ hr this),
      fun γ ↦ by
        obtain ⟨hγ, hd⟩ := mem_closedShifts.1 γ.2
        obtain ⟨m, hm⟩ := mem_shiftLattice.1 hγ
        refine ⟨⟨m, funext fun σ ↦ ?_⟩, Subtype.ext hm⟩
        have := congrFun hd σ
        rw [← hm, coboundary_mul_intCast] at this
        simp only [Pi.zero_apply, mul_eq_zero, hr, false_or, Int.cast_eq_zero] at this
        exact this⟩

omit [Fintype X] in
theorem closedShiftsEquiv_apply (hr : r ≠ 0)
    (m : {m : CubicalCell X ι k → ℤ // coboundary e k m = 0}) :
    ((closedShiftsEquiv e r k hr m : closedShifts e r k) : CubicalCell X ι k → ℝ) =
      fun b ↦ r * (m.1 b : ℝ) :=
  rfl

/-- **On the trivial sector the fibre density is the periodization over the closed shifts**:
`h^♯[x, 0] = ∑_{γ ∈ r Z^k(ℤ)} h(x + γ)` ([LP1, §5.1]: summing the winding vector periodizes the
electric kernels on `Γ_s`). -/
theorem fibreDensity_realShift (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (x : CubicalCell X ι k → ℝ) :
    fibreDensity e r k h (realShift e r k x) = ∑' γ : closedShifts e r k, h (x + γ) := by
  rw [realShift_apply, fibreDensity_mk hr, ← (closedShiftsEquiv e r k hr).tsum_eq]
  refine (tsum_congr fun m ↦ ?_).trans ((tsum_subtype {m : CubicalCell X ι k → ℤ |
    coboundary e k m = 0} fun m ↦ h (x + fun b ↦ r * (m b : ℝ))).symm.trans rfl)
  simp only [ZeroMemClass.coe_zero, indicator_apply, mem_ofPred_eq]
  by_cases hm : coboundary e k m = 0
  · simp only [hm, ite_true]
    rfl
  · simp only [Ne.symm hm, hm, ite_false]

/-- **On the trivial sector the complex fibre density is the periodization over the closed
shifts**: `h^♯[x, 0] = ∑_{γ ∈ r Z^k(ℤ)} h(x + γ)`. -/
theorem cfibreDensity_realShift (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (x : CubicalCell X ι k → ℝ) :
    cfibreDensity e r k h (realShift e r k x) = ∑' γ : closedShifts e r k, h (x + γ) := by
  rw [realShift_apply, cfibreDensity_mk hr, ← (closedShiftsEquiv e r k hr).tsum_eq]
  refine (tsum_congr fun m ↦ ?_).trans ((tsum_subtype {m : CubicalCell X ι k → ℤ |
    coboundary e k m = 0} fun m ↦ h (x + fun b ↦ r * (m b : ℝ))).symm.trans rfl)
  simp only [ZeroMemClass.coe_zero, indicator_apply, mem_ofPred_eq]
  by_cases hm : coboundary e k m = 0
  · simp only [hm, ite_true]
    rfl
  · simp only [Ne.symm hm, hm, ite_false]

/-- **The electric argument of a σ₀-unfolded path** ([LP1, eq:slab-unfolded-curvatures]): between
slices `[A]`, `[A']` of the trivial sector with temporal coboundary `x = d a`, the fibre density
is the periodization of `h` at `F^el = A' - A - d a`. -/
theorem fibreDensity_quotientRealShift_sub (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (A' A x : CubicalCell X ι k → ℝ) :
    fibreDensity e r k h (quotientRealShift e r k ((A' : ClosedShiftQuotient e r k) - A) -
      realShift e r k x) = ∑' γ : closedShifts e r k, h (A' - A - x + γ) := by
  rw [← QuotientAddGroup.mk_sub, quotientRealShift_mk, ← map_sub, fibreDensity_realShift hr]

/-- The complex form of `fibreDensity_quotientRealShift_sub`. -/
theorem cfibreDensity_quotientRealShift_sub (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (A' A x : CubicalCell X ι k → ℝ) :
    cfibreDensity e r k h (quotientRealShift e r k ((A' : ClosedShiftQuotient e r k) - A) -
      realShift e r k x) = ∑' γ : closedShifts e r k, h (A' - A - x + γ) := by
  rw [← QuotientAddGroup.mk_sub, quotientRealShift_mk, ← map_sub, cfibreDensity_realShift hr]

end Trivial

/-! ### Fibre densities between flux sectors -/

section Sector

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}

/-- **The real translations have no flux.** -/
@[simp]
theorem fluxSector_realShift (x : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    fluxSector n r k (realShift (torusSteps n) r k x) = 0 := by
  rw [realShift_apply, fluxSector_mk]
  simp

/-- The integer flux of a shifted representative has the periods of the flux. -/
theorem periods_snd_vadd (p : (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) ×
      cocycles ℤ (torusSteps n) (k + 1))
    (g : (integerShift (torusSteps n) r k).range.op) :
    periods 0 (((g +ᵥ p).2 : cocycles ℤ (torusSteps n) (k + 1)) :
      CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) =
      periods 0 ((p.2 : cocycles ℤ (torusSteps n) (k + 1)) :
        CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) := by
  obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_op.1 g.2)
  change periods 0 (((p + AddOpposite.unop (g : _)).2 : cocycles ℤ (torusSteps n) (k + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = _
  rw [← hm, integerShift_apply]
  simp only [Prod.snd_add, Submodule.coe_add, NegMemClass.coe_neg, map_add, map_neg,
    add_eq_left, neg_eq_zero]
  exact periods_coboundary 0 m

/-- **The fibre density vanishes off the trivial flux sector**: `h^♯[A, z] = 0` when `z` has
nonzero periods, since `z = d n` has none. -/
theorem fibreDensity_eq_zero_of_fluxSector_ne_zero
    {h : (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℝ≥0∞} {c : Configuration (torusSteps n) r k}
    (hc : fluxSector n r k c ≠ 0) : fibreDensity (torusSteps n) r k h c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    change ∑' g : (integerShift (torusSteps n) r k).range.op,
      (if (g +ᵥ p).2 = 0 then h (g +ᵥ p).1 else 0) = 0
    refine ENNReal.tsum_eq_zero.2 fun g ↦ (ite_eq_right_iff.2 fun hg ↦ absurd ?_ hc)
    rw [fluxSector_mk, ← periods_snd_vadd p g, hg]
    simp

/-- **The complex fibre density vanishes off the trivial flux sector.** -/
theorem cfibreDensity_eq_zero_of_fluxSector_ne_zero
    {h : (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℂ} {c : Configuration (torusSteps n) r k}
    (hc : fluxSector n r k c ≠ 0) : cfibreDensity (torusSteps n) r k h c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    change ∑' g : (integerShift (torusSteps n) r k).range.op,
      (if (g +ᵥ p).2 = 0 then h (g +ᵥ p).1 else 0) = 0
    refine (tsum_congr fun g ↦ (ite_eq_right_iff.2 fun hg ↦ absurd ?_ hc)).trans tsum_zero
    rw [fluxSector_mk, ← periods_snd_vadd p g, hg]
    simp

variable (s : (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w)

/-- The trivial sector of the splitting is `quotientRealShift`. -/
theorem sectorEquiv_zero_left (q : ClosedShiftQuotient (torusSteps n) r k) :
    sectorEquiv s hs (0, q) = quotientRealShift (torusSteps n) r k q := by
  induction q using QuotientAddGroup.induction_on with
  | H A =>
    rw [sectorEquiv_apply_mk, quotientRealShift_mk, realShift_apply, map_zero]

/-- **Two slices of one flux sector differ by a slice of the trivial sector.** -/
theorem sectorEquiv_sub_sectorEquiv (w : Set.powersetCard ι (k + 1) → ℤ)
    (q' q : ClosedShiftQuotient (torusSteps n) r k) :
    sectorEquiv s hs (w, q') - sectorEquiv s hs (w, q) =
      quotientRealShift (torusSteps n) r k (q' - q) := by
  rw [← map_sub, Prod.mk_sub_mk, sub_self, sectorEquiv_zero_left]

omit [∀ i, NeZero (n i)] in
theorem measurable_quotientRealShift :
    Measurable (quotientRealShift (torusSteps n) r k) :=
  measurable_from_quotient.2 measurable_realShift

/-- **The measure of the closed-shift quotient is `σ`-finite**: its image in the configurations
(the trivial sector) lies below the `σ`-finite configuration measure. -/
theorem sigmaFinite_volume_closedShiftQuotient (hr : 0 < r) :
    SigmaFinite (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)) := by
  have := sigmaFinite_volume_configuration (e := torusSteps n) (k := k) hr
  have hle : (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)).map
      (quotientRealShift (torusSteps n) r k) ≤ volume := by
    rw [← (measurePreserving_sectorEquiv (seamSection n k) periods_seamSection hr).map_eq]
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [Measure.map_apply measurable_quotientRealShift hB,
      Measure.map_apply (measurable_sectorEquiv (seamSection n k) periods_seamSection) hB,
      Measure.prod_apply (measurable_sectorEquiv (seamSection n k) periods_seamSection hB),
      lintegral_count]
    refine le_of_eq_of_le ?_ (ENNReal.le_tsum 0)
    congr 1
    ext q
    simp [sectorEquiv_zero_left (seamSection n k) periods_seamSection]
  have : SigmaFinite ((volume : Measure (ClosedShiftQuotient (torusSteps n) r k)).map
      (quotientRealShift (torusSteps n) r k)) := Measure.sigmaFinite_of_le _ hle
  exact SigmaFinite.of_map _ measurable_quotientRealShift.aemeasurable this

end Sector

/-! ### The σ₀-unfolded paths -/

section Path

variable {T : Type*} [Fintype T] {ι : Type*} [LinearOrder ι]
  [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ} {k : ℕ}
  (s : (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w)

variable (T r) in
/-- **The σ₀-unfolded slice paths** ([LP1, §5.1]): a flux sector `w` and a path `t ↦ [A_t]` in
`C^k(ℝ) ⧸ r Z^k(ℤ)` give the path of configurations `t ↦ [A_t, s(w)]`. -/
def sectorPath (p : (Set.powersetCard ι (k + 1) → ℤ) × (T → ClosedShiftQuotient (torusSteps n) r k))
    (t : T) : Configuration (torusSteps n) r k :=
  sectorEquiv s hs (p.1, p.2 t)

variable (T r) in
/-- The splitting of every slice of a path, `(w, q) ↦ (t ↦ [q_t, s(w_t)])`, as a measurable
equivalence. -/
def sectorPathEquiv : ((T → Set.powersetCard ι (k + 1) → ℤ) ×
    (T → ClosedShiftQuotient (torusSteps n) r k)) ≃ᵐ (T → Configuration (torusSteps n) r k) :=
  (MeasurableEquiv.arrowProdEquivProdArrow _ _ T).symm.trans
    (MeasurableEquiv.piCongrRight fun _ ↦ sectorMeasurableEquiv (r := r) s hs)

omit [Fintype T] in
theorem sectorPath_eq (p : (Set.powersetCard ι (k + 1) → ℤ) ×
    (T → ClosedShiftQuotient (torusSteps n) r k)) :
    sectorPath T r s hs p = sectorPathEquiv T r s hs (Function.const T p.1, p.2) :=
  rfl

/-- **The splitting of the slices preserves the path measures.** -/
theorem measurePreserving_sectorPathEquiv (hr : 0 < r) :
    MeasurePreserving (sectorPathEquiv T r s hs)
      ((Measure.count : Measure (T → Set.powersetCard ι (k + 1) → ℤ)).prod
        (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k))))
      (Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))) := by
  have := sigmaFinite_volume_closedShiftQuotient (n := n) (k := k) hr
  have := sigmaFinite_volume_configuration (e := torusSteps n) (k := k) hr
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Set.powersetCard ι (k + 1) → ℤ)
    (ClosedShiftQuotient (torusSteps n) r k) T (fun _ ↦ Measure.count) fun _ ↦ volume).symm
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ T)
  rw [Measure.pi_count] at h1
  exact (measurePreserving_pi _ _ fun _ ↦ measurePreserving_sectorEquiv s hs hr).comp h1

omit [LinearOrder ι] [Fintype T] [Fintype ι] in
/-- The constant paths of flux sectors, a measurable embedding of the sectors. -/
theorem measurableEmbedding_const_sector [Finite T] [Finite ι] [Nonempty T] :
    MeasurableEmbedding (Function.const T : (Set.powersetCard ι (k + 1) → ℤ) → T → _) :=
  ⟨Function.const_injective, measurable_of_countable _,
    fun _ _ ↦ (Set.to_countable _).measurableSet⟩

omit [Fintype T] in
theorem measurableEmbedding_sectorPath [Finite T] [Nonempty T] :
    MeasurableEmbedding (sectorPath T r s hs) :=
  (sectorPathEquiv T r s hs).measurableEmbedding.comp
    (measurableEmbedding_const_sector.prodMap MeasurableEmbedding.id)

/-- **The σ₀-unfolded paths carry the path measure** ([LP1, §5.1]): on the paths that stay in one
flux sector, the product of the configuration measures is the image of counting measure on the
sectors times the product of the quotient measures. -/
theorem restrict_range_sectorPath (hr : 0 < r) [Nonempty T] :
    (Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))).restrict
        (range (sectorPath T r s hs)) =
      ((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
        (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))).map
          (sectorPath T r s hs) := by
  have := sigmaFinite_volume_closedShiftQuotient (n := n) (k := k) hr
  have hc := measurableEmbedding_const_sector (T := T) (ι := ι) (k := k)
  have hpre : sectorPathEquiv T r s hs ⁻¹' range (sectorPath T r s hs) =
      range (Function.const T) ×ˢ univ := by
    ext x
    simp only [mem_preimage, mem_range, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨p, hp⟩
      rw [sectorPath_eq] at hp
      exact ⟨p.1, congrArg Prod.fst ((sectorPathEquiv T r s hs).injective hp)⟩
    · rintro ⟨w₀, hw⟩
      exact ⟨(w₀, x.2), by rw [sectorPath_eq, hw]⟩
  have hmap := Measure.map_prod_map (Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ))
    (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))
    hc.measurable measurable_id
  rw [Measure.map_id] at hmap
  rw [← (measurePreserving_sectorPathEquiv s hs hr).map_eq, MeasurableEquiv.restrict_map, hpre,
    ← Measure.restrict_prod_eq_prod_univ, ← hc.map_count, hmap,
    Measure.map_map (sectorPathEquiv T r s hs).measurable (hc.measurable.prodMap measurable_id)]
  rfl

/-- **Integrals over the paths of one flux sector, in `ℝ≥0∞`**: an integrand vanishing on the
paths that leave their flux sector integrates over the σ₀-unfolded paths. -/
theorem lintegral_eq_lintegral_sectorPath (hr : 0 < r) [Nonempty T] {A : Type*}
    [MeasurableSpace A] (μA : Measure A) [SFinite μA]
    {F : (T → Configuration (torusSteps n) r k) × A → ℝ≥0∞}
    (hF : ∀ p, p.1 ∉ range (sectorPath T r s hs) → F p = 0) :
    ∫⁻ p, F p ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))).prod
      μA) = ∫⁻ p, F (sectorPath T r s hs p.1, p.2)
        ∂(((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))).prod
            μA) := by
  have := sigmaFinite_volume_closedShiftQuotient (n := n) (k := k) hr
  have := sigmaFinite_volume_configuration (e := torusSteps n) (k := k) hr
  have : SigmaFinite (Measure.pi fun _ : T ↦
    (volume : Measure (Configuration (torusSteps n) r k))) := inferInstance
  have hmap := Measure.map_prod_map
    ((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
      (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))) μA
    (measurableEmbedding_sectorPath s hs).measurable measurable_id
  rw [Measure.map_id] at hmap
  rw [← setLIntegral_eq_of_support_subset (s := range (sectorPath T r s hs) ×ˢ univ)
      fun p hp ↦ ⟨by_contra fun h ↦ hp (hF p h), mem_univ _⟩,
    ← Measure.restrict_prod_eq_prod_univ, restrict_range_sectorPath s hs hr, hmap,
    ((measurableEmbedding_sectorPath s hs).prodMap MeasurableEmbedding.id).lintegral_map]
  rfl

/-- **Integrals over the paths of one flux sector**: an integrand vanishing on the paths that
leave their flux sector integrates over the σ₀-unfolded paths. -/
theorem integral_eq_integral_sectorPath (hr : 0 < r) [Nonempty T] {A : Type*}
    [MeasurableSpace A] (μA : Measure A) [SFinite μA] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (T → Configuration (torusSteps n) r k) × A → E}
    (hF : ∀ p, p.1 ∉ range (sectorPath T r s hs) → F p = 0) :
    ∫ p, F p ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))).prod
      μA) = ∫ p, F (sectorPath T r s hs p.1, p.2)
        ∂(((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))).prod
            μA) := by
  have := sigmaFinite_volume_closedShiftQuotient (n := n) (k := k) hr
  have := sigmaFinite_volume_configuration (e := torusSteps n) (k := k) hr
  have : SigmaFinite (Measure.pi fun _ : T ↦
    (volume : Measure (Configuration (torusSteps n) r k))) := inferInstance
  have hmap := Measure.map_prod_map
    ((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
      (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))) μA
    (measurableEmbedding_sectorPath s hs).measurable measurable_id
  rw [Measure.map_id] at hmap
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := range (sectorPath T r s hs) ×ˢ univ)
      fun p hp ↦ hF p fun h ↦ hp ⟨h, mem_univ _⟩,
    ← Measure.restrict_prod_eq_prod_univ, restrict_range_sectorPath s hs hr, hmap,
    ((measurableEmbedding_sectorPath s hs).prodMap MeasurableEmbedding.id).integral_map]
  rfl

end Path

/-! ### Slice paths stay in one flux sector -/

section Slice

variable {T : Type*} [AddCommGroup T] [Fintype T] {τ : T} {ι : Type*} [LinearOrder ι]
  [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ} {k : ℕ}
  (s : (Set.powersetCard ι (k + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℤ) = w)

omit [Fintype T] in
/-- **A path whose flux sector does not change in time is σ₀-unfolded**, when the time step `τ`
generates the times. -/
theorem mem_range_sectorPath (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {σ : T → Configuration (torusSteps n) r k}
    (hσ : ∀ t, fluxSector n r k (σ (t + τ)) = fluxSector n r k (σ t)) :
    σ ∈ range (sectorPath T r s hs) := by
  have hconst : ∀ t, fluxSector n r k (σ t) = fluxSector n r k (σ 0) := fun t ↦ by
    obtain ⟨j, rfl⟩ := hτ t
    induction j with
    | zero => rw [zero_smul]
    | succ j ih => rw [succ_nsmul, hσ, ih]
  refine ⟨(fluxSector n r k (σ 0), fun t ↦ ((sectorEquiv s hs).symm (σ t)).2), funext fun t ↦ ?_⟩
  have h1 := fluxSector_sectorEquiv s hs ((sectorEquiv s hs).symm (σ t))
  rw [AddEquiv.apply_symm_apply] at h1
  change sectorEquiv s hs (fluxSector n r k (σ 0), ((sectorEquiv s hs).symm (σ t)).2) = σ t
  rw [← hconst t, h1, Prod.mk.eta, AddEquiv.apply_symm_apply]

omit [Fintype T] in
/-- **A slice path stays in one flux sector** ([LP1, §5.1]): along a path that is not
σ₀-unfolded some electric step changes the flux sector, and its fibre density vanishes. -/
theorem exists_fluxSector_ne_of_notMem (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {σ : T → Configuration (torusSteps n) r k} (hσ : σ ∉ range (sectorPath T r s hs))
    (x : T → CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    ∃ t, fluxSector n r k (σ (t + τ) - σ t - realShift (torusSteps n) r k (x t)) ≠ 0 := by
  by_contra h
  push Not at h
  refine hσ (mem_range_sectorPath s hs hτ fun t ↦ ?_)
  have := h t
  rwa [map_sub, map_sub, fluxSector_realShift, sub_zero, sub_eq_zero] at this

theorem prod_fibreDensity_eq_zero_of_notMem (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {σ : T → Configuration (torusSteps n) r k} (hσ : σ ∉ range (sectorPath T r s hs))
    (h : T → (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℝ≥0∞)
    (x : T → CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    ∏ t, fibreDensity (torusSteps n) r k (h t)
      (σ (t + τ) - σ t - realShift (torusSteps n) r k (x t)) = 0 := by
  obtain ⟨t, ht⟩ := exists_fluxSector_ne_of_notMem s hs hτ hσ x
  exact Finset.prod_eq_zero (Finset.mem_univ t) (fibreDensity_eq_zero_of_fluxSector_ne_zero ht)

theorem prod_cfibreDensity_eq_zero_of_notMem (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {σ : T → Configuration (torusSteps n) r k} (hσ : σ ∉ range (sectorPath T r s hs))
    (h : T → (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℂ)
    (x : T → CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    ∏ t, cfibreDensity (torusSteps n) r k (h t)
      (σ (t + τ) - σ t - realShift (torusSteps n) r k (x t)) = 0 := by
  obtain ⟨t, ht⟩ := exists_fluxSector_ne_of_notMem s hs hτ hσ x
  exact Finset.prod_eq_zero (Finset.mem_univ t) (cfibreDensity_eq_zero_of_fluxSector_ne_zero ht)

omit [Fintype T] in
/-- **The electric step of a σ₀-unfolded path** is a step of the trivial sector
([LP1, eq:slab-unfolded-curvatures]). -/
theorem sectorPath_add_sub_sub (p : (Set.powersetCard ι (k + 1) → ℤ) ×
    (T → ClosedShiftQuotient (torusSteps n) r k)) (t : T)
    (y : CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    sectorPath T r s hs p (t + τ) - sectorPath T r s hs p t - realShift (torusSteps n) r k y =
      quotientRealShift (torusSteps n) r k (p.2 (t + τ) - p.2 t) -
        realShift (torusSteps n) r k y := by
  rw [sectorPath, sectorPath, sectorEquiv_sub_sectorEquiv]

/-- **The slice path integral over the σ₀-unfolded paths** ([LP1, §5.1], Tonelli): a path
integral with electric fibre densities between consecutive slices is the integral over a flux
sector `w` (counting measure), a path `t ↦ [A_t]` in `C^k(ℝ) ⧸ r Z^k(ℤ)` and the remaining
variables, with the slices `[A_t, s(w)]` and the fibre densities of the trivial sector, the
periodizations of `h_t` at `A_{t+τ} - A_t - x_t` (`fibreDensity_quotientRealShift_sub`). -/
theorem lintegral_slicePath_eq_lintegral_sectorPath (hr : 0 < r) [Nonempty T]
    (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ) {A : Type*} [MeasurableSpace A] (μA : Measure A)
    [SFinite μA] (Φ : (T → Configuration (torusSteps n) r k) × A → ℝ≥0∞)
    (h : T → (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℝ≥0∞)
    (x : T → A → CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    ∫⁻ p, Φ p * ∏ t, fibreDensity (torusSteps n) r k (h t)
        (p.1 (t + τ) - p.1 t - realShift (torusSteps n) r k (x t p.2))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))).prod μA) =
      ∫⁻ p, Φ (sectorPath T r s hs p.1, p.2) * ∏ t, fibreDensity (torusSteps n) r k (h t)
        (quotientRealShift (torusSteps n) r k (p.1.2 (t + τ) - p.1.2 t) -
          realShift (torusSteps n) r k (x t p.2))
        ∂(((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))).prod
            μA) := by
  rw [lintegral_eq_lintegral_sectorPath s hs hr μA fun p hp ↦ by
    rw [prod_fibreDensity_eq_zero_of_notMem s hs hτ hp h fun t ↦ x t p.2, mul_zero]]
  simp only [sectorPath_add_sub_sub]

/-- **The slice path integral over the σ₀-unfolded paths** ([LP1, §5.1], Fubini), for complex
integrands and complex electric fibre densities; no integrability is needed, since the two
integrands correspond under a measure-preserving embedding. -/
theorem integral_slicePath_eq_integral_sectorPath (hr : 0 < r) [Nonempty T]
    (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ) {A : Type*} [MeasurableSpace A] (μA : Measure A)
    [SFinite μA] (Φ : (T → Configuration (torusSteps n) r k) × A → ℂ)
    (h : T → (CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) → ℂ)
    (x : T → A → CubicalCell (∀ i, ZMod (n i)) ι k → ℝ) :
    ∫ p, Φ p * ∏ t, cfibreDensity (torusSteps n) r k (h t)
        (p.1 (t + τ) - p.1 t - realShift (torusSteps n) r k (x t p.2))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration (torusSteps n) r k))).prod μA) =
      ∫ p, Φ (sectorPath T r s hs p.1, p.2) * ∏ t, cfibreDensity (torusSteps n) r k (h t)
        (quotientRealShift (torusSteps n) r k (p.1.2 (t + τ) - p.1.2 t) -
          realShift (torusSteps n) r k (x t p.2))
        ∂(((Measure.count : Measure (Set.powersetCard ι (k + 1) → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps n) r k)))).prod
            μA) := by
  rw [integral_eq_integral_sectorPath s hs hr μA fun p hp ↦ by
    rw [prod_cfibreDensity_eq_zero_of_notMem s hs hτ hp h fun t ↦ x t p.2, mul_zero]]
  simp only [sectorPath_add_sub_sub]

end Slice

/-! ### The configuration integral over the σ₀-unfolded paths -/

section Torus

variable {T : Type*} [AddCommGroup T] [Fintype T] [Nonempty T] {τ : T} {d : ℕ}
  {m : Fin d → ℕ} [∀ i, NeZero (m i)] {r : ℝ}
  (s : (Set.powersetCard (Fin d) 2 → ℤ) →+ cocycles ℤ (torusSteps m) 2)
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps m) 2) :
    CubicalCell (∀ i, ZMod (m i)) (Fin d) 2 → ℤ) = w)

/-- **The configuration integral over the σ₀-unfolded paths** ([LP1, §5.1],
eq:slab-unfolded-curvatures, Tonelli): on `T × ∏ ℤ/mᵢ` with time step `τ` generating `T`, for
measurable `Ψ, hₜ ≥ 0`,

`∫ Ψ(slices, [a]) ∏ₜ hₜ(F^el_t) = ∑_w ∫_{t ↦ [A_t] ∈ C¹(ℝ)/Γ_s} ∫_a Ψ([A_t, s(w)], [a])
  ∏ₜ ∑_{γ ∈ Γ_s} hₜ(A_{t+τ} - A_t - d a_t + γ)`,

`Γ_s = r Z¹(ℤ)` the closed shifts (`fibreDensity_quotientRealShift_sub`), `s` a section of the flux
sectors (`cellSection`: the magnetic integers `w 1_{σ₀}`, `fieldStrength_sectorEquiv`). LP1 then
unfolds the `Γ_s`-sums into paths in `ℝ^{Σ¹}` with a winding vector `g ∈ Γ_s`; the periodized form
is the one its trace formula uses. -/
theorem lintegral_eq_lintegral_sectorPath_slice (hr : 0 < r) (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {Ψ : (T → Configuration (torusSteps m) r 1) →
      (T → CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 → AddCircle r) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ))
    {h : T → (CubicalCell (∀ i, ZMod (m i)) (Fin d) 1 → ℝ) → ℝ≥0∞} (hh : ∀ t, Measurable (h t)) :
    ∫⁻ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        Ψ (fun t ↦ configurationSlice τ (torusSteps m) r 1 t c)
            (fun t ↦ temporalPhase τ (torusSteps m) r t c) *
          ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ (torusSteps m)) r 1 c)) =
      ∫⁻ p, Ψ (sectorPath T r s hs p.1) (fun t v ↦ (p.2 (t, v) : AddCircle r)) *
        ∏ t, fibreDensity (torusSteps m) r 1 (h t)
          (quotientRealShift (torusSteps m) r 1 (p.1.2 (t + τ) - p.1.2 t) -
            realShift (torusSteps m) r 1 (coboundary (torusSteps m) 0 fun v ↦ p.2 (t, v)))
        ∂(((Measure.count : Measure (Set.powersetCard (Fin d) 2 → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps m) r 1)))).prod
            (Measure.pi fun _ : T × CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 ↦ boxMeasure₁ r)) := by
  rw [lintegral_eq_lintegral_slicePath hr hΨ hh,
    ← lintegral_prod _ (measurable_slicePath_integrand hr hΨ hh).aemeasurable]
  exact lintegral_slicePath_eq_lintegral_sectorPath s hs hr hτ
    (Measure.pi fun _ : T × CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 ↦ boxMeasure₁ r)
    (fun p ↦ Ψ p.1 fun t v ↦ (p.2 (t, v) : AddCircle r)) h
    fun t a ↦ coboundary (torusSteps m) 0 fun v ↦ a (t, v)

/-- **The configuration integral over the σ₀-unfolded paths, for complex observables**
([LP1, §5.1], Fubini): under the hypotheses of `integral_eq_integral_slicePath_cfibreDensity`
(measurable `Ψ, hₜ`, finite `‖hₜ‖^♯`, `‖Ψ‖ ∏ₜ ‖hₜ(F^el_t)‖` integrable),

`∫ Ψ(slices, [a]) ∏ₜ hₜ(F^el_t) = ∫_{(w, [A], a)} Ψ([A_t, s(w)], [a])
  ∏ₜ hₜ^♯([A_{t+τ} - A_t, 0] - [d a_t, 0])`. -/
theorem integral_eq_integral_sectorPath_slice (hr : 0 < r) (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {Ψ : (T → Configuration (torusSteps m) r 1) ×
      (T → CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ) {h : T → (CubicalCell (∀ i, ZMod (m i)) (Fin d) 1 → ℝ) → ℂ}
    (hh : ∀ t, Measurable (h t))
    (hfd : ∀ t c, fibreDensity (torusSteps m) r 1 (fun x ↦ ‖h t x‖ₑ) c ≠ ∞)
    (hint : ∫⁻ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ (torusSteps m) r 1 t c),
        fun t ↦ temporalPhase τ (torusSteps m) r t c)‖ₑ *
        ∏ t, ‖h t (temporalSlice t (fieldStrength (timeSteps τ (torusSteps m)) r 1 c))‖ₑ ≠ ∞) :
    ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        Ψ ((fun t ↦ configurationSlice τ (torusSteps m) r 1 t c),
            fun t ↦ temporalPhase τ (torusSteps m) r t c) *
          ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ (torusSteps m)) r 1 c)) =
      ∫ p, Ψ (sectorPath T r s hs p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) *
        ∏ t, cfibreDensity (torusSteps m) r 1 (h t)
          (quotientRealShift (torusSteps m) r 1 (p.1.2 (t + τ) - p.1.2 t) -
            realShift (torusSteps m) r 1 (coboundary (torusSteps m) 0 fun v ↦ p.2 (t, v)))
        ∂(((Measure.count : Measure (Set.powersetCard (Fin d) 2 → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps m) r 1)))).prod
            (Measure.pi fun _ : T × CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 ↦ boxMeasure₁ r)) := by
  rw [integral_eq_integral_slicePath_cfibreDensity hr hΨ hh hfd hint]
  exact integral_slicePath_eq_integral_sectorPath s hs hr hτ
    (Measure.pi fun _ : T × CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 ↦ boxMeasure₁ r)
    (fun p ↦ Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))) h
    fun t a ↦ coboundary (torusSteps m) 0 fun v ↦ a (t, v)

end Torus

end AbelianGauge
