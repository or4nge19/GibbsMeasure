/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FluxSectorOperator
public import GibbsMeasure.Specification.RandomField.Character
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication

/-!
# The magnetic characters on the σ₀-unfolded slice space

A curvature character `φ_β(F) = e^{i⟨β, F⟩}` of [LP1, eq:diag-coordinate-bound] separates, on a
coordinate torus in time slices, into electric factors `e^{i⟨β_j, F^el_j⟩}` (the Bloch twists of the
slice operators, `sliceX`) and **magnetic unitaries** `u_j = e^{i⟨β_j^mag, F^mag_j⟩}`, functions of
the slice ([LP1, proof of prop:diag-coordinate-insertions]). On the σ₀-unfolded slice space the
magnetic curvature of the slice `[A, s(w)]` is `d A + r s(w)` (`fieldStrength_sectorEquiv`), and
`u_β` is the multiplication by `char β (d A + r s(w))` (`sectorCharacterOp`): a unitary, with
`u_β u_{β'} = u_{β + β'}` and `u_β⋆ = u_{-β}`.

## Main definitions

* `AbelianGauge.sectorCharacter`: the function `(w, [A], i) ↦ char β (F(sectorEquiv (w, [A])))`.
* `AbelianGauge.sectorCharacterOp`: the multiplication operator.

## Main results

* `AbelianGauge.coeFn_sectorCharacterOp`, `AbelianGauge.sectorCharacter_mk` (`d A + r s(w)`),
  `AbelianGauge.sectorCharacterOp_mul`, `AbelianGauge.sectorCharacterOp_zero`,
  `AbelianGauge.norm_sectorCharacterOp_le`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 and §7.2 (eq:diag-coordinate-bound, eq:diag-mixed-trace).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Set RandomField
open scoped ENNReal

namespace AbelianGauge

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {r : ℝ}
  {k : ℕ}
  (s : (Set.powersetCard ι (k + 1 + 1) → ℤ) →+ cocycles ℤ (torusSteps n) (k + 1 + 1))
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps n) (k + 1 + 1)) :
    CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℤ) = w)
  {I : Type*} [MeasurableSpace I]

/-- **The magnetic character on the σ₀-unfolded slice space**: `char β` of the field strength of
the slice. -/
def sectorCharacter (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ)
    (p : ((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
      ClosedShiftQuotient (torusSteps n) r (k + 1)) × I) : ℂ :=
  char β (fieldStrength (torusSteps n) r (k + 1) (sectorEquiv s hs p.1))

omit [MeasurableSpace I] in
/-- On the slice `[A, s(w)]` the magnetic character is `char β (d A + r s(w))`. -/
theorem sectorCharacter_mk (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ)
    (w : Set.powersetCard ι (k + 1 + 1) → ℤ) (A : CubicalCell (∀ i, ZMod (n i)) ι (k + 1) → ℝ)
    (i : I) :
    sectorCharacter s hs β ((w, (A : ClosedShiftQuotient (torusSteps n) r (k + 1))), i) =
      char β (coboundary (torusSteps n) (k + 1) A + fun σ ↦
        r * ((s w : cocycles ℤ (torusSteps n) (k + 1 + 1)) :
          CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) → ℤ) σ) := by
  rw [sectorCharacter, fieldStrength_sectorEquiv]

omit [MeasurableSpace I] in
theorem norm_sectorCharacter (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ)
    (p : ((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
      ClosedShiftQuotient (torusSteps n) r (k + 1)) × I) :
    ‖sectorCharacter s hs (I := I) β p‖ = 1 :=
  norm_char_apply β _

theorem measurable_sectorCharacter (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ) :
    Measurable (sectorCharacter s hs (I := I) (r := r) β) :=
  (char β).continuous.measurable.comp (measurable_fieldStrength.comp
    ((measurable_sectorEquiv s hs).comp measurable_fst))

theorem memLp_top_sectorCharacter (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ)
    (μ : Measure (((Set.powersetCard ι (k + 1 + 1) → ℤ) ×
      ClosedShiftQuotient (torusSteps n) r (k + 1)) × I)) :
    MemLp (sectorCharacter s hs (I := I) β) ∞ μ :=
  Lp.memLp_top_of_norm_le (measurable_sectorCharacter s hs β).aestronglyMeasurable
    fun p ↦ (norm_sectorCharacter s hs β p).le

variable (I) in
/-- **The magnetic unitary `u_β`** on the σ₀-unfolded slice space ([LP1, proof of
prop:diag-coordinate-insertions]): the multiplication by `char β (d A + r s(w))`. -/
def sectorCharacterOp (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ) :
    Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I) →L[ℂ] Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I) :=
  Lp.mulOfMemLpTop 2 _ (sectorCharacter s hs β) (memLp_top_sectorCharacter s hs β _)

theorem coeFn_sectorCharacterOp (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ)
    (f : Lp ℂ 2 (sectorSliceMeasure n r (k + 1) I)) :
    (sectorCharacterOp s hs I β f : _ → ℂ) =ᵐ[sectorSliceMeasure n r (k + 1) I]
      fun p ↦ sectorCharacter s hs β p * f p :=
  Lp.coeFn_mulOfMemLpTop _ _ f

/-- **The magnetic unitaries multiply as the characters**: `u_β u_{β'} = u_{β + β'}`. -/
theorem sectorCharacterOp_mul (β β' : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ) :
    sectorCharacterOp s hs I (r := r) β ∘L sectorCharacterOp s hs I (r := r) β' =
      sectorCharacterOp s hs I (r := r) (β + β') := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_sectorCharacterOp s hs β (sectorCharacterOp s hs I β' f),
    coeFn_sectorCharacterOp s hs β' f, coeFn_sectorCharacterOp s hs (β + β') f] with p h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, sectorCharacter, sectorCharacter,
    sectorCharacter, char_add, BoundedContinuousFunction.coe_mul, Pi.mul_apply, mul_assoc]

theorem sectorCharacterOp_zero : sectorCharacterOp s hs I (r := r) 0 = 1 := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_sectorCharacterOp s hs 0 f] with p h1
  rw [h1, sectorCharacter, char_zero, BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul,
    one_apply_eq_self]

/-- **The magnetic unitaries are contractions** (they are unitaries: `u_β u_{-β} = 1`). -/
theorem norm_sectorCharacterOp_le (β : CubicalCell (∀ i, ZMod (n i)) ι (k + 1 + 1) →₀ ℝ) :
    ‖sectorCharacterOp s hs I (r := r) β‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_sectorCharacterOp s hs β f] with p hp
  rw [hp, norm_mul, norm_sectorCharacter, one_mul]

end AbelianGauge
