/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFixingWeight

/-!
# The renormalization transformation of special unitary gauge fields

For fields with values in `SU(n)`, the double-contour block average (0.4) of T. Bałaban, CMP 109
(1987), is taken in `U(n)`: the block-averaging map of the torus applied to the field composed with
the inclusion `SU(n) →* U(n)` (`torusSpecialUnitaryBlockAverageMap`), on the fields whose image
lies in its domain (`torusSpecialUnitaryBlockAverageDomain`). The renormalization transformation
`torusSpecialUnitaryBlockTransform ν L N ρ` is the push-forward `blockTransform` of the density `ρ`
with respect to the product prior `ν^L` of a probability `ν` on `SU(n)`, a measure on `U(n)`-valued
coarse fields. It satisfies
* (0.13): `lintegral_torusSpecialUnitaryBlockTransform`;
* coarse gauge invariance under `SU(n)`-valued gauge transformations, for a bi-invariant `ν` and a
  gauge-invariant `ρ`: `map_gaugeTransform_torusSpecialUnitaryBlockTransform`;
* (0.15)–(0.16) with the axial contour variables and the gauge-fixing function
  `χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)`, whose normalisation over `SU(n)` is positive:
  `torusSpecialUnitaryBlockTransform_prod_gaugeFixing_mul`.

The coarse field is `U(n)`-valued: the principal logarithm of a special unitary loop need not be
traceless. That it is `SU(n)`-valued on small fields is not formalised here.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- The inclusion `SU(n) →* U(n)`. -/
noncomputable abbrev specialUnitaryInclusion :
    Matrix.specialUnitaryGroup n ℂ →* Matrix.unitaryGroup n ℂ :=
  Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup

theorem continuous_specialUnitaryInclusion :
    Continuous (specialUnitaryInclusion (n := n)) :=
  continuous_subtype_val.subtype_mk _

/-- The field `U` composed with the inclusion `SU(n) →* U(n)`. -/
noncomputable abbrev toUnitaryField
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ) :=
  fun l ↦ specialUnitaryInclusion (U l)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_toUnitaryField :
    Continuous (toUnitaryField (ι := ι) (n := n) (L := L) (N := N)) :=
  continuous_pi fun l ↦ continuous_specialUnitaryInclusion.comp (continuous_apply l)

omit [Fintype ι] in
theorem toUnitaryField_gaugeTransform (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (specialUnitaryInclusion ∘ u) (toUnitaryField U) := by
  ext1 l
  simp [toUnitaryField, gaugeTransform_apply, map_mul, map_inv]

/-- **The domain of the block-averaging map for special unitary fields**: the fields whose image
in `U(n)` lies in the domain of the double-contour block average. -/
def torusSpecialUnitaryBlockAverageDomain (L N : ℕ) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  toUnitaryField ⁻¹' torusBlockAverageDomain (A := Matrix n n ℂ) L N

/-- **The block-averaging map for special unitary fields**: the double-contour block average (0.4)
of the field in `U(n)`. -/
noncomputable def torusSpecialUnitaryBlockAverageMap (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → unitary (Matrix n n ℂ) :=
  torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U)

theorem gaugeTransform_mem_torusSpecialUnitaryBlockAverageDomain_iff [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        torusSpecialUnitaryBlockAverageDomain L N ↔
      U ∈ torusSpecialUnitaryBlockAverageDomain L N := by
  simp only [torusSpecialUnitaryBlockAverageDomain, Set.mem_preimage,
    toUnitaryField_gaugeTransform, gaugeTransform_mem_torusBlockAverageDomain_iff]

/-- **Gauge covariance of the block-averaging map for special unitary fields.** -/
theorem torusSpecialUnitaryBlockAverageMap_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (specialUnitaryInclusion ∘ u ∘ torusBlockCenter L N)
        (torusSpecialUnitaryBlockAverageMap L N U) := by
  rw [torusSpecialUnitaryBlockAverageMap, toUnitaryField_gaugeTransform,
    torusBlockAverageMap_gaugeTransform]
  rfl

theorem measurableSet_torusSpecialUnitaryBlockAverageDomain [NeZero L] [NeZero N] :
    MeasurableSet (torusSpecialUnitaryBlockAverageDomain (ι := ι) (n := n) L N) :=
  ((isOpen_torusBlockAverageDomain (ι := ι) (A := Matrix n n ℂ) (L := L) (N := N)).preimage
    continuous_toUnitaryField).measurableSet

/-- The block-averaging map for special unitary fields is almost everywhere measurable for every
measure restricted to its domain. -/
theorem aemeasurable_torusSpecialUnitaryBlockAverageMap [NeZero L] [NeZero N]
    (μ : Measure (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)) :
    AEMeasurable (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N)
      (μ.restrict (torusSpecialUnitaryBlockAverageDomain L N)) :=
  ((continuousOn_torusBlockAverageMap (ι := ι) (A := Matrix n n ℂ) (L := L) (N := N)).comp
    continuous_toUnitaryField.continuousOn
    fun _ hU ↦ hU).aemeasurable measurableSet_torusSpecialUnitaryBlockAverageDomain

/-- **The renormalization transformation of special unitary fields** (CMP 109 (0.13), (0.17)):
the push-forward `blockTransform` under the double-contour block average in `U(n)`. -/
noncomputable def torusSpecialUnitaryBlockTransform (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (L N : ℕ) [NeZero L] [NeZero N]
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → unitary (Matrix n n ℂ)) :=
  blockTransform ν (torusSpecialUnitaryBlockAverageDomain L N)
    (torusSpecialUnitaryBlockAverageMap L N) ρ

variable [NeZero L] [NeZero N] (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
  {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}

/-- **Expectations under the transformed measure** (0.13) for special unitary fields. -/
theorem lintegral_torusSpecialUnitaryBlockTransform (hρ : Measurable ρ)
    {F : (LatticeLink (ι → ZMod N) ι → unitary (Matrix n n ℂ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, F V ∂torusSpecialUnitaryBlockTransform ν L N ρ =
      ∫⁻ U in torusSpecialUnitaryBlockAverageDomain L N,
        ρ U * F (torusSpecialUnitaryBlockAverageMap L N U) ∂Measure.pi fun _ ↦ ν :=
  lintegral_blockTransform ν (aemeasurable_torusSpecialUnitaryBlockAverageMap _) hρ hF

/-- **Gauge invariance of the renormalization transformation of special unitary fields**: for a
left- and right-invariant `ν` and a gauge-invariant `ρ`, the transformed measure is invariant
under every `SU(n)`-valued gauge transformation of the coarse torus. -/
theorem map_gaugeTransform_torusSpecialUnitaryBlockTransform [SigmaFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (hρ : Measurable ρ)
    (hρu : ∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      ρ U) (v : (ι → ZMod N) → Matrix.specialUnitaryGroup n ℂ) :
    (torusSpecialUnitaryBlockTransform ν L N ρ).map
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (specialUnitaryInclusion ∘ v)) =
      torusSpecialUnitaryBlockTransform ν L N ρ :=
  map_gaugeTransform_blockTransform ν specialUnitaryInclusion
    measurableSet_torusSpecialUnitaryBlockAverageDomain
    (aemeasurable_torusSpecialUnitaryBlockAverageMap _)
    gaugeTransform_mem_torusSpecialUnitaryBlockAverageDomain_iff
    torusSpecialUnitaryBlockAverageMap_gaugeTransform hρ hρu v

/-- **Gauge fixing with the exponential weight in the renormalization transformation of special
unitary fields** (CMP 109 (0.15)–(0.16)), with the axial contours in the order `o`: for a left- and
right-invariant probability `ν` on `SU(n)` positive on open sets (its Haar probability) and `ρ`
invariant under the gauge transformations equal to `1` at the block centres, multiplying `ρ` by
`∏_x f (U(Γ_{y,x})) / z`, `f = χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)`, does not change the
transformed measure. -/
theorem torusSpecialUnitaryBlockTransform_prod_gaugeFixing_mul [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀)
    (hρ : Measurable ρ)
    (hρu : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
        ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) :
    torusSpecialUnitaryBlockTransform ν L N (fun U ↦ ENNReal.ofReal
        (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
          gaugeFixing α ε₀ ((pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N (torusBlockIndex L N x)) (axialWord o (torusBlockOffset L N x)) :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) /
            ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν) * ρ U) =
      torusSpecialUnitaryBlockTransform ν L N ρ := by
  refine blockTransform_prod_mul_of_covariant (G := Matrix.specialUnitaryGroup n ℂ)
    (H := unitary (Matrix n n ℂ)) ν specialUnitaryInclusion
    measurableSet_torusSpecialUnitaryBlockAverageDomain
    (aemeasurable_torusSpecialUnitaryBlockAverageMap _)
    gaugeTransform_mem_torusSpecialUnitaryBlockAverageDomain_iff
    torusSpecialUnitaryBlockAverageMap_gaugeTransform
    (fun x U ↦ pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x))) (fun x ↦ measurable_pathHolonomy _ _)
    (f := fun g ↦ gaugeFixing α ε₀ (g : Matrix n n ℂ)) (fun u hu x _ U ↦ ?_)
    ((measurable_gaugeFixing α ε₀).comp measurable_subtype_coe)
    (fun g ↦ gaugeFixing_nonneg α ε₀ _) (integral_gaugeFixing_specialUnitary_pos ν hα hε₀).ne'
    hρ hρu
  rw [pathHolonomy_gaugeTransform, hu, one_mul, pathEnd_axialWord_of_nodup ho ho',
    sum_zsmul_single_one, torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

end LatticeGauge
