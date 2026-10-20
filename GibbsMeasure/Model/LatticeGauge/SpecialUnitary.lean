/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFixingWeight
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# The renormalization transformation of special unitary gauge fields

For a field `U` with values in `SU(n)`, the double-contour block average (0.4) of T. Bałaban,
CMP 109 (1987), of its image in `U(n)` (`toUnitaryField U`) on the coarse link `c` is
`exp (i Y) U(c)`, `Y` the self-adjoint generator (`torusSpecialUnitaryBlockGenerator`) and `U(c)`
the transport along the straight path. The **block-averaging map for special unitary fields**
`torusSpecialUnitaryBlockAverageMap L N` is `exp (i Y₀) U(c)`, `Y₀ = Y - (tr Y / n) 1` the
traceless part of the generator (`Matrix.tracelessPart`); it is `SU(n)`-valued on every field
(`Matrix.exp_I_smul_mem_specialUnitaryGroup`), and it is the double-contour average whenever
`tr Y = 0` (`toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero`). On small fields the
loops are special unitary near `1`, so their arguments and `Y` are traceless
(`Matrix.exists_trace_argSelfAdjoint_eq_zero`; `AbsoluteContinuitySpecialUnitary.lean`). The
traceless part commutes with unitary conjugation
(`Matrix.coe_tracelessPart_of_coe_eq_mul_mul_star`), so the map is gauge covariant on every field
(`torusSpecialUnitaryBlockAverageMap_gaugeTransform`); it is continuous on the fields whose image
lies in the domain of the double-contour average (`torusSpecialUnitaryBlockAverageDomain`).

The renormalization transformation `torusSpecialUnitaryBlockTransform ν L N ρ` is the
push-forward `blockTransform` of the density `ρ` with respect to the product prior `ν^L` of a
probability `ν` on `SU(n)`: a measure on `SU(n)`-valued coarse fields. It satisfies
* (0.13): `lintegral_torusSpecialUnitaryBlockTransform`;
* coarse gauge invariance under `SU(n)`-valued gauge transformations, for a bi-invariant `ν` and a
  gauge-invariant `ρ`: `map_gaugeTransform_torusSpecialUnitaryBlockTransform`;
* (0.15)–(0.16) with the axial contour variables and the gauge-fixing function
  `χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)`, whose normalisation over `SU(n)` is positive:
  `torusSpecialUnitaryBlockTransform_prod_gaugeFixing_mul`.
-/

@[expose] public section

open MeasureTheory Function Complex
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- The field `U` composed with the inclusion `SU(n) →* U(n)`. -/
noncomputable abbrev toUnitaryField
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ) :=
  fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_toUnitaryField :
    Continuous (toUnitaryField (ι := ι) (n := n) (L := L) (N := N)) :=
  continuous_pi fun l ↦
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)

omit [Fintype ι] in
theorem toUnitaryField_gaugeTransform (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ u) (toUnitaryField U) := by
  ext1 l
  simp [toUnitaryField, gaugeTransform_apply, map_mul, map_inv]

omit [Fintype ι] in
/-- The transport of `toUnitaryField U` is the image of the transport of `U`. -/
theorem pathHolonomy_toUnitaryField (U : LatticeLink (ι → ZMod (L * N)) ι →
    Matrix.specialUnitaryGroup n ℂ) (x : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    pathHolonomy (Pi.single · 1) (toUnitaryField U) x w =
      Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U x w) :=
  (map_pathHolonomy U Matrix.specialUnitaryGroup.toUnitary x w).symm

/-- **The domain of the block-averaging map for special unitary fields**: the fields whose image
in `U(n)` lies in the domain of the double-contour block average. -/
def torusSpecialUnitaryBlockAverageDomain (L N : ℕ) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  toUnitaryField ⁻¹' torusBlockAverageDomain (A := Matrix n n ℂ) L N

theorem gaugeTransform_mem_torusSpecialUnitaryBlockAverageDomain_iff [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        torusSpecialUnitaryBlockAverageDomain L N ↔
      U ∈ torusSpecialUnitaryBlockAverageDomain L N := by
  simp only [torusSpecialUnitaryBlockAverageDomain, Set.mem_preimage,
    toUnitaryField_gaugeTransform, gaugeTransform_mem_torusBlockAverageDomain_iff]

theorem measurableSet_torusSpecialUnitaryBlockAverageDomain [NeZero L] [NeZero N] :
    MeasurableSet (torusSpecialUnitaryBlockAverageDomain (ι := ι) (n := n) L N) :=
  ((isOpen_torusBlockAverageDomain (ι := ι) (A := Matrix n n ℂ) (L := L) (N := N)).preimage
    continuous_toUnitaryField).measurableSet

/-- **The generator of the double-contour average of a special unitary field** on the coarse link
`c`: the self-adjoint generator of the block average (0.4) of the field in `U(n)`. -/
noncomputable def torusSpecialUnitaryBlockGenerator (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : selfAdjoint (Matrix n n ℂ) :=
  ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L (toUnitaryField U)
    (torusBlockCenter L N c.site) c.dir⟩

theorem coe_torusSpecialUnitaryBlockGenerator
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    (torusSpecialUnitaryBlockGenerator L N U c : Matrix n n ℂ) =
      blockAverageGenerator (Pi.single · 1) L (toUnitaryField U) (torusBlockCenter L N c.site)
        c.dir :=
  rfl

/-- **The block-averaging map for special unitary fields** (0.4) in `SU(n)`: on the coarse link
`c`, `exp (i Y₀) U(c)`, `Y₀` the traceless part of the generator of the double-contour average
of the field in `U(n)` and `U(c)` the transport along the straight path of `c`. -/
noncomputable def torusSpecialUnitaryBlockAverageMap (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := fun c ↦
  ⟨NormedSpace.exp (I • (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c) :
      Matrix n n ℂ)) *
    ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ),
    mul_mem (Matrix.exp_I_smul_mem_specialUnitaryGroup
      (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c)).2.1
      (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c)).2.2)
      (pathHolonomy (Pi.single · 1) U _ _).2⟩

/-- In `U(n)`, the special unitary block average is `exp (i Y₀) U(c)`. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n
        (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c))) *
        pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)) := by
  rw [pathHolonomy_toUnitaryField]
  apply Subtype.ext
  rw [Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  rfl

/-- **The special unitary block average is the double-contour average** when the generator is
traceless. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c := by
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap,
    Matrix.tracelessToSelfAdjoint_tracelessPart_of_trace_eq_zero h]
  rfl

/-- **Gauge covariance of the block-averaging map for special unitary fields**, on every field:
the generator is conjugated by the frame at the block centre, and so are its traceless part and
its exponential. -/
theorem torusSpecialUnitaryBlockAverageMap_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (torusSpecialUnitaryBlockAverageMap L N U) := by
  ext1 c
  refine Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective ?_
  have hY : ((torusSpecialUnitaryBlockGenerator L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)) : Matrix n n ℂ) *
        (torusSpecialUnitaryBlockGenerator L N U c : Matrix n n ℂ) *
        star (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)) :
          Matrix n n ℂ) := by
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator,
      toUnitaryField_gaugeTransform, blockAverageGenerator_gaugeTransform]
    rfl
  have hexp : selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n
      (torusSpecialUnitaryBlockGenerator L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c))) =
      Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)) *
        selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n
          (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c))) *
        (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)))⁻¹ := by
    refine selfAdjoint.expUnitary_eq_mul_mul_inv _ ?_
    rw [Matrix.coe_tracelessToSelfAdjoint, Matrix.coe_tracelessToSelfAdjoint]
    exact Matrix.coe_tracelessPart_of_coe_eq_mul_mul_star _ hY
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap, hexp, toUnitaryField_gaugeTransform,
    pathHolonomy_gaugeTransform, pathEnd_replicate, gaugeTransform_apply, map_mul, map_mul,
    map_inv, toUnitary_torusSpecialUnitaryBlockAverageMap]
  simp only [comp_apply, LatticeLink.target, torusBlockCenter_add_single]
  group

/-- **The block-averaging map for special unitary fields is continuous on its domain.** -/
theorem continuousOn_torusSpecialUnitaryBlockAverageMap [NeZero L] [NeZero N] :
    ContinuousOn (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N)
      (torusSpecialUnitaryBlockAverageDomain L N) := by
  refine continuousOn_pi.2 fun c ↦ ?_
  have hY : ContinuousOn (fun U ↦ torusSpecialUnitaryBlockGenerator (ι := ι) (n := n) L N U c)
      (torusSpecialUnitaryBlockAverageDomain L N) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (continuousOn_blockAverageGenerator _ _ _ _).comp continuous_toUnitaryField.continuousOn
      fun U hU ↦ Set.mem_iInter.1 hU c
  have hP := (continuous_subtype_val.comp (Matrix.tracelessPart n).continuous).comp_continuousOn hY
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact ((NormedSpace.exp_continuous.comp_continuousOn (hP.const_smul I)).mul
    (continuous_subtype_val.comp (continuous_pathHolonomy (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)))).continuousOn).congr fun U _ ↦ rfl

/-- The block-averaging map for special unitary fields is almost everywhere measurable for every
measure restricted to its domain. -/
theorem aemeasurable_torusSpecialUnitaryBlockAverageMap [NeZero L] [NeZero N]
    (μ : Measure (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)) :
    AEMeasurable (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N)
      (μ.restrict (torusSpecialUnitaryBlockAverageDomain L N)) :=
  continuousOn_torusSpecialUnitaryBlockAverageMap.aemeasurable
    measurableSet_torusSpecialUnitaryBlockAverageDomain

/-- **The renormalization transformation of special unitary fields** (CMP 109 (0.13), (0.17)):
the push-forward `blockTransform` under the special unitary block average, a measure on the
`SU(n)`-valued coarse fields. -/
noncomputable def torusSpecialUnitaryBlockTransform (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (L N : ℕ) [NeZero L] [NeZero N]
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :=
  blockTransform ν (torusSpecialUnitaryBlockAverageDomain L N)
    (torusSpecialUnitaryBlockAverageMap L N) ρ

variable [NeZero L] [NeZero N] (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
  {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}

/-- **Expectations under the transformed measure** (0.13) for special unitary fields. -/
theorem lintegral_torusSpecialUnitaryBlockTransform (hρ : Measurable ρ)
    {F : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}
    (hF : Measurable F) :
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
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v) =
      torusSpecialUnitaryBlockTransform ν L N ρ :=
  map_gaugeTransform_blockTransform ν (MonoidHom.id _)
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
    (H := Matrix.specialUnitaryGroup n ℂ) ν (MonoidHom.id _)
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
