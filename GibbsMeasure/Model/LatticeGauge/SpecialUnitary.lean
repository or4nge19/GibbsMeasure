/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFixingWeight
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgMeasurable
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Matrix

/-!
# The renormalization transformation of special unitary gauge fields

For a field `U` with values in `SU(n)`, the double-contour block average (0.4) of T. Bałaban,
CMP 109 (1987), of its image in `U(n)` (`toUnitaryField U`) on the coarse link `c` is
`exp (i Y) U(c)`, `Y` the self-adjoint generator (`torusSpecialUnitaryBlockGenerator`) and `U(c)`
the transport along the straight path. The **block-averaging map for special unitary fields**
`torusSpecialUnitaryBlockAverageMap L N` is `exp (i Y₀) U(c)`, `Y₀ = Y - (tr Y / n) 1` the
traceless part of the generator (`Matrix.specialUnitaryGroup.expTracelessPart`); it is
`SU(n)`-valued on every field, and it is the double-contour average whenever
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

**The block average with averaged contour variables (0.12).** For all small `r` and `ε` the
averaged contour variables of a special unitary field are special unitary
(`eventually_contourBarycenter_mem_range_toUnitary`, from (0.9) for `SU(n)`,
`Matrix.eventually_unitaryExpBarycenter_mem_specialUnitaryGroup`), and so are the loops of (0.12)
(`eventually_barycentricBlockLoop_mem_range_toUnitary`). The block-averaging map
`torusSpecialUnitaryBarycentricBlockAverageMap r ε L N` is `exp (i Y₀) U(c)` with `Y` the
generator of (0.12) of the field in `U(n)`; it is the block average (0.12) when `tr Y = 0`
(`toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_of_trace_eq_zero`), gauge covariant
and continuous on its domain for all small `r` and `ε`. The transformation
`torusSpecialUnitaryBarycentricBlockTransform` satisfies (0.13)
(`eventually_lintegral_torusSpecialUnitaryBarycentricBlockTransform`), coarse gauge invariance
(`eventually_map_gaugeTransform_torusSpecialUnitaryBarycentricBlockTransform`) and (0.15)–(0.16)
with the averaged contour variables in `SU(n)` (`specialUnitaryContourBarycenter`, covariant and
measurable for all small `r` and `ε`):
`eventually_torusSpecialUnitaryBarycentricBlockTransform_prod_gaugeFixing_mul`.
-/

@[expose] public section

open MeasureTheory Function Complex Filter Topology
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
noncomputable def torusSpecialUnitaryBlockAverageDomain (L N : ℕ) :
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
of the field in `U(n)` (`Matrix.specialUnitaryGroup.expTracelessPart`) and `U(c)` the transport
along the straight path of `c`. -/
noncomputable def torusSpecialUnitaryBlockAverageMap (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := fun c ↦
  Matrix.specialUnitaryGroup.expTracelessPart (torusSpecialUnitaryBlockGenerator L N U c) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))

/-- In `U(n)`, the special unitary block average is `exp (i Y₀) U(c)`. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      selfAdjoint.expUnitary (Matrix.tracelessToSelfAdjoint n
        (Matrix.tracelessPart n (torusSpecialUnitaryBlockGenerator L N U c))) *
        pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)) := by
  rw [torusSpecialUnitaryBlockAverageMap, map_mul,
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart, pathHolonomy_toUnitaryField]

/-- **The special unitary block average is the double-contour average** when the generator is
traceless. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c := by
  rw [torusSpecialUnitaryBlockAverageMap, map_mul,
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero h,
    ← pathHolonomy_toUnitaryField]
  rfl

/-- **Gauge covariance of the block-averaging map for special unitary fields**, on every field:
the generator is conjugated by the frame at the block centre, and so is the exponential of its
traceless part (`Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star`). -/
theorem torusSpecialUnitaryBlockAverageMap_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (torusSpecialUnitaryBlockAverageMap L N U) := by
  ext1 c
  have hY : ((torusSpecialUnitaryBlockGenerator L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) *
        (torusSpecialUnitaryBlockGenerator L N U c : Matrix n n ℂ) *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator,
      toUnitaryField_gaugeTransform, blockAverageGenerator_gaugeTransform]
    rfl
  rw [torusSpecialUnitaryBlockAverageMap,
    Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star _ hY,
    pathHolonomy_gaugeTransform, pathEnd_replicate, gaugeTransform_apply,
    torusSpecialUnitaryBlockAverageMap]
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
  exact (Matrix.specialUnitaryGroup.continuous_expTracelessPart.comp_continuousOn hY).mul
    (continuous_pathHolonomy _ _).continuousOn

/-- **The generator of the special unitary block average is Borel measurable** on every field: it
is a weighted sum of the arguments of loop transports (`blockAverageGenerator_eq_sum`), and the
argument is Borel on `U(n)` (`Matrix.measurable_argSelfAdjoint`). -/
theorem measurable_torusSpecialUnitaryBlockGenerator [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      torusSpecialUnitaryBlockGenerator L N U c := by
  have h : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ blockAverageGenerator (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir := by
    simp only [blockAverageGenerator_eq_sum]
    refine Finset.measurable_sum _ fun t _ ↦ Measurable.const_smul ?_ _
    exact measurable_subtype_coe.comp (Matrix.measurable_argSelfAdjoint.comp
      ((continuous_pathHolonomy _ _).comp continuous_toUnitaryField).measurable)
  exact h.subtype_mk

/-- **The special unitary block average is Borel measurable** on every field, not only on its
domain. -/
theorem measurable_torusSpecialUnitaryBlockAverageMap [NeZero L] [NeZero N] :
    Measurable (torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N) := by
  refine Measurable.of_eval fun c ↦ ?_
  change Measurable fun U ↦ Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBlockGenerator L N U c) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  exact (Matrix.specialUnitaryGroup.continuous_expTracelessPart.measurable.comp
    (measurable_torusSpecialUnitaryBlockGenerator c)).mul (continuous_pathHolonomy _ _).measurable

/-- **The renormalization transformation of special unitary fields** (CMP 109 (0.13), (0.17)):
the push-forward `blockTransform` under the special unitary block average, a measure on the
`SU(n)`-valued coarse fields. -/
noncomputable def torusSpecialUnitaryBlockTransform (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (L N : ℕ) [NeZero L] [NeZero N]
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :=
  blockTransform ν (torusSpecialUnitaryBlockAverageDomain L N)
    (torusSpecialUnitaryBlockAverageMap L N) ρ

section Transform

variable [NeZero L] [NeZero N] (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
  {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}

/-- **Expectations under the transformed measure** (0.13) for special unitary fields. -/
theorem lintegral_torusSpecialUnitaryBlockTransform (hρ : Measurable ρ)
    {F : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ V, F V ∂torusSpecialUnitaryBlockTransform ν L N ρ =
      ∫⁻ U in torusSpecialUnitaryBlockAverageDomain L N,
        ρ U * F (torusSpecialUnitaryBlockAverageMap L N U) ∂Measure.pi fun _ ↦ ν :=
  lintegral_blockTransform ν measurable_torusSpecialUnitaryBlockAverageMap.aemeasurable hρ hF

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
    measurable_torusSpecialUnitaryBlockAverageMap.aemeasurable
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
    measurable_torusSpecialUnitaryBlockAverageMap.aemeasurable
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

end Transform

/-! ### The block average with averaged contour variables (0.12) for special unitary fields -/

section Barycentric

/-- **The averaged contour variables of a special unitary field are special unitary, uniformly in
the torus** (0.9 for `SU(n)`): for all small `r` and `ε` and the offsets of a finite set, on every
torus `(ℤ/LN)^ι`. -/
theorem eventually_contourBarycenter_mem_range_toUnitary_uniform (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ (N : ℕ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)), contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q ∈
          Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) := by
  refine eventually_eventually_all_finset s fun q _ ↦ ?_
  filter_upwards [Matrix.eventually_unitaryExpBarycenter_mem_specialUnitaryGroup (n := n)
    (ι := contourFamily q)] with r hr
  filter_upwards [hr] with ε hε N U y
  have hhol (w : List (ι × Bool)) : ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  unfold contourBarycenter
  exact ⟨⟨_, hε _ _ (fun Γ ↦ hhol Γ) (hhol _)⟩, rfl⟩

/-- **The averaged contour variables of a special unitary field are special unitary** (0.9 for
`SU(n)`): for all small `r` and `ε` and the offsets of a finite set. -/
theorem eventually_contourBarycenter_mem_range_toUnitary (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s,
      ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)), contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q ∈
          Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
  (eventually_contourBarycenter_mem_range_toUnitary_uniform (n := n) (L := L) s).mono
    fun _ h ↦ h.mono fun _ h q hq ↦ h q hq N

/-- **The loops of (0.12) of a special unitary field are special unitary, uniformly in the
torus**: for all small `r` and `ε`, on every torus `(ℤ/LN)^ι`. -/
theorem eventually_barycentricBlockLoop_mem_range_toUnitary_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)) (μ : ι), ∀ q ∈ blockOffsets L,
        barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U) y μ q ∈
          Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) := by
  filter_upwards [eventually_contourBarycenter_mem_range_toUnitary_uniform (ι := ι) (n := n)
    (L := L) (blockOffsets L)] with r hr
  filter_upwards [hr] with ε h N U y μ q hq
  obtain ⟨g₁, hg₁⟩ := h q hq N U y
  obtain ⟨g₂, hg₂⟩ := h q hq N U (y + L • Pi.single μ 1)
  refine ⟨g₁ * pathHolonomy (Pi.single · 1) U (y + ∑ ν, q ν • Pi.single ν 1)
    (List.replicate L (μ, true)) * g₂⁻¹ *
      (pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true)))⁻¹, ?_⟩
  rw [barycentricBlockLoop, map_mul, map_mul, map_mul, map_inv, map_inv, hg₁, hg₂,
    pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField]

/-- **The loops of (0.12) of a special unitary field are special unitary**, for all small `r` and
`ε`. -/
theorem eventually_barycentricBlockLoop_mem_range_toUnitary :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)) (μ : ι), ∀ q ∈ blockOffsets L,
        barycentricBlockLoop r ε (Pi.single · 1) L (toUnitaryField U) y μ q ∈
          Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
  (eventually_barycentricBlockLoop_mem_range_toUnitary_uniform (ι := ι) (n := n)
    (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

/-- **The generator of (0.12) of a special unitary field** on the coarse link `c`: the
self-adjoint generator of the block average (0.12) of the field in `U(n)`. -/
noncomputable def torusSpecialUnitaryBarycentricBlockGenerator (r ε : ℝ) (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) : selfAdjoint (Matrix n n ℂ) :=
  ⟨_, barycentricBlockAverageGenerator_mem_selfAdjoint r ε (Pi.single · 1) L (toUnitaryField U)
    (torusBlockCenter L N c.site) c.dir⟩

theorem coe_torusSpecialUnitaryBarycentricBlockGenerator (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι) :
    (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c : Matrix n n ℂ) =
      barycentricBlockAverageGenerator r ε (Pi.single · 1) L (toUnitaryField U)
        (torusBlockCenter L N c.site) c.dir :=
  rfl

/-- **The block-averaging map (0.12) for special unitary fields** in `SU(n)`: on the coarse link
`c`, `exp (i Y₀) U(c)`, `Y₀` the traceless part of the generator of the block average (0.12) of
the field in `U(n)` and `U(c)` the transport along the straight path of `c`. -/
noncomputable def torusSpecialUnitaryBarycentricBlockAverageMap (r ε : ℝ) (L N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ := fun c ↦
  Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))

/-- **The special unitary block average (0.12) is the block average (0.12)** when the generator
is traceless. -/
theorem toUnitary_torusSpecialUnitaryBarycentricBlockAverageMap_of_trace_eq_zero (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ((torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0) :
    Matrix.specialUnitaryGroup.toUnitary
        (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U c) =
      torusBarycentricBlockAverageMap (A := Matrix n n ℂ) r ε L N (toUnitaryField U) c := by
  rw [torusSpecialUnitaryBarycentricBlockAverageMap, map_mul,
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero h,
    ← pathHolonomy_toUnitaryField]
  rfl

/-- **The special unitary block average (0.12) does not depend on the tolerances** on its
domain, uniformly in the torus: there is a set `G` of pairs `(r, ε)` containing, for all small
`r`, all small `ε`, such that for any two pairs of `G` and every field in the domain of (0.12) on
`c` at both, the averages on `c` agree (`exists_barycentricBlockAverageGenerator_eq`). -/
theorem exists_torusSpecialUnitaryBarycentricBlockAverageMap_eq :
    ∃ G ∈ (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℝ)), ∀ p ∈ G, ∀ p' ∈ G, ∀ (N : ℕ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (c : LatticeLink (ι → ZMod N) ι),
        toUnitaryField U ∈ barycentricBlockAverageDomain p.1 p.2 (Pi.single · 1) L
            (torusBlockCenter L N c.site) c.dir →
          toUnitaryField U ∈ barycentricBlockAverageDomain p'.1 p'.2 (Pi.single · 1) L
            (torusBlockCenter L N c.site) c.dir →
            torusSpecialUnitaryBarycentricBlockAverageMap p.1 p.2 L N U c =
              torusSpecialUnitaryBarycentricBlockAverageMap p'.1 p'.2 L N U c := by
  obtain ⟨G, hG, hGeq⟩ := exists_barycentricBlockAverageGenerator_eq (A := Matrix n n ℂ)
    (ι := ι) L
  refine ⟨G, hG, fun p hp p' hp' N U c hU hU' ↦ ?_⟩
  have h : torusSpecialUnitaryBarycentricBlockGenerator p.1 p.2 L N U c =
      torusSpecialUnitaryBarycentricBlockGenerator p'.1 p'.2 L N U c :=
    Subtype.ext (hGeq p hp p' hp' _ _ _ _ _ hU hU')
  simp only [torusSpecialUnitaryBarycentricBlockAverageMap, h]

/-- **Gauge covariance of the block-averaging map (0.12) for special unitary fields**, for all
small `r` and `ε`. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform [NeZero L]
    [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
        torusSpecialUnitaryBarycentricBlockAverageMap r ε L N
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L N)
            (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U) := by
  filter_upwards [eventually_barycentricBlockAverageGenerator_gaugeTransform
    (A := Matrix n n ℂ) (ι := ι) (Pi.single · (1 : ZMod (L * N))) L] with r hr
  filter_upwards [hr] with ε hgen u U
  ext1 c
  have hY : ((torusSpecialUnitaryBarycentricBlockGenerator r ε L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) *
        (torusSpecialUnitaryBarycentricBlockGenerator r ε L N U c : Matrix n n ℂ) *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator,
      coe_torusSpecialUnitaryBarycentricBlockGenerator, toUnitaryField_gaugeTransform, hgen]
    rfl
  rw [torusSpecialUnitaryBarycentricBlockAverageMap,
    Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star _ hY,
    pathHolonomy_gaugeTransform, pathEnd_replicate, gaugeTransform_apply,
    torusSpecialUnitaryBarycentricBlockAverageMap]
  simp only [comp_apply, LatticeLink.target, torusBlockCenter_add_single]
  group

/-- **The domain of the block-averaging map (0.12) for special unitary fields**: the fields whose
image in `U(n)` lies in the domain of the block average (0.12). -/
noncomputable def torusSpecialUnitaryBarycentricBlockAverageDomain (r ε : ℝ) (L N : ℕ) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :=
  toUnitaryField ⁻¹' torusBarycentricBlockAverageDomain (A := Matrix n n ℂ) r ε L N

theorem eventually_isOpen_torusSpecialUnitaryBarycentricBlockAverageDomain [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsOpen (torusSpecialUnitaryBarycentricBlockAverageDomain (ι := ι) (n := n) r ε L N) := by
  filter_upwards [eventually_isOpen_torusBarycentricBlockAverageDomain (A := Matrix n n ℂ)
    (ι := ι) (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε h
  exact h.preimage continuous_toUnitaryField

theorem eventually_gaugeTransform_mem_torusSpecialUnitaryBarycentricBlockAverageDomain_iff
    [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
            torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N ↔
          U ∈ torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N := by
  filter_upwards [eventually_gaugeTransform_mem_torusBarycentricBlockAverageDomain_iff
    (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε h u U
  simp only [torusSpecialUnitaryBarycentricBlockAverageDomain, Set.mem_preimage,
    toUnitaryField_gaugeTransform, h]

/-- **The block-averaging map (0.12) for special unitary fields is continuous on its domain,
uniformly in the torus**: for all small `r` and `ε`, on every torus `(ℤ/LN)^ι`. -/
theorem eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform
    [NeZero L] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ContinuousOn (torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N)
        (torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N) := by
  filter_upwards [eventually_continuousOn_barycentricBlockAverageGenerator_uniform
    (A := Matrix n n ℂ) (ι := ι) L] with r hr
  filter_upwards [hr] with ε h N _
  refine continuousOn_pi.2 fun c ↦ ?_
  have hY : ContinuousOn
      (fun U ↦ torusSpecialUnitaryBarycentricBlockGenerator (ι := ι) (n := n) r ε L N U c)
      (torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (h (ι → ZMod (L * N)) (Pi.single · (1 : ZMod (L * N))) _ _).comp
      continuous_toUnitaryField.continuousOn fun U hU ↦ Set.mem_iInter.1 hU c
  exact (Matrix.specialUnitaryGroup.continuous_expTracelessPart.comp_continuousOn hY).mul
    (continuous_pathHolonomy _ _).continuousOn

/-- **The block-averaging map (0.12) for special unitary fields is continuous on its domain**,
for all small `r` and `ε`. -/
theorem eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap [NeZero L]
    [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn (torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n) r ε L N)
        (torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N) :=
  (eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform (ι := ι)
    (n := n) (L := L)).mono fun _ h ↦ h.mono fun _ h ↦ h N

/-- For all small `r` and `ε`, the domain of the block-averaging map (0.12) for special unitary
fields is measurable and the map is almost everywhere measurable on it. -/
theorem eventually_aemeasurable_torusSpecialUnitaryBarycentricBlockAverageMap [NeZero L]
    [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      MeasurableSet (torusSpecialUnitaryBarycentricBlockAverageDomain (ι := ι) (n := n) r ε L N) ∧
        ∀ μ : Measure (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ),
          AEMeasurable (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N)
            (μ.restrict (torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N)) := by
  filter_upwards [eventually_isOpen_torusSpecialUnitaryBarycentricBlockAverageDomain (ι := ι)
    (n := n) (L := L) (N := N),
    eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap
      (ι := ι) (n := n) (L := L) (N := N)] with r ho hc
  filter_upwards [ho, hc] with ε ho hc
  exact ⟨ho.measurableSet, fun μ ↦ hc.aemeasurable ho.measurableSet⟩

open scoped Classical in
/-- **The averaged contour variable of a special unitary field, in `SU(n)`**: the averaged
contour variable `𝐔(y, y + ∑ q μ e μ)` of the field in `U(n)` when it is special unitary, which is
always the case for all small `r` and `ε` (`eventually_contourBarycenter_mem_range_toUnitary`),
and `1` otherwise. -/
noncomputable def specialUnitaryContourBarycenter (r ε : ℝ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (q : ι → ℤ) : Matrix.specialUnitaryGroup n ℂ :=
  if h : ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ then ⟨_, h⟩ else 1

theorem toUnitary_specialUnitaryContourBarycenter_of_mem {r ε : ℝ}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * N)} {q : ι → ℤ}
    (h : contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q ∈
      Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n))) :
    Matrix.specialUnitaryGroup.toUnitary (specialUnitaryContourBarycenter r ε U y q) =
      contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q := by
  obtain ⟨g, hg⟩ := h
  have hmem : ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [← hg]
    exact g.2
  apply Subtype.ext
  simp only [specialUnitaryContourBarycenter, hmem, ↓reduceDIte]
  rfl

/-- **Gauge covariance of the averaged contour variables in `SU(n)`, uniformly in the torus**: for
all small `r` and `ε` and the offsets of a finite set, on every torus `(ℤ/LN)^ι`,
`𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹`. -/
theorem eventually_specialUnitaryContourBarycenter_gaugeTransform_uniform [NeZero L]
    (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ (N : ℕ) [NeZero N]
      (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)),
        specialUnitaryContourBarycenter r ε
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y q =
          u y * specialUnitaryContourBarycenter r ε U y q *
            (u (y + ∑ μ, q μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ := by
  filter_upwards [eventually_contourBarycenter_mem_range_toUnitary_uniform (ι := ι) (n := n)
    (L := L) s, eventually_contourBarycenter_gaugeTransform_uniform (A := Matrix n n ℂ) (ι := ι)
      s] with r hm hc
  filter_upwards [hm, hc] with ε hm hc q hq N _ u U y
  refine Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective ?_
  rw [map_mul, map_mul, map_inv, toUnitary_specialUnitaryContourBarycenter_of_mem (hm q hq N _ y),
    toUnitary_specialUnitaryContourBarycenter_of_mem (hm q hq N _ y), toUnitaryField_gaugeTransform,
    hc q hq _ (Pi.single · (1 : ZMod (L * N)))]
  rfl

/-- **Gauge covariance of the averaged contour variables in `SU(n)`**: for all small `r` and `ε`
and the offsets of a finite set, `𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹`. -/
theorem eventually_specialUnitaryContourBarycenter_gaugeTransform [NeZero L] [NeZero N]
    (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s,
      ∀ (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
        (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
        (y : ι → ZMod (L * N)),
        specialUnitaryContourBarycenter r ε
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y q =
          u y * specialUnitaryContourBarycenter r ε U y q *
            (u (y + ∑ μ, q μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ :=
  (eventually_specialUnitaryContourBarycenter_gaugeTransform_uniform (n := n) (L := L) s).mono
    fun _ h ↦ h.mono fun _ h q hq ↦ h q hq N

/-- **Measurability of the averaged contour variables in `SU(n)`, uniformly in the torus**, for
all small `r` and `ε` and the offsets of a finite set. -/
theorem eventually_measurable_specialUnitaryContourBarycenter_uniform (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ (N : ℕ) (y : ι → ZMod (L * N)),
      Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
        specialUnitaryContourBarycenter r ε U y q := by
  filter_upwards [eventually_contourBarycenter_mem_range_toUnitary_uniform (ι := ι) (n := n)
    (L := L) s, eventually_measurable_contourBarycenter_uniform (A := Matrix n n ℂ) (ι := ι)
      s] with r hm hmeas
  filter_upwards [hm, hmeas] with ε hm hmeas q hq N y
  have hmem (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
      ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    obtain ⟨g, hg⟩ := hm q hq N U y
    rw [← hg]
    exact g.2
  have h : (fun U ↦ specialUnitaryContourBarycenter r ε U y q) = fun U ↦
      (⟨_, hmem U⟩ : Matrix.specialUnitaryGroup n ℂ) :=
    funext fun U ↦ by simp only [specialUnitaryContourBarycenter, hmem U, ↓reduceDIte]
  have hU : Measurable (toUnitaryField (ι := ι) (n := n) (L := L) (N := N)) :=
    Measurable.of_eval fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.measurable.comp
        (measurable_pi_apply l)
  rw [h]
  exact (measurable_subtype_coe.comp
    ((hmeas q hq _ (Pi.single · (1 : ZMod (L * N))) y).comp hU)).subtype_mk

/-- **Measurability of the averaged contour variables in `SU(n)`**, for all small `r` and `ε` and
the offsets of a finite set. -/
theorem eventually_measurable_specialUnitaryContourBarycenter (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ y : ι → ZMod (L * N),
      Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
        specialUnitaryContourBarycenter r ε U y q :=
  (eventually_measurable_specialUnitaryContourBarycenter_uniform (n := n) (L := L) s).mono
    fun _ h ↦ h.mono fun _ h q hq ↦ h q hq N

variable (ν : Measure (Matrix.specialUnitaryGroup n ℂ))

/-- **The renormalization transformation (0.12) of special unitary fields**: the push-forward
`blockTransform` under the special unitary block average (0.12), a measure on the `SU(n)`-valued
coarse fields. -/
noncomputable def torusSpecialUnitaryBarycentricBlockTransform (r ε : ℝ)
    (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (L N : ℕ) [NeZero L] [NeZero N]
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) :=
  blockTransform ν (torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N)
    (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N) ρ

/-- **Expectations under the transformed measure** (0.13) for (0.12) and special unitary fields,
for all small `r` and `ε`. -/
theorem eventually_lintegral_torusSpecialUnitaryBarycentricBlockTransform [NeZero L] [NeZero N] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞},
        Measurable ρ →
      ∀ {F : (LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞}, Measurable F →
        ∫⁻ V, F V ∂torusSpecialUnitaryBarycentricBlockTransform r ε ν L N ρ =
          ∫⁻ U in torusSpecialUnitaryBarycentricBlockAverageDomain r ε L N,
            ρ U * F (torusSpecialUnitaryBarycentricBlockAverageMap r ε L N U)
              ∂Measure.pi fun _ ↦ ν := by
  filter_upwards [eventually_aemeasurable_torusSpecialUnitaryBarycentricBlockAverageMap
    (ι := ι) (n := n) (L := L) (N := N)] with r hr
  filter_upwards [hr] with ε h ρ hρ F hF
  exact lintegral_blockTransform ν (h.2 _) hρ hF

/-- **Gauge invariance of the renormalization transformation (0.12) of special unitary fields**:
for all small `r` and `ε`, a left- and right-invariant `ν` and a gauge-invariant `ρ`, the
transformed measure is invariant under every `SU(n)`-valued gauge transformation of the coarse
torus. -/
theorem eventually_map_gaugeTransform_torusSpecialUnitaryBarycentricBlockTransform [NeZero L]
    [NeZero N] [SigmaFinite ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞},
        Measurable ρ →
      (∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        ρ U) → ∀ v : (ι → ZMod N) → Matrix.specialUnitaryGroup n ℂ,
        (torusSpecialUnitaryBarycentricBlockTransform r ε ν L N ρ).map
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v) =
          torusSpecialUnitaryBarycentricBlockTransform r ε ν L N ρ := by
  filter_upwards [eventually_aemeasurable_torusSpecialUnitaryBarycentricBlockAverageMap
    (ι := ι) (n := n) (L := L) (N := N),
    eventually_gaugeTransform_mem_torusSpecialUnitaryBarycentricBlockAverageDomain_iff
      (ι := ι) (n := n) (L := L) (N := N),
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform (ι := ι) (n := n)
      (L := L) (N := N)] with r hm hd hM
  filter_upwards [hm, hd, hM] with ε hm hd hM ρ hρ hρu v
  exact map_gaugeTransform_blockTransform ν (MonoidHom.id _) hm.1 (hm.2 _) hd hM hρ hρu v

/-- **Gauge fixing with the exponential weight and the averaged contour variables in the
renormalization transformation (0.12) of special unitary fields** (CMP 109 (0.12), (0.15)–(0.16)):
for all small `r` and `ε`, a left- and right-invariant probability `ν` on `SU(n)` positive on open
sets (its Haar probability) and `ρ` invariant under the gauge transformations equal to `1` at the
block centres, multiplying `ρ` by `∏_x f (𝐔(y, x)) / z`,
`f = χ(|g - 1| < ε₀) exp (-(1 - Re tr g) / α)`, over the sites `x` that are not block centres, `y`
the centre of the block of `x`, does not change the transformed measure. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockTransform_prod_gaugeFixing_mul [NeZero L]
    [NeZero N] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    [ν.IsOpenPosMeasure] {α ε₀ : ℝ} (hα : 0 < α) (hε₀ : 0 < ε₀) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {ρ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ≥0∞},
        Measurable ρ →
      (∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
          ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) →
      torusSpecialUnitaryBarycentricBlockTransform r ε ν L N (fun U ↦ ENNReal.ofReal
          (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
            gaugeFixing α ε₀ ((specialUnitaryContourBarycenter r ε U
              (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) /
              ∫ g, gaugeFixing α ε₀ (g : Matrix n n ℂ) ∂ν) * ρ U) =
        torusSpecialUnitaryBarycentricBlockTransform r ε ν L N ρ := by
  filter_upwards [eventually_specialUnitaryContourBarycenter_gaugeTransform (ι := ι) (n := n)
      (L := L) (N := N) (blockOffsets L),
    eventually_measurable_specialUnitaryContourBarycenter (ι := ι) (n := n) (L := L) (N := N)
      (blockOffsets L),
    eventually_aemeasurable_torusSpecialUnitaryBarycentricBlockAverageMap (ι := ι) (n := n)
      (L := L) (N := N),
    eventually_gaugeTransform_mem_torusSpecialUnitaryBarycentricBlockAverageDomain_iff (ι := ι)
      (n := n) (L := L) (N := N),
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform (ι := ι) (n := n)
      (L := L) (N := N)] with r hc hw hm hd hM
  filter_upwards [hc, hw, hm, hd, hM] with ε hc hw hm hd hM ρ hρ hρu
  refine blockTransform_prod_mul_of_covariant (G := Matrix.specialUnitaryGroup n ℂ)
    (H := Matrix.specialUnitaryGroup n ℂ) ν (MonoidHom.id _) hm.1 (hm.2 _) hd hM
    (fun x U ↦ specialUnitaryContourBarycenter r ε U
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x))
    (fun x ↦ hw _ (torusBlockOffset_mem_blockOffsets x) _)
    (f := fun g ↦ gaugeFixing α ε₀ (g : Matrix n n ℂ)) (fun u hu x _ U ↦ ?_)
    ((measurable_gaugeFixing α ε₀).comp measurable_subtype_coe)
    (fun g ↦ gaugeFixing_nonneg α ε₀ _) (integral_gaugeFixing_specialUnitary_pos ν hα hε₀).ne'
    hρ hρu
  rw [hc _ (torusBlockOffset_mem_blockOffsets x), hu, one_mul, sum_zsmul_single_one,
    torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

end Barycentric

end LatticeGauge
