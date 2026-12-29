/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperator
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Multiplication by strongly measurable fields of operators on `Lp`

A field `T : α → F →L[𝕜] F` of operators is a **bounded field** (`IsBoundedField T μ`) if its
orbits `x ↦ T x v` are a.e. strongly measurable and its operator norm is a.e. bounded. It acts
on `Lp F p μ` pointwise, `(mulField T f) x = T x (f x)`. The field need not be measurable for
the operator norm: a unitary group `t ↦ U_t` is only strongly continuous. For a bounded
continuous field this is `MeasureTheory.Lp.mulL` (`mulField_eq_mulL`).

## Main definitions

* `MeasureTheory.Lp.IsBoundedField T μ`.
* `MeasureTheory.Lp.mulField p μ T`, with junk value `0` if `T` is not a bounded field.

## Main results

* `MeasureTheory.AEStronglyMeasurable.apply_of_forall`: `x ↦ T x (f x)` is a.e. strongly
  measurable if `f` and all orbits `x ↦ T x v` are.
* `HilbertBasis.aestronglyMeasurable_of_inner` (Pettis for a countable Hilbert basis): a family
  in a Hilbert space whose coefficients `⟪b i, f x⟫` are a.e. strongly measurable is a.e.
  strongly measurable.
* `MeasureTheory.Lp.coeFn_mulField`, `MeasureTheory.Lp.norm_mulField_le`,
  `MeasureTheory.Lp.mulField_comp_mulField`, `MeasureTheory.Lp.mulField_eq_mulL`,
  `MeasureTheory.Lp.norm_mulField_apply` (a field of isometries acts isometrically),
  `MeasureTheory.Lp.mulField_compMeasurePreserving` (transport by a measure-preserving map).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

variable {α : Type*} {m0 : MeasurableSpace α}

section Measurability

variable {μ : Measure α}

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A strongly measurable field of operators applied to a measurable function** is measurable:
approximate the function by simple functions. -/
theorem MeasureTheory.AEStronglyMeasurable.apply_of_forall {T : α → F →L[𝕜] G}
    (hT : ∀ v, AEStronglyMeasurable (fun x ↦ T x v) μ) {f : α → F}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x ↦ T x (f x)) μ := by
  classical
  obtain ⟨g, hg, hfg⟩ := hf
  have happrox (n : ℕ) : AEStronglyMeasurable (fun x ↦ T x (hg.approx n x)) μ := by
    have h : (fun x ↦ T x (hg.approx n x)) = fun x ↦ ∑ v ∈ (hg.approx n).range,
        ((hg.approx n) ⁻¹' {v}).indicator (fun x ↦ T x v) x := by
      funext x
      rw [Finset.sum_eq_single_of_mem (hg.approx n x) (SimpleFunc.mem_range_self _ x)
        fun v _ hv ↦ Set.indicator_of_notMem (s := (hg.approx n) ⁻¹' {v})
          (a := x) (fun h ↦ hv (Set.mem_singleton_iff.mp h).symm) _,
        Set.indicator_of_mem (Set.mem_preimage.2 (Set.mem_singleton _))]
    rw [h]
    exact Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦
      (hT v).indicator (SimpleFunc.measurableSet_fiber _ _)
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox ?_
  filter_upwards [hfg] with x hx
  rw [hx]
  exact ((T x).continuous.tendsto _).comp (hg.tendsto_approx x)

end Measurability

section Pettis

variable {μ : Measure α} {ι 𝕜 H : Type*} [Countable ι] [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- **Pettis' theorem for a countable Hilbert basis**: a function into a Hilbert space whose
coefficients in the basis are a.e. strongly measurable is a.e. strongly measurable, as the limit
of the partial sums of its expansion. -/
theorem HilbertBasis.aestronglyMeasurable_of_inner (b : HilbertBasis ι 𝕜 H) {f : α → H}
    (hf : ∀ i, AEStronglyMeasurable (fun x ↦ ⟪b i, f x⟫_𝕜) μ) : AEStronglyMeasurable f μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s x ↦ ∑ i ∈ s, ⟪b i, f x⟫_𝕜 • b i) (fun s ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).smul_const _
  · have h := b.hasSum_repr (f x)
    simp only [b.repr_apply_apply] at h
    exact h

end Pettis

namespace MeasureTheory.Lp

variable {p : ℝ≥0∞} {μ : Measure α} {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A **bounded field** of operators: a.e. strongly measurable orbits and an a.e. bound. -/
structure IsBoundedField (T : α → F →L[𝕜] F) (μ : Measure α) : Prop where
  aestronglyMeasurable_apply (v : F) : AEStronglyMeasurable (fun x ↦ T x v) μ
  exists_bound : ∃ C, ∀ᵐ x ∂μ, ‖T x‖ ≤ C

variable {T S : α → F →L[𝕜] F}

theorem IsBoundedField.memLp (hT : IsBoundedField T μ) (f : Lp F p μ) :
    MemLp (fun x ↦ T x (f x)) p μ := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  refine (Lp.memLp f).of_le_mul (AEStronglyMeasurable.apply_of_forall
    hT.aestronglyMeasurable_apply (Lp.aestronglyMeasurable f)) (c := C) ?_
  filter_upwards [hC] with x hx
  exact (T x).le_opNorm_of_le le_rfl |>.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The multiplication operator of a bounded field, as a linear map. -/
def mulFieldₗ (hT : IsBoundedField T μ) : Lp F p μ →ₗ[𝕜] Lp F p μ where
  toFun f := (hT.memLp f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(hT.memLp (f + g)).coeFn_toLp, Lp.coeFn_add f g, Lp.coeFn_add
      ((hT.memLp f).toLp _) ((hT.memLp g).toLp _), (hT.memLp f).coeFn_toLp,
      (hT.memLp g).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₅, h₂, Pi.add_apply, map_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(hT.memLp (c • f)).coeFn_toLp, Lp.coeFn_smul c f, Lp.coeFn_smul c
      ((hT.memLp f).toLp _), (hT.memLp f).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₄, h₂, Pi.smul_apply, map_smul]

open scoped Classical in
variable (p μ) in
/-- **The multiplication operator** `(mulField T f) x = T x (f x)` of a bounded field of
operators (`0` if `T` is not a bounded field). -/
def mulField [Fact (1 ≤ p)] (T : α → F →L[𝕜] F) : Lp F p μ →L[𝕜] Lp F p μ :=
  if hT : IsBoundedField T μ then
    (mulFieldₗ hT).mkContinuous hT.exists_bound.choose fun f ↦
      Lp.norm_le_mul_norm_of_ae_le_mul <| by
        filter_upwards [(hT.memLp f).coeFn_toLp, hT.exists_bound.choose_spec] with x h₁ h₂
        change ‖((hT.memLp f).toLp _ : Lp F p μ) x‖ ≤ _
        rw [h₁]
        exact (T x).le_opNorm_of_le le_rfl |>.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  else 0

variable [Fact (1 ≤ p)]

theorem coeFn_mulField (hT : IsBoundedField T μ) (f : Lp F p μ) :
    mulField p μ T f =ᵐ[μ] fun x ↦ T x (f x) := by
  rw [mulField, dite_eq_left_of_eq_true (eq_true hT)]
  exact (hT.memLp f).coeFn_toLp

theorem norm_mulField_le (hT : IsBoundedField T μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖T x‖ ≤ C) : ‖mulField p μ T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [coeFn_mulField hT f, hC] with x h₁ h₂
    rw [h₁]
    exact (T x).le_opNorm_of_le le_rfl |>.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- **A field of isometries acts isometrically.** -/
theorem norm_mulField_apply (hT : IsBoundedField T μ) (hiso : ∀ᵐ x ∂μ, ∀ v, ‖T x v‖ = ‖v‖)
    (f : Lp F p μ) : ‖mulField p μ T f‖ = ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖(mulField p μ T f) x‖ = ‖f x‖ := by
    filter_upwards [coeFn_mulField hT f, hiso] with x h₁ h₂
    rw [h₁, h₂]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) h]

theorem IsBoundedField.comp (hT : IsBoundedField T μ) (hS : IsBoundedField S μ) :
    IsBoundedField (fun x ↦ T x ∘L S x) μ := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  obtain ⟨D, hD⟩ := hS.exists_bound
  refine ⟨fun v ↦ AEStronglyMeasurable.apply_of_forall hT.aestronglyMeasurable_apply
    (hS.aestronglyMeasurable_apply v), C * D, ?_⟩
  filter_upwards [hC, hD] with x hx hx'
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hx hx' (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- **Multiplication operators compose pointwise.** -/
theorem mulField_comp_mulField (hT : IsBoundedField T μ) (hS : IsBoundedField S μ) :
    mulField p μ T ∘L mulField p μ S = mulField p μ (fun x ↦ T x ∘L S x) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulField hT (mulField p μ S f), coeFn_mulField hS f,
    coeFn_mulField (hT.comp hS) f] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, ContinuousLinearMap.comp_apply]

theorem isBoundedField_const (A : F →L[𝕜] F) : IsBoundedField (fun _ : α ↦ A) μ :=
  ⟨fun _ ↦ aestronglyMeasurable_const, ‖A‖, ae_of_all _ fun _ ↦ le_rfl⟩

/-- The constant field `1` acts as the identity. -/
theorem mulField_one : mulField p μ (fun _ : α ↦ (1 : F →L[𝕜] F)) = 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulField (isBoundedField_const (μ := μ) (1 : F →L[𝕜] F)) f] with x h
  rw [h]
  rfl

theorem IsBoundedField.comp_measurePreserving {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {T : β → F →L[𝕜] F} (hT : IsBoundedField T ν) :
    IsBoundedField (fun x ↦ T (φ x)) μ := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  exact ⟨fun v ↦ (hT.aestronglyMeasurable_apply v).comp_measurePreserving hφ, C,
    hφ.quasiMeasurePreserving.ae hC⟩

/-- **Multiplication operators are transported by measure-preserving maps**:
`M_{T ∘ φ} (f ∘ φ) = (M_T f) ∘ φ`. -/
theorem mulField_compMeasurePreserving {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {T : β → F →L[𝕜] F} (hT : IsBoundedField T ν)
    (f : Lp F p ν) :
    mulField p μ (fun x ↦ T (φ x)) (Lp.compMeasurePreserving φ hφ f) =
      Lp.compMeasurePreserving φ hφ (mulField p ν T f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulField (hT.comp_measurePreserving hφ) (Lp.compMeasurePreserving φ hφ f),
    Lp.coeFn_compMeasurePreserving (mulField p ν T f) hφ,
    hφ.quasiMeasurePreserving.ae (coeFn_mulField hT f),
    Lp.coeFn_compMeasurePreserving f hφ] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Function.comp_apply, h₃, h₄, Function.comp_apply]

section Continuous

variable [TopologicalSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]

theorem isBoundedField_of_boundedContinuous (T : α →ᵇ (F →L[𝕜] F)) : IsBoundedField T μ :=
  ⟨fun v ↦ ((ContinuousLinearMap.apply 𝕜 F v).continuous.comp T.continuous).aestronglyMeasurable,
    ‖T‖, ae_of_all _ fun x ↦ T.norm_coe_le_norm x⟩

/-- **For a bounded continuous field the multiplication operator is `mulL`.** -/
theorem mulField_eq_mulL [BorelSpace α] (T : α →ᵇ (F →L[𝕜] F)) :
    mulField p μ T = mulL p μ T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulField (isBoundedField_of_boundedContinuous T) f, coeFn_mulL T f]
    with x h₁ h₂
  rw [h₁, h₂]

/-- **A bounded field intertwines two continuous fields** if it does so pointwise. -/
theorem mulField_comp_mulL [BorelSpace α] (hT : IsBoundedField T μ) {G G' : α →ᵇ (F →L[𝕜] F)}
    (h : ∀ x, T x ∘L G x = G' x ∘L T x) :
    mulField p μ T ∘L mulL p μ G = mulL p μ G' ∘L mulField p μ T := by
  rw [← mulField_eq_mulL G, ← mulField_eq_mulL G',
    mulField_comp_mulField hT (isBoundedField_of_boundedContinuous G),
    mulField_comp_mulField (isBoundedField_of_boundedContinuous G') hT]
  exact congrArg (mulField p μ) (funext h)

end Continuous

end MeasureTheory.Lp
