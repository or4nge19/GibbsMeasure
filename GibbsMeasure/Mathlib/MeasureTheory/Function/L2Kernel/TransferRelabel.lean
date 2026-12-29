/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferReflection

/-!
# Transfer operators of integrands relabeled on the output side

A slab whose upper mirror is read through a measure-preserving relabeling `A` of the mirror
space `Z × J` (a translation of the upper collar and of the crossing modes), with signs `s` of
modulus one on the output (the reordering signs of the modes), has the transfer operator
`𝔖[g'] = M_s V_A 𝔖[g]` (`transferOp_eq_unitMul_comp`), where `V_A f = f ∘ A` and `M_s` is the
multiplication by `s` (`Lp.unitMulₗᵢ`, a linear isometry of `L²`). Since `M_s V_A` is an isometry,
`𝔖[g']⋆ 𝔖[g'] = 𝔖[g]⋆ 𝔖[g]` (`adjoint_comp_transferOp_eq_of_relabel`): the folds
`tr ((𝔖⋆ 𝔖)^N)` and the Schatten norms of the two slabs agree. This is the translation rule of
[LP1] `eq:slab-operator-rules` (`𝔖[G_v] = V_v 𝔖[G]`) in the form used by the closing of a
twisted torus (`prop:slab-fold-holder`, second line).

* `Lp.unitMulₗᵢ`, `Lp.coeFn_unitMulₗᵢ`: multiplication by a measurable function of modulus one.
* `HasL2Kernel.unitMul_comp`, `HasL2Kernel.comp_measurePreserving_left`: the kernels of
  `M_s T` and `V_A T`.
* `unitMul_comp_compMeasurePreserving_mem_unitary`: `M_s V_A` is unitary (`M_s` and `V_A` are
  onto, `Lp.unitMulₗᵢ_surjective`, `Lp.compMeasurePreserving_surjective`), so the relabeling
  operators of the slab rules are unitary; `ContinuousLinearMap.norm_le_one_of_mem_unitary`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2–4.3,
  `eq:slab-operator-rules`, `prop:slab-fold-holder`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

open L2Kernel

/-! ### Multiplication by a function of modulus one -/

section UnitMul

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem memLp_unitMul {s : X → ℂ} (hs : Measurable s) (h1 : ∀ x, ‖s x‖ = 1)
    (f : Lp ℂ 2 μ) : MemLp (fun x ↦ s x * f x) 2 μ :=
  (Lp.memLp f).of_le (hs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x ↦ by rw [norm_mul, h1, one_mul])

/-- **The multiplication by a measurable function of modulus one**, a linear isometry of `L²`. -/
noncomputable def Lp.unitMulₗᵢ (s : X → ℂ) (hs : Measurable s) (h1 : ∀ x, ‖s x‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_unitMul hs h1 f).toLp (fun x ↦ s x * f x)
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitMul hs h1 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_unitMul hs h1 f).toLp _) ((memLp_unitMul hs h1 g).toLp _),
      (memLp_unitMul hs h1 f).coeFn_toLp, (memLp_unitMul hs h1 g).coeFn_toLp,
      Lp.coeFn_add f g] with x e1 e2 e3 e4 e5
    rw [e1, e2, Pi.add_apply, e3, e4, e5, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_unitMul hs h1 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_unitMul hs h1 f).toLp _), (memLp_unitMul hs h1 f).coeFn_toLp,
      Lp.coeFn_smul c f] with x e1 e2 e3 e4
    rw [e1, e4, RingHom.id_apply, e2]
    simp only [Pi.smul_apply]
    rw [e3, smul_eq_mul, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(memLp_unitMul hs h1 f).toLp (fun x ↦ s x * f x)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (f := fun x ↦ s x * f x)
      (hs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun x ↦ by rw [norm_mul, h1, one_mul])

theorem Lp.coeFn_unitMulₗᵢ (s : X → ℂ) (hs : Measurable s) (h1 : ∀ x, ‖s x‖ = 1)
    (f : Lp ℂ 2 μ) : (Lp.unitMulₗᵢ s hs h1 f : X → ℂ) =ᵐ[μ] fun x ↦ s x * f x := by
  change ((memLp_unitMul hs h1 f).toLp (fun x ↦ s x * f x) : X → ℂ) =ᵐ[μ] _
  exact (memLp_unitMul hs h1 f).coeFn_toLp

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- **The kernel of `M_s T`** is `(y, x) ↦ s y k(y, x)`. -/
theorem HasL2Kernel.unitMul_comp {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {k : Y × X → ℂ}
    (hT : HasL2Kernel T k) (s : Y → ℂ) (hs : Measurable s) (h1 : ∀ y, ‖s y‖ = 1) :
    HasL2Kernel ((Lp.unitMulₗᵢ s hs h1).toContinuousLinearMap ∘L T)
      fun p ↦ s p.1 * k p := fun f ↦ by
  filter_upwards [Lp.coeFn_unitMulₗᵢ s hs h1 (T f), hT f] with y e1 e2
  change (Lp.unitMulₗᵢ s hs h1 (T f) : Y → ℂ) y = _
  rw [e1, e2, ← integral_const_mul]
  simp only [mul_assoc]

/-- **The kernel of `V_A T`**, `V_A f = f ∘ A` for a measure-preserving equivalence `A`, is
`(y, x) ↦ k(A y, x)`. -/
theorem HasL2Kernel.comp_measurePreserving_left {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν}
    {k : Y × X → ℂ} (hT : HasL2Kernel T k) (A : Y ≃ᵐ Y) (hA : MeasurePreserving A ν ν) :
    HasL2Kernel ((Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L T)
      fun p ↦ k (A p.1, p.2) := fun f ↦ by
  filter_upwards [Lp.coeFn_compMeasurePreserving (T f) hA,
    hA.quasiMeasurePreserving.ae_eq_comp (hT f)] with y e1 e2
  change (Lp.compMeasurePreservingₗᵢ ℂ A hA (T f) : Y → ℂ) y = _
  rw [show (Lp.compMeasurePreservingₗᵢ ℂ A hA (T f) : Y → ℂ) =
    (Lp.compMeasurePreserving A hA (T f) : Y → ℂ) from rfl, e1, Function.comp_apply]
  exact e2

end UnitMul

/-! ### The relabeling operators are unitary -/

section UnitaryRelabel

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplication by a measurable function of modulus one is onto `L²`: its inverse is the
multiplication by the conjugate. -/
theorem Lp.unitMulₗᵢ_surjective (s : X → ℂ) (hs : Measurable s) (h1 : ∀ x, ‖s x‖ = 1) :
    Function.Surjective (Lp.unitMulₗᵢ (μ := μ) s hs h1) := fun f ↦ by
  have hm : Measurable fun x ↦ (starRingEnd ℂ) (s x) := Complex.continuous_conj.measurable.comp hs
  have hc : ∀ x, ‖(starRingEnd ℂ) (s x)‖ = 1 := fun x ↦ by rw [Complex.norm_conj, h1]
  refine ⟨Lp.unitMulₗᵢ _ hm hc f, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_unitMulₗᵢ s hs h1 (Lp.unitMulₗᵢ _ hm hc f),
    Lp.coeFn_unitMulₗᵢ _ hm hc f] with x e1 e2
  rw [e1, e2, ← mul_assoc, Complex.mul_conj', h1]
  simp

/-- Composition with a measure-preserving measurable equivalence is onto `Lp`: its inverse is the
composition with the inverse equivalence. -/
theorem Lp.compMeasurePreserving_surjective {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (A : X ≃ᵐ Y) (hA : MeasurePreserving A μ ν) :
    Function.Surjective (Lp.compMeasurePreserving (E := E) (p := p) A hA) := fun f ↦ by
  refine ⟨Lp.compMeasurePreserving A.symm (MeasurePreserving.symm A hA) f, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving A.symm (MeasurePreserving.symm A hA) f) hA,
    hA.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (MeasurePreserving.symm A hA))] with x e1 e2
  rw [e1, e2]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

/-- A surjective linear isometry of a Hilbert space is unitary (`Unitary.linearIsometryEquiv`). -/
theorem _root_.LinearIsometry.toContinuousLinearMap_mem_unitary {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (f : H →ₗᵢ[𝕜] H)
    (hf : Function.Surjective f) : f.toContinuousLinearMap ∈ unitary (H →L[𝕜] H) :=
  (Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective f hf)).2

/-- A unitary operator has norm at most `1` (`norm_map_of_mem_unitary`). -/
theorem _root_.ContinuousLinearMap.norm_le_one_of_mem_unitary {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {U : H →L[𝕜] H}
    (hU : U ∈ unitary (H →L[𝕜] H)) : ‖U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary hU x).le

/-- **The relabeling operator `M_s V_A` is unitary** (`V_A f = f ∘ A`, `A` a measure-preserving
measurable equivalence, `M_s` the multiplication by `s`, `|s| = 1`): the operator of
`transferOp_eq_unitMul_comp`, e.g. the signed translation `V_v` of the mirror data in [LP1]
`eq:slab-operator-rules`. -/
theorem unitMul_comp_compMeasurePreserving_mem_unitary (A : X ≃ᵐ X)
    (hA : MeasurePreserving A μ μ) (s : X → ℂ) (hs : Measurable s) (h1 : ∀ x, ‖s x‖ = 1) :
    (Lp.unitMulₗᵢ s hs h1).toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∈
        unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  mul_mem (LinearIsometry.toContinuousLinearMap_mem_unitary _ (Lp.unitMulₗᵢ_surjective s hs h1))
    (LinearIsometry.toContinuousLinearMap_mem_unitary _ (Lp.compMeasurePreserving_surjective A hA))

end UnitaryRelabel

/-! ### The relabeling rule for transfer operators -/

section Relabel

variable {Z S J : Type*} [MeasurableSpace Z] [MeasurableSpace S] {ν : Measure S}
  {ζ : Measure Z} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

omit [MeasurableSpace Z] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
/-- **The transfer kernel of an integrand relabeled on the output side.** -/
theorem transferKernel_eq_of_relabel {g g' : Z → S → Z → Matrix J J ℂ} (A : Z × J → Z × J)
    (s : Z × J → ℂ)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w (A (x', I')).1 (A (x', I')).2 I)
    (p : (Z × J) × (Z × J)) :
    transferKernel ν g' p = s p.1 * transferKernel ν g (A p.1, p.2) := by
  simp only [transferKernel, hrel, Prod.mk.eta]
  exact integral_const_mul _ _

/-- **The relabeling rule** ([LP1] `eq:slab-operator-rules`, the translation of a slab): if
`g'(x, w, x')_{I' I} = s(x', I') g(x, w, (A (x', I')).1)_{(A (x', I')).2, I}` with `A` measure
preserving and `|s| = 1`, then `𝔖[g'] = M_s V_A 𝔖[g]`. -/
theorem transferOp_eq_unitMul_comp [SFinite ν] [SFinite ζ] {g g' : Z → S → Z → Matrix J J ℂ}
    (A : Z × J ≃ᵐ Z × J) (hA : MeasurePreserving A (ζ.prod Measure.count) (ζ.prod Measure.count))
    (s : Z × J → ℂ) (hs : Measurable s) (h1 : ∀ y, ‖s y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w (A (x', I')).1 (A (x', I')).2 I)
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    transferOp ν ζ g' = (Lp.unitMulₗᵢ s hs h1).toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L transferOp ν ζ g := by
  have hK := memLp_transferKernel (ζ := ζ) hg h2
  have hR := ((hasL2Kernel_transferOp hg h2).comp_measurePreserving_left A hA).unitMul_comp s hs h1
  have hk' : transferKernel ν g' = fun p ↦ s p.1 * transferKernel ν g (A p.1, p.2) :=
    funext (transferKernel_eq_of_relabel A s hrel)
  have hm : MemLp (transferKernel ν g') 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hk']
    have hc := hK.comp_measurePreserving (hA.prod (MeasurePreserving.id (ζ.prod Measure.count)))
    refine hc.of_le ((hs.comp measurable_fst).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, h1, one_mul]
    rfl
  have hS := hasL2Kernel_transferOp_of_memLp hm
  rw [hk'] at hS
  exact hS.unique hR

/-- **The relabeled slab has the same `𝔖⋆ 𝔖`**: with the hypotheses of
`transferOp_eq_unitMul_comp`, `𝔖[g']⋆ 𝔖[g'] = 𝔖[g]⋆ 𝔖[g]`, so the folds `tr ((𝔖⋆ 𝔖)^N)` of the
two slabs agree. -/
theorem adjoint_comp_transferOp_eq_of_relabel [SFinite ν] [SFinite ζ]
    {g g' : Z → S → Z → Matrix J J ℂ}
    (A : Z × J ≃ᵐ Z × J) (hA : MeasurePreserving A (ζ.prod Measure.count) (ζ.prod Measure.count))
    (s : Z × J → ℂ) (hs : Measurable s) (h1 : ∀ y, ‖s y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I = s (x', I') * g x w (A (x', I')).1 (A (x', I')).2 I)
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    ContinuousLinearMap.adjoint (transferOp ν ζ g') ∘L transferOp ν ζ g' =
      ContinuousLinearMap.adjoint (transferOp ν ζ g) ∘L transferOp ν ζ g := by
  have e : ∀ (V : Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J))) (Y : Lp ℂ 2 (ζ.prod (Measure.count :
        Measure J)) →L[ℂ] Lp ℂ 2 (ζ.prod (Measure.count : Measure J))),
      (∀ f, ‖V f‖ = ‖f‖) → ContinuousLinearMap.adjoint V ∘L (V ∘L Y) = Y := fun V Y hV ↦ by
    rw [← ContinuousLinearMap.comp_assoc,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self V).1 hV]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [transferOp_eq_unitMul_comp A hA s hs h1 hrel hg h2, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [e _ _ fun f ↦ LinearIsometry.norm_map _ f, e _ _ fun f ↦ LinearIsometry.norm_map _ f]

end Relabel

/-! ### The signed reflection rule -/

section SignedReflection

open scoped ComplexConjugate

variable {Z S S' J : Type*} [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace S']
  {ν : Measure S} {ν' : Measure S'} {ζ : Measure Z} [MeasurableSpace J] [Countable J]
  [MeasurableSingletonClass J]

/-- **The reflection rule with a sign** ([LP1] `eq:slab-operator-rules`, a reflection composed
with a translation): if the reflected integrand is
`g'(x, w, x')_{I' I} = s(x', I') conj g(a, θ w, b)_{β α}` with `(a, α) = A (x', I')`,
`(b, β) = B (x, I)`, `θ`, `A`, `B` measure preserving and `|s| = 1`, then
`𝔖[g'] = M_s V_A 𝔖[g]⋆ V_B⁻¹`. -/
theorem transferOp_eq_unitMul_comp_adjoint_comp [SFinite ν] [SFinite ζ]
    {g : Z → S → Z → Matrix J J ℂ} {g' : Z → S' → Z → Matrix J J ℂ} (θ : S' ≃ᵐ S)
    (hθ : MeasurePreserving θ ν' ν) (A B : Z × J ≃ᵐ Z × J)
    (hA : MeasurePreserving A (ζ.prod Measure.count) (ζ.prod Measure.count))
    (hB : MeasurePreserving B (ζ.prod Measure.count) (ζ.prod Measure.count))
    (s : Z × J → ℂ) (hs : Measurable s) (h1 : ∀ y, ‖s y‖ = 1)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      s (x', I') * conj (g (A (x', I')).1 (θ w) (B (x, I)).1 (B (x, I)).2 (A (x', I')).2))
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    transferOp ν' ζ g' = (Lp.unitMulₗᵢ s hs h1).toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (transferOp ν ζ g) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).toContinuousLinearMap := by
  have hK := memLp_transferKernel (ζ := ζ) hg h2
  have hR := ((hasL2Kernel_adjoint_transferOp hg h2).relabel A B hA hB).unitMul_comp s hs h1
  have hk' : transferKernel ν' g' = fun p ↦ s p.1 * conj (transferKernel ν g (B p.2, A p.1)) := by
    funext p
    simp only [transferKernel, hrel, Prod.mk.eta]
    rw [integral_const_mul, integral_conj]
    congr 2
    exact hθ.integral_comp θ.measurableEmbedding
      (fun w ↦ g (A p.1).1 w (B p.2).1 (B p.2).2 (A p.1).2)
  have hm : MemLp (transferKernel ν' g') 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hk']
    have hc := (memLp_adjointKernel hK).comp_measurePreserving (hA.prod hB)
    refine hc.of_le ((hs.comp measurable_fst).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, h1, one_mul]
    rfl
  have hS := hasL2Kernel_transferOp_of_memLp hm
  rw [hk'] at hS
  exact hS.unique hR

end SignedReflection

end MeasureTheory
