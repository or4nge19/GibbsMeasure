/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTrace
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Gram

/-!
# The reflection rule for transfer operators

A slab integrand `g : Z → S → Z → Matrix J J ℂ` (lower mirror, interior, upper mirror) has the
transfer operator `𝔖[g]` on `L²(ζ ⊗ count)` (`transferOp`). Reflecting a slab exchanges its two
mirrors and conjugates the coefficients of its integrand. If the reflected integrand `g'` is

`g'(x, w, x')_{I' I} = conj g((A (x', I')).1, θ w, (B (x, I)).1)_{(B (x, I)).2, (A (x', I')).2}`

for a measure-preserving equivalence `θ` of the interiors and measure-preserving relabelings `A`,
`B` of the mirror space `Z × J` (the reflected positions of the mirrors and of the modes), then

`𝔖[g'] = V_A 𝔖[g]⋆ V_B⁻¹`, `V_A f = f ∘ A`

(`transferOp_eq_comp_adjoint_comp`, [LP1] `eq:slab-operator-rules`, the reflection rule, and
`eq:slab-matrix-adjoint`). Only the integrand of the original slab is assumed measurable with a
square-integrable absolute kernel. With trivial relabelings, the reflected integrand
`(g(x', θ w, x))ᴴ` (`reflectSlabIntegrand`) has the adjoint operator
(`transferOp_reflectSlabIntegrand`).

* `HasL2Kernel.relabel`: relabeling an operator by measure-preserving equivalences on both
  sides relabels its kernel, `(y, x) ↦ k(A y, B x)`.
* `transferKernel_eq_conj_of_reflect`, `transferAbsKernel_eq_of_reflect`: the kernels of the
  reflected integrand.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-matrix-adjoint`, `eq:slab-operator-rules`.
-/

@[expose] public section

open Set
open scoped ENNReal ComplexConjugate

namespace MeasureTheory

open L2Kernel

/-! ### Relabeling a kernel operator -/

section Relabel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Relabeling a kernel operator on both sides**: if `T` has the kernel `k` and `A`, `B` are
measure-preserving equivalences, then `f ↦ (T (f ∘ B⁻¹)) ∘ A` has the kernel
`(y, x) ↦ k(A y, B x)`. -/
theorem HasL2Kernel.relabel {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : X × X → ℂ}
    (hT : HasL2Kernel T k) (A B : X ≃ᵐ X) (hA : MeasurePreserving A μ μ)
    (hB : MeasurePreserving B μ μ) :
    HasL2Kernel ((Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L T ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).toContinuousLinearMap)
      fun p ↦ k (A p.1, B p.2) := fun f ↦ by
  set f' := Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm f
  have h1 : (f' : X → ℂ) =ᵐ[μ] f ∘ B.symm := Lp.coeFn_compMeasurePreserving f hB.symm
  filter_upwards [Lp.coeFn_compMeasurePreserving (T f') hA,
    hA.quasiMeasurePreserving.ae_eq_comp (hT f')] with y hy1 hy2
  change (Lp.compMeasurePreservingₗᵢ ℂ A hA (T f') : X → ℂ) y = _
  rw [show (Lp.compMeasurePreservingₗᵢ ℂ A hA (T f') : X → ℂ) =
    (Lp.compMeasurePreserving A hA (T f') : X → ℂ) from rfl, hy1, Function.comp_apply]
  have hy2' : (T f' : X → ℂ) (A y) = ∫ x, k (A y, x) * f' x ∂μ := hy2
  rw [hy2', integral_congr_ae (h1.mono fun x hx ↦ by rw [hx]),
    ← hB.integral_comp B.measurableEmbedding]
  simp

end Relabel

/-! ### The reflection rule -/

section Reflection

variable {Z S S' J : Type*} [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace S']
  {ν : Measure S} {ν' : Measure S'} {ζ : Measure Z}

omit [MeasurableSpace Z] in
/-- **The transfer kernel of a reflected slab integrand** is the relabeled adjoint kernel:
`K'(y, x) = conj K(B x, A y)`. -/
theorem transferKernel_eq_conj_of_reflect {g : Z → S → Z → Matrix J J ℂ}
    {g' : Z → S' → Z → Matrix J J ℂ} (θ : S' ≃ᵐ S) (hθ : MeasurePreserving θ ν' ν)
    (A B : Z × J → Z × J)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      conj (g (A (x', I')).1 (θ w) (B (x, I)).1 (B (x, I)).2 (A (x', I')).2))
    (p : (Z × J) × (Z × J)) :
    transferKernel ν' g' p = conj (transferKernel ν g (B p.2, A p.1)) := by
  simp only [transferKernel, hrel, Prod.mk.eta]
  rw [integral_conj]
  congr 1
  exact hθ.integral_comp θ.measurableEmbedding
    (fun w ↦ g (A p.1).1 w (B p.2).1 (B p.2).2 (A p.1).2)

omit [MeasurableSpace Z] in
/-- **The absolute transfer kernel of a reflected slab integrand** is the relabeled swapped
absolute kernel. -/
theorem transferAbsKernel_eq_of_reflect {g : Z → S → Z → Matrix J J ℂ}
    {g' : Z → S' → Z → Matrix J J ℂ} (θ : S' ≃ᵐ S) (hθ : MeasurePreserving θ ν' ν)
    (A B : Z × J → Z × J)
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      conj (g (A (x', I')).1 (θ w) (B (x, I)).1 (B (x, I)).2 (A (x', I')).2))
    (p : (Z × J) × (Z × J)) :
    transferAbsKernel ν' g' p = transferAbsKernel ν g (B p.2, A p.1) := by
  simp only [transferAbsKernel, hrel, Prod.mk.eta, RCLike.eNorm_conj]
  exact hθ.lintegral_comp_emb θ.measurableEmbedding
    (fun w ↦ ‖g (A p.1).1 w (B p.2).1 (B p.2).2 (A p.1).2‖ₑ)

variable [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

/-- **The adjoint of a transfer operator** has the adjoint transfer kernel
`(y, x) ↦ conj K(x, y)`. -/
theorem hasL2Kernel_adjoint_transferOp [SFinite ν] [SFinite ζ] {g : Z → S → Z → Matrix J J ℂ}
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    HasL2Kernel (ContinuousLinearMap.adjoint (transferOp ν ζ g))
      fun p ↦ conj (transferKernel ν g (p.2, p.1)) := by
  classical
  have hK := memLp_transferKernel (ζ := ζ) hg h2
  have h := hasL2Kernel_integralOperator _ (memLp_adjointKernel hK)
  rw [← adjoint_integralOperator] at h
  rwa [transferOp, dite_eq_left hK]

omit [MeasurableSingletonClass J] in
/-- The transfer operator of an integrand whose transfer kernel is square integrable has that
kernel. -/
theorem hasL2Kernel_transferOp_of_memLp [SFinite ζ] {g : Z → S → Z → Matrix J J ℂ}
    (hm : MemLp (transferKernel ν g) 2 ((ζ.prod Measure.count).prod (ζ.prod Measure.count))) :
    HasL2Kernel (transferOp ν ζ g) (transferKernel ν g) := by
  classical
  rw [transferOp, dite_eq_left hm]
  exact hasL2Kernel_integralOperator _ hm

/-- **The reflection rule** ([LP1] `eq:slab-operator-rules`, `eq:slab-matrix-adjoint`): if the
reflected integrand is
`g'(x, w, x')_{I' I} = conj g((A (x', I')).1, θ w, (B (x, I)).1)_{(B (x, I)).2, (A (x', I')).2}`
with `θ`, `A`, `B` measure preserving, then `𝔖[g'] = V_A 𝔖[g]⋆ V_B⁻¹`, `V_A f = f ∘ A`. -/
theorem transferOp_eq_comp_adjoint_comp [SFinite ν] [SFinite ζ] {g : Z → S → Z → Matrix J J ℂ}
    {g' : Z → S' → Z → Matrix J J ℂ} (θ : S' ≃ᵐ S) (hθ : MeasurePreserving θ ν' ν)
    (A B : Z × J ≃ᵐ Z × J)
    (hA : MeasurePreserving A (ζ.prod Measure.count) (ζ.prod Measure.count))
    (hB : MeasurePreserving B (ζ.prod Measure.count) (ζ.prod Measure.count))
    (hrel : ∀ x w x' I' I, g' x w x' I' I =
      conj (g (A (x', I')).1 (θ w) (B (x, I)).1 (B (x, I)).2 (A (x', I')).2))
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    transferOp ν' ζ g' = (Lp.compMeasurePreservingₗᵢ ℂ A hA).toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (transferOp ν ζ g) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ B.symm hB.symm).toContinuousLinearMap := by
  have hK := memLp_transferKernel (ζ := ζ) hg h2
  have hR := (hasL2Kernel_adjoint_transferOp hg h2).relabel A B hA hB
  have hk' : transferKernel ν' g' = fun p ↦ conj (transferKernel ν g (B p.2, A p.1)) :=
    funext (transferKernel_eq_conj_of_reflect θ hθ A B hrel)
  have hm : MemLp (transferKernel ν' g') 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hk']
    exact (memLp_adjointKernel hK).comp_measurePreserving (hA.prod hB)
  have hS := hasL2Kernel_transferOp_of_memLp hm
  rw [hk'] at hS
  exact hS.unique hR

variable (θ : S' → S) in
/-- **The reflected slab integrand** `(Θ g)(x, w, x') = (g(x', θ w, x))ᴴ`: the mirrors exchanged,
the interior reflected and the coefficients conjugate transposed. -/
def reflectSlabIntegrand (g : Z → S → Z → Matrix J J ℂ) : Z → S' → Z → Matrix J J ℂ :=
  fun x w x' ↦ (g x' (θ w) x).conjTranspose

/-- **The reflection rule with fixed mirrors**: the reflected slab integrand has the adjoint
transfer operator, `𝔖[Θ g] = 𝔖[g]⋆`. -/
theorem transferOp_reflectSlabIntegrand [SFinite ν] [SFinite ζ] {g : Z → S → Z → Matrix J J ℂ}
    (θ : S' ≃ᵐ S) (hθ : MeasurePreserving θ ν' ν)
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    transferOp ν' ζ (reflectSlabIntegrand θ g) =
      ContinuousLinearMap.adjoint (transferOp ν ζ g) := by
  have hK := memLp_transferKernel (ζ := ζ) hg h2
  have hk' : transferKernel ν' (reflectSlabIntegrand θ g) =
      fun p ↦ conj (transferKernel ν g (p.2, p.1)) :=
    funext (transferKernel_eq_conj_of_reflect θ hθ id id
      (fun x w x' I' I ↦ by simp [reflectSlabIntegrand, Matrix.conjTranspose_apply]))
  have hm : MemLp (transferKernel ν' (reflectSlabIntegrand θ g)) 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hk']
    exact memLp_adjointKernel hK
  have hS := hasL2Kernel_transferOp_of_memLp hm
  rw [hk'] at hS
  exact hS.unique (hasL2Kernel_adjoint_transferOp hg h2)

end Reflection

end MeasureTheory
