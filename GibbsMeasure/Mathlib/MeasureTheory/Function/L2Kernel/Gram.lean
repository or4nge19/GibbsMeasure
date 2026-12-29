/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel

/-!
# Gram kernels: `K = B B⋆` from the kernels

An operator on `L²` is determined by its kernel (`MeasureTheory.HasL2Kernel.unique`). If `T` has
the square-integrable kernel `k`, an operator with the kernel `(x, y) ↦ conj k(y, x)` is its
adjoint (`HasL2Kernel.eq_adjoint`); in particular the adjoint of an integral operator is the
integral operator of the adjoint kernel (`adjoint_integralOperator`). Hence an operator `K` on
`L²(ν)` whose kernel is the Gram kernel `(y, y') ↦ ∫ B(y, ξ) conj B(y', ξ) dγ(ξ)` of a
square-integrable `B` is `K = T T⋆`, `T` the operator of the kernel `B`, which is Hilbert–Schmidt
(`HasL2Kernel.eq_comp_adjoint_of_gram`). This is the positivity and the Hilbert–Schmidt square root
of a transfer operator with a Gram kernel, with no spectral theorem and no Mercer theorem.
Conjugating by a measure-preserving equivalence `g` relabels the kernel by `g`
(`HasL2Kernel.conj_measurePreserving`).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

namespace MeasureTheory

open L2Kernel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {γ : Measure Z}

/-- **An operator is determined by its kernel.** -/
theorem HasL2Kernel.unique {T T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {k : Y × X → ℂ} (h : HasL2Kernel T k)
    (h' : HasL2Kernel T' k) : T = T' :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext ((h f).trans (h' f).symm)

/-- Taking the integral operator preserves finite sums of square-integrable kernels. -/
theorem integralOperator_finsetSum [SFinite μ] [SFinite ν] {ι : Type*} (s : Finset ι)
    (k : ι → Y × X → ℂ) (hk : ∀ i, MemLp (k i) 2 (ν.prod μ)) :
    integralOperator (fun p ↦ ∑ i ∈ s, k i p)
        (memLp_finsetSum s fun i _ ↦ hk i) =
      ∑ i ∈ s, integralOperator (k i) (hk i) :=
  (hasL2Kernel_integralOperator _ _).unique
    (HasL2Kernel.finsetSum s (fun i _ ↦ hasL2Kernel_integralOperator _ (hk i))
      fun i _ ↦ ae_memLp_slice (hk i))

/-- **The adjoint kernel**: if `T` has the square-integrable kernel `k` and `S` has the kernel
`(x, y) ↦ conj k(y, x)`, then `S = T⋆`. -/
theorem HasL2Kernel.eq_adjoint [SFinite μ] [SFinite ν] {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν}
    {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ} {k : Y × X → ℂ} (hT : HasL2Kernel T k)
    (hS : HasL2Kernel S fun p ↦ conj (k (p.2, p.1))) (hk : MemLp k 2 (ν.prod μ)) :
    S = ContinuousLinearMap.adjoint T := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  have hint := integrable_mul_mul_prod (Lp.memLp f) ((Lp.memLp g).star)
    (hk.comp_measurePreserving Measure.measurePreserving_swap)
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪(S g : X → ℂ) x, (f : X → ℂ) x⟫_ℂ ∂μ
      = ∫ x, ∫ y, (f : X → ℂ) x * k (y, x) * conj ((g : Y → ℂ) y) ∂ν ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hS g] with x hx
        rw [hx, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [map_mul, Complex.conj_conj]
        ring
    _ = ∫ y, ∫ x, (f : X → ℂ) x * k (y, x) * conj ((g : Y → ℂ) y) ∂μ ∂ν :=
        integral_integral_swap (f := fun x y ↦ (f : X → ℂ) x * k (y, x) * conj ((g : Y → ℂ) y))
          (hint.congr (ae_of_all _ fun p ↦ rfl))
    _ = ∫ y, ⟪(g : Y → ℂ) y, (T f : Y → ℂ) y⟫_ℂ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT f] with y hy
        rw [hy, RCLike.inner_apply, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only
        ring

/-- **A Gram kernel is `T T⋆`**: if `K` on `L²(ν)` has the kernel
`(y, y') ↦ ∫ B(y, ξ) conj B(y', ξ) dγ(ξ)` of a square-integrable `B`, `T : L²(γ) → L²(ν)` has the
kernel `B` and `S` the kernel `(ξ, y) ↦ conj B(y, ξ)`, then `S = T⋆` and `K = T T⋆`; `T` is
Hilbert–Schmidt (`tsum_enorm_apply_sq_ne_top_of_hasL2Kernel`). -/
theorem HasL2Kernel.eq_comp_adjoint_of_gram [SFinite ν] [SFinite γ]
    {K : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {T : Lp ℂ 2 γ →L[ℂ] Lp ℂ 2 ν}
    {S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 γ} {B : Y × Z → ℂ} (hB : MemLp B 2 (ν.prod γ))
    (hK : HasL2Kernel K fun p ↦ ∫ ξ, B (p.1, ξ) * conj (B (p.2, ξ)) ∂γ) (hT : HasL2Kernel T B)
    (hS : HasL2Kernel S fun p ↦ conj (B (p.2, p.1))) :
    S = ContinuousLinearMap.adjoint T ∧ K = T ∘L ContinuousLinearMap.adjoint T := by
  have hS' := hT.eq_adjoint hS hB
  refine ⟨hS', ?_⟩
  have hB' : MemLp (fun p : Z × Y ↦ conj (B (p.2, p.1))) 2 (γ.prod ν) :=
    (hB.comp_measurePreserving Measure.measurePreserving_swap).star
  rw [← hS']
  exact hK.unique (HasL2Kernel.comp hS hT hB' hB)

/-- **The adjoint of an integral operator** is the integral operator of the adjoint kernel
`(x, y) ↦ conj k(y, x)` (`HasL2Kernel.eq_adjoint`). -/
theorem adjoint_integralOperator [SFinite μ] [SFinite ν] (k : Y × X → ℂ)
    (hk : MemLp k 2 (ν.prod μ)) :
    ContinuousLinearMap.adjoint (integralOperator k hk) =
      integralOperator (fun p : X × Y ↦ conj (k (p.2, p.1))) (memLp_adjointKernel hk) :=
  ((hasL2Kernel_integralOperator k hk).eq_adjoint
    (hasL2Kernel_integralOperator _ (memLp_adjointKernel hk)) hk).symm

/-- **Conjugating a kernel operator by a measure-preserving equivalence** relabels the kernel:
if `T` has the kernel `k`, then `f ↦ (T (f ∘ g⁻¹)) ∘ g` has the kernel `(y, x) ↦ k(g y, g x)`. -/
theorem HasL2Kernel.conj_measurePreserving {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : X × X → ℂ}
    (hT : HasL2Kernel T k) (g : X ≃ᵐ X) (hg : MeasurePreserving g μ μ) :
    HasL2Kernel ((Lp.compMeasurePreservingₗᵢ ℂ g hg).toContinuousLinearMap ∘L T ∘L
      (Lp.compMeasurePreservingₗᵢ ℂ g.symm hg.symm).toContinuousLinearMap)
      fun p ↦ k (g p.1, g p.2) := fun f ↦ by
  set f' := Lp.compMeasurePreservingₗᵢ ℂ g.symm hg.symm f
  have h1 : (f' : X → ℂ) =ᵐ[μ] f ∘ g.symm := Lp.coeFn_compMeasurePreserving f hg.symm
  filter_upwards [Lp.coeFn_compMeasurePreserving (T f') hg,
    hg.quasiMeasurePreserving.ae_eq_comp (hT f')] with y hy1 hy2
  change (Lp.compMeasurePreservingₗᵢ ℂ g hg (T f') : X → ℂ) y = _
  rw [show (Lp.compMeasurePreservingₗᵢ ℂ g hg (T f') : X → ℂ) =
    (Lp.compMeasurePreserving g hg (T f') : X → ℂ) from rfl, hy1, Function.comp_apply]
  have hy2' : (T f' : X → ℂ) (g y) = ∫ x, k (g y, x) * f' x ∂μ := hy2
  rw [hy2']
  rw [integral_congr_ae (h1.mono fun x hx ↦ by rw [hx]),
    ← hg.integral_comp g.measurableEmbedding]
  simp

end MeasureTheory
