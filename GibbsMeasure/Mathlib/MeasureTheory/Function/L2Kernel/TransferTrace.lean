/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Linear
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PiProdCount
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import Mathlib.MeasureTheory.Integral.Pi
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiSigma

/-!
# The transfer-matrix trace formula with a closing twist

A periodic chain of `m + 2` slabs is described by a **mirror space** `Z × J` (the configurations
`Z` of a mirror, with a `σ`-finite measure `ζ`, and finitely many modes `J`, counted), and for each
slab `j` an **interior space** `S j` (with a `σ`-finite measure `ν j`, the heights of the slabs
being arbitrary) and a matrix-valued **slab integrand** `g j : Z → S j → Z → Matrix J J ℂ` of its
lower mirror, its interior and its upper mirror. Its **transfer kernel**

`K_j((x', I'), (x, I)) = ∫ g_j(x, w, x')_{I' I} dν_j(w)` (`transferKernel`)

defines the transfer operator of the slab on `L²(ζ ⊗ count)`. The slab `j` lies below the slab
`j - 1`; the chain closes through a **twist** `W`, `(W f)(z, I) = u(z, I) f(φ z, σ I)`, `φ` a
measure-preserving equivalence of the mirror configurations, `σ` a permutation of the modes and
`u` a bounded function (a translation of the mirror, a character, a parity of the modes). Then

`Tr (W 𝔖₀ 𝔖₁ ⋯ 𝔖_{m+1}) = ∫ tr (M(x_{m+1}) ∏ⱼ g_j(x_j, w_j, x_{j-1}^φ)) d(ζ^{m+2} ⊗ ∏ⱼ νⱼ)`,

the upper mirror of the slab `0` being `φ` of the lowest mirror (`twistUpper`) and
`M(z)_{I I'} = u(z, I) [I' = σ I]` (`twistMatrix`). Nothing here refers to a lattice: the mirror
configurations and the slab interiors are arbitrary measure spaces, so the formula applies to the
time slices of a product torus, to twisted tori (a translation of the cross section at the
closing), and to diagonal slicings.

## Main definitions

* `MeasureTheory.transferKernel`, `MeasureTheory.transferAbsKernel`, `MeasureTheory.transferOp`.
* `MeasureTheory.twistMatrix`, `MeasureTheory.twistUpper`.

## Main results

* `MeasureTheory.tsum_inner_mul_list_prod_apply_eq_integral_cyclicKernel`: **the operator half**,
  on any `L²(μ)`: `Tr (W T₀ ⋯ T_{n+1}) = ∫ k₀' k₁ ⋯ k_{n+1}` for kernel operators `Tᵢ` and a closing
  operator `W` with `W T₀` of kernel `k₀'`; with a twist `(W f)(y) = u(y) f(Φ y)`
  (`HasL2Kernel.comp_twist`, `memLp_twist`), `k₀'(y, x) = u(y) k₀(Φ y, x)`
  (`tsum_inner_twist_mul_list_prod_apply_eq_integral_cyclicKernel`).
* `MeasureTheory.tsum_inner_list_prod_eq_integral_trace_transferKernel`: **the transfer-matrix trace
  formula** for slabs of arbitrary interiors.
* `MeasureTheory.tsum_inner_mul_list_prod_eq_integral_trace_twist`,
  `MeasureTheory.tsum_inner_mul_list_prod_eq_integral_trace_twist_pi`: **the trace formula with a
  closing twist**, over the mirrors and the interiors, or slab by slab.
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace

namespace List

/-- **A factor in front of an ordered product is absorbed into its first factor.** -/
theorem mul_prod_ofFn_eq_prod_ofFn_update {M : Type*} [Monoid M] {n : ℕ} (w : M)
    (f : Fin (n + 1) → M) :
    w * (List.ofFn f).prod = (List.ofFn (Function.update f 0 (w * f 0))).prod := by
  rw [List.ofFn_succ (f := Function.update f 0 (w * f 0)), List.prod_cons, Function.update_self,
    List.ofFn_succ (f := f), List.prod_cons, ← mul_assoc]
  congr 2

end List

namespace MeasureTheory

open L2Kernel

/-! ### A twist after a kernel operator -/

section Twist

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **A twist after a kernel operator**: if `(W f)(y) = u(y) f(Φ y)` with `Φ` measure preserving
and `T` has the kernel `k`, then `W T` has the kernel `u(y) k(Φ y, x)`. -/
theorem HasL2Kernel.comp_twist {T W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : X × X → ℂ}
    (hT : HasL2Kernel T k) {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ) {u : X → ℂ}
    (hW : ∀ f, (W f : X → ℂ) =ᵐ[μ] fun y ↦ u y * f (Φ y)) :
    HasL2Kernel (W ∘L T) fun p ↦ u p.1 * k (Φ p.1, p.2) := by
  intro f
  filter_upwards [hW (T f), hΦ.quasiMeasurePreserving.ae_eq_comp (hT f)] with y hy1 hy2
  rw [ContinuousLinearMap.comp_apply, hy1]
  simp only [Function.comp_apply] at hy2
  rw [hy2, ← integral_const_mul]
  simp only [mul_assoc]

/-- **The twisted kernel is square integrable** for a bounded measurable `u`. -/
theorem memLp_twist [SFinite μ] {k : X × X → ℂ} (hk : MemLp k 2 (μ.prod μ)) {Φ : X → X}
    (hΦ : MeasurePreserving Φ μ μ) {u : X → ℂ} (hu : StronglyMeasurable u) {C : ℝ}
    (hC : ∀ y, ‖u y‖ ≤ C) :
    MemLp (fun p : X × X ↦ u p.1 * k (Φ p.1, p.2)) 2 (μ.prod μ) :=
  memLp_mul_left (k := fun p ↦ k (Φ p.1, p.2))
    (hk.comp_measurePreserving (hΦ.prod (MeasurePreserving.id μ))) hu hC

variable [SigmaFinite μ]

/-- **The trace of a cyclic product of kernel operators with a closing operator** (the operator
half of the transfer-matrix trace formula with a closing twist): for kernel operators
`T₀, …, T_{n+1}` on `L²(μ)` with kernels `kᵢ` and an operator `W` such that `W T₀` has the
square-integrable kernel `k₀'`, in every countable Hilbert basis,
`Tr (W T₀ T₁ ⋯ T_{n+1}) = ∫ k₀'(x₀, x₁) k₁(x₁, x₂) ⋯ k_{n+1}(x_{n+1}, x₀) dμ^{n+2}(x)`. -/
theorem tsum_inner_mul_list_prod_apply_eq_integral_cyclicKernel {n : ℕ}
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (T : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : Fin (n + 2) → X × X → ℂ) (hT : ∀ i, HasL2Kernel (T i) (k i))
    (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) (hks : ∀ i, StronglyMeasurable (k i))
    {k₀ : X × X → ℂ} (hW : HasL2Kernel (W * T 0) k₀) (hk₀ : MemLp k₀ 2 (μ.prod μ))
    (hk₀s : StronglyMeasurable k₀) {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' j, ⟪b j, (W * (List.ofFn T).prod) (b j)⟫_ℂ =
      ∫ x, cyclicKernel (Function.update k 0 k₀) x ∂(Measure.pi fun _ ↦ μ) := by
  rw [List.mul_prod_ofFn_eq_prod_ofFn_update]
  refine tsum_inner_list_prod_apply_eq_integral_cyclicKernel _ _ (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_) b <;> rcases eq_or_ne i 0 with rfl | hi
  · simpa only [Function.update_self] using hW
  · simpa only [Function.update_of_ne hi] using hT i
  · simpa only [Function.update_self] using hk₀
  · simpa only [Function.update_of_ne hi] using hk i
  · simpa only [Function.update_self] using hk₀s
  · simpa only [Function.update_of_ne hi] using hks i

/-- **The trace formula with a closing twist**: if `(W f)(y) = u(y) f(Φ y)` with `Φ` measure
preserving and `u` bounded (a translation, a character, a parity), then
`Tr (W T₀ T₁ ⋯ T_{n+1}) = ∫ u(x₀) k₀(Φ x₀, x₁) k₁(x₁, x₂) ⋯ k_{n+1}(x_{n+1}, x₀) dμ^{n+2}(x)`. -/
theorem tsum_inner_twist_mul_list_prod_apply_eq_integral_cyclicKernel {n : ℕ}
    (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (T : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (k : Fin (n + 2) → X × X → ℂ) (hT : ∀ i, HasL2Kernel (T i) (k i))
    (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) (hks : ∀ i, StronglyMeasurable (k i)) {Φ : X → X}
    (hΦ : MeasurePreserving Φ μ μ) {u : X → ℂ} (hu : StronglyMeasurable u) {C : ℝ}
    (hC : ∀ y, ‖u y‖ ≤ C) (hW : ∀ f, (W f : X → ℂ) =ᵐ[μ] fun y ↦ u y * f (Φ y)) {ι : Type*}
    [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' j, ⟪b j, (W * (List.ofFn T).prod) (b j)⟫_ℂ =
      ∫ x, cyclicKernel (Function.update k 0 fun p ↦ u p.1 * k 0 (Φ p.1, p.2)) x
        ∂(Measure.pi fun _ ↦ μ) :=
  tsum_inner_mul_list_prod_apply_eq_integral_cyclicKernel W T k hT hk hks
    ((hT 0).comp_twist hΦ hW) (memLp_twist (hk 0) hΦ hu hC)
    ((hu.comp_measurable measurable_fst).mul ((hks 0).comp_measurable
      ((hΦ.measurable.comp measurable_fst).prodMk measurable_snd))) b

end Twist

/-! ### Transfer kernels -/

section Kernel

variable {Z S J : Type*} [MeasurableSpace Z] [MeasurableSpace S] {ν : Measure S}

variable (ν) in
/-- **The transfer kernel** of a slab integrand `g`: at the upper mirror `(x', I')` and the lower
mirror `(x, I)`, `∫ g(x, w, x')_{I' I} dν(w)`. -/
noncomputable def transferKernel (g : Z → S → Z → Matrix J J ℂ) : (Z × J) × (Z × J) → ℂ :=
  fun p ↦ ∫ w, g p.2.1 w p.1.1 p.1.2 p.2.2 ∂ν

omit [MeasurableSpace Z] in
/-- Integrating the slab interior preserves a finite sum when its entries are integrable. -/
theorem transferKernel_finsetSum {ι : Type*} (s : Finset ι)
    (g : ι → Z → S → Z → Matrix J J ℂ)
    (hg : ∀ i ∈ s, ∀ x x' a b, Integrable (fun w ↦ g i x w x' a b) ν) :
    transferKernel ν (fun x w x' ↦ ∑ i ∈ s, g i x w x') =
      fun p ↦ ∑ i ∈ s, transferKernel ν (g i) p := by
  funext p
  simp only [transferKernel, Matrix.sum_apply]
  exact integral_finsetSum s fun i hi ↦ hg i hi p.2.1 p.1.1 p.1.2 p.2.2

variable (ν) in
/-- **The absolute transfer kernel**: `∫ ‖g(x, w, x')_{I' I}‖ dν(w)`. -/
noncomputable def transferAbsKernel (g : Z → S → Z → Matrix J J ℂ) :
    (Z × J) × (Z × J) → ℝ≥0∞ :=
  fun p ↦ ∫⁻ w, ‖g p.2.1 w p.1.1 p.1.2 p.2.2‖ₑ ∂ν

omit [MeasurableSpace Z] in
theorem enorm_transferKernel_le (g : Z → S → Z → Matrix J J ℂ) (p : (Z × J) × (Z × J)) :
    ‖transferKernel ν g p‖ₑ ≤ transferAbsKernel ν g p :=
  eNorm_integral_le_lintegral_eNorm _

variable [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  {g : Z → S → Z → Matrix J J ℂ}

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_transferIntegrand [MeasurableSpace J] [MeasurableSingletonClass J]
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I') :
    Measurable fun q : ((Z × J) × (Z × J)) × S ↦ g q.1.2.1 q.2 q.1.1.1 q.1.1.2 q.1.2.2 := by
  have h : Measurable fun v : ((Z × S) × Z) × (J × J) ↦ g v.1.1.1 v.1.1.2 v.1.2 v.2.1 v.2.2 :=
    measurable_from_prod_countable_left fun ij ↦ hg ij.1 ij.2
  exact h.comp (f := fun q : ((Z × J) × (Z × J)) × S ↦
    (((q.1.2.1, q.2), q.1.1.1), (q.1.1.2, q.1.2.2))) (by fun_prop)

theorem measurable_transferAbsKernel [SFinite ν]
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I') :
    Measurable (transferAbsKernel ν g) :=
  (measurable_transferIntegrand hg).eNorm.lintegral_prod_right'

theorem stronglyMeasurable_transferKernel [SFinite ν]
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I') :
    StronglyMeasurable (transferKernel ν g) :=
  (measurable_transferIntegrand hg).stronglyMeasurable.integral_prod_right'

/-- **The transfer kernel is square integrable** if the absolute transfer kernel is. -/
theorem memLp_transferKernel [SFinite ν] {ζ : Measure Z}
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    MemLp (transferKernel ν g) 2 ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) :=
  memLp_two_of_lintegral_ne_top (stronglyMeasurable_transferKernel hg).aestronglyMeasurable
    (ne_top_of_le_ne_top h2 (lintegral_mono fun p ↦
      pow_le_pow_left₀ (zero_le) (enorm_transferKernel_le g p) 2))

variable (ν) in
open Classical in
/-- **The transfer operator** on `L²(ζ ⊗ count)` with the transfer kernel of `g` (`0` if the kernel
is not square integrable, `hasL2Kernel_transferOp`). -/
noncomputable def transferOp (ζ : Measure Z) [SFinite ζ] (g : Z → S → Z → Matrix J J ℂ) :
    Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) :=
  if h : MemLp (transferKernel ν g) 2 ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) then
    integralOperator _ h
  else 0

/-- **The transfer operator has the transfer kernel** when the absolute kernel is square
integrable. -/
theorem hasL2Kernel_transferOp [SFinite ν] {ζ : Measure Z} [SFinite ζ]
    (hg : ∀ I I', Measurable fun q : (Z × S) × Z ↦ g q.1.1 q.1.2 q.2 I I')
    (h2 : ∫⁻ p, transferAbsKernel ν g p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) :
    HasL2Kernel (transferOp ν ζ g) (transferKernel ν g) := by
  classical
  have h := memLp_transferKernel hg h2
  rw [transferOp, dite_eq_left h]
  exact hasL2Kernel_integralOperator _ h
omit [MeasurableSingletonClass J] in
/-- The transfer operator preserves finite sums whose interior entries are integrable and
whose transfer kernels are square integrable. Both conditions are needed because the total
Bochner integral and the square-integrability fallback in `transferOp` are not linear. -/
theorem transferOp_finsetSum {ι : Type*} (s : Finset ι) {ζ : Measure Z} [SFinite ζ]
    (g : ι → Z → S → Z → Matrix J J ℂ)
    (hg : ∀ i ∈ s, ∀ x x' a b, Integrable (fun w ↦ g i x w x' a b) ν)
    (hk : ∀ i, MemLp (transferKernel ν (g i)) 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count))) :
    transferOp ν ζ (fun x w x' ↦ ∑ i ∈ s, g i x w x') =
      ∑ i ∈ s, transferOp ν ζ (g i) := by
  classical
  have hkernel := transferKernel_finsetSum s g hg
  have hsum : MemLp (transferKernel ν (fun x w x' ↦ ∑ i ∈ s, g i x w x')) 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
    rw [hkernel]
    exact memLp_finsetSum s fun i _ ↦ hk i
  have hi (i) : transferOp ν ζ (g i) = integralOperator _ (hk i) := by
    rw [transferOp, dite_eq_left (hk i)]
  rw [transferOp, dite_eq_left hsum]
  simp_rw [hi]
  simpa only [hkernel] using integralOperator_finsetSum s _ hk

/-- Scalar multiplication of an integrand scales its transfer kernel. -/
theorem transferKernel_smul {Z S J : Type*} [MeasurableSpace S]
    (ν : Measure S) (a : ℂ) (g : Z → S → Z → Matrix J J ℂ) :
    transferKernel ν (fun x w x' ↦ a • g x w x') = a • transferKernel ν g := by
  funext p
  simp only [transferKernel, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
  exact integral_const_mul a _

/-- The transfer operator is homogeneous in its integrand. Nonzero scalars preserve
its square-integrability domain; at zero the integral kernel is zero. -/
theorem transferOp_smul {Z S J : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    [MeasurableSpace J] [Countable J]
    (ν : Measure S) (ζ : Measure Z) [SFinite ζ] (a : ℂ)
    (g : Z → S → Z → Matrix J J ℂ) :
    transferOp ν ζ (fun x w x' ↦ a • g x w x') = a • transferOp ν ζ g := by
  classical
  have hkernel := transferKernel_smul ν a g
  by_cases ha : a = 0
  · subst a
    have hk : MemLp (transferKernel ν (fun x w x' ↦ (0 : ℂ) • g x w x')) 2
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
      rw [hkernel, zero_smul]
      exact MemLp.zero
    have hleft : HasL2Kernel (transferOp ν ζ (fun x w x' ↦ (0 : ℂ) • g x w x'))
        (0 : (Z × J) × (Z × J) → ℂ) := by
      rw [transferOp, dite_eq_left hk]
      have h := hasL2Kernel_integralOperator _ hk
      have hkzero : transferKernel ν (fun x w x' ↦ (0 : ℂ) • g x w x') = 0 :=
        hkernel.trans (_root_.zero_smul ℂ _)
      exact hkzero ▸ h
    have hzero : HasL2Kernel (0 : Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
        Lp ℂ 2 (ζ.prod (Measure.count : Measure J))) (0 : (Z × J) × (Z × J) → ℂ) := by
      intro f
      simp only [_root_.zero_apply, Pi.zero_apply, zero_mul, integral_zero]
      exact Lp.coeFn_zero ℂ 2 _
    refine (hleft.unique hzero).trans ?_
    apply ContinuousLinearMap.ext
    intro f
    change (0 : Lp ℂ 2 (ζ.prod (Measure.count : Measure J))) =
      (0 : ℂ) • transferOp ν ζ g f
    exact (_root_.zero_smul ℂ _).symm
  by_cases hk : MemLp (transferKernel ν g) 2
      ((ζ.prod Measure.count).prod (ζ.prod Measure.count))
  · have hk' : MemLp (transferKernel ν (fun x w x' ↦ a • g x w x')) 2
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
      rw [hkernel]
      exact hk.const_smul a
    have hleft : HasL2Kernel (transferOp ν ζ (fun x w x' ↦ a • g x w x'))
        (transferKernel ν (fun x w x' ↦ a • g x w x')) := by
      rw [transferOp, dite_eq_left hk']
      exact hasL2Kernel_integralOperator _ hk'
    have hbase : HasL2Kernel (transferOp ν ζ g) (transferKernel ν g) := by
      rw [transferOp, dite_eq_left hk]
      exact hasL2Kernel_integralOperator _ hk
    have hright : HasL2Kernel (a • transferOp ν ζ g)
        (transferKernel ν (fun x w x' ↦ a • g x w x')) := by
      rw [hkernel]
      exact hbase.smul a
    exact hleft.unique hright
  · have hk' : ¬ MemLp (transferKernel ν (fun x w x' ↦ a • g x w x')) 2
        ((ζ.prod Measure.count).prod (ζ.prod Measure.count)) := by
      rw [hkernel]
      intro hscaled
      apply hk
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hscaled.const_smul a⁻¹
    rw [transferOp, dite_eq_right hk', transferOp, dite_eq_right hk]
    apply ContinuousLinearMap.ext
    intro f
    change (0 : Lp ℂ 2 (ζ.prod (Measure.count : Measure J))) = a • 0
    exact (_root_.smul_zero a).symm


end Kernel

/-! ### The trace formula -/

section Trace

variable {Z J : Type*} [MeasurableSpace Z] {ζ : Measure Z} [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J] {m : ℕ} {S : Fin (m + 2) → Type*}
  [∀ j, MeasurableSpace (S j)] {ν : ∀ j, Measure (S j)}

/-- **The factor of the slab `j` along the modes `I`**, at the lower mirrors `x` of the slabs and
the interior `w` of the slab `j`: the entry `(I j, I (j + 1))` of `g j (x j) w (x (j - 1))`. Its
integral over `w` is the transfer kernel (`integral_transferFactor`). -/
def transferFactor (g : ∀ j, Z → S j → Z → Matrix J J ℂ) (I : Fin (m + 2) → J)
    (x : Fin (m + 2) → Z) (j : Fin (m + 2)) (w : S j) : ℂ :=
  g j (x j) w (x ((finRotate (m + 2)).symm j)) (I j) (I (finRotate (m + 2) j))

omit [MeasurableSpace Z] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
theorem integral_transferFactor (g : ∀ j, Z → S j → Z → Matrix J J ℂ) (I : Fin (m + 2) → J)
    (x : Fin (m + 2) → Z) (j : Fin (m + 2)) :
    ∫ w, transferFactor g I x j w ∂ν j =
      transferKernel (ν j) (g j) ((x ((finRotate (m + 2)).symm j), I j),
        (x j, I (finRotate (m + 2) j))) :=
  rfl

omit [MeasurableSpace Z] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
theorem lintegral_enorm_transferFactor (g : ∀ j, Z → S j → Z → Matrix J J ℂ)
    (I : Fin (m + 2) → J) (x : Fin (m + 2) → Z) (j : Fin (m + 2)) :
    ∫⁻ w, ‖transferFactor g I x j w‖ₑ ∂ν j =
      transferAbsKernel (ν j) (g j) ((x ((finRotate (m + 2)).symm j), I j),
        (x j, I (finRotate (m + 2) j))) :=
  rfl

omit [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_transferFactor {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (I : Fin (m + 2) → J) (j : Fin (m + 2)) :
    Measurable fun p : (Fin (m + 2) → Z) × (∀ j, S j) ↦ transferFactor g I p.1 j (p.2 j) :=
  (hg j _ _).comp (f := fun p : (Fin (m + 2) → Z) × (∀ j, S j) ↦
    ((p.1 j, p.2 j), p.1 ((finRotate (m + 2)).symm j))) (by fun_prop)

omit [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_transferFactor_apply {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (I : Fin (m + 2) → J) (x : Fin (m + 2) → Z) (j : Fin (m + 2)) :
    Measurable (transferFactor g I x j) :=
  (hg j _ _).comp (f := fun w : S j ↦ ((x j, w), x ((finRotate (m + 2)).symm j)))
    (by fun_prop)

omit [Fintype J] [DecidableEq J] in
/-- **A cyclic product of kernels along fixed modes** is at most the cyclic integral over the
mirror space. -/
theorem lintegral_prod_modes_le_lintegral_cyclicKernel [Finite J] [SigmaFinite ζ]
    {κ : Fin (m + 2) → (Z × J) × (Z × J) → ℝ≥0∞} (hκ : ∀ j, Measurable (κ j))
    (I : Fin (m + 2) → J) :
    ∫⁻ z, ∏ j, κ j ((z j, I j), (z (finRotate (m + 2) j), I (finRotate (m + 2) j)))
        ∂(Measure.pi fun _ ↦ ζ) ≤
      ∫⁻ y, cyclicKernel κ y ∂(Measure.pi fun _ ↦ ζ.prod Measure.count) := by
  classical
  have := Fintype.ofFinite J
  have hm : Measurable (cyclicKernel κ) := Finset.measurable_prod _ fun j _ ↦
    (hκ j).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply _))
  rw [lintegral_pi_prod_count hm]
  exact lintegral_mono fun z ↦ Finset.single_le_sum (f := fun I' : Fin (m + 2) → J ↦
    cyclicKernel κ fun i ↦ (z i, I' i)) (fun _ _ ↦ zero_le) (Finset.mem_univ I)

omit [Fintype J] [DecidableEq J] in
/-- **The slab factors along fixed modes are jointly integrable** over the lower mirrors and the
interiors, if the absolute transfer kernels are square integrable. -/
theorem integrable_prod_transferFactor [Finite J] [SigmaFinite ζ] [∀ j, SigmaFinite (ν j)]
    {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (h2 : ∀ j, ∫⁻ p, transferAbsKernel (ν j) (g j) p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞) (I : Fin (m + 2) → J) :
    Integrable (fun p : (Fin (m + 2) → Z) × (∀ j, S j) ↦ ∏ j, transferFactor g I p.1 j (p.2 j))
      ((Measure.pi fun _ ↦ ζ).prod (Measure.pi ν)) := by
  have hm := fun j ↦ measurable_transferFactor hg I j
  refine ⟨(Finset.measurable_prod _ fun j _ ↦ hm j).aestronglyMeasurable, ?_⟩
  have hprod : ∀ p : (Fin (m + 2) → Z) × (∀ j, S j),
      ‖∏ j, transferFactor g I p.1 j (p.2 j)‖ₑ = ∏ j, ‖transferFactor g I p.1 j (p.2 j)‖ₑ :=
    fun p ↦ by
      rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
      simp only [ofReal_norm]
  rw [HasFiniteIntegral]
  simp only [hprod]
  have hmeas : Measurable fun p : (Fin (m + 2) → Z) × (∀ j, S j) ↦
      ∏ j, ‖transferFactor g I p.1 j (p.2 j)‖ₑ :=
    Finset.measurable_prod _ fun j _ ↦ (hm j).eNorm
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hpi : ∀ x : Fin (m + 2) → Z,
      ∫⁻ w, ∏ j, ‖transferFactor g I x j (w j)‖ₑ ∂(Measure.pi ν) =
        ∏ j, transferAbsKernel (ν j) (g j)
          ((x ((finRotate (m + 2)).symm j), I j), (x j, I (finRotate (m + 2) j))) := fun x ↦ by
    rw [lintegral_pi_prod ν (g := fun j w ↦ ‖transferFactor g I x j w‖ₑ)
      fun j ↦ (measurable_transferFactor_apply hg I x j).eNorm]
    exact Finset.prod_congr rfl fun j _ ↦ lintegral_enorm_transferFactor g I x j
  simp only [hpi]
  rw [lintegral_pi_comp_equiv (finRotate (m + 2))]
  simp only [Equiv.apply_symm_apply]
  exact (lintegral_prod_modes_le_lintegral_cyclicKernel
    (fun j ↦ measurable_transferAbsKernel (hg j)) I).trans_lt
    (lintegral_cyclicKernel_lt_top _ (fun j ↦ measurable_transferAbsKernel (hg j)) h2)

/-- **The transfer-matrix trace formula**: for slab integrands `g j` with square-integrable
absolute transfer kernels and operators `T j` with the transfer kernels, in every countable Hilbert
basis of `L²(ζ ⊗ count)`,

`Tr (T₀ T₁ ⋯ T_{m+1}) = ∫ tr (∏ⱼ g_j(x_j, w_j, x_{j-1})) d(ζ^{m+2} ⊗ ∏ⱼ νⱼ)`,

the slab `j` between its lower mirror `x_j` and its upper mirror `x_{j-1}` (indices modulo
`m + 2`). -/
theorem tsum_inner_list_prod_eq_integral_trace_transferKernel [SigmaFinite ζ]
    [∀ j, SigmaFinite (ν j)] {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (h2 : ∀ j, ∫⁻ p, transferAbsKernel (ν j) (g j) p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞)
    (T : Fin (m + 2) → Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))
    (hT : ∀ j, HasL2Kernel (T j) (transferKernel (ν j) (g j))) {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))) :
    ∑' k, ⟪b k, (List.ofFn T).prod (b k)⟫_ℂ =
      ∫ p, Matrix.trace (List.ofFn fun j ↦
          g j (p.1 j) (p.2 j) (p.1 ((finRotate (m + 2)).symm j))).prod
        ∂((Measure.pi fun _ ↦ ζ).prod (Measure.pi ν)) := by
  have hk := fun j ↦ memLp_transferKernel (hg j) (h2 j)
  have hks := fun j ↦ stronglyMeasurable_transferKernel (ν := ν j) (hg j)
  rw [tsum_inner_list_prod_apply_eq_integral_cyclicKernel T
      (fun j ↦ transferKernel (ν j) (g j)) hT hk hks b,
    integral_pi_prod_count (integrable_cyclicKernel hk hks),
    integral_pi_comp_equiv (finRotate (m + 2)).symm]
  have hint := integrable_prod_transferFactor hg h2
  have hpt : ∀ (x : Fin (m + 2) → Z) (I : Fin (m + 2) → J),
      cyclicKernel (fun j ↦ transferKernel (ν j) (g j))
          (fun i ↦ (x ((finRotate (m + 2)).symm i), I i)) =
        ∫ w, ∏ j, transferFactor g I x j (w j) ∂(Measure.pi ν) := by
    intro x I
    rw [integral_fintype_prod_eq_prod (f := fun j w ↦ transferFactor g I x j w)]
    simp only [cyclicKernel, integral_transferFactor, Equiv.symm_apply_apply]
  simp only [hpt]
  have htr : ∀ p : (Fin (m + 2) → Z) × (∀ j, S j),
      Matrix.trace (List.ofFn fun j ↦
          g j (p.1 j) (p.2 j) (p.1 ((finRotate (m + 2)).symm j))).prod =
        ∑ I : Fin (m + 2) → J, ∏ j, transferFactor g I p.1 j (p.2 j) := fun p ↦
    Matrix.trace_list_ofFn_prod _
  simp only [htr]
  rw [integral_finsetSum _ fun I _ ↦ (hint I).integral_prod_left,
    integral_finsetSum _ fun I _ ↦ hint I]
  exact Finset.sum_congr rfl fun I _ ↦ (integral_prod _ (hint I)).symm

end Trace

/-! ### The trace formula with a closing twist -/

section Twisted

variable {Z J : Type*} [MeasurableSpace Z] {ζ : Measure Z} [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J] {m : ℕ} {S : Fin (m + 2) → Type*}
  [∀ j, MeasurableSpace (S j)] {ν : ∀ j, Measure (S j)}

omit [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- A permutation of finitely many modes preserves the counting measure. -/
theorem measurePreserving_count_equiv [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (σ : J ≃ J) :
    MeasurePreserving σ (Measure.count : Measure J) Measure.count := by
  refine ⟨measurable_of_countable _, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) hs,
    Measure.count_apply (hs.preimage (measurable_of_countable _)), Measure.count_apply hs,
    ← σ.image_symm_eq_preimage, σ.symm.injective.encard_image]

/-- **The twist matrix** of a closing `(z, I) ↦ u(z, I) f(φ z, σ I)` on the modes:
`M(z)_{I I'} = u(z, I) [I' = σ I]`. -/
def twistMatrix (σ : J ≃ J) (u : Z × J → ℂ) (z : Z) : Matrix J J ℂ :=
  Matrix.of fun I I' ↦ if I' = σ I then u (z, I) else 0

omit [MeasurableSpace Z] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem twistMatrix_mul_apply (σ : J ≃ J) (u : Z × J → ℂ) (z : Z) (A : Matrix J J ℂ)
    (I I' : J) : (twistMatrix σ u z * A) I I' = u (z, I) * A (σ I) I' := by
  simp [twistMatrix, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq']

/-- **The upper mirrors of a twisted chain**: the upper mirror of the slab `j` is the lower mirror
of the slab `j - 1`, and that of the slab `0` is `φ` of the lowest mirror. -/
def twistUpper (φ : Z → Z) (x : Fin (m + 2) → Z) (j : Fin (m + 2)) : Z :=
  if j = 0 then φ (x ((finRotate (m + 2)).symm j)) else x ((finRotate (m + 2)).symm j)

/-- **The transfer-matrix trace formula with a closing twist**: for slab integrands `g j` with
square-integrable absolute transfer kernels, operators `T j` with the transfer kernels, and a
twist `(W f)(z, I) = u(z, I) f(φ z, σ I)` (`φ` measure preserving, `σ` a permutation of the modes,
`u` bounded), in every countable Hilbert basis of `L²(ζ ⊗ count)`,

`Tr (W T₀ T₁ ⋯ T_{m+1}) = ∫ tr (M(x_{m+1}) ∏ⱼ g_j(x_j, w_j, x_{j-1}^φ)) d(ζ^{m+2} ⊗ ∏ⱼ νⱼ)`,

`M = twistMatrix σ u`, the upper mirror of the slab `0` being `φ` of the lowest mirror
(`twistUpper`). -/
theorem tsum_inner_mul_list_prod_eq_integral_trace_twist [SigmaFinite ζ]
    [∀ j, SigmaFinite (ν j)] {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (h2 : ∀ j, ∫⁻ p, transferAbsKernel (ν j) (g j) p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞)
    (T : Fin (m + 2) → Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))
    (hT : ∀ j, HasL2Kernel (T j) (transferKernel (ν j) (g j))) {φ : Z → Z}
    (hφ : MeasurePreserving φ ζ ζ) (σ : J ≃ J) {u : Z × J → ℂ} (hu : Measurable u) {C : ℝ}
    (hC : ∀ y, ‖u y‖ ≤ C) (W : Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))
    (hW : ∀ f, (W f : Z × J → ℂ) =ᵐ[ζ.prod Measure.count] fun y ↦ u y * f (φ y.1, σ y.2))
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))) :
    ∑' k, ⟪b k, (W * (List.ofFn T).prod) (b k)⟫_ℂ =
      ∫ p, Matrix.trace (twistMatrix σ u (p.1 (Fin.last (m + 1))) *
          (List.ofFn fun j ↦ g j (p.1 j) (p.2 j) (twistUpper φ p.1 j)).prod)
        ∂((Measure.pi fun _ ↦ ζ).prod (Measure.pi ν)) := by
  have hΦ : MeasurePreserving (fun y : Z × J ↦ (φ y.1, σ y.2)) (ζ.prod Measure.count)
      (ζ.prod Measure.count) := hφ.prod (measurePreserving_count_equiv σ)
  -- the twisted integrand of the slab `0`
  set g₀ : Z → S 0 → Z → Matrix J J ℂ := fun x w y ↦ twistMatrix σ u y * g 0 x w (φ y)
    with hg₀
  have hg₀e : ∀ x w y I I', g₀ x w y I I' = u (y, I) * g 0 x w (φ y) (σ I) I' :=
    fun x w y I I' ↦ twistMatrix_mul_apply σ u y _ I I'
  have hk₀ : transferKernel (ν 0) g₀ =
      fun p ↦ u p.1 * transferKernel (ν 0) (g 0) ((φ p.1.1, σ p.1.2), p.2) := by
    funext p
    simp only [transferKernel, hg₀e]
    exact integral_const_mul _ _
  have hak₀ : ∀ p, transferAbsKernel (ν 0) g₀ p ≤
      ENNReal.ofReal C * transferAbsKernel (ν 0) (g 0) ((φ p.1.1, σ p.1.2), p.2) := by
    intro p
    simp only [transferAbsKernel, hg₀e, eNorm_mul]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ mul_le_mul_left ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _)
  set h : ∀ j, Z → S j → Z → Matrix J J ℂ := Function.update g 0 g₀ with hh
  have hh0 : h 0 = g₀ := Function.update_self _ _ _
  have hhs : ∀ j, j ≠ 0 → h j = g j := fun j hj ↦ Function.update_of_ne hj _ _
  have hgh : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ h j q.1.1 q.1.2 q.2 I I' := by
    intro j I I'
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hh0]
      simp only [hg₀e]
      exact (hu.comp (measurable_snd.prodMk measurable_const)).mul
        ((hg 0 (σ I) I').comp (f := fun q : (Z × S 0) × Z ↦ ((q.1.1, q.1.2), φ q.2))
          ((measurable_fst.fst.prodMk measurable_fst.snd).prodMk
            (hφ.measurable.comp measurable_snd)))
    · rw [hhs j hj]
      exact hg j I I'
  have h2h : ∀ j, ∫⁻ p, transferAbsKernel (ν j) (h j) p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞ := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hh0]
      have hm := (measurable_transferAbsKernel (ν := ν 0) (hg 0)).pow_const 2
      have hcomp : ∫⁻ p, transferAbsKernel (ν 0) (g 0) ((φ p.1.1, σ p.1.2), p.2) ^ 2
          ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) =
          ∫⁻ p, transferAbsKernel (ν 0) (g 0) p ^ 2
            ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) :=
        (hΦ.prod (MeasurePreserving.id (ζ.prod (Measure.count : Measure J)))).lintegral_comp hm
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (n := 2) (ENNReal.ofReal_ne_top (r := C))) (hcomp ▸ h2 0)) ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (n := 2) (ENNReal.ofReal_ne_top (r := C)))]
      refine lintegral_mono fun p ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (zero_le) (hak₀ p) 2
    · rw [hhs j hj]
      exact h2 j
  have hTh : ∀ j, HasL2Kernel (Function.update T 0 (W * T 0) j)
      (transferKernel (ν j) (h j)) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Function.update_self, hh0, hk₀, ContinuousLinearMap.mul_def]
      exact (hT 0).comp_twist hΦ hW
    · rw [Function.update_of_ne hj, hhs j hj]
      exact hT j
  rw [List.mul_prod_ofFn_eq_prod_ofFn_update,
    tsum_inner_list_prod_eq_integral_trace_transferKernel hgh h2h _ hTh b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := fun j ↦ g j (p.1 j) (p.2 j)
    (twistUpper φ p.1 j)), List.prod_cons, hh0, ← mul_assoc]
  have hlast : (finRotate (m + 2)).symm 0 = Fin.last (m + 1) := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  have e1 : g₀ (p.1 0) (p.2 0) (p.1 ((finRotate (m + 2)).symm 0)) =
      twistMatrix σ u (p.1 (Fin.last (m + 1))) * g 0 (p.1 0) (p.2 0) (twistUpper φ p.1 0) := by
    rw [hg₀, twistUpper, ite_eq_left rfl, hlast]
  have e2 : (fun i : Fin (m + 1) ↦ h i.succ (p.1 i.succ) (p.2 i.succ)
      (p.1 ((finRotate (m + 2)).symm i.succ))) =
        fun i ↦ g i.succ (p.1 i.succ) (p.2 i.succ) (twistUpper φ p.1 i.succ) :=
    funext fun i ↦ by rw [hhs _ (Fin.succ_ne_zero i), twistUpper, ite_eq_right (Fin.succ_ne_zero i)]
  rw [e1, e2]

/-- **The trace formula with a closing twist, slab by slab**: the integral of
`tsum_inner_mul_list_prod_eq_integral_trace_twist` over the families `q j = (x_j, w_j)` of a
lower mirror and an interior per slab, `∏ⱼ (ζ ⊗ νⱼ)`. -/
theorem tsum_inner_mul_list_prod_eq_integral_trace_twist_pi [SigmaFinite ζ]
    [∀ j, SigmaFinite (ν j)] {g : ∀ j, Z → S j → Z → Matrix J J ℂ}
    (hg : ∀ j I I', Measurable fun q : (Z × S j) × Z ↦ g j q.1.1 q.1.2 q.2 I I')
    (h2 : ∀ j, ∫⁻ p, transferAbsKernel (ν j) (g j) p ^ 2
      ∂((ζ.prod Measure.count).prod (ζ.prod Measure.count)) ≠ ∞)
    (T : Fin (m + 2) → Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))
    (hT : ∀ j, HasL2Kernel (T j) (transferKernel (ν j) (g j))) {φ : Z → Z}
    (hφ : MeasurePreserving φ ζ ζ) (σ : J ≃ J) {u : Z × J → ℂ} (hu : Measurable u) {C : ℝ}
    (hC : ∀ y, ‖u y‖ ≤ C) (W : Lp ℂ 2 (ζ.prod (Measure.count : Measure J)) →L[ℂ]
      Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))
    (hW : ∀ f, (W f : Z × J → ℂ) =ᵐ[ζ.prod Measure.count] fun y ↦ u y * f (φ y.1, σ y.2))
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (ζ.prod (Measure.count : Measure J)))) :
    ∑' k, ⟪b k, (W * (List.ofFn T).prod) (b k)⟫_ℂ =
      ∫ q, Matrix.trace (twistMatrix σ u (q (Fin.last (m + 1))).1 *
          (List.ofFn fun j ↦ g j (q j).1 (q j).2 (twistUpper φ (fun i ↦ (q i).1) j)).prod)
        ∂(Measure.pi fun j ↦ ζ.prod (ν j)) := by
  rw [tsum_inner_mul_list_prod_eq_integral_trace_twist hg h2 T hT hφ σ hu hC W hW b,
    ← (measurePreserving_piProdEquivProdPi S (fun _ ↦ ζ) ν).integral_comp
      (MeasurableEquiv.measurableEmbedding _)]
  rfl

end Twisted

end MeasureTheory
