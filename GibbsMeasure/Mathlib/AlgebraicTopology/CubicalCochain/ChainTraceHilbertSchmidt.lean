/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigma

/-!
# The slab operators of a chain are Hilbert–Schmidt

`CubicalCochain.tsum_enorm_transferOp_sigmaSlabKernel_sq_ne_top`: the transfer operator on the
collars of all classes (`sigmaCollarMeasure`) of the kernel of a slab integrand `G` from the class
`a` to the class `b` (`sigmaSlabKernel`) has a finite Hilbert–Schmidt sum `∑ᵢ ‖𝔖 bᵢ‖² < ∞` in
every Hilbert basis, under the two hypotheses of `integral_trace_readSlab_eq_tsum_inner_sigma` on
that slab (a measurable integrand, an absolute kernel square integrable on the two pieces). This
is the hypothesis of the trace Hölder inequalities
(`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_pow_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] {h : X →+ ℤ} {e : ι → X} [Fintype ι]
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {M₁ M₂ : Type*} [MeasurableSpace M₁]
  [MeasurableSpace M₂] [Zero M₁] [Zero M₂] {k : ℕ} (μ₁ : Measure M₁) (μ₂ : Measure M₂)
  [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **The slab operator of a chain is Hilbert–Schmidt**: for a slab integrand `G` from the class
`a` to the class `b` (translation `v`), measurable on the two pieces and with an absolute kernel
square integrable on them, the transfer operator of its kernel on the collars of all classes has
`∑ᵢ ‖𝔖[G] bᵢ‖² < ∞` in every Hilbert basis `b` (`hasL2Kernel_transferOp`,
`tsum_enorm_apply_sq_ne_top_of_hasL2Kernel`). -/
theorem tsum_enorm_transferOp_sigmaSlabKernel_sq_ne_top {O : Type*} [Finite O] [DecidableEq O]
    {ofs : O → ℤ} (v : X) (a b : O) {H : ℤ} {J : Type*} [Finite J] [MeasurableSpace J]
    [MeasurableSingletonClass J]
    {G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ}
    (hG : ∀ I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs a) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H) × CollarCellVar e hfin δ M₁ M₂ k (ofs b) ↦
      G (slabAssemble e hfin δ v (ofs a) (ofs b) H q.1.1 q.1.2 q.2) I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖G (slabAssemble e hfin δ v (ofs a) (ofs b) H p.2.1 w p.1.1)
          p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs b)).prod (Measure.count : Measure J)).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs a)).prod Measure.count)) ≠ ⊤)
    {κ : Type*} (bs : HilbertBasis κ ℂ (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
      (Measure.count : Measure J)))) :
    ∑' i, ‖transferOp (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H)
      (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂) (sigmaSlabKernel e hfin δ v a b G) (bs i)‖ₑ ^ 2 ≠
        ⊤ := by
  have hg := measurable_sigmaSlabKernel v a b hG
  have h2' := (lintegral_transferAbsKernel_sigmaSlabKernel_sq μ₁ μ₂ v a b
    (interiorMeasure e hfin δ k μ₁ μ₂ (ofs a) H) G).trans_ne h2
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2')
    (memLp_transferKernel hg h2') bs

end CubicalCochain
