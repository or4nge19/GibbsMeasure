/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigma

/-!
# The chain trace formula with prescribed slab steps

The slab `j` of a chain `s₀, …, s_r` has the step `s_{j+1} - s_j` and the height
`h (s_{j+1} - s_j) + o_{j+1}`; its variables form the type `SlabCellVar … o_j H_j`, which depends
on the height `H_j`. When the slabs of a chain are translates of one standard slab (a straight
chain `s_j = j v`), the steps and heights are equal, not identical, to those of the standard slab.

* `slabVarCast` transports the variables of a slab along an equality of heights, and the slabs
  read on a torus are transported to the slabs read with the other height
  (`slabVarCast_readSlab`).
* `integral_trace_readSlab_eq_tsum_inner_sigma_of_step`: the chain trace formula
  `integral_trace_readSlab_eq_tsum_inner_sigma` with the steps `v j` and the heights `H j` of the
  slabs given as data equal to `s_{j+1} - s_j` and `h (v j) + o_{j+1}`. The integrands, their
  kernels and the slab operators are then those of the data: for a straight chain, of the
  standard slab.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] {π : X →+ T} {h : X →+ ℤ} {e : ι → X}
  [Fintype ι] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ}

/-! ### Slab variables along an equality of heights -/

section Cast

variable (e hfin δ) {M₁ M₂ : Type*} {k : ℕ}

/-- **The variables of a slab between the levels `o` and `H`, read as variables between `o` and
`H' = H`.** -/
def slabVarCast {o H H' : ℤ} (hH : H = H') (D : SlabCellVar e hfin δ M₁ M₂ k o H) :
    SlabCellVar e hfin δ M₁ M₂ k o H' :=
  hH ▸ D

@[simp]
theorem slabVarCast_rfl {o H : ℤ} (D : SlabCellVar e hfin δ M₁ M₂ k o H) :
    slabVarCast e hfin δ rfl D = D :=
  rfl

variable (π) in
/-- **A slab read on a torus, transported along an equality of heights, is the slab read with the
other height.** -/
theorem slabVarCast_readSlab {o H H' : ℤ} (hH : H = H') (s : X)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) :
    slabVarCast e hfin δ hH (readSlab π e hfin δ s o H p) = readSlab π e hfin δ s o H' p := by
  subst hH
  rfl

end Cast

/-! ### The trace formula with prescribed steps -/

section Trace

variable {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂] {k : ℕ}
  (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **The transfer-matrix trace of a torus cut along a chain, with prescribed slab steps**: the
trace formula `integral_trace_readSlab_eq_tsum_inner_sigma` for slab integrands `G_j` of the
variables of slabs of heights `H j`, with the slab steps `v j = s_{j+1} - s_j` and the heights
`H j = h (v j) + o_{j+1}` given as data: `∫ tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀)) = Tr (𝔖_{r-1} ⋯ 𝔖₀)`,
the slab `j` read on the torus at `s_j` with the height `H j`, and `𝔖_j` the transfer operator of
the kernel of `G_j` with the step `v j`. -/
theorem integral_trace_readSlab_eq_tsum_inner_sigma_of_step [Fintype T] [Zero M₁] [Zero M₂]
    {O : Type*} [Finite O] [DecidableEq O] (ofs : O → ℤ) {m : ℕ} {s : Fin (m + 2 + 1) → X}
    {o : Fin (m + 2 + 1) → O} (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ n : ℤ, x = n • (s (Fin.last (m + 2)) - s 0))
    (hπ : π (s (Fin.last (m + 2)) - s 0) = 0) (hP : 0 < h (s (Fin.last (m + 2)) - s 0))
    (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last (m + 2)) = o 0)
    (hgap : ∀ j : Fin (m + 2),
      h (s j.castSucc) + ofs (o j.castSucc) + 2 * δ < h (s j.succ) + ofs (o j.succ))
    (v : Fin (m + 2) → X) (H : Fin (m + 2) → ℤ) (hv : ∀ j, s j.succ - s j.castSucc = v j)
    (hH : ∀ j, H j = h (v j) + ofs (o j.succ))
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (G : (j : Fin (m + 2)) → SlabCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc)) (H j) →
      Matrix J J ℂ)
    (hG : ∀ j I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc)) ×
        InteriorCellVar e hfin δ M₁ M₂ k (ofs (o j.castSucc)) (H j)) ×
          CollarCellVar e hfin δ M₁ M₂ k (ofs (o (finRotate (m + 2) j).castSucc)) ↦
      G j (slabAssemble e hfin δ (v j) (ofs (o j.castSucc))
        (ofs (o (finRotate (m + 2) j).castSucc)) (H j) q.1.1 q.1.2 q.2) I I')
    (h2 : ∀ j, ∫⁻ p, (∫⁻ w, ‖G j (slabAssemble e hfin δ (v j)
          (ofs (o j.castSucc)) (ofs (o (finRotate (m + 2) j).castSucc)) (H j) p.2.1 w p.1.1)
            p.1.2 p.2.2‖ₑ ∂(interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc)) (H j))) ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ (ofs (o (finRotate (m + 2) j).castSucc))).prod
          Measure.count).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ (ofs (o j.castSucc))).prod Measure.count)) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 ((sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂).prod
      (Measure.count : Measure J)))) :
    ∫ p, Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (readSlab π e hfin δ
        (s l.rev.castSucc) (ofs (o l.rev.castSucc)) (H l.rev) p)).prod
      ∂((Measure.pi fun _ : CubicalCell T ι k ↦ μ₁).prod
        (Measure.pi fun _ : CubicalCell T ι (k + 1) ↦ μ₂)) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (m + 2) ↦ transferOp
        (interiorMeasure e hfin δ k μ₁ μ₂ (ofs (o l.rev.castSucc)) (H l.rev))
        (sigmaCollarMeasure e hfin δ k ofs μ₁ μ₂)
        (sigmaSlabKernel e hfin δ (v l.rev) (o l.rev.castSucc)
          (o (finRotate (m + 2) l.rev).castSucc) (G l.rev))).prod (b i)⟫_ℂ := by
  obtain rfl : v = fun j ↦ s j.succ - s j.castSucc := (funext hv).symm
  obtain rfl : H = fun j ↦ h (s j.succ - s j.castSucc) + ofs (o j.succ) := funext hH
  exact integral_trace_readSlab_eq_tsum_inner_sigma μ₁ μ₂ ofs hsurj hker hπ hP hδ0 hδ ho hgap G
    hG h2 b

end Trace

end CubicalCochain
