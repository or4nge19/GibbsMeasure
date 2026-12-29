/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockGaussian
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis

/-!
# The fluctuation map is injective on the basis coordinates

The fluctuation map `Sq_k` of a block step is a square root of the covariance on the coordinate
space: `⟨Sq_k ζ, Δ_k Sq_k ζ'⟩ = ⟨ζ, P ζ'⟩` (`dotProduct_sliceSqrt_mulVec`), and the basis `E` of
the fluctuation space is orthonormal with `E Eᵀ = P`. Hence `z ↦ Sq_k (E z)` is injective.

* `LatticeGauge.Abelian.sliceSqrt_mulVec_sliceBasis_mulVec_ne_zero`: for basis coordinates
  `z ≠ 0` the fluctuation `Sq_k (E z)` is not zero.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The fluctuation of nonzero basis coordinates is not zero**: for odd `L`, a level `k`, an
orthonormal basis `b` of the block kernel and coordinates `z ≠ 0`, `Sq_k (E z) ≠ 0`. -/
theorem sliceSqrt_mulVec_sliceBasis_mulVec_ne_zero (hL : Odd L) (k : ℕ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {z : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ} (hz : z ≠ 0) :
    sliceSqrt ι L N k *ᵥ (sliceBasis N b *ᵥ z) ≠ 0 := by
  classical
  intro h
  have hE : (sliceBasis N b)ᵀ *ᵥ (sliceBasis N b *ᵥ z) = z := by
    rw [mulVec_mulVec, transpose_sliceBasis_mul_self, one_mulVec]
  have hP : sliceProjection ι L N *ᵥ (sliceBasis N b *ᵥ z) = sliceBasis N b *ᵥ z := by
    rw [← sliceBasis_mulVec_transpose_mulVec_eq hL b, hE]
  have h1 := dotProduct_sliceSqrt_mulVec hL k (sliceBasis N b *ᵥ z) (sliceBasis N b *ᵥ z)
  rw [h, zero_dotProduct, hP] at h1
  have h2 : sliceBasis N b *ᵥ z = 0 := dotProduct_self_eq_zero.1 h1.symm
  rw [h2, mulVec_zero] at hE
  exact hz hE.symm

end LatticeGauge.Abelian
