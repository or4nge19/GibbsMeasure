/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineIterate

/-!
# The rows of the weakened photon field at side one

QED3.tex 31a47c5 eq:rgnl-restricted-photon (l.11620–11633) "also hold at level zero"
(l.11646–11653): at side `1` the weakened fluctuation field is `H_0(s₀) T (C E) C^{1/2}(s)`
(`weakenedFluctuation_one_side`, MBM1 (photon-weakened-level-zero)), `H_0` the diagonal family,
`T` the relabelling of the torus `(ℤ/1·ℓ)^ι = (ℤ/ℓ)^ι`.

* `LatticeGauge.Abelian.map_toMatrix'_linkTransport_mul_apply`: left multiplication by the
  relabelling matrix reads the row at the relabelled link (the left twin of
  `mul_map_toMatrix'_linkTransport_apply`);
* `LatticeGauge.Abelian.weakenedFluctuation_one_apply_congr`: the row `l` of the side-one field
  reads the minimiser parameters only on the parameter cubes containing `l` and the root
  parameters only through the root rows read by the row `l` of `T (C E)` (the side-one twin of
  `weakenedFluctuation_apply_congr_of_params`, which asks `n ≠ 1`).

No carrier statement is edited.

## References

* QED3.tex (31a47c5): eq:rgnl-restricted-photon (l.11620–11633), its level-zero sentence
  (l.11646–11653); MBM1 (photon-weakened-level-zero).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix

namespace LatticeGauge.Abelian

/-- **Left multiplication by the relabelling matrix** reads the row at the relabelled link:
`(T A)(j, x) = A(j, x)` with `j` read on `(ℤ/P)^ι`, `T` the matrix of `linkTransport` (the left
twin of `mul_map_toMatrix'_linkTransport_apply`). -/
theorem map_toMatrix'_linkTransport_mul_apply {ι X : Type*} [Fintype ι] [LinearOrder ι]
    {P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) (A : Matrix (LatticeLink (ι → ZMod P) ι) X ℂ)
    (j : LatticeLink (ι → ZMod Q) ι) (x : X) :
    ((LinearMap.toMatrix' (linkTransport (ι := ι) h).toLinearMap).map ((↑) : ℝ → ℂ) * A) j x =
      A ⟨fun σ ↦ ZMod.ringEquivCongr h.symm (j.site σ), j.dir⟩ x := by
  subst h
  have hT : LinearMap.toMatrix' (linkTransport (ι := ι) (rfl : P = P)).toLinearMap = 1 := by
    ext a c
    rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, linkTransport_self, Pi.single_apply,
      Matrix.one_apply]
  simp only [hT, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mul,
    ZMod.ringEquivCongr_refl_apply]

section SideOne

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N M K M' K' : ℕ} [NeZero L] [NeZero N]
  [NeZero K] [NeZero K'] {κ : Type*} [Fintype κ]

/-- **The rows of the weakened fluctuation field at side one read the parameters of their link and
of their root rows** (NLM1 eq:rgnl-restricted-photon, QED3.tex 31a47c5 l.11620–11633, at level
zero, l.11646–11653; the side-one twin of `weakenedFluctuation_apply_congr_of_params`, which asks
`n ≠ 1`): at side `1` the field is `H_0(s₀) T (C E) C^{1/2}(s)` (`weakenedFluctuation_one_side`);
if `s₀ = s₀'` on the parameter cubes containing the link `l` (the diagonal entry of `H_0`) and the
rows of `C^{1/2}(s)` and `C^{1/2}(s')` agree at every `Υ` read by the row of `C E` at the
relabelled link, the rows `l` of the two fields agree. -/
theorem weakenedFluctuation_one_apply_congr (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {s₀ s₀' : (ι → ZMod K) → ℂ}
    {s s' : (ι → ZMod K') → ℂ} (l : LatticeLink (ι → ZMod (1 * (L * N))) ι)
    (hs₀ : ∀ c ∈ linkParams (1 * M) K l, s₀ c = s₀' c)
    (hroot : ∀ Υ, (sliceCoordinate ι L N * sliceBasis N b)
        ⟨fun σ ↦ ZMod.ringEquivCongr (one_mul (L * N)) (l.site σ), l.dir⟩ Υ ≠ 0 →
      ∀ Υ'', weakenedSliceCovarianceRoot L M' K' k b s Υ Υ'' =
        weakenedSliceCovarianceRoot L M' K' k b s' Υ Υ'')
    (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedFluctuation (N := N) 1 L M K M' K' k b s₀ s l Υ' =
      weakenedFluctuation (N := N) 1 L M K M' K' k b s₀' s' l Υ' := by
  rw [weakenedFluctuation_one_side, weakenedFluctuation_one_side]
  simp only [Matrix.mul_assoc, weakenedDiagonal, Matrix.diagonal_mul,
    map_toMatrix'_linkTransport_mul_apply]
  rw [Finset.prod_congr rfl hs₀]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply]
  refine Finset.sum_congr rfl fun Υ _ ↦ ?_
  by_cases hΥ : (sliceCoordinate ι L N * sliceBasis N b)
      ⟨fun σ ↦ ZMod.ringEquivCongr (one_mul (L * N)) (l.site σ), l.dir⟩ Υ = 0
  · simp only [hΥ, Complex.ofReal_zero, zero_mul]
  · rw [hroot Υ hΥ Υ']

end SideOne

end LatticeGauge.Abelian
