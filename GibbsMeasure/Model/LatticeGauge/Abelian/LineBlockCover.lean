/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCover
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube

/-!
# The block minimiser under finite torus covers

For `N ∣ P` the reduction `(ℤ/P)^ι → (ℤ/N)^ι` of the coarse tori and the reduction
`(ℤ/L P)^ι → (ℤ/L N)^ι` of the unit tori (`torusReduce`) form a cover. The block minimiser
`A_k^min = blockMinimizer` of `LineBlock` (QED3.tex 31a47c5 l.5744–5762) commutes with the
pullback along the cover: eq:photon-minimizer-cover-consistency (l.6356–6359), at every `N ∣ P`
(the print takes `P = J N`, `J` odd). The proof follows the defining formula
`A^min = (1 - ∇ μ) Q_k (H_{k+1} A')` (relabelled), not the orthogonality characterisation that the
print tests against axial fluctuations (l.6370–6384): every factor commutes with the pullback.

* `gradient_comp_map`: the gradient along a group hom matching the unit steps;
* `linkTransport_comp_torusReduce`: the relabelling of the sides commutes with the reduction;
* `axialGaugePotential_comp_torusReduce`: the gauge into the averaged axial gauge;
* `blockMinimizer_comp_torusReduce`: `A^min (A' ∘ π) = (A^min A') ∘ π`.

## References

* QED3.tex 31a47c5: l.5735–5763 (the block minimiser), l.6335–6384
  (subsec:photon-cover-consistency).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

section Map

variable {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {e : ι → X} {e' : ι → X'}
  {φ : X' →+ X}

omit [Fintype ι] [LinearOrder ι] in
/-- **The gradient of a pulled-back function** is the gradient of the function on the image link,
for a group hom `φ` that maps the unit steps to the unit steps. -/
theorem gradient_comp_map (he : ∀ μ, φ (e' μ) = e μ) (χ : X → ℝ) :
    gradient e' (χ ∘ φ) = fun l ↦ gradient e χ ⟨φ l.site, l.dir⟩ := by
  funext l
  simp only [gradient_apply, LatticeLink.target, Function.comp_apply, map_add, he]

end Map

omit [Fintype ι] [LinearOrder ι] in
/-- **The relabelling of the sides commutes with the reduction**: for `m = m'`, `n = n'`, the
relabelled pullback along `(ℤ/n)^ι → (ℤ/m)^ι` is the pullback of the relabelled field along
`(ℤ/n')^ι → (ℤ/m')^ι`. -/
theorem linkTransport_comp_torusReduce {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (h : m ∣ n)
    (h' : m' ∣ n') (B : LatticeLink (ι → ZMod m) ι → ℝ) :
    linkTransport hn (fun l ↦ B ⟨torusReduce ι h l.site, l.dir⟩) =
      fun l ↦ linkTransport hm B ⟨torusReduce ι h' l.site, l.dir⟩ := by
  subst hm hn
  rfl

omit [LinearOrder ι] in
/-- **The gauge into the averaged axial gauge commutes with the pullback**: for `N ∣ P`,
`μ^P (A ∘ π) = μ^N A ∘ π` on the sites of `(ℤ/L P)^ι` (`μ = axialGaugePotential`, the averaged
axial sums `τ A` from the block centre minus their block mean, the negative of the correction `λ`
of QED3.tex 31a47c5 eq:axial-gauge-correction l.4446–4449). WEAKER THAN THE PRINT: nothing. The
block index and the offset of a site reduce with the site. -/
theorem axialGaugePotential_comp_torusReduce [LinearOrder ι] (h : N ∣ P)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    axialGaugePotential L P (fun l ↦ A ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      axialGaugePotential L N A ∘ torusReduce ι (mul_dvd_mul_left L h) := by
  funext x
  have hb := torusBlockIndex_torusReduce (L := L) h x
  have hs : (⟨torusBlockOffset L N (torusReduce ι (mul_dvd_mul_left L h) x),
      mem_blockOffsets.2 (torusBlockOffset_mem_box (torusReduce ι (mul_dvd_mul_left L h) x))⟩ :
        (blockOffsets L : Finset (ι → ℤ))) =
      ⟨torusBlockOffset L P x, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩ :=
    Subtype.ext (torusBlockOffset_torusReduce h x)
  simp only [axialGaugePotential, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    torusAxialAverage_comp_torusReduce h, hb, hs]

/-- **The block minimiser commutes with the pullback along a cover of the tori** (QED3.tex
31a47c5 eq:photon-minimizer-cover-consistency l.6356–6359,
`(A_k^min)^{(2)} (pj^* A') = pj^* (A_k^min)^{(1)} (A')`): for `N ∣ P`, the block minimiser on
`(ℤ/L P)^ι` of the pullback of a coarse field `A'` on `(ℤ/N)^ι` is the pullback of the block
minimiser of `A'` along the reduction `(ℤ/L P)^ι → (ℤ/L N)^ι`. WEAKER THAN THE PRINT: nothing;
the minimiser is in lattice units (the rescaling `A'_L` of l.5744 does not enter). STRONGER: every
`N ∣ P` (the print takes `P = J N`, `J` odd) and every finite ordered set of directions. Proof:
by the defining formula `A^min = (1 - ∇ μ) Q_k (H_{k+1} A')` (relabelled; `blockMinimizer`), each
factor commuting with the pullback (`lineLandauMinimizer_comp_torusReduce`,
`linkTransport_comp_torusReduce`, `iterLineAverage_comp_torusReduce`,
`axialGaugePotential_comp_torusReduce`, `gradient_comp_map`), not by testing the orthogonality
eq:photon-block-minimizer-orthogonality against axial fluctuations as at l.6370–6384.

Label RV133-ah. eq:photon-minimizer-cover-consistency, ALTERNATIVE PROOF. QED3.tex 31a47c5
l.6356–6359: (A_k^min)^{(2)}(pj^*A′) = pj^*(A_k^min)^{(1)}(A′), in lattice units, for every N ∣ P
(the print: P = JN, J odd, l.6338) and every finite ordered set of directions. Proved from the
defining formula of the block minimiser, each factor commuting with the pullback. The print's proof
tests the orthogonality eq:photon-block-minimizer-orthogonality against axial fluctuations
(l.6370–6384); those sentences are not stated. -/
theorem blockMinimizer_comp_torusReduce (h : N ∣ P) (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    blockMinimizer L P k (fun c ↦ A' ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ blockMinimizer L N k A' ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  have he : ∀ μ, torusReduce ι (mul_dvd_mul_left L h)
      (Pi.single μ (1 : ZMod (L * P))) = Pi.single μ 1 :=
    fun μ ↦ torusReduce_single _ μ
  simp only [blockMinimizer, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  rw [lineLandauMinimizer_comp_torusReduce h (k + 1),
    linkTransport_comp_torusReduce (towerSize_succ' (L := L) (N := N) k)
      (towerSize_succ' (L := L) (N := P) k) (towerSize_dvd_towerSize h (k + 1))
      (towerSize_dvd_towerSize (mul_dvd_mul_left L h) k),
    iterLineAverage_comp_torusReduce (mul_dvd_mul_left L h) k,
    axialGaugePotential_comp_torusReduce h, gradient_comp_map he]
  rfl

end LatticeGauge.Abelian
