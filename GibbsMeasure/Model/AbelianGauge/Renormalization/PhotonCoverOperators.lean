/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonCoverMinimizer
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockCover

/-!
# The photon operators of the cover at the periodic pullback

QED3.tex 31a47c5 eq:photon-exact-cover-consistency (l.6349–6355) and
eq:photon-minimizer-cover-consistency (l.6356–6359) at the data of the projected system
(l.12925–12949): the coarse torus of side `J N` covers that of side `N` by `siteProj J N`, and
`photonPullback J N` is the periodic pullback `pj^*` of coarse photon fields; on the unit lattice
the periodic pullback is `photonPullback J (L N)`, read on the torus of side `L (J N)` through the
relabelling `J (L N) = L (J N)` (`linkTransport`). Each operator of the printed list other than
`H_k^ph` (`lineLandauMinimizer_photonPullback`) commutes with these pullbacks; the statements are
the host theorems of `LineCoarseCover`, `LineSliceCover` and `LineBlockCover` at `P = J N`.

* `photonPullback_eq_comp_torusReduce`, `linkTransport_photonPullback`: the periodic pullbacks
  are the pullbacks along the reductions of the tori;
* `mulVec_linkTransport_photonPullback`: a weighted image of weight `1` along the reduction of the
  unit tori commutes with the periodic pullback;
* `lineCoarseForm_mulVec_photonPullback` (`Δ_k`), `blockMinimizer_photonPullback` (`A_k^min`),
  `sliceCoordinate_mulVec_photonPullback` (`C`), `transpose_sliceCoordinate_mulVec_photonPullback`,
  `sliceForm_mulVec_photonPullback` (`Δ̃_k`),
  `inv_compression_sliceForm_add_mul_mulVec_photonPullback` (`(Δ̃_k + x)⁻¹` on `V_k`),
  `sliceCovarianceRoot_mulVec_photonPullback` (`C_k^{1/2}`), `sliceSqrt_mulVec_photonPullback`
  (`Sq_k`), `transpose_sliceSqrt_mulVec_photonPullback`.

## References

* QED3.tex 31a47c5: l.5735–5765, l.6335–6384, l.12925–12951.
-/

@[expose] public section

open LatticeGauge LatticeGauge.Abelian Matrix

namespace AbelianGauge.OddCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (J N : ℕ) [NeZero J] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero J] [NeZero N] in
/-- The periodic pullback of the cover of side `J N` is the pullback along the reduction
`(ℤ/J N)^ι → (ℤ/N)^ι` of the tori. -/
theorem photonPullback_eq_comp_torusReduce {R : Type*} (B : LatticeLink (ι → ZMod N) ι → R) :
    photonPullback J N B = fun c ↦ B ⟨torusReduce ι (Dvd.intro_left J rfl) c.site, c.dir⟩ := by
  funext l
  rfl

omit [Fintype ι] [LinearOrder ι] [NeZero J] [NeZero N] in
/-- **The periodic pullback of the unit lattice**: `photonPullback J (L N)`, relabelled to the torus
of side `L (J N)` (`J (L N) = L (J N)`), is the pullback along the reduction
`(ℤ/L (J N))^ι → (ℤ/L N)^ι` of the unit tori. -/
theorem linkTransport_photonPullback (L : ℕ) (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      fun l ↦ f ⟨torusReduce ι (mul_dvd_mul_left L (Dvd.intro_left J rfl)) l.site, l.dir⟩ := by
  have key : ∀ {M : ℕ} (hM : J * (L * N) = M) (h' : L * N ∣ M),
      linkTransport hM (fun l ↦ f ⟨torusReduce ι (Dvd.intro_left J rfl) l.site, l.dir⟩) =
        fun l ↦ f ⟨torusReduce ι h' l.site, l.dir⟩ := by
    intro M hM h'
    subst hM
    rfl
  rw [photonPullback_eq_comp_torusReduce]
  exact key _ _

/-- **A weighted image along the reduction of the unit tori commutes with the periodic pullback**:
if `O` is the weighted image of weight `1` of `O₁` along `(ℤ/L (J N))^ι → (ℤ/L N)^ι`, then
`O (pj^* f) = pj^* (O₁ f)` for the relabelled periodic pullback of the unit lattice. -/
theorem mulVec_linkTransport_photonPullback (L : ℕ) [NeZero L]
    {O : Matrix (LatticeLink (ι → ZMod (L * (J * N))) ι) (LatticeLink (ι → ZMod (L * (J * N))) ι)
      ℝ}
    {O₁ : Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ}
    (hO : IsWeightedImage (fun l : LatticeLink (ι → ZMod (L * (J * N))) ι ↦
        (⟨torusReduce ι (mul_dvd_mul_left L (Dvd.intro_left J rfl)) l.site, l.dir⟩ :
          LatticeLink (ι → ZMod (L * N)) ι)) 1 O O₁)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    O *ᵥ linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N) (photonPullback J (L * N) (O₁ *ᵥ f)) := by
  rw [linkTransport_photonPullback, linkTransport_photonPullback]
  have hm := hO.mulVec f
  simpa only [Pi.one_apply, one_mul] using hm

/-- **The coarse form commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = Δ_k`, at the cover of l.12925–12949):
`Δ_k^{(J N)} (pj^* B) = pj^* (Δ_k^{(N)} B)`. WEAKER THAN THE PRINT: nothing. STRONGER: every `J`,
odd or not. -/
theorem lineCoarseForm_mulVec_photonPullback (L : ℕ) [NeZero L] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineCoarseForm L (J * N) k *ᵥ photonPullback J N B =
      photonPullback J N (lineCoarseForm L N k *ᵥ B) := by
  rw [photonPullback_eq_comp_torusReduce, photonPullback_eq_comp_torusReduce]
  exact lineCoarseForm_mulVec_comp_torusReduce (Dvd.intro_left J rfl) k B

/-- **The block minimiser commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-minimizer-cover-consistency l.6356–6359, at the cover of l.12925–12949):
`A_k^min (pj^* A')` on the cover is `A_k^min A'` read through the reduction of the unit tori
`(ℤ/L (J N))^ι → (ℤ/L N)^ι`. WEAKER THAN THE PRINT: nothing; the unit-lattice pullback is stated
as the reduction (`linkTransport_photonPullback` relates it to `photonPullback J (L N)`).
STRONGER: every `J`, odd or not. -/
theorem blockMinimizer_photonPullback (L : ℕ) [NeZero L] (k : ℕ)
    (A' : LatticeLink (ι → ZMod N) ι → ℝ) :
    blockMinimizer L (J * N) k (photonPullback J N A') =
      fun l ↦ blockMinimizer L N k A'
        ⟨torusReduce ι (mul_dvd_mul_left L (Dvd.intro_left J rfl)) l.site, l.dir⟩ := by
  rw [photonPullback_eq_comp_torusReduce]
  exact blockMinimizer_comp_torusReduce (Dvd.intro_left J rfl) k A'

variable {J N} {L : ℕ} [NeZero L]

/-- **The block coordinate map commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = C`, l.5457–5463, at the cover of
l.12925–12949). WEAKER THAN THE PRINT: nothing (`C` as a matrix on all links; its restriction to
`V_k` is the print's `C`). STRONGER: every `J`, odd or not. -/
theorem sliceCoordinate_mulVec_photonPullback (hL : Odd L)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceCoordinate ι L (J * N) *ᵥ
        linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N) (photonPullback J (L * N) (sliceCoordinate ι L N *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_sliceCoordinate hL (Dvd.intro_left J rfl)) f

/-- **The transpose of the block coordinate map commutes with the periodic pullback** (QED3.tex
31a47c5 l.6364–6366, transposes, at `O = C`). WEAKER THAN THE PRINT: nothing. STRONGER: every
`J`. -/
theorem transpose_sliceCoordinate_mulVec_photonPullback (hL : Odd L)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceCoordinate ι L (J * N))ᵀ *ᵥ
        linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N)
        (photonPullback J (L * N) ((sliceCoordinate ι L N)ᵀ *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_transpose_sliceCoordinate hL (Dvd.intro_left J rfl)) f

/-- **The fluctuation form commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = Δ̃_k`, l.5623–5625). WEAKER THAN THE PRINT:
nothing. STRONGER: every `J`. -/
theorem sliceForm_mulVec_photonPullback (hL : Odd L) (k : ℕ)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceForm ι L (J * N) k *ᵥ linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N) (photonPullback J (L * N) (sliceForm ι L N k *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_sliceForm hL (Dvd.intro_left J rfl) k) f

/-- **The resolvents on `V_k` commute with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6355 at `O = (Δ̃_k + x)⁻¹`, `x ≥ 0`). WEAKER THAN THE
PRINT: nothing beyond the reading of the resolvent on `V_k` as the carrier's `(T + x)⁻¹ P`,
`T = P Δ̃_k P + (1 - P)` (equal to the resolvent on `V_k = ran P`, zero on `ker P`). STRONGER:
every `J`. -/
theorem inv_compression_sliceForm_add_mul_mulVec_photonPullback (hL : Odd L) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ((compression (sliceProjection ι L (J * N)) (sliceForm ι L (J * N) k) + x • 1)⁻¹ *
        sliceProjection ι L (J * N)) *ᵥ
        linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N) (photonPullback J (L * N)
        (((compression (sliceProjection ι L N) (sliceForm ι L N k) + x • 1)⁻¹ *
          sliceProjection ι L N) *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_inv_compression_sliceForm_add_mul hL (Dvd.intro_left J rfl) k hx) f

/-- **The covariance root commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = C_k^{1/2}`, l.5726). WEAKER THAN THE PRINT:
nothing. STRONGER: every `J`. -/
theorem sliceCovarianceRoot_mulVec_photonPullback (hL : Odd L) (k : ℕ)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceCovarianceRoot ι L (J * N) k *ᵥ
        linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N)
        (photonPullback J (L * N) (sliceCovarianceRoot ι L N k *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_sliceCovarianceRoot hL (Dvd.intro_left J rfl) k) f

/-- **`Sq_k` commutes with the periodic pullback** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = Sq_k`, l.5765). WEAKER THAN THE PRINT:
nothing. STRONGER: every `J`. -/
theorem sliceSqrt_mulVec_photonPullback (hL : Odd L) (k : ℕ)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceSqrt ι L (J * N) k *ᵥ linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N) (photonPullback J (L * N) (sliceSqrt ι L N k *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_sliceSqrt hL (Dvd.intro_left J rfl) k) f

/-- **The transpose of `Sq_k` commutes with the periodic pullback** (QED3.tex 31a47c5
l.6364–6366, transposes, at `O = Sq_k`). WEAKER THAN THE PRINT: nothing. STRONGER: every `J`. -/
theorem transpose_sliceSqrt_mulVec_photonPullback (hL : Odd L) (k : ℕ)
    (f : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceSqrt ι L (J * N) k)ᵀ *ᵥ
        linkTransport (mul_left_comm J L N) (photonPullback J (L * N) f) =
      linkTransport (mul_left_comm J L N)
        (photonPullback J (L * N) ((sliceSqrt ι L N k)ᵀ *ᵥ f)) :=
  mulVec_linkTransport_photonPullback J N L
    (isWeightedImage_transpose_sliceSqrt hL (Dvd.intro_left J rfl) k) f

end AbelianGauge.OddCover
