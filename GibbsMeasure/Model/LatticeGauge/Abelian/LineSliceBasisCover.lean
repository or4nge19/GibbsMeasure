/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize

/-!
# The fluctuation coordinates and the covariance root under finite torus covers

For `N ∣ P` and odd `L`, the reduction `π ⟨x, μ⟩ = ⟨torusReduce x, μ⟩` of the links of the unit
tori `(ℤ/L P)^ι → (ℤ/L N)^ι` lies over the reduction of the coarse tori, block by block. The
orthonormal basis `{Υ} = {e_i^y} ∪ {δ_b}` of the fluctuation space (`sliceBasis`, QED3.tex
31a47c5 l.5444–5456) is built from one reflection eigenbasis `b` of `ker τ_0` in every block, so
its indices reduce with the blocks and the noncentral face links (`sliceIndexReduce`): the
"pullback on fluctuation coordinates" that "the common reflection eigenbasis in each block makes
well defined" (l.6339–6342). The basis and its transpose commute with the pullbacks, so the
covariance root in the coordinates of the basis, `Eᵀ C_k^{1/2} E` (eq:photon-weakened-definitions
l.6056–6058 at `s = 1`), is the weighted image of weight `1` of its smaller-torus counterpart along
`sliceIndexReduce`, and the periodic image of the weakened root at full strength is the smaller
torus's weakened root at full strength (l.12977–12978).

* `isFaceLink_torusReduce_iff`, `torusReduce_blockLink`: face links and block links reduce;
* `sliceIndexReduce`: the reduction of the fluctuation indices;
* `transpose_sliceBasis_mulVec_eq`, `transpose_blockBasisMatrix_mulVec_apply`,
  `blockBasisMatrix_mulVec_apply`: the coordinates on one torus;
* `transpose_sliceBasis_mulVec_comp_torusReduce`, `sliceBasis_mulVec_comp_sliceIndexReduce`: the
  basis and its transpose commute with the pullbacks;
* `isWeightedImage_conj_sliceBasis_sliceCovarianceRoot`: `Eᵀ C_k^{1/2} E` on covers;
* `periodize_weakenedSliceCovarianceRoot_one`: the weakened root at full strength.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*}

section Index

omit [Fintype ι] [LinearOrder ι] in
/-- **A link is a face link iff its reduction is**: the reduction keeps the offsets of the sites
in their blocks. -/
theorem isFaceLink_torusReduce_iff (h : N ∣ P) (l : LatticeLink (ι → ZMod (L * P)) ι) :
    IsFaceLink L N (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) ↔ IsFaceLink L P l := by
  simp only [IsFaceLink, torusBlockOffset_torusReduce h]

omit [NeZero L] [NeZero N] in
/-- **The block link of a block reduces to the block link of the reduced block** at the same
interior bond. -/
theorem torusReduce_blockLink (h : N ∣ P) (y : ι → ZMod P) (p : BlockBond ι L) :
    (⟨torusReduce ι (mul_dvd_mul_left L h) (blockLink L P y p).site, (blockLink L P y p).dir⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = blockLink L N (torusReduce ι h y) p := by
  refine LatticeLink.ext ?_ rfl
  simp only [blockLink, map_add, torusReduce_torusBlockCenter h]
  congr 1
  funext ν
  rw [torusReduce_apply, map_intCast]

variable (κ) in
/-- **The reduction of the fluctuation indices** (QED3.tex 31a47c5 l.6339–6342: the pullback on
fluctuation coordinates): the basis vector `e_i^y` of the block `y` of `(ℤ/P)^ι` goes to
`e_i^{p y}`, and the point mass `δ_b` of a noncentral face link `b` of `(ℤ/L P)^ι` to that of
its reduction, which is again a noncentral face link (`isFaceLink_torusReduce_iff`,
`mem_centralLinks_iff_torusReduce`; blocks of odd side `L`).

Label RV133-j. AUXILIARY INDEX MAP OF A PRINTED PULLBACK. QED3.tex 31a47c5 l.6339–6342 names the
periodic pullback pj* 'also … on fluctuation coordinates' and no map of indices. This is the map of
the indices {e_i^y} ∪ {δ_b} (l.5447–5449) of the cover (ℤ/LP)^ι to those of (ℤ/LN)^ι: (y, i) ↦ (y
mod N, i), and a noncentral face link ↦ its reduction mod LN. The print's pullback of coordinates is
ζ ↦ ζ ∘ sliceIndexReduce: sliceBasis_mulVec_comp_sliceIndexReduce and
transpose_sliceBasis_mulVec_comp_torusReduce are the two identities that make it so ('the common
reflection eigenbasis in each block makes the last pullback well defined'). Total, no junk value;
the value does not depend on the proof of Odd L, which enters only the membership of the image.
Defined for every N ∣ P; the print's covers are ℓ₂ = Jℓ₁ with J odd (l.6338). Onto, with fibres the
orbits of the deck translations by N·ℤ^ι (LineSliceDeckCover); the fibre cardinality (P/N)^{|ι|}
behind ⟨pj*f, pj*h⟩ = J³⟨f, h⟩ (l.6345–6346) is not stated there. -/
noncomputable def sliceIndexReduce (hL : Odd L) (h : N ∣ P) :
    (ι → ZMod P) × κ ⊕ NoncentralFace ι L P → (ι → ZMod N) × κ ⊕ NoncentralFace ι L N :=
  Sum.map (fun c ↦ (torusReduce ι h c.1, c.2)) fun f ↦
    ⟨⟨torusReduce ι (mul_dvd_mul_left L h) f.1.site, f.1.dir⟩,
      (isFaceLink_torusReduce_iff h f.1).2 f.2.1,
      fun hc ↦ f.2.2 ((mem_centralLinks_iff_torusReduce hL h f.1).1 hc)⟩

end Index

section OneTorus

variable [Fintype κ]

/-- **The coordinates of a field**: `Eᵀ w` is the block-basis transform of the block-link values
on the block vectors and the face values on the face vectors. -/
theorem transpose_sliceBasis_mulVec_eq (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceBasis N b)ᵀ *ᵥ w = Sum.elim ((blockBasisMatrix N b)ᵀ *ᵥ ((blockLinkMatrix L N)ᵀ *ᵥ w))
      ((faceMatrix ι L N)ᵀ *ᵥ w) := by
  rw [sliceBasis, transpose_fromCols, fromRows_mulVec, transpose_mul, ← mulVec_mulVec]

omit [NeZero L] in
/-- The block-basis coordinates: `(B̃ᵀ u)(y, i) = ∑_p b_i(p) u(y, p)`. -/
theorem transpose_blockBasisMatrix_mulVec_apply (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (u : (ι → ZMod N) × BlockBond ι L → ℝ) (c : (ι → ZMod N) × κ) :
    ((blockBasisMatrix N b)ᵀ *ᵥ u) c =
      ∑ p, (b c.2 : EuclideanSpace ℝ (BlockBond ι L)) p * u (c.1, p) := by
  simp only [mulVec, dotProduct, transpose_apply, blockBasisMatrix, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single c.1 (fun y _ hy ↦ sum_eq_zero fun p _ ↦ ite_eq_right hy)
    (fun hc ↦ absurd (mem_univ _) hc)]
  simp

omit [NeZero L] in
/-- The block-basis expansion: `(B̃ v)(y, p) = ∑_i b_i(p) v(y, i)`. -/
theorem blockBasisMatrix_mulVec_apply (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (v : (ι → ZMod N) × κ → ℝ) (q : (ι → ZMod N) × BlockBond ι L) :
    (blockBasisMatrix N b *ᵥ v) q =
      ∑ i, (b i : EuclideanSpace ℝ (BlockBond ι L)) q.2 * v (q.1, i) := by
  simp only [mulVec, dotProduct, blockBasisMatrix, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single q.1 (fun y _ hy ↦ sum_eq_zero fun i _ ↦ ite_eq_right (Ne.symm hy))
    (fun hc ↦ absurd (mem_univ _) hc)]
  simp

end OneTorus

section Cover

variable [Fintype κ]

/-- **The coordinates of a pulled-back field are the pulled-back coordinates** (QED3.tex 31a47c5
l.6339–6342): `Eᵀ_P (w ∘ π) = (Eᵀ_N w) ∘ sliceIndexReduce`. -/
theorem transpose_sliceBasis_mulVec_comp_torusReduce (hL : Odd L) (h : N ∣ P)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (sliceBasis P b)ᵀ *ᵥ (fun l ↦ w ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun Υ ↦ ((sliceBasis N b)ᵀ *ᵥ w) (sliceIndexReduce κ hL h Υ) := by
  funext Υ
  rw [transpose_sliceBasis_mulVec_eq, transpose_sliceBasis_mulVec_eq]
  rcases Υ with c | f
  · simp only [sliceIndexReduce, Sum.map_inl, Sum.elim_inl,
      transpose_blockBasisMatrix_mulVec_apply, transpose_blockLinkMatrix_mulVec,
      torusReduce_blockLink h]
  · simp only [sliceIndexReduce, Sum.map_inr, Sum.elim_inr, transpose_faceMatrix_mulVec]

/-- **The basis maps pulled-back coordinates to the pulled-back field** (QED3.tex 31a47c5
l.6339–6342): `E_P (ζ ∘ sliceIndexReduce) = (E_N ζ) ∘ π`, blocks of odd side `L`. -/
theorem sliceBasis_mulVec_comp_sliceIndexReduce (hL : Odd L) (h : N ∣ P)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ) :
    sliceBasis P b *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ (sliceBasis N b *ᵥ ζ) ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  funext l
  simp only [sliceBasis, fromCols_mulVec, ← mulVec_mulVec, Pi.add_apply]
  rcases exists_blockLink_eq_or_isFaceLink hL l with ⟨y, p, rfl⟩ | hf
  · rw [torusReduce_blockLink h, blockLinkMatrix_mulVec_blockLink, blockLinkMatrix_mulVec_blockLink,
      faceMatrix_mulVec, faceMatrix_mulVec,
      dite_eq_right (not_and_of_not_left _ (not_isFaceLink_blockLink y p)),
      dite_eq_right (not_and_of_not_left _ (not_isFaceLink_blockLink (torusReduce ι h y) p)),
      blockBasisMatrix_mulVec_apply, blockBasisMatrix_mulVec_apply]
    simp [sliceIndexReduce]
  · have hf' := (isFaceLink_torusReduce_iff h l).2 hf
    rw [blockLinkMatrix_mulVec_of_isFaceLink _ hf, blockLinkMatrix_mulVec_of_isFaceLink _ hf',
      faceMatrix_mulVec, faceMatrix_mulVec]
    by_cases hc : l ∈ centralLinks ι L P
    · rw [dite_eq_right (not_and_of_not_right _ (not_not_intro hc)),
        dite_eq_right (not_and_of_not_right _
          (not_not_intro ((mem_centralLinks_iff_torusReduce hL h l).2 hc)))]
    · rw [dite_eq_left (show IsFaceLink L P l ∧ l ∉ centralLinks ι L P from ⟨hf, hc⟩),
        dite_eq_left (show IsFaceLink L N ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ ∧
          (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι) ∉ centralLinks ι L N from
          ⟨hf', fun h' ↦ hc ((mem_centralLinks_iff_torusReduce hL h l).1 h')⟩)]
      rfl

variable [DecidableEq κ]

/-- **The covariance root in the coordinates of the basis commutes with the cover pullback**
(QED3.tex 31a47c5 eq:photon-exact-cover-consistency l.6349–6354 at `O = C_k^{1/2}`, read in the
fluctuation coordinates of l.6339–6342; the kernel `C_k^{1/2}(Υ, Υ')` of
eq:photon-weakened-definitions l.6056–6058): `Eᵀ C_k^{1/2} E` on `(ℤ/L P)^ι` is the weighted image
of weight `1` of `Eᵀ C_k^{1/2} E` on `(ℤ/L N)^ι` along `sliceIndexReduce`. WEAKER THAN THE PRINT:
nothing. STRONGER: every `N ∣ P`. -/
theorem isWeightedImage_conj_sliceBasis_sliceCovarianceRoot (hL : Odd L) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    IsWeightedImage (sliceIndexReduce κ hL h) 1
      ((sliceBasis P b)ᵀ * sliceCovarianceRoot ι L P k * sliceBasis P b)
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) :=
  IsWeightedImage.of_mulVec fun ψ ↦ by
    have hC := (isWeightedImage_sliceCovarianceRoot (ι := ι) hL h k).mulVec
      (sliceBasis N b *ᵥ ψ)
    simp only [Pi.one_apply, one_mul] at hC
    simp only [Pi.one_apply, one_mul, ← mulVec_mulVec]
    rw [sliceBasis_mulVec_comp_sliceIndexReduce hL h, hC,
      transpose_sliceBasis_mulVec_comp_torusReduce hL h]

/-- **At full strength the periodic image of the weakened covariance root is the smaller torus's
weakened root** (QED3.tex 31a47c5 l.12977–12978, "At full strength its operators are the exact
smaller-torus operators"; eq:photon-weakened-definitions l.6065, "At `s = 1` the exact operators
are recovered"): for every section `σ` of `sliceIndexReduce`,
`periodize σ (sliceIndexReduce) 1 C^{1/2}(1) = C^{1/2}(1)`. WEAKER THAN THE PRINT: nothing.
STRONGER: every `N ∣ P`. At `s = 1` every parameter product is `1`, so the labels `M`, `K`, `K'` of
the parameter cubes play no role. NOT SHOWN: the periodic image at `s ≠ 1`. -/
theorem periodize_weakenedSliceCovarianceRoot_one (hL : Odd L) (h : N ∣ P) {M K K' : ℕ}
    [NeZero K] [NeZero K'] (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (σ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ : ∀ Υ, sliceIndexReduce κ hL h (σ Υ) = Υ) :
    periodize σ (sliceIndexReduce κ hL h) 1 (weakenedSliceCovarianceRoot L M K' k b 1) =
      weakenedSliceCovarianceRoot L M K k b 1 := by
  ext Υ Υ'
  have hW := isWeightedImage_conj_sliceBasis_sliceCovarianceRoot hL h k b (σ Υ) Υ'
  simp only [Pi.one_apply, mul_one, one_mul, hσ] at hW
  rw [periodize_apply, weakenedSliceCovarianceRoot_one]
  simp only [Pi.one_apply, one_mul, weakenedSliceCovarianceRoot_one]
  rw [← Complex.ofReal_sum, hW]

end Cover

end LatticeGauge.Abelian
