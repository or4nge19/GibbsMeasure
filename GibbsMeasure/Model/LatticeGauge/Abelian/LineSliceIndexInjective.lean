/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasisCover

/-!
# Injectivity of the reduction of the fluctuation indices

For `N ∣ P` and odd `L`, the reduction `sliceIndexReduce` of the fluctuation indices
`{e_i^y} ∪ {δ_b}` of `(ℤ/L P)^ι` (QED3.tex 31a47c5 l.5447–5449) to those of `(ℤ/L N)^ι` is
injective on every set of indices whose points (`sliceBasisPoints`: the centre of the block of
`e_i^y`, the two ends of `δ_b`) lie in a set of sites on which the reduction of the sites is
injective. This is the fluctuation-index form of the step "separation leaves only the original
column, with sign one" of the proof of prop:rgcov-supported-rows (l.13158–13161).

* `injOn_sliceIndexReduce_of_injOn`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*}

/-- **The reduction of the fluctuation indices is injective where the reduction of their points
is** (QED3.tex 31a47c5 l.13158–13161, "separation leaves only the original column", on the
indices of l.5447–5449): if the reduction of the sites `(ℤ/L P)^ι → (ℤ/L N)^ι` is injective on a
set `T`, then `sliceIndexReduce` is injective on the indices whose points lie in `T`. The two
kinds of indices do not mix (`Sum.map`); a block index is read off its centre and a face index
off its base site. -/
theorem injOn_sliceIndexReduce_of_injOn (hL : Odd L) (h : N ∣ P)
    {T : Set (ι → ZMod (L * P))} (hT : Set.InjOn (torusReduce ι (mul_dvd_mul_left L h)) T) :
    Set.InjOn (sliceIndexReduce κ hL h) {Υ | ∀ x ∈ sliceBasisPoints L P Υ, x ∈ T} := by
  rintro (c₁ | f₁) h₁ (c₂ | f₂) h₂ he
  · have h₁' : ∀ x ∈ sliceBasisPoints L P (Sum.inl c₁ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        x ∈ T := h₁
    have h₂' : ∀ x ∈ sliceBasisPoints L P (Sum.inl c₂ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        x ∈ T := h₂
    simp only [sliceIndexReduce, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at he
    have hcc : torusBlockCenter L P c₁.1 = torusBlockCenter L P c₂.1 :=
      hT (h₁' _ (by simp [sliceBasisPoints])) (h₂' _ (by simp [sliceBasisPoints]))
        (by rw [torusReduce_torusBlockCenter h, torusReduce_torusBlockCenter h, he.1])
    have hy : c₁.1 = c₂.1 := by
      simpa only [torusBlockIndex_torusBlockCenter] using congrArg (torusBlockIndex L P) hcc
    exact congrArg Sum.inl (Prod.ext hy he.2)
  · simp [sliceIndexReduce] at he
  · simp [sliceIndexReduce] at he
  · have h₁' : ∀ x ∈ sliceBasisPoints L P (Sum.inr f₁ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        x ∈ T := h₁
    have h₂' : ∀ x ∈ sliceBasisPoints L P (Sum.inr f₂ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        x ∈ T := h₂
    simp only [sliceIndexReduce, Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq,
      LatticeLink.mk.injEq] at he
    have hsite : f₁.1.site = f₂.1.site :=
      hT (h₁' _ (by simp [sliceBasisPoints])) (h₂' _ (by simp [sliceBasisPoints])) he.1
    exact congrArg Sum.inr (Subtype.ext (LatticeLink.ext hsite he.2))

end LatticeGauge.Abelian
