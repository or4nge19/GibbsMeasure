/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDeckCover
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusCoverSymmetry

/-!
# The reduction of the fluctuation indices: sites and lattice symmetries

For `N ∣ P` and odd `L` the fluctuation indices `{e_i^y} ∪ {δ_b}` of the cover `(ℤ/L P)^ι` reduce
to those of `(ℤ/L N)^ι` (`sliceIndexReduce`, QED3.tex 31a47c5 l.6339–6342). This file proves that
the reduction carries the sites of an index and the lattice symmetries of the indices
(QED3.tex 31a47c5 l.13046–13049: "Gauge and lattice actions ... commute with pullback"):

* `linkMap_blockSymm_one_eq_add`: without sign changes the link map of `blockSymm s 1 a` on
  `(ι → R)` is the translation by `s a`, for every ring `R` and every block side `s`;
* `torusReduce_linkMap`: the reduction of the links commutes with the link map of every affine
  signed permutation (the link form of `torusReduce_smul`);
* `sliceIndexReduce_sliceBasisSignedPerm`, `sliceBasisSignedPerm_left_sliceIndexReduce`: the
  reduction intertwines the signed permutations of the two bases, with the same signs;
* `sliceBasisSites_sliceIndexReduce`: the sites of the reduced index are the reductions of the
  sites of the index (the `L`-block of `e_i^y`, the two ends of `δ_b`).
-/

@[expose] public section

open Finset AffineSignedPerm

namespace LatticeGauge.Abelian

section LinkMap

variable {ι : Type*} [DecidableEq ι]

/-- **Without sign changes the link map of `blockSymm s 1 a` is the translation by `s a`**, on
`(ι → R)` for every ring `R` and every side `s` (the case `s = L`, `R = ℤ/L N` is
`linkMap_blockSymm_one`). -/
theorem linkMap_blockSymm_one_eq_add {R : Type*} [Ring R] (s : ℕ) (a : ι → ℤ)
    (l : LatticeLink (ι → R) ι) :
    linkMap (Pi.single · 1) (MulAction.toPerm (blockSymm s 1 a) : Equiv.Perm (ι → R))
        (1 : SignedPerm ι).right (fun i ↦ (1 : SignedPerm ι).left ((1 : SignedPerm ι).right i))
        l =
      ⟨l.site + fun i ↦ (s : R) * (a i : R), l.dir⟩ := by
  simp only [linkMap_apply, MulAction.toPerm_apply, blockSymm_translation_smul,
    SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, Equiv.Perm.coe_one,
    id_eq, edgeLink, ↓reduceIte]

/-- **The reduction of the links commutes with the link maps of the lattice symmetries**: for
`m ∣ n`, every affine signed permutation `g` of the sites, every permutation `σ` of the directions
and all signs `s`, reducing the image of a link of `(ℤ/n)^ι` gives the image of its reduction. -/
theorem torusReduce_linkMap {m n : ℕ} (h : m ∣ n) (g : AffineSignedPerm ι)
    (σ : Equiv.Perm ι) (s : ι → ℤˣ) (l : LatticeLink (ι → ZMod n) ι) :
    (⟨torusReduce ι h (linkMap (Pi.single · 1)
        (MulAction.toPerm g : Equiv.Perm (ι → ZMod n)) σ s l).site,
      (linkMap (Pi.single · 1) (MulAction.toPerm g : Equiv.Perm (ι → ZMod n)) σ s l).dir⟩ :
        LatticeLink (ι → ZMod m) ι) =
      linkMap (Pi.single · 1) (MulAction.toPerm g : Equiv.Perm (ι → ZMod m)) σ s
        ⟨torusReduce ι h l.site, l.dir⟩ := by
  by_cases hs : s l.dir = 1
  · simp only [linkMap_apply, MulAction.toPerm_apply, edgeLink, hs, ↓reduceIte,
      torusReduce_smul]
  · simp only [linkMap_apply, MulAction.toPerm_apply, edgeLink, hs, ↓reduceIte,
      torusReduce_smul, map_sub, torusReduce_single]

end LinkMap

section Index

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*}

/-- **The reduction of the fluctuation indices intertwines the signed permutations of the
bases** (QED3.tex 31a47c5 l.13046–13049): for `N ∣ P`, odd `L`, a sign change `r` with block
translation `a` and signs `t`, `ρ (Π_P Υ) = Π_N (ρ Υ)`: `e_i^y ↦ e_i^{g y}` commutes with
`y ↦ y mod N` (`torusReduce_smul`), `δ_b ↦ δ_{G b}` with the reduction of the links
(`torusReduce_linkMap`). -/
theorem sliceIndexReduce_sliceBasisSignedPerm (hL : Odd L) (h : N ∣ P) {r : SignedPerm ι}
    (hr : r.right = 1) (a : ι → ℤ) (t : κ → ℤˣ) (Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) :
    sliceIndexReduce κ hL h ((sliceBasisSignedPerm P hL hr a t).right Υ) =
      (sliceBasisSignedPerm N hL hr a t).right (sliceIndexReduce κ hL h Υ) := by
  rcases Υ with ⟨y, i⟩ | f
  · simp only [sliceIndexReduce, sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, MulAction.toPerm_apply,
      torusReduce_smul]
  · simp only [sliceIndexReduce, sliceBasisSignedPerm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.Perm.subtypePerm_apply, Sum.inr.injEq]
    exact Subtype.ext (torusReduce_linkMap (mul_dvd_mul_left L h) _ _ _ f.1)

/-- **The reduction of the fluctuation indices keeps the signs of the signed permutations of the
bases**: the sign of `ρ Υ` under `Π_N` is the sign of `Υ` under `Π_P` (`t_i` on `e_i^y`, the
orientation sign of the direction on `δ_b`). -/
theorem sliceBasisSignedPerm_left_sliceIndexReduce (hL : Odd L) (h : N ∣ P) {r : SignedPerm ι}
    (hr : r.right = 1) (a : ι → ℤ) (t : κ → ℤˣ) (Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) :
    (sliceBasisSignedPerm N hL hr a t).left (sliceIndexReduce κ hL h Υ) =
      (sliceBasisSignedPerm P hL hr a t).left Υ := by
  rcases Υ with c | f <;> rfl

/-- **The sites of the reduced index are the reductions of the sites** (QED3.tex 31a47c5
l.13033–13034, "shared sites and common faces project"): for `N ∣ P` and odd `L`,
`St(ρ Υ) = p (St Υ)`, `p : (ℤ/L P)^ι → (ℤ/L N)^ι`. For `e_i^y` the `L`-block of `y mod N` is the
reduction of the `L`-block of `y`: a site of it is the reduction of the site at the same offset
from the centre of the block `y` (the block chart). For `δ_b` the two ends reduce. -/
theorem sliceBasisSites_sliceIndexReduce (hL : Odd L) (h : N ∣ P)
    (Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) :
    sliceBasisSites L N (sliceIndexReduce κ hL h Υ) =
      (sliceBasisSites L P Υ).image (torusReduce ι (mul_dvd_mul_left L h)) := by
  have hrc : ∀ w : ι → ℤ, torusReduce ι (mul_dvd_mul_left L h) (fun ν ↦ (w ν : ZMod (L * P))) =
      fun ν ↦ (w ν : ZMod (L * N)) := fun w ↦ funext fun ν ↦ by
    rw [torusReduce_apply, map_intCast]
  rcases Υ with ⟨y, i⟩ | f
  · ext x
    simp only [sliceIndexReduce, Sum.map_inl, sliceBasisSites, mem_filter, mem_univ, true_and,
      mem_image]
    constructor
    · intro hx
      refine ⟨torusBlockCenter L P y + fun ν ↦ (torusBlockOffset L N x ν : ZMod (L * P)),
        (torusBlockIndex_torusBlockOffset_torusBlockCenter_add y
          fun ν ↦ torusBlockOffset_mem_box x ν).1, ?_⟩
      rw [map_add, torusReduce_torusBlockCenter h, hrc, ← hx]
      exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
    · rintro ⟨x', hx', rfl⟩
      have e : torusReduce ι (mul_dvd_mul_left L h) x' =
          torusBlockCenter L N (torusReduce ι h y) +
            fun ν ↦ (torusBlockOffset L P x' ν : ZMod (L * N)) := by
        conv_lhs => rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x']
        rw [map_add, torusReduce_torusBlockCenter h, hx', hrc]
      rw [e]
      exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
        fun ν ↦ torusBlockOffset_mem_box x' ν).1
  · simp only [sliceIndexReduce, Sum.map_inr, sliceBasisSites, image_insert, image_singleton,
      map_add, torusReduce_single]

end Index

end LatticeGauge.Abelian
