/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusLimit
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover

/-!
# The members of `IsBlockAverage` commute with the reduction of the tori

For `N ∣ P` the torus `(ℤ/LP)^ι` covers `(ℤ/LN)^ι` (`Abelian.torusReduce`). A block-averaging
rule that reads a field only through its pull-back to `ℤ^ι` from the block centres (the field
`pattern` of `LatticeGauge.IsBlockAverage`, on tori of side at least `M₀`) sends the pull-back of
a field along the cover to the pull-back of its average, and so do its iterates along the tower
`towerSize L N`:

* `apply_comp_torusReduce_of_pattern`: one step, for a family of maps with values in any type
  that has `pattern`: for `N ∣ P`, `M₀ ≤ N`, the value on the link `c` of `(ℤ/P)^ι` at the
  pulled-back field is the value on the image of `c` at the field. The pull-backs to `ℤ^ι` agree
  because the reduction maps block centres to block centres
  (`Abelian.torusReduce_torusBlockCenter`) and commutes with `ZMod.torusCast`
  (`torusReduce_torusCast`). `IsBlockAverage.apply_eq_apply_comp_castHom` is this fact at the one
  lift of a link of the small torus; here it is at every link of the cover.
* `LargeField.finestAverage_comp_torusReduce_of_step`: along the tower, for ANY one-step maps
  that commute with the reduction from a level `i₀` on (a lemma about a variable family): the
  averages of the pulled-back finest field on the levels `i₀ ≤ i ≤ K` are the pull-backs of the
  averages (`LargeField.finestAverage_succ`).
* `LargeField.finestAverage_comp_torusReduce_of_pattern`: its premise from `pattern`, on the
  levels of side at least `M₀`.
* `IsBlockAverage.apply_comp_torusReduce`, `IsBlockAverage.finestAverage_comp_torusReduce`: the
  two statements for a member.

**The guard.** `pattern` is a field on tori of side at least `M₀`. For the members whose branch
set is read on the double block of a link (`M₀ = 3`: the Lie-mean map
`isBlockAverage_lieMeanExtendedBlockAverageMap`) the step onto a torus of side at most `2` is
outside: there the double block wraps around the torus and a plaquette of the small torus with
corners in it need not lift to one of the cover. On a tower over `N = 2` the statements here start
at the level `1` when `M₀ ≤ 2 L` (the side of the level `1`; at `M₀ = 3`: every `L ≥ 2`), in
general at the first level of side at least `M₀`. That the statement fails on side `2` is not
proved.

The double-contour average (0.4) of CMP 109 on unitary fields has this property on every torus
(`levelFieldN_comp_torusReduce`, with no guard).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### One step -/

section Step

variable {ι : Type*} {L : ℕ}

/-- **A rule with `pattern` commutes with the reduction of the tori**: for `N ∣ P` and
`M₀ ≤ N`, the value of the rule on a link `c` of `(ℤ/P)^ι` at the pull-back of a field `U` of
`(ℤ/LN)^ι` along `(ℤ/LP)^ι → (ℤ/LN)^ι` is its value at `U` on the image of `c` (for a family of
maps with values in any type; `M₀ ≤ P` follows from `N ∣ P`). -/
theorem apply_comp_torusReduce_of_pattern {X Y : Type*}
    (F : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → X) → LatticeLink (ι → ZMod M) ι → Y)
    {M₀ : ℕ}
    (hpattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → X) (U' : LatticeLink (ι → ZMod (L * M')) ι → X)
        (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
      (∀ l : LatticeLink (ι → ℤ) ι,
        U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
          U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
      F M U c = F M' U' c')
    {N P : ℕ} [NeZero N] [NeZero P] (hN : M₀ ≤ N) (h : N ∣ P)
    (U : LatticeLink (ι → ZMod (L * N)) ι → X) (c : LatticeLink (ι → ZMod P) ι) :
    F P (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      F N U ⟨Abelian.torusReduce ι h c.site, c.dir⟩ :=
  hpattern P N (hN.trans (Nat.le_of_dvd (NeZero.pos P) h)) hN _ U c _ rfl fun l ↦ by
    simp only [map_add, torusReduce_torusCast]
    rw [Abelian.torusReduce_torusBlockCenter h]

end Step

/-! ### Along the tower -/

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N P K : ℕ}

/-- **The averages of a finest field commute with the reduction of the tori, for one-step maps
that do** (a lemma about variable families `A`, `A'` on the towers over `N ∣ P`): if every step
`j`, `i₀ ≤ j < K`, sends the pull-back of a field of level `j + 1` to the pull-back of its image,
then on every level `i₀ ≤ i ≤ K` the average of the pulled-back finest field is the pull-back of
the average. -/
theorem finestAverage_comp_torusReduce_of_step (h : N ∣ P)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (A' : (j : ℕ) → LevelField ι n L P (j + 1) → LevelField ι n L P j) {i₀ : ℕ}
    (hA : ∀ j, i₀ ≤ j → j < K → ∀ V : LevelField ι n L N (j + 1),
      A' j (fun l ↦ V ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (j + 1)) l.site, l.dir⟩) =
        fun c ↦ A j V ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h j) c.site, c.dir⟩)
    (U : LevelField ι n L N K) {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) :
    (fun b ↦ finestAverage L P i
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) b A') =
      fun b ↦ finestAverage L N i U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) b.site, b.dir⟩ A := by
  suffices key : ∀ j (hj : j ≤ K), i₀ ≤ j →
      (fun b ↦ finestAverage L P j
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) b A') =
      fun b ↦ finestAverage L N j U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h j) b.site, b.dir⟩ A from
    key i hiK hi₀
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    funext b
    rw [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map]
  | of_succ j hjK ih =>
    intro hij
    have e1 := finestAverage_succ (L := L) (N := P) (K := K) (i := j) (by omega)
      (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) A'
    have e2 := finestAverage_succ (L := L) (N := N) (K := K) (i := j) (by omega) U A
    rw [e1, ih (by omega)]
    refine (hA j hij hjK (fun b ↦ finestAverage L N (j + 1) U b A)).trans ?_
    funext c
    exact (congrFun e2 _).symm

variable [NeZero L] [NeZero N] [NeZero P]

/-- **The averages of a finest field by a rule with `pattern` commute with the reduction of the
tori** on the levels of side at least `M₀`: for `N ∣ P` and a level `i₀` with
`M₀ ≤ towerSize L N i₀`, on every level `i₀ ≤ i ≤ K` the average of the pulled-back finest field
along the tower over `P` is the pull-back of the average along the tower over `N`
(`apply_comp_torusReduce_of_pattern` at every step,
`finestAverage_comp_torusReduce_of_step`). -/
theorem finestAverage_comp_torusReduce_of_pattern
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) {M₀ : ℕ}
    (hpattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
        (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
      (∀ l : LatticeLink (ι → ℤ) ι,
        U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
          U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
      𝓐 M U c = 𝓐 M' U' c')
    (h : N ∣ P) {i₀ : ℕ} (hi₀ : M₀ ≤ towerSize L N i₀) (U : LevelField ι n L N K) {i : ℕ}
    (hi : i₀ ≤ i) (hiK : i ≤ K) :
    (fun b ↦ finestAverage L P i
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) b
        fun j ↦ 𝓐 (towerSize L P j)) =
      fun b ↦ finestAverage L N i U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) b.site, b.dir⟩
        fun j ↦ 𝓐 (towerSize L N j) :=
  finestAverage_comp_torusReduce_of_step h (fun j ↦ 𝓐 (towerSize L N j))
    (fun j ↦ 𝓐 (towerSize L P j)) (i₀ := i₀)
    (fun j hj _ V ↦ funext fun c ↦ apply_comp_torusReduce_of_pattern 𝓐 hpattern
      (le_towerSize_of_le hi₀ hj) (towerSize_dvd_towerSize h j) V c) U hi hiK

end LargeField

/-! ### The members of the class -/

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **A member of `IsBlockAverage` commutes with the reduction of the tori** onto tori of side at
least `M₀`: for `N ∣ P`, `M₀ ≤ N`, the average on a link `c` of `(ℤ/P)^ι` of the pull-back of a
field of `(ℤ/LN)^ι` is the average of the field on the image of `c` (the field `pattern`,
`apply_comp_torusReduce_of_pattern`). -/
theorem IsBlockAverage.apply_comp_torusReduce
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {N P : ℕ} [NeZero N] [NeZero P] (hN : M₀ ≤ N) (h : N ∣ P)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod P) ι) :
    𝓐 P (fun l ↦ U ⟨Abelian.torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      𝓐 N U ⟨Abelian.torusReduce ι h c.site, c.dir⟩ :=
  apply_comp_torusReduce_of_pattern 𝓐
    (fun M M' _ _ hM hM' U U' c c' hdir h ↦ h𝓐.pattern M M' hM hM' U U' c c' hdir h) hN h U c

/-- **The averages of a finest field by a member of `IsBlockAverage` commute with the reduction
of the tori** on the levels of side at least `M₀`
(`LargeField.finestAverage_comp_torusReduce_of_pattern`). -/
theorem IsBlockAverage.finestAverage_comp_torusReduce
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) {i₀ : ℕ}
    (hi₀ : M₀ ≤ towerSize L N i₀) (U : LevelField ι n L N K) {i : ℕ} (hi : i₀ ≤ i)
    (hiK : i ≤ K) :
    (fun b ↦ LargeField.finestAverage L P i
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) b
        fun j ↦ 𝓐 (towerSize L P j)) =
      fun b ↦ LargeField.finestAverage L N i U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) b.site, b.dir⟩
        fun j ↦ 𝓐 (towerSize L N j) :=
  LargeField.finestAverage_comp_torusReduce_of_pattern 𝓐
    (fun M M' _ _ hM hM' U U' c c' hdir h ↦ h𝓐.pattern M M' hM hM' U U' c c' hdir h) h hi₀ U hi
    hiK

end Member

end LatticeGauge

/-- info:
'LatticeGauge.apply_comp_torusReduce_of_pattern'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.apply_comp_torusReduce_of_pattern

/-- info:
'LatticeGauge.LargeField.finestAverage_comp_torusReduce_of_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.finestAverage_comp_torusReduce_of_step

/-- info:
'LatticeGauge.LargeField.finestAverage_comp_torusReduce_of_pattern'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.finestAverage_comp_torusReduce_of_pattern

/-- info:
'LatticeGauge.IsBlockAverage.apply_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.apply_comp_torusReduce

/-- info:
'LatticeGauge.IsBlockAverage.finestAverage_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.finestAverage_comp_torusReduce
