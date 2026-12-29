/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassCover
public import GibbsMeasure.Model.LatticeGauge.BlockAverageLocality

/-!
# The members of `IsBlockAverage` commute with the translations of the tori

A block-averaging rule that reads a field only through its pull-back to `ℤ^ι` from the block
centres (the field `pattern` of `LatticeGauge.IsBlockAverage`, on tori of side at least `M₀`)
commutes with the translations of the tori by whole blocks, and so do its iterates along the tower
`towerSize L N`. On a cover `N ∣ P` of the tower these are the deck translations: the translation
of the finest torus by the image of `L^K N Y` acts on the level `i` as the translation by the image
of `L^i N Y`, which reduces to `0` on the base.

* `apply_comp_add_intCast_of_pattern`: one step, for a family of maps with values in any type
  that has `pattern`: translating a field of `(ℤ/LM)^ι` by the image of `L Y`, `Y ∈ ℤ^ι`,
  translates its value on the links of `(ℤ/M)^ι` by the image of `Y`, for `M₀ ≤ M`
  (`torusBlockCenter_add_intCast`).
* `LargeField.finestAverage_comp_add_of_step`: along the tower, for ANY one-step maps that commute
  with these translations from a level `i₀` on (a lemma about a variable family).
* `IsBlockAverage.apply_comp_add_intCast`, `IsBlockAverage.finestAverage_comp_add`: the two
  statements for a member; `LargeField.finestAverage_comp_add_intCast`: for the double-contour
  average (0.4) of CMP 109 (`M₀ = 1`), on every level.
* `torusReduce_intCast_pow_mul_mul`: the translations by `L^j N Y` reduce to `0`;
  `exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero`: conversely, the kernel of the reduction
  consists of these translations (the deck group of the cover).
* `LargeField.levelCenter_add_intCast`, `LargeField.towerLift_add_intCast`: moving a site of level
  `m` by the image of `t ∈ ℤ^ι` moves its iterated block centre on the level `m + k`, and its finest
  lift, by the image of `L^k t` (the embedding `levelEmbedN` in the coordinates `0 ≤ s < L^i N` is
  `levelEmbedN_add_levelShift`).

The identities are exact, on every torus, before any differentiation.
-/

@[expose] public section

namespace LatticeGauge

section Translate

variable {ι : Type*} {L : ℕ}

/-- **A rule with `pattern` commutes with the translations of the tori**: translating a field of
`(ℤ/LM)^ι` by the image of `L Y`, `Y ∈ ℤ^ι`, translates the value of the rule on the links of
`(ℤ/M)^ι` by the image of `Y` (for a family of maps with values in any type, on tori of side at
least `M₀`). The pull-backs to `ℤ^ι` from the block centres agree
(`torusBlockCenter_add_intCast`). -/
theorem apply_comp_add_intCast_of_pattern {X Y' : Type*}
    (F : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → X) → LatticeLink (ι → ZMod M) ι → Y')
    {M₀ : ℕ}
    (hpattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
      ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → X) (U' : LatticeLink (ι → ZMod (L * M')) ι → X)
        (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
      (∀ l : LatticeLink (ι → ℤ) ι,
        U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
          U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
      F M U c = F M' U' c')
    {M : ℕ} [NeZero M] (hM : M₀ ≤ M) (U : LatticeLink (ι → ZMod (L * M)) ι → X) (Y : ι → ℤ)
    (c : LatticeLink (ι → ZMod M) ι) :
    F M (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) * Y σ : ℤ) : ZMod (L * M)), l.dir⟩) c =
      F M U ⟨c.site + fun σ ↦ (Y σ : ZMod M), c.dir⟩ :=
  hpattern M M hM hM _ U c _ rfl fun l ↦ by
    have h := torusBlockCenter_add_intCast (L := L) c.site Y
    change U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site +
        (fun σ ↦ (((L : ℤ) * Y σ : ℤ) : ZMod (L * M))), l.dir⟩ =
      U ⟨torusBlockCenter L M (c.site + fun σ ↦ (Y σ : ZMod M)) + ZMod.torusCast (L * M) l.site,
        l.dir⟩
    rw [h, add_right_comm]

end Translate

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}

/-- **The averages of a finest field commute with the translations of the tower, for one-step maps
that do** (a lemma about a variable family `A`): if every step `j`, `i₀ ≤ j < K`, sends the field
of level `j + 1` translated by the image of `L^{j+1} Y` to its image translated by the image of
`L^j Y` (`Y ∈ ℤ^ι`), then on every level `i₀ ≤ i ≤ K` the average of the finest field translated by
the image of `L^K Y` is the average translated by the image of `L^i Y`. -/
theorem finestAverage_comp_add_of_step
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (Y : ι → ℤ) {i₀ : ℕ}
    (hA : ∀ j, i₀ ≤ j → j < K → ∀ V : LevelField ι n L N (j + 1),
      A j (fun l ↦ V ⟨l.site + fun σ ↦ (((L : ℤ) ^ (j + 1) * Y σ : ℤ) :
        ZMod (towerSize L N (j + 1))), l.dir⟩) =
        fun c ↦ A j V ⟨c.site + fun σ ↦ (((L : ℤ) ^ j * Y σ : ℤ) : ZMod (towerSize L N j)),
          c.dir⟩)
    (U : LevelField ι n L N K) {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) :
    (fun b ↦ finestAverage L N i (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * Y σ : ℤ) :
        ZMod (towerSize L N K)), l.dir⟩) b A) =
      fun b ↦ finestAverage L N i U
        ⟨b.site + fun σ ↦ (((L : ℤ) ^ i * Y σ : ℤ) : ZMod (towerSize L N i)), b.dir⟩ A := by
  suffices key : ∀ j (hj : j ≤ K), i₀ ≤ j →
      (fun b ↦ finestAverage L N j (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * Y σ : ℤ) :
        ZMod (towerSize L N K)), l.dir⟩) b A) =
      fun b ↦ finestAverage L N j U
        ⟨b.site + fun σ ↦ (((L : ℤ) ^ j * Y σ : ℤ) : ZMod (towerSize L N j)), b.dir⟩ A from
    key i hiK hi₀
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    funext b
    rw [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map]
  | of_succ j hjK ih =>
    intro hij
    have e1 := finestAverage_succ (L := L) (N := N) (K := K) (i := j) (by omega)
      (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * Y σ : ℤ) : ZMod (towerSize L N K)), l.dir⟩) A
    have e2 := finestAverage_succ (L := L) (N := N) (K := K) (i := j) (by omega) U A
    rw [e1, ih (by omega)]
    refine (hA j hij hjK (fun b ↦ finestAverage L N (j + 1) U b A)).trans ?_
    funext c
    exact (congrFun e2 _).symm

end LargeField

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **A member of `IsBlockAverage` commutes with the translations of the tori** of side at least
`M₀`: translating a field of `(ℤ/LM)^ι` by the image of `L Y`, `Y ∈ ℤ^ι`, translates its average
on the links of `(ℤ/M)^ι` by the image of `Y` (the field `pattern`,
`apply_comp_add_intCast_of_pattern`). -/
theorem IsBlockAverage.apply_comp_add_intCast
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) (Y : ι → ℤ)
    (c : LatticeLink (ι → ZMod M) ι) :
    𝓐 M (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) * Y σ : ℤ) : ZMod (L * M)), l.dir⟩) c =
      𝓐 M U ⟨c.site + fun σ ↦ (Y σ : ZMod M), c.dir⟩ :=
  apply_comp_add_intCast_of_pattern 𝓐
    (fun M M' _ _ hM hM' U U' c c' hdir h ↦ h𝓐.pattern M M' hM hM' U U' c c' hdir h) hM U Y c

/-- **The averages of a finest field by a member of `IsBlockAverage` commute with the
translations of the tower** on the levels of side at least `M₀`: on every level `i₀ ≤ i ≤ K`, with
`M₀ ≤ towerSize L N i₀`, the average of the finest field translated by the image of `L^K Y` is the
average translated by the image of `L^i Y` (`IsBlockAverage.apply_comp_add_intCast` at every
step, `LargeField.finestAverage_comp_add_of_step`). -/
theorem IsBlockAverage.finestAverage_comp_add
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {N K : ℕ} [NeZero N] {i₀ : ℕ} (hi₀ : M₀ ≤ towerSize L N i₀)
    (Y : ι → ℤ) (U : LevelField ι n L N K) {i : ℕ} (hi : i₀ ≤ i) (hiK : i ≤ K) :
    (fun b ↦ LargeField.finestAverage L N i (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * Y σ : ℤ) :
        ZMod (towerSize L N K)), l.dir⟩) b fun j ↦ 𝓐 (towerSize L N j)) =
      fun b ↦ LargeField.finestAverage L N i U
        ⟨b.site + fun σ ↦ (((L : ℤ) ^ i * Y σ : ℤ) : ZMod (towerSize L N i)), b.dir⟩
        fun j ↦ 𝓐 (towerSize L N j) :=
  LargeField.finestAverage_comp_add_of_step (fun j ↦ 𝓐 (towerSize L N j)) Y (i₀ := i₀)
    (fun j hj _ V ↦ funext fun c ↦ by
      have h := h𝓐.apply_comp_add_intCast (le_towerSize_of_le hi₀ hj) V
        (fun σ ↦ (L : ℤ) ^ j * Y σ) c
      refine Eq.trans (congrArg (fun w : ι → ZMod (L * towerSize L N j) ↦
        𝓐 (towerSize L N j) (fun l ↦ V ⟨l.site + w, l.dir⟩) c) ?_) h
      exact funext fun σ ↦
        congrArg (fun z : ℤ ↦ (z : ZMod (L * towerSize L N j))) (by ring)) U hi hiK

/-- **The averages of a finest field by the double-contour average (0.4) of CMP 109 commute with
the translations of the tower**, on every level: the member
`isBlockAverage_torusSpecialUnitaryBlockAverageMap` (`M₀ = 1`) of
`IsBlockAverage.finestAverage_comp_add`. -/
theorem LargeField.finestAverage_comp_add_intCast {N K : ℕ} [NeZero N] (Y : ι → ℤ)
    (U : LevelField ι n L N K) {i : ℕ} (hiK : i ≤ K) :
    (fun b ↦ LargeField.finestAverage L N i (fun l ↦ U ⟨l.site + fun σ ↦ (((L : ℤ) ^ K * Y σ : ℤ) :
        ZMod (towerSize L N K)), l.dir⟩) b) =
      fun b ↦ LargeField.finestAverage L N i U
        ⟨b.site + fun σ ↦ (((L : ℤ) ^ i * Y σ : ℤ) : ZMod (towerSize L N i)), b.dir⟩ :=
  isBlockAverage_torusSpecialUnitaryBlockAverageMap.finestAverage_comp_add
    (i₀ := 0) (NeZero.pos (towerSize L N 0)) Y U (Nat.zero_le i) hiK
end Member

section Deck

variable {ι : Type*}

/-- **The translations of a cover of the tower by whole blocks of the base reduce to `0`**: for
`N ∣ P`, the image in `(ℤ/L^j P)^ι` of `L^j N Y`, `Y ∈ ℤ^ι`, reduces to `0` in `(ℤ/L^j N)^ι`: the
translations of `finestAverage_comp_add_intCast` at `Y = N Y'` are deck translations of the cover
on every level. -/
theorem torusReduce_intCast_pow_mul_mul {L N P : ℕ} (h : N ∣ P) (j : ℕ) (Y : ι → ℤ) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h j)
      (fun σ ↦ (((L : ℤ) ^ j * (N * Y σ) : ℤ) : ZMod (towerSize L P j))) = 0 := by
  funext σ
  simp only [Abelian.torusReduce_apply, map_intCast, Pi.zero_apply]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, towerSize_eq]
  push_cast
  exact ⟨Y σ, by ring⟩

/-- **The deck translations of a cover of the tower are the kernel of the reduction**: for `N ∣ P`,
an element of `(ℤ/L^j P)^ι` that reduces to `0` in `(ℤ/L^j N)^ι` is the image of `L^j N Y` for some
`Y ∈ ℤ^ι` (the converse of `torusReduce_intCast_pow_mul_mul`). -/
theorem exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero {L N P : ℕ} [NeZero L] [NeZero N]
    [NeZero P] (h : N ∣ P) (j : ℕ) {d : ι → ZMod (towerSize L P j)}
    (hd : Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h j) d = 0) :
    ∃ Y : ι → ℤ, d = fun σ ↦ (((L : ℤ) ^ j * (N * Y σ) : ℤ) : ZMod (towerSize L P j)) := by
  have hσ : ∀ σ, ∃ y : ℤ, d σ = (((L : ℤ) ^ j * (N * y) : ℤ) : ZMod (towerSize L P j)) := by
    intro σ
    have h1 : ((ZMod.cast (d σ) : ℤ) : ZMod (towerSize L N j)) = 0 := by
      have h2 := congrFun hd σ
      rw [Abelian.torusReduce_apply, Pi.zero_apply] at h2
      rw [← map_intCast (ZMod.castHom (towerSize_dvd_towerSize (L := L) h j)
        (ZMod (towerSize L N j))), ZMod.intCast_zmod_cast]
      exact h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, towerSize_eq] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, ?_⟩
    rw [← ZMod.intCast_zmod_cast (d σ), hy]
    exact congrArg (fun a : ℤ ↦ (a : ZMod (towerSize L P j))) (by push_cast; ring)
  choose Y hY using hσ
  exact ⟨Y, funext hY⟩

end Deck

namespace LargeField

section DeckLift

variable {ι : Type*} {L N : ℕ} [NeZero L] [NeZero N]

/-- **The iterated block centres commute with the translations by whole blocks**: moving a site `z`
of level `m` by the image of `t ∈ ℤ^ι` moves its iterated block centre on the level `m + k` by the
image of `L^k t` (`torusBlockCenter_add_intCast` at every step). -/
theorem levelCenter_add_intCast (m k : ℕ) (z : ι → ZMod (towerSize L N m)) (t : ι → ℤ) :
    levelCenter L N m k (z + fun σ ↦ (t σ : ZMod (towerSize L N m))) =
      levelCenter L N m k z + fun σ ↦ (((L : ℤ) ^ k * t σ : ℤ) : ZMod (towerSize L N (m + k))) := by
  induction k with
  | zero =>
    exact congrArg (z + ·) (funext fun σ ↦
      congrArg (fun a : ℤ ↦ (a : ZMod (towerSize L N m))) (by ring))
  | succ k ih =>
    have h := torusBlockCenter_add_intCast (L := L) (levelCenter L N m k z)
      (fun σ ↦ (L : ℤ) ^ k * t σ)
    have e : (fun ν ↦ ((L * ((L : ℤ) ^ k * t ν) : ℤ) : ZMod (L * towerSize L N (m + k)))) =
        fun ν ↦ (((L : ℤ) ^ (k + 1) * t ν : ℤ) : ZMod (L * towerSize L N (m + k))) :=
      funext fun ν ↦ congrArg (fun a : ℤ ↦ (a : ZMod (L * towerSize L N (m + k)))) (by ring)
    exact (congrArg (torusBlockCenter L (towerSize L N (m + k))) ih).trans
      (h.trans (congrArg
        (torusBlockCenter L (towerSize L N (m + k)) (levelCenter L N m k z) + ·) e))

/-- **The finest lift commutes with the translations by whole blocks**: for `i ≤ K`, moving a site
`z` of level `i` by the image of `t ∈ ℤ^ι` moves its finest lift by the image of `L^{K-i} t`
(`levelCenter_add_intCast` through the cast of `towerLift`). -/
theorem towerLift_add_intCast {K i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i))
    (t : ι → ℤ) :
    towerLift L N K i (z + fun σ ↦ (t σ : ZMod (towerSize L N i))) =
      towerLift L N K i z + fun σ ↦ (((L : ℤ) ^ (K - i) * t σ : ℤ) : ZMod (towerSize L N K)) := by
  have key : ∀ (k : ℕ) (hk : i + k = K),
      cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) hk)
          (levelCenter L N i k (z + fun σ ↦ (t σ : ZMod (towerSize L N i)))) =
        cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) hk) (levelCenter L N i k z) +
          fun σ ↦ (((L : ℤ) ^ k * t σ : ℤ) : ZMod (towerSize L N K)) := by
    intro k hk
    subst hk
    simp only [cast_eq]
    exact levelCenter_add_intCast i k z t
  unfold towerLift
  simp only [hi, ↓reduceDIte]
  exact key _ (Nat.add_sub_cancel' hi)

end DeckLift

end LargeField

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.apply_comp_add_intCast_of_pattern' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.apply_comp_add_intCast_of_pattern

/-- info:
'LatticeGauge.LargeField.finestAverage_comp_add_of_step' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestAverage_comp_add_of_step

/-- info:
'LatticeGauge.IsBlockAverage.apply_comp_add_intCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.apply_comp_add_intCast

/-- info:
'LatticeGauge.IsBlockAverage.finestAverage_comp_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.finestAverage_comp_add

/-- info:
'LatticeGauge.LargeField.finestAverage_comp_add_intCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestAverage_comp_add_intCast

/-- info:
'LatticeGauge.torusReduce_intCast_pow_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusReduce_intCast_pow_mul_mul

/-- info:
'LatticeGauge.exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eq_intCast_pow_mul_mul_of_torusReduce_eq_zero

/-- info:
'LatticeGauge.LargeField.levelCenter_add_intCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.levelCenter_add_intCast

/-- info:
'LatticeGauge.LargeField.towerLift_add_intCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.towerLift_add_intCast
