/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryExploration
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.AddCircleLattice

/-!
# The collar, the rim and the hit cubes of an exploration

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-decomposition, L33632–33638 and L33720–33757,
at generic dimension. At step `t = k + 1` lengths are measured at level `k`; the bonds are the
positive level-`k` links of the torus `(ℤ/m)^ι`, the coarse cubes those of `𝒫_t`, read through
the cell map `cell : (ℤ/m)^ι → C` of the level-`k` sites.

* `linkEnds b`: the endpoints `e(b)` of a bond; `linkSegment b` its segment
  `{b₋ + s e_μ : 0 ≤ s ≤ 1}` in the real torus `(ℝ/mℤ)^ι` (`linkPoint`), and `linkDist b b'` the
  distance `dist_∞(b, b′)` of two bonds, the least sup distance of points of their segments
  ("Distances between bonds are distances between their segments", L33746–33747).
  `linkDist_eq`: **it is the least sup distance of their endpoints** (`setTorusSupDist`): each
  coordinate of the difference of two segment points depends on one segment parameter, or (for
  parallel bonds) on their difference, and along a unit step from a lattice point the circle norm
  is least at an end (`AddCircle.min_le_norm_coe_add`; `exists_endpoints_dist_le`).
* `incidentLinks S` (`X^{(k)}`, the level-`k` bonds with an endpoint in `S`) and
  `starLinks L N K k S` (`X^{(k)*}`, L33635–33636): the incident bonds which are not level pivots;
  the literal "pivot bonds of incident level-`t` bonds removed" is the same set on unions of
  level-`t` blocks (`starLinks_preimage_levelBlock`, `levelBlock` the block map `⌊x/L⌋`), and the
  carrier's `nonpivotIncidentLinks Z` is `starLinks` of the sites of `Z`
  (`coe_nonpivotIncidentLinks`).
* `innerLinks X cell 𝒴` (`𝔹(𝒴)`, L33743–33744): the bonds of `X` with both endpoints in `𝒴`;
  `collarLinks X cell ϖ 𝒴` (`Col(𝒴)`, L33744–33748): the bonds of `X` with no endpoint in `𝒴`
  within `ϖ` of a bond of `𝔹(𝒴)` (an empty minimum is `+∞`, so crossing bonds are excluded).
* `rimCells 𝖪 Z` (`rim(Z)`, L33755–33756): the cubes of `𝖪` in `Z` touching `Zᶜ`;
  `hitCells 𝖪 cell I` (`𝖪(I)`, L33756–33757): the cubes of `𝖪` containing an endpoint of a bond
  of `I`.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The endpoints** `e(b) = {b₋, b₊}` of a positive bond. -/
def linkEnds (b : LatticeLink (ι → ZMod m) ι) : Finset (ι → ZMod m) :=
  {b.site, b.site + Pi.single b.dir 1}

theorem site_mem_linkEnds (b : LatticeLink (ι → ZMod m) ι) : b.site ∈ linkEnds b :=
  Finset.mem_insert_self _ _

/-- **The point `b₋ + s e_μ`** of the segment of a bond `b = ⟨b₋, μ⟩` in the real torus
`(ℝ/mℤ)^ι`. -/
noncomputable def linkPoint (b : LatticeLink (ι → ZMod m) ι) (s : ℝ) : ι → AddCircle (m : ℝ) :=
  fun ν ↦ ((((b.site ν).val : ℝ) + s * (Pi.single b.dir (1 : ℝ) : ι → ℝ) ν : ℝ) :
    AddCircle (m : ℝ))

/-- **The segment of a bond** `{b₋ + s e_μ : 0 ≤ s ≤ 1}` in the real torus `(ℝ/mℤ)^ι`. -/
noncomputable def linkSegment (b : LatticeLink (ι → ZMod m) ι) : Set (ι → AddCircle (m : ℝ)) :=
  linkPoint b '' Icc 0 1

/-- **The distance of two bonds** `dist_∞(b, b′)` (YM3_main.tex L33746–33747: "Distances between
bonds are distances between their segments"): the least sup distance of points of their segments
in the real torus. It is the least sup distance of their endpoints (`linkDist_eq`). -/
noncomputable def linkDist (b b' : LatticeLink (ι → ZMod m) ι) : ℝ :=
  sInf (image2 dist (linkSegment b) (linkSegment b'))

omit [Fintype ι] in
theorem linkPoint_zero (b : LatticeLink (ι → ZMod m) ι) :
    linkPoint b 0 = ZMod.torusPoint b.site := by
  funext ν
  simp [linkPoint, ZMod.torusPoint]

omit [Fintype ι] in
theorem linkPoint_one [NeZero m] (b : LatticeLink (ι → ZMod m) ι) :
    linkPoint b 1 = ZMod.torusPoint (b.site + Pi.single b.dir 1) := by
  funext ν
  simp only [linkPoint, ZMod.torusPoint, one_mul]
  have key : ((((b.site ν).val : ℤ) + (Pi.single b.dir (1 : ℤ) : ι → ℤ) ν : ℤ) : ZMod m) =
      ((((b.site + Pi.single b.dir (1 : ZMod m) : ι → ZMod m) ν).val : ℤ) : ZMod m) := by
    by_cases h : ν = b.dir
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have := AddCircle.coe_intCast_eq_of_cast_eq key
  push_cast at this
  convert this using 3
  by_cases h : ν = b.dir
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype ι] in
/-- The difference of two segment points in one coordinate. -/
theorem linkPoint_sub_apply (b b' : LatticeLink (ι → ZMod m) ι) (s s' : ℝ) (ν : ι) :
    linkPoint b s ν - linkPoint b' s' ν =
      ((((((b.site ν).val : ℤ) - (b'.site ν).val : ℤ) : ℝ) +
        s * (Pi.single b.dir (1 : ℝ) : ι → ℝ) ν - s' * (Pi.single b'.dir (1 : ℝ) : ι → ℝ) ν :
          ℝ) : AddCircle (m : ℝ)) := by
  simp only [linkPoint, ← AddCircle.coe_sub]
  congr 1
  push_cast
  ring

/-- **Segment distances are attained at endpoints**: for points of the segments of two bonds
there are endpoints at no larger sup distance. Each coordinate of the difference depends on one
segment parameter, or (parallel bonds) on their difference, and along a unit step from a lattice
point the circle norm is least at an end (`AddCircle.min_le_norm_coe_add`). -/
theorem exists_endpoints_dist_le [NeZero m] (b b' : LatticeLink (ι → ZMod m) ι) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ∃ e ∈ ({0, 1} : Set ℝ), ∃ e' ∈ ({0, 1} : Set ℝ),
      dist (linkPoint b e) (linkPoint b' e') ≤ dist (linkPoint b s) (linkPoint b' s') := by
  have hm : 0 < m := NeZero.pos m
  set Nm : ℝ → ℝ := fun x ↦ ‖(x : AddCircle (m : ℝ))‖ with hNm
  have hneg (x : ℝ) : Nm (-x) = Nm x := by simp only [hNm, AddCircle.coe_neg, norm_neg]
  set c : ι → ℤ := fun ν ↦ ((b.site ν).val : ℤ) - (b'.site ν).val with hc
  have hdist (t t' : ℝ) (ν : ι) : dist (linkPoint b t ν) (linkPoint b' t' ν) =
      Nm ((c ν : ℝ) + t * (Pi.single b.dir (1 : ℝ) : ι → ℝ) ν -
        t' * (Pi.single b'.dir (1 : ℝ) : ι → ℝ) ν) := by
    rw [dist_eq_norm, linkPoint_sub_apply]
  suffices H : ∃ e ∈ ({0, 1} : Set ℝ), ∃ e' ∈ ({0, 1} : Set ℝ), ∀ ν,
      Nm ((c ν : ℝ) + e * (Pi.single b.dir (1 : ℝ) : ι → ℝ) ν -
        e' * (Pi.single b'.dir (1 : ℝ) : ι → ℝ) ν) ≤
      Nm ((c ν : ℝ) + s * (Pi.single b.dir (1 : ℝ) : ι → ℝ) ν -
        s' * (Pi.single b'.dir (1 : ℝ) : ι → ℝ) ν) by
    obtain ⟨e, he, e', he', h⟩ := H
    refine ⟨e, he, e', he', (dist_pi_le_iff dist_nonneg).2 fun ν ↦ ?_⟩
    rw [hdist]
    exact (h ν).trans ((hdist s s' ν).symm.le.trans (dist_le_pi_dist _ _ ν))
  have key (k : ℤ) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
      min (Nm k) (Nm ((k : ℝ) + 1)) ≤ Nm ((k : ℝ) + u) :=
    AddCircle.min_le_norm_coe_add hm k hu₀ hu₁
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨hs₀', hs₁'⟩ := hs'
  by_cases hd : b.dir = b'.dir
  · set d := b.dir
    rw [← hd]
    have hother (e e' : ℝ) {ν : ι} (hν : ν ≠ d) :
        (c ν : ℝ) + e * (Pi.single d (1 : ℝ) : ι → ℝ) ν -
          e' * (Pi.single d (1 : ℝ) : ι → ℝ) ν = c ν := by
      simp [Pi.single_eq_of_ne hν]
    have hdd (e e' : ℝ) : (c d : ℝ) + e * (Pi.single d (1 : ℝ) : ι → ℝ) d -
        e' * (Pi.single d (1 : ℝ) : ι → ℝ) d = c d + (e - e') := by
      simp only [Pi.single_eq_same]; ring
    rcases le_total s' s with hss | hss
    · have hk := key (c d) (u := s - s') (by linarith) (by linarith)
      by_cases hmin : Nm (c d) ≤ Nm ((c d : ℝ) + 1)
      · refine ⟨0, by simp, 0, by simp, fun ν ↦ ?_⟩
        by_cases hν : ν = d
        · subst hν; rw [hdd, hdd]; rw [min_eq_left hmin] at hk; simpa using hk
        · rw [hother _ _ hν, hother _ _ hν]
      · refine ⟨1, by simp, 0, by simp, fun ν ↦ ?_⟩
        by_cases hν : ν = d
        · subst hν; rw [hdd, hdd]; rw [min_eq_right (le_of_not_ge hmin)] at hk; simpa using hk
        · rw [hother _ _ hν, hother _ _ hν]
    · have hk := key (c d - 1) (u := s - s' + 1) (by linarith) (by linarith)
      push_cast at hk
      have e1 : (c d : ℝ) - 1 + 1 = c d := by ring
      have e2 : (c d : ℝ) - 1 + (s - s' + 1) = c d + (s - s') := by ring
      rw [e1, e2] at hk
      by_cases hmin : Nm ((c d : ℝ) - 1) ≤ Nm (c d)
      · refine ⟨0, by simp, 1, by simp, fun ν ↦ ?_⟩
        by_cases hν : ν = d
        · subst hν; rw [hdd, hdd]; rw [min_eq_left hmin] at hk
          convert hk using 2; ring
        · rw [hother _ _ hν, hother _ _ hν]
      · refine ⟨0, by simp, 0, by simp, fun ν ↦ ?_⟩
        by_cases hν : ν = d
        · subst hν; rw [hdd, hdd]; rw [min_eq_right (le_of_not_ge hmin)] at hk; simpa using hk
        · rw [hother _ _ hν, hother _ _ hν]
  · set d := b.dir
    set d' := b'.dir
    have hk := key (c d) (u := s) hs₀ hs₁
    have hk' := key (-c d') (u := s') hs₀' hs₁'
    push_cast at hk'
    have e3 : -(c d' : ℝ) + s' = -((c d' : ℝ) - s') := by ring
    have e4 : -(c d' : ℝ) + 1 = -((c d' : ℝ) - 1) := by ring
    rw [e3, e4, hneg, hneg, hneg] at hk'
    obtain ⟨e, he, hke⟩ : ∃ e ∈ ({0, 1} : Set ℝ), Nm ((c d : ℝ) + e) ≤ Nm ((c d : ℝ) + s) := by
      by_cases hmin : Nm (c d) ≤ Nm ((c d : ℝ) + 1)
      · exact ⟨0, by simp, by rw [min_eq_left hmin] at hk; simpa using hk⟩
      · exact ⟨1, by simp, by rw [min_eq_right (le_of_not_ge hmin)] at hk; exact hk⟩
    obtain ⟨e', he', hke'⟩ : ∃ e' ∈ ({0, 1} : Set ℝ),
        Nm ((c d' : ℝ) - e') ≤ Nm ((c d' : ℝ) - s') := by
      by_cases hmin : Nm (c d') ≤ Nm ((c d' : ℝ) - 1)
      · exact ⟨0, by simp, by rw [min_eq_left hmin] at hk'; simpa using hk'⟩
      · exact ⟨1, by simp, by rw [min_eq_right (le_of_not_ge hmin)] at hk'; exact hk'⟩
    refine ⟨e, he, e', he', fun ν ↦ ?_⟩
    by_cases hν : ν = d
    · subst hν
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hd, mul_one, mul_zero, sub_zero]
      exact hke
    · by_cases hν' : ν = d'
      · subst hν'
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hν, mul_one, mul_zero, add_zero]
        exact hke'
      · simp [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν']

/-- **The distance of two bonds is the least sup distance of their endpoints** (YM3_main.tex
L33746–33747): `dist_∞(b, b′) = min_{x ∈ e(b), y ∈ e(b′)} |x - y|_∞` (`setTorusSupDist`). -/
theorem linkDist_eq [NeZero m] (b b' : LatticeLink (ι → ZMod m) ι) :
    linkDist b b' = ZMod.setTorusSupDist (linkEnds b) (linkEnds b') := by
  have hends (e : ℝ) (he : e ∈ ({0, 1} : Set ℝ)) (c : LatticeLink (ι → ZMod m) ι) :
      ∃ x ∈ linkEnds c, linkPoint c e = ZMod.torusPoint x := by
    rcases he with rfl | rfl
    · exact ⟨c.site, by simp [linkEnds], linkPoint_zero c⟩
    · exact ⟨_, by simp [linkEnds], linkPoint_one c⟩
  have hne : (image2 dist (linkSegment b) (linkSegment b')).Nonempty :=
    ⟨_, mem_image2_of_mem (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩
  have hbdd : BddBelow (image2 dist (linkSegment b) (linkSegment b')) :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, y, hy, hxy⟩ := ZMod.exists_eq_setTorusSupDist (A := linkEnds b)
      (B := linkEnds b') (by simp [linkEnds]) (by simp [linkEnds])
    rw [hxy, ← ZMod.dist_torusPoint]
    refine csInf_le hbdd ⟨ZMod.torusPoint x, ?_, ZMod.torusPoint y, ?_, rfl⟩
    · simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, left_mem_Icc.2 zero_le_one, linkPoint_zero b⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, linkPoint_one b⟩
    · simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨0, left_mem_Icc.2 zero_le_one, linkPoint_zero b'⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, linkPoint_one b'⟩
  · refine le_csInf hne ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨s', hs', rfl⟩, rfl⟩
    obtain ⟨e, he, e', he', hle⟩ := exists_endpoints_dist_le b b' hs hs'
    obtain ⟨x, hx, hex⟩ := hends e he b
    obtain ⟨y, hy, hey⟩ := hends e' he' b'
    rw [hex, hey, ZMod.dist_torusPoint] at hle
    exact le_trans (by exact_mod_cast ZMod.setTorusSupDist_le hx hy) hle

/-- **The bonds incident to a set of sites** `X^{(k)}`: the bonds with an endpoint in `S`. -/
def incidentLinks (S : Set (ι → ZMod m)) : Set (LatticeLink (ι → ZMod m) ι) :=
  {b | ∃ x ∈ linkEnds b, x ∈ S}

variable (L N K k : ℕ) in
/-- **The block of a level-`k` site** at level `t = k + 1`: `x ↦ ⌊x/L⌋` (`cubeIndex L`), the
level-`t` site whose block (side `L`, the carrier's corner blocks of `levelAverage`) contains it.
On the fine torus of the step it is `torusBlockIndex` (`levelBlock_castSite`, `k < K`). -/
def levelBlock (x : ι → ZMod (towerSize L N (K - k))) : ι → ZMod (towerSize L N (K - (k + 1))) :=
  cubeIndex L _ x

omit [Fintype ι] [DecidableEq ι] in
theorem levelBlock_castSite {L N K k : ℕ} [NeZero L] [NeZero N] (hk : k < K)
    (x : ι → ZMod (L * towerSize L N (K - (k + 1)))) :
    levelBlock L N K k (castSite ι _ _ x) = torusBlockIndex L _ x := by
  funext μ
  simp only [levelBlock, cubeIndex, torusBlockIndex]
  rw [val_castSite_step hk]

variable (L N K k : ℕ) in
/-- **The starred bonds** `X^{(k)*}` (YM3_main.tex L33635–33636) of a set `S` of level-`k` sites:
the level-`k` bonds with an endpoint in `S` which are not level pivots (`levelPivotLink`, the
pivots `b₀(c)` of the level-`t` bonds `c`, `t = k + 1`). The source removes "the pivot bonds of
incident level-`t` bonds"; for every `X` it is applied to (a coarse region, `□′^{∼2}`, `c`, `𝔖`:
unions of level-`t` blocks) this is the same set (`starLinks_preimage_levelBlock`). The carrier's
nonpivot incident bonds `nonpivotIncidentLinks Z` of a set of cubes are `starLinks` of its sites
(`coe_nonpivotIncidentLinks`). -/
def starLinks (S : Set (ι → ZMod (towerSize L N (K - k)))) :
    Set (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :=
  incidentLinks S \ Set.range (levelPivotLink L N K k)

section Pivot

variable {L N K k : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The level pivot starts in the block of `c₋`** (odd `L`, `k < K`). -/
theorem levelBlock_levelPivotLink_site (hL : Odd L) (hk : k < K)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    levelBlock L N K k (levelPivotLink L N K k c).site = c.site := by
  rw [show (levelPivotLink L N K k c).site = castSite ι _ _ (pivotLink L _ c).site from rfl,
    levelBlock_castSite hk]
  exact (torusBlockIndex_pivotLink_site hL c).1

omit [Fintype ι] in
/-- **The level pivot ends in the block of `c₊ = c₋ + e_μ`** (odd `L`, `k < K`). -/
theorem levelBlock_levelPivotLink_end (hL : Odd L) (hk : k < K)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    levelBlock L N K k ((levelPivotLink L N K k c).site + Pi.single c.dir 1) =
      c.site + Pi.single c.dir 1 := by
  rw [show (levelPivotLink L N K k c).site = castSite ι _ _ (pivotLink L _ c).site from rfl,
    show c.dir = (pivotLink L _ c).dir from rfl, ← castSite_add_single hk,
    levelBlock_castSite hk]
  exact (torusBlockIndex_pivotLink_end hL c).1

/-- **On unions of level-`t` blocks the starred bonds are the source's** (YM3_main.tex
L33635–33636): for the level-`k` sites `S` of the blocks of a set `S′` of level-`t` sites,
`X^{(k)*}` — the incident bonds with "the pivot bonds of incident level-`t` bonds removed" — is
`starLinks S`: a level pivot `b₀(c)` with an endpoint in `S` has that endpoint in the block of
`c₋` or of `c₊`, so `c` is incident to `S′` (odd `L`, `k < K`). -/
theorem starLinks_preimage_levelBlock (hL : Odd L) (hk : k < K)
    (S' : Set (ι → ZMod (towerSize L N (K - (k + 1))))) :
    starLinks L N K k (levelBlock L N K k ⁻¹' S') =
      incidentLinks (levelBlock L N K k ⁻¹' S') \
        levelPivotLink L N K k '' incidentLinks S' := by
  ext b
  simp only [starLinks, Set.mem_sdiff, Set.mem_range, Set.mem_image, not_exists, not_and]
  refine and_congr_right fun hb ↦ ⟨fun h c _ hc ↦ h c hc, fun h c hc ↦ h c ?_ hc⟩
  subst hc
  obtain ⟨x, hx, hxS⟩ := hb
  simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨c.site, by simp [linkEnds], by
      rw [← levelBlock_levelPivotLink_site hL hk c]; exact hxS⟩
  · exact ⟨c.site + Pi.single c.dir 1, by simp [linkEnds], by
      rw [← levelBlock_levelPivotLink_end hL hk c]; exact hxS⟩

/-- **The carrier's nonpivot incident bonds are the starred bonds of the sites of the cubes**:
`𝔛⟨Z⟩ = (sites of Z)^{(k)*}` (`nonpivotIncidentLinks`, L35513–35516). -/
theorem coe_nonpivotIncidentLinks {M : ℕ} (Z : Region ι L N K M k) :
    (↑(nonpivotIncidentLinks L N K M k Z) : Set _) =
      starLinks L N K k (domainPoints L N K M k Z) := by
  classical
  ext b
  simp [nonpivotIncidentLinks, starLinks, incidentLinks, linkEnds, levelPivotLinks]

end Pivot

variable {C : Type*}

/-- **The inner bonds** `𝔹(𝒴)` of a set `X` of bonds in a coarse region `𝒴` (YM3_main.tex
L33743–33744): the bonds of `X` with both endpoints in `𝒴`. -/
def innerLinks (X : Set (LatticeLink (ι → ZMod m) ι)) (cell : (ι → ZMod m) → C) (Y : Set C) :
    Set (LatticeLink (ι → ZMod m) ι) :=
  {b ∈ X | ∀ x ∈ linkEnds b, cell x ∈ Y}

/-- **The collar** `Col(𝒴)` (YM3_main.tex L33744–33748): the bonds of `X` with no endpoint in `𝒴`
within distance `ϖ` of a bond of `𝔹(𝒴)`; an empty minimum is `+∞`, so a crossing bond is never
in the collar. -/
def collarLinks (X : Set (LatticeLink (ι → ZMod m) ι)) (cell : (ι → ZMod m) → C) (ϖ : ℕ)
    (Y : Set C) : Set (LatticeLink (ι → ZMod m) ι) :=
  {b ∈ X | (∀ x ∈ linkEnds b, cell x ∉ Y) ∧ ∃ b' ∈ innerLinks X cell Y, linkDist b b' ≤ ϖ}

/-- **The collar consists of exterior bonds** (L33749–33750: crossing bonds are excluded). -/
theorem disjoint_collarLinks_incidentLinks (X : Set (LatticeLink (ι → ZMod m) ι))
    (cell : (ι → ZMod m) → C) (ϖ : ℕ) (Y : Set C) :
    Disjoint (collarLinks X cell ϖ Y) (incidentLinks (cell ⁻¹' Y)) :=
  disjoint_left.2 fun _ hb ⟨x, hx, hxY⟩ ↦ hb.2.1 x hx hxY

/-- **The collar of the empty region is empty** (no inner bond, empty minimum). -/
theorem collarLinks_empty (X : Set (LatticeLink (ι → ZMod m) ι)) (cell : (ι → ZMod m) → C)
    (ϖ : ℕ) : collarLinks X cell ϖ ∅ = ∅ := by
  ext b
  simp only [collarLinks, innerLinks, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  rintro - - ⟨b', ⟨-, hb'⟩, -⟩
  exact hb' _ (site_mem_linkEnds b')

variable {Nc : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **The rim** `rim(Z)` (YM3_main.tex L33755–33756): the cubes of `𝖪` in `Z` which touch `Zᶜ`. -/
def rimCells (Kc Z : Set (ι → ZMod Nc)) : Set (ι → ZMod Nc) :=
  {c ∈ Kc ∩ Z | ∃ c' ∉ Z, CellsTouch c c'}

omit [Fintype ι] [DecidableEq ι] in
theorem rimCells_subset (Kc Z : Set (ι → ZMod Nc)) : rimCells Kc Z ⊆ Kc ∩ Z :=
  fun _ hc ↦ hc.1

/-- **The cubes hit by a set of bonds** `𝖪(I)` (YM3_main.tex L33756–33757): the cubes of `𝖪`
containing an endpoint of a bond of `I`. -/
def hitCells (Kc : Set (ι → ZMod Nc)) (cell : (ι → ZMod m) → (ι → ZMod Nc))
    (I : Set (LatticeLink (ι → ZMod m) ι)) : Set (ι → ZMod Nc) :=
  {c | ∃ b ∈ I, c ∈ Kc ∧ ∃ x ∈ linkEnds b, cell x = c}

theorem hitCells_eq (Kc : Set (ι → ZMod Nc)) (cell : (ι → ZMod m) → (ι → ZMod Nc))
    (I : Set (LatticeLink (ι → ZMod m) ι)) :
    hitCells Kc cell I = {c | ∃ b ∈ I, c ∈ Kc ∧ ∃ x ∈ linkEnds b, cell x = c} :=
  rfl

theorem hitCells_subset (Kc : Set (ι → ZMod Nc)) (cell : (ι → ZMod m) → (ι → ZMod Nc))
    (I : Set (LatticeLink (ι → ZMod m) ι)) : hitCells Kc cell I ⊆ Kc :=
  fun _ ⟨_, _, hc, _⟩ ↦ hc

end LatticeGauge.LargeField
