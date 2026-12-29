/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale

/-!
# The bonds of the levels that are retained rows

T. Bałaban, CMP 99 (1985) 389, (3.16) (extract balaban1985-2 A l.139: the bonds `b ∈ Λ_j`,
`j = 0, …, k`, of the averaging energy) and CMP 102 (1985) 277, Introduction (extract
balaban1985-3 Introduction l.15: `Λ_j = Ω_j^{(j)} ∖ Ω_{j+1}^{(j)}`), §C (extract C l.7–11: the
restrictions `L^j η Q_j A = B` on `Λ_j`). The carrier has two indexings of the same bonds: the
bonds of the levels of the multiscale geometry (`Multiscale.LevelBond univ L K Ω`, the triples
`(j′, y, μ)` with `Multiscale.IsLevelBond`) and the retained rows of a domain sequence
(`retainedBonds`, the bonds of the torus of level `i` with an end point in `Λ_{K-i}` and none
inside `Ω_{K-i+1}`), joined by `retainedLevelBond` (the row read at its corner), which is
injective (`retainedLevelBond_injective`). Here its image is computed: a bond of the levels is
the bond of a retained row iff it meets `Ω₀`. The only bonds of the levels that are not retained
rows are the fine links (`j′ = 0`) with both end points outside `Ω₀`: the layer of a site outside
`Ω₀` is `0` as for the sites of `Ω₀ ∖ Ω₁`. For `Ω₀` the torus (the torus-rooted tower) the map is
a bijection.

* `isLevelBond_zero_of_notMem` — a fine link outside `Ω₀` is a bond of the levels.
* `exists_retainedLevelBond_eq_iff` — the image, for every domain sequence.
* `retainedLevelBond_surjective`, `retainedLevelBond_bijective` — at `Ω 0 = univ`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **A fine link with both end points outside `Ω₀` is a bond of the levels** (CMP 99 (3.16),
extract balaban1985-2 A l.139): for a domain sequence, the layer of a site outside `Ω₀` is `0`
(`Ω_j ⊆ Ω₀`), so a fine link `(y, μ)` with `y ∉ Ω₀` and `y + e_μ ∉ Ω₀` satisfies every clause of
`Multiscale.IsLevelBond univ L K Ω 0`: the bonds of the levels contain links that do not meet
`Ω₀`, and by `exists_retainedLevelBond_eq_iff` these are exactly the bonds of the levels that are
not retained rows. -/
theorem isLevelBond_zero_of_notMem {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {y : ι → ZMod (towerSize L N K)} (μ : ι) (hy : y ∉ Ω 0)
    (hy' : y + Pi.single μ 1 ∉ Ω 0) :
    Multiscale.IsLevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω 0 y μ := by
  have hbc (x : ι → ZMod (towerSize L N K)) : Multiscale.blockCorner L 0 x = x := by
    funext ν
    refine ZMod.val_injective _ ?_
    rw [Multiscale.val_blockCorner, pow_zero, Nat.div_one, mul_one]
  have hlay (x : ι → ZMod (towerSize L N K)) (hx : x ∉ Ω 0) : Multiscale.layer K Ω x = 0 :=
    Nat.findGreatest_eq_zero_iff.2 fun j _ hj hxj ↦ hx (hΩ.antitone_le (Nat.zero_le j) hj hxj)
  have hy'' : y + (L ^ 0) • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) ∉ Ω 0 := by
    rwa [pow_zero, one_smul]
  refine ⟨hbc y, fun x hx ↦ ?_, fun x hx ↦ ?_, Or.inl (hlay y hy), Or.inl (mem_univ _)⟩
  · rw [hbc x] at hx
    rw [hx]
    exact (hlay y hy).le
  · rw [hbc x] at hx
    rw [hx]
    exact (hlay _ hy'').le

/-- **The bonds of the levels that are retained rows are those that meet `Ω₀`** (CMP 99 (3.16),
extract balaban1985-2 A l.139, `b ∈ Λ_j`; CMP 102b extract Introduction l.15, C l.7–11): for a
domain sequence, a bond `c = (j′, y, μ)` of the levels of the multiscale geometry is the bond
`retainedLevelBond hΩ j b` of a retained row `(j, b)` iff `y ∈ Ω₀` or `y + L^{j′} e_μ ∈ Ω₀`.
For `j′ ≥ 1` the end point of layer `j′` lies in `Ω_{j′} ⊆ Ω₀`, so every such bond is a retained
row; for `j′ = 0` (the fine links) the links with both end points outside `Ω₀` are bonds of the
levels (`isLevelBond_zero_of_notMem`: their layers are `0`) and are not retained rows. The row is
`j = K − j′`,
`b = (y / L^{j′}, μ)`: no end point of `b` is inside `Ω_{j′+1}` by the layer clauses of
`Multiscale.IsLevelBond`, and the end point of layer `j′` is in `Λ_{K-j}` when it is in `Ω₀`. -/
theorem exists_retainedLevelBond_eq_iff {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (c : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
    (∃ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j), retainedLevelBond hΩ j b = c) ↔
      c.1.1.2 ∈ Ω 0 ∨ c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → _) ∈ Ω 0 := by
  constructor
  · rintro ⟨j, b, rfl⟩
    have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
    obtain ⟨hend, -, -⟩ := mem_retainedBonds.1 b.2
    have htgt : towerCorner L N K j (b.1.target (Pi.single · 1)) =
        towerCorner L N K j b.1.site + (L ^ (K - j)) • Pi.single b.1.dir 1 := by
      have h := towerCorner_add_nsmul_single hj b.1.site b.1.dir 1
      rw [one_smul, one_mul] at h
      exact h
    change towerCorner L N K j b.1.site ∈ Ω 0 ∨
      towerCorner L N K j b.1.site + (L ^ (K - (j : ℕ))) • Pi.single b.1.dir 1 ∈ Ω 0
    rcases hend with h | h
    · left
      rw [← towerIndex_towerCorner hj b.1.site] at h
      exact ((mem_levelSites_towerIndex_iff hΩ hj _).1 h).1
    · right
      rw [← towerIndex_towerCorner hj (b.1.target (Pi.single · 1)), htgt] at h
      exact ((mem_levelSites_towerIndex_iff hΩ hj _).1 h).1
  · obtain ⟨⟨⟨j', y⟩, μ⟩, hc⟩ := c
    intro hmeet
    change y ∈ Ω 0 ∨ y + (L ^ (j' : ℕ)) • (Pi.single μ 1 : ι → _) ∈ Ω 0 at hmeet
    have hc' := hc
    obtain ⟨hcorner, hin₁, hin₂, hlay, -⟩ := hc'
    have hj' : (j' : ℕ) ≤ K := Nat.le_of_lt_succ j'.2
    obtain ⟨i, hi_val⟩ : ∃ i : Fin (K + 1), (i : ℕ) = K - j' := ⟨⟨K - j', by omega⟩, rfl⟩
    have hi : (i : ℕ) ≤ K := by omega
    have hKi : K - (i : ℕ) = j' := by omega
    have hcorner' : Multiscale.blockCorner L (K - i) y = y := by
      rw [hKi]
      exact hcorner
    have hys : towerCorner L N K i (towerIndex L N K i y) = y :=
      towerCorner_towerIndex_of_blockCorner hi hcorner'
    have hys' : towerCorner L N K i (towerIndex L N K i y + Pi.single μ 1) =
        y + (L ^ (j' : ℕ)) • Pi.single μ 1 := by
      have h := towerCorner_add_nsmul_single hi (towerIndex L N K i y) μ 1
      rw [one_smul, one_mul, hys, hKi] at h
      exact h
    -- no end point of the row is inside `Ω_{j′+1}`
    have hinner (t : ι → ZMod (towerSize L N i)) (z : ι → ZMod (towerSize L N K))
        (hz : towerCorner L N K i t = z)
        (hlz : ∀ x, Multiscale.blockCorner L j' x = z → Multiscale.layer K Ω x ≤ j') :
        t ∉ levelInnerSites L N K Ω i := by
      intro h
      obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 h
      have hxl := (Finset.mem_filter.1 hx).2
      have hbc := blockCorner_eq_towerCorner_towerIndex hi x
      rw [hKi, hxt, hz] at hbc
      have := hlz x hbc
      omega
    -- the layers of the two end points
    have hly : Multiscale.layer K Ω y ≤ j' := hin₁ y hcorner
    have hly' : Multiscale.layer K Ω (y + (L ^ (j' : ℕ)) • Pi.single μ 1) ≤ j' := by
      have hbt := blockCorner_towerCorner hi (towerIndex L N K i y + Pi.single μ 1)
      rw [hKi, hys'] at hbt
      exact hin₂ _ hbt
    -- an end point of layer `j′` is in `Ω₀`, unless `j′ = 0`
    have hmem (z : ι → ZMod (towerSize L N K)) (hz : Multiscale.layer K Ω z = j') :
        z ∈ Ω 0 ∨ (j' : ℕ) = 0 := by
      by_cases hj0 : (j' : ℕ) = 0
      · exact Or.inr hj0
      left
      have hx : z ∈ Ω (Multiscale.layer K Ω z) :=
        Nat.findGreatest_of_ne_zero (m := Multiscale.layer K Ω z) rfl (by omega)
      rw [hz] at hx
      exact hΩ.antitone_le (Nat.zero_le _) hj' hx
    -- an end point in `Ω₀` of layer `j′` is in `Λ_{K-i}`
    have hendp (t : ι → ZMod (towerSize L N i)) (h0 : towerCorner L N K i t ∈ Ω 0)
        (hl : Multiscale.layer K Ω (towerCorner L N K i t) = j') :
        t ∈ levelSites L N K Ω i := by
      have h := (mem_levelSites_towerIndex_iff hΩ hi (towerCorner L N K i t)).2 ⟨h0, by omega⟩
      rwa [towerIndex_towerCorner hi] at h
    have hA (h0 : y ∈ Ω 0) (hl : Multiscale.layer K Ω y = j') :
        towerIndex L N K i y ∈ levelSites L N K Ω i :=
      hendp _ (by rw [hys]; exact h0) (by rw [hys]; exact hl)
    have hB (h0 : y + (L ^ (j' : ℕ)) • Pi.single μ 1 ∈ Ω 0)
        (hl : Multiscale.layer K Ω (y + (L ^ (j' : ℕ)) • Pi.single μ 1) = j') :
        towerIndex L N K i y + Pi.single μ 1 ∈ levelSites L N K Ω i :=
      hendp _ (by rw [hys']; exact h0) (by rw [hys']; exact hl)
    have hend : towerIndex L N K i y ∈ levelSites L N K Ω i ∨
        towerIndex L N K i y + Pi.single μ 1 ∈ levelSites L N K Ω i := by
      rcases hlay with h | h
      · rcases hmem _ h with h0 | hj0
        · exact Or.inl (hA h0 h)
        · rcases hmeet with h0 | h0
          · exact Or.inl (hA h0 h)
          · exact Or.inr (hB h0 (by omega))
      · rcases hmem _ h with h0 | hj0
        · exact Or.inr (hB h0 h)
        · rcases hmeet with h0 | h0
          · exact Or.inl (hA h0 (by omega))
          · exact Or.inr (hB h0 h)
    have hb : (⟨towerIndex L N K i y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈
        retainedBonds L N K Ω i :=
      mem_retainedBonds.2 ⟨hend, hinner _ _ hys hin₁, hinner _ _ hys' hin₂⟩
    exact ⟨i, ⟨_, hb⟩, Subtype.ext (Prod.ext (Prod.ext (Fin.ext hKi) hys) rfl)⟩

/-- **At the torus-rooted tower every bond of the levels is the bond of a retained row** (CMP 99
(3.16), extract balaban1985-2 A l.139; CMP 102b extract C l.7–11 on `Λ_j`): for a domain sequence
with `Ω 0 = univ`, `retainedLevelBond` is onto the bonds of the levels
(`exists_retainedLevelBond_eq_iff`). -/
theorem retainedLevelBond_surjective {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hΩ0 : Ω 0 = univ) :
    Function.Surjective fun s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
      retainedLevelBond hΩ s.1 s.2 := by
  intro c
  obtain ⟨j, b, h⟩ := (exists_retainedLevelBond_eq_iff hΩ c).2 (Or.inl (by
    rw [hΩ0]
    exact mem_univ _))
  exact ⟨⟨j, b⟩, h⟩

/-- **At the torus-rooted tower the retained rows are the bonds of the levels**: for a domain
sequence with `Ω 0 = univ`, `retainedLevelBond` is a bijection from the retained rows onto
`Multiscale.LevelBond univ L K Ω` (`retainedLevelBond_injective`,
`retainedLevelBond_surjective`). -/
theorem retainedLevelBond_bijective {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hΩ0 : Ω 0 = univ) :
    Function.Bijective fun s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦
      retainedLevelBond hΩ s.1 s.2 :=
  ⟨retainedLevelBond_injective hΩ, retainedLevelBond_surjective hΩ hΩ0⟩

end LatticeGauge
