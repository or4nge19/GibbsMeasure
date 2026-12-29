/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic

/-!
# (7) for the data of a field on a domain sequence, for every member of `IsBlockAverage`

T. Bałaban, CMP 102 (1985), 277–309; (7) on p. 278 (Intro, the explanation of `(∂V)(p′)` at the
boundary
of `Λ_j`), with CMP 98 Proposition 2 (53)/(54) along the tower and CMP 109 p. 263
("`|∂Ū^p − 1| < 2α₀′(L^nξ)²`"), for the data of a field on a domain sequence whose `Ω₀` need NOT be
the torus, the averages by a member `𝓐` of `IsBlockAverage` (a variable). This is not at the flat
background: it is about the data (the averages on the retained bonds) of an arbitrary `SU(n)` field
`V` whose plaquettes on `Ω₀` are small.

* `towerCorner_mem_of_isMixedPlaquette`, `mem_of_towerIndex_mem_corners_of_isMixedPlaquette`:
  THE CONES. On a domain sequence of separation `ϱ ≥ 2 d L` (any `Ω₀`), every finest site over a
  corner of a plaquette of `Λ_j`, `j = K - i ≥ 1`, lies in `Ω_{j-1}` (the corner in `Ω_j`, the
  distance at most `2 d L^j < ϱ L^{j-1}`).
* `mem_retainedBonds_succ_of_isMixedPlaquette`: the read cone of a MEMBER (the links with both
  end points in the blocks of the end points of a bond) of a bond off the data of a plaquette of
  `Λ_j`, `j ≥ 1`, lies in the data of the next finer level;
  `mem_retainedBonds_of_isMixedPlaquette_of_mem_image`: on the finest level a bond of a plaquette
  of `Λ_0` meeting `Ω₀` is data. This is `isMixedCone_of_isMixedPlaquette` (MixedCone) without
  `Ω₀ = torus`, for the member's cone.
* `mixedLinkOf_mixedData_of_twoBlock`: the mixed data of a field read its averages there.
* `IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le`: **(7) for the data**, with
  the constant of (54) level by level: on every plaquette of `Λ_j` for `j ≥ 1`, and on the
  plaquettes of `Λ_0` with all four corners in `Ω₀`, the mixed holonomy is within `a + 2 C₀ a²`,
  `a = L^{2j} θ`, of `1` (the print's `2 α₀′ (L^n ξ)²` with `θ = α₀′ ξ²`), when the plaquettes
  of `V` on `Ω₀` are within `θ`. Witnesses at (0.4) and at the Lie mean.

**THE OUTER BOUNDARY OF `Ω₀`** (a statement-level finding, recorded in the docstring of the
theorem): on the finest level the carrier's `mixedLinkOf` puts `1` on a bond of a plaquette of
`Λ_0` with no end point in `Ω₀`, where the print (Intro, "y, z ∈ Λ_{j-1}") defines nothing
(there is no `Λ_{-1}`); such plaquettes are excluded here, and `MixedCurvatureSmallOf` in full is
not implied by small plaquettes when `Ω₀` is a proper subset of the torus.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Cones

variable {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The corners of a plaquette (`LatticePlaquette.corners`, the end points of its links) are its
site plus `0` or `1` in each of its two directions. -/
theorem mem_cornerSet_of_mem_corners {T : ℕ} {p : LatticePlaquette (ι → ZMod T) ι}
    {x : ι → ZMod T} (hx : x ∈ p.corners (Pi.single · 1)) :
    x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod T)) := by
  obtain ⟨l, hl, rfl | rfl⟩ := hx
  · exact (endpoints_mem_corners hl).1
  · exact (endpoints_mem_corners hl).2

/-- **The domains are unions of blocks of their level**: a finest site whose block of level `i`
is the block of a site of `Ω_{K-i}` lies in `Ω_{K-i}`. -/
theorem mem_of_towerIndex_mem_image (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hiK : i ≤ K)
    {j : ℕ} (hj : K - i = j) {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x ∈ (Ω j).image (towerIndex L N K i)) : x ∈ Ω j := by
  subst hj
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  exact hΩ.mem_of_blockCorner_eq (NeZero.pos L) (Nat.sub_le _ _) ((towerIndex_eq_iff hiK).1 hyx) hy

/-- **The cone of a plaquette of `Λ_j` lies in `Ω_{j-1}`** (`j = K - i ≥ 1`; CMP 102b (1)): on a
domain sequence of separation `ϱ ≥ 2 d L` (any `Ω₀`), the fine corner of a site of level `i + 1`
whose block of level `i` is a corner of a plaquette `p` of `Λ_{K-i}` lies in `Ω_{K-i-1}`: `p` has a
corner in `Ω_{K-i}`, within `2 d L^{K-i}` (`dist_towerCorner_le`), and a site outside `Ω_{K-i-1}`
is farther than `ϱ L^{K-i-1} ≥ 2 d L^{K-i}` from `Ω_{K-i}`. -/
theorem towerCorner_mem_of_isMixedPlaquette (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K)
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι} (hp : LargeField.IsMixedPlaquette Ω i p)
    {t : ι → ZMod (towerSize L N ((i : ℕ) + 1))}
    (ht : torusBlockIndex L (towerSize L N i) t ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod (towerSize L N i)))) :
    towerCorner L N K ((i : ℕ) + 1) t ∈ Ω (K - i - 1) := by
  have hL := NeZero.pos L
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  obtain ⟨c, hcc, hcΩ⟩ : ∃ c ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod (towerSize L N i))), c ∈ (Ω (K - i)).image (towerIndex L N K i) := by
    rcases hp.1 with h | h | h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  by_contra hyΩ
  obtain ⟨x0, hx0, hx0c⟩ := Finset.mem_image.1 hcΩ
  have hx' : towerCorner L N K i c ∈ Ω (K - i - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K - i)]
    refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hx0
    rw [← towerIndex_eq_iff hiK, hx0c, towerIndex_towerCorner hiK]
  have hsep := hΩ.separated (K - i - 1) (by omega) _ hyΩ _ hx'
  obtain ⟨δ, hδ, hcδ⟩ := exists_eq_add_of_mem_corners_of_mem_corners p ht hcc
  have hdist := dist_towerCorner_le hi1 hδ hcδ
  have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K - i)]
  have hcast : ((𝕋 (towerSize L N K)).dist (towerCorner L N K ((i : ℕ) + 1) t)
      (towerCorner L N K i c) : ℝ) ≤ Fintype.card ι * (2 * (L : ℝ) ^ (K - i)) := by
    exact_mod_cast hdist
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
  nlinarith

/-- **Every finest site over a corner of a plaquette of `Λ_j`, `j ≥ 1`, lies in `Ω_{j-1}`**: the
block of level `i + 1` of the site is a block of a corner of `p`, and `Ω_{K-i-1}` is a union of
blocks of level `i + 1` (`towerCorner_mem_of_isMixedPlaquette`). -/
theorem mem_of_towerIndex_mem_corners_of_isMixedPlaquette (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K)
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι} (hp : LargeField.IsMixedPlaquette Ω i p)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x ∈ ({p.site, p.site + Pi.single p.dir1 1,
      p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
        Set (ι → ZMod (towerSize L N i)))) :
    x ∈ Ω (K - i - 1) := by
  have hL := NeZero.pos L
  have hbt : torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) =
      towerIndex L N K i x := by
    rw [← LargeField.towerIndex_towerIndex (by omega : (i : ℕ) ≤ (i : ℕ) + 1) hi1,
      towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
  have hA := towerCorner_mem_of_isMixedPlaquette hΩ hϱ hi1 hp
    (t := towerIndex L N K ((i : ℕ) + 1) x) (hbt ▸ hx)
  have e : K - (i : ℕ) - 1 = K - ((i : ℕ) + 1) := by omega
  rw [e] at hA ⊢
  refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hA
  rw [← towerIndex_eq_iff hi1, towerIndex_towerCorner hi1]

/-- **The read cone of a member, of a bond off the data of a plaquette of `Λ_j`, `j ≥ 1`, lies in
the data of level `i + 1`** (CMP 102b (7) with the member's two-block locality; the hypothesis
`IsMixedCone` of the (0.4) case, for the read links of a member and without `Ω₀ = torus`): a link
of level `i + 1` with both end points in the blocks of the end points of `b` is retained. -/
theorem mem_retainedBonds_succ_of_isMixedPlaquette (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K)
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι} (hp : LargeField.IsMixedPlaquette Ω i p)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ p.links (Pi.single · 1))
    (hret : b ∉ retainedBonds L N K Ω i)
    (l : LatticeLink (ι → ZMod (towerSize L N ((i : ℕ) + 1))) ι)
    (h₁ : torusBlockIndex L (towerSize L N i) l.site = b.site ∨
      torusBlockIndex L (towerSize L N i) l.site = b.site + Pi.single b.dir 1)
    (h₂ : torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = b.site ∨
      torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) =
        b.site + Pi.single b.dir 1) :
    l ∈ retainedBonds L N K Ω ⟨(i : ℕ) + 1, by omega⟩ := by
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hnest : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j := fun j _ hj ↦ hΩ.antitone j hj
  have hj1 : 1 ≤ K - i := by omega
  obtain ⟨hbs, hbt⟩ := endpoints_mem_corners hb
  have hcorner : ∀ x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))),
      x ∉ levelInnerSites L N K Ω i := by
    intro x hx
    rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
    · rw [levelInnerSites_of_eq_zero h]
      exact Finset.notMem_empty x
    · refine notMem_levelInnerSites_of_notMem_image hΩ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hout : ∀ x, (x = b.site ∨ x = b.site + Pi.single b.dir 1) →
      x ∉ (Ω (K - i)).image (towerIndex L N K i) := by
    rintro x hx hmem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hmem
    have hxc : towerIndex L N K i y ∈ ({p.site, p.site + Pi.single p.dir1 1,
        p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
          Set (ι → ZMod (towerSize L N i))) := by
      rcases hx with hx | hx <;> rw [hx]
      · exact hbs
      · exact hbt
    have hlayer : Multiscale.layer K Ω y = K - i := by
      refine le_antisymm ?_ ?_
      · by_contra hlt
        push Not at hlt
        have hy' : y ∈ Ω (K - i + 1) :=
          (Multiscale.mem_iff_le_layer hnest (by omega) (by
            have := Multiscale.layer_le K Ω y; omega)).2 hlt
        rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
        · have := Multiscale.layer_le K Ω y
          omega
        · have himg : towerIndex L N K i y ∈ (Ω (K - i + 1)).image (towerIndex L N K i) :=
            Finset.mem_image_of_mem _ hy'
          rcases hxc with h | h | h | h <;> rw [h] at himg <;> tauto
      · exact (Multiscale.mem_iff_le_layer hnest hj1 (Nat.sub_le _ _)).1 hy
    have hls : towerIndex L N K i y ∈ levelSites L N K Ω i :=
      (mem_levelSites_towerIndex_iff hΩ hiK y).2
        ⟨hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le _ _) hy, hlayer⟩
    refine hret ((mem_retainedBonds).2 ⟨?_, hcorner _ hbs, hcorner _ hbt⟩)
    rcases hx with hx | hx
    · exact Or.inl (by rw [← hx]; exact hls)
    · exact Or.inr (by
        rw [show LatticeLink.target (Pi.single · 1) b = b.site + Pi.single b.dir 1 from rfl, ← hx]
        exact hls)
  have hsite : ∀ t : ι → ZMod (towerSize L N ((i : ℕ) + 1)),
      (torusBlockIndex L (towerSize L N i) t = b.site ∨
        torusBlockIndex L (towerSize L N i) t = b.site + Pi.single b.dir 1) →
      t ∈ levelSites L N K Ω ((i : ℕ) + 1) := by
    intro t hls'
    have hyl : towerIndex L N K ((i : ℕ) + 1) (towerCorner L N K ((i : ℕ) + 1) t) = t :=
      towerIndex_towerCorner hi1 _
    have hyi : towerIndex L N K i (towerCorner L N K ((i : ℕ) + 1) t) =
        torusBlockIndex L (towerSize L N i) t := by
      rw [← LargeField.towerIndex_towerIndex (by omega : (i : ℕ) ≤ (i : ℕ) + 1) hi1, hyl]
      exact (towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl t).trans (towerIndex_self _)
    have hyout : towerCorner L N K ((i : ℕ) + 1) t ∉ Ω (K - i) := fun hyΩ ↦
      hout _ hls' (hyi ▸ Finset.mem_image_of_mem _ hyΩ)
    have hlt : Multiscale.layer K Ω (towerCorner L N K ((i : ℕ) + 1) t) < K - i := by
      by_contra hge
      push Not at hge
      exact hyout ((Multiscale.mem_iff_le_layer hnest hj1 (Nat.sub_le _ _)).2 hge)
    have hyΩ : towerCorner L N K ((i : ℕ) + 1) t ∈ Ω (K - i - 1) :=
      towerCorner_mem_of_isMixedPlaquette hΩ hϱ hi1 hp (by
        rcases hls' with h | h <;> rw [h]
        exacts [hbs, hbt])
    have hy0 : towerCorner L N K ((i : ℕ) + 1) t ∈ Ω 0 :=
      hΩ.antitone_le (Nat.zero_le _) (by omega) hyΩ
    have hge : K - i - 1 ≤ Multiscale.layer K Ω (towerCorner L N K ((i : ℕ) + 1) t) := by
      rcases Nat.eq_zero_or_pos (K - i - 1) with h | h
      · rw [h]
        exact Nat.zero_le _
      · exact (Multiscale.mem_iff_le_layer hnest h (by omega)).1 hyΩ
    have hls : towerIndex L N K ((i : ℕ) + 1) (towerCorner L N K ((i : ℕ) + 1) t) ∈
        levelSites L N K Ω ((i : ℕ) + 1) :=
      (mem_levelSites_towerIndex_iff hΩ hi1 _).2 ⟨hy0, by omega⟩
    rw [hyl] at hls
    exact hls
  have hs₁ := hsite l.site h₁
  have hs₂ := hsite (l.site + Pi.single l.dir 1) h₂
  exact (mem_retainedBonds).2 ⟨Or.inl hs₁, notMem_levelInnerSites_of_mem_levelSites hΩ hi1 hs₁,
    notMem_levelInnerSites_of_mem_levelSites hΩ hi1 hs₂⟩

/-- **On the finest level a bond of a plaquette of `Λ_0` with an end point in `Ω₀` is data**: its
end point in `Ω₀` has layer `0` (no corner of the plaquette is in `Ω₁`) and no end point is in
`Ω₁`. (At the outer boundary of `Ω₀` a bond with no end point in `Ω₀` is not data, and the
carrier's `mixedLinkOf` puts `1` there.) -/
theorem mem_retainedBonds_of_isMixedPlaquette_of_mem_image (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} (hiK : (i : ℕ) = K)
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι} (hp : LargeField.IsMixedPlaquette Ω i p)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ p.links (Pi.single · 1))
    (hz : b.site ∈ (Ω 0).image (towerIndex L N K i) ∨
      b.site + Pi.single b.dir 1 ∈ (Ω 0).image (towerIndex L N K i)) :
    b ∈ retainedBonds L N K Ω i := by
  obtain ⟨hbs, hbt⟩ := endpoints_mem_corners hb
  have hcorner : ∀ x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))),
      x ∉ levelInnerSites L N K Ω i := by
    intro x hx
    rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
    · rw [levelInnerSites_of_eq_zero h]
      exact Finset.notMem_empty x
    · refine notMem_levelInnerSites_of_notMem_image hΩ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hls : ∀ x, x ∈ (Ω 0).image (towerIndex L N K i) →
      x ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (towerSize L N i))) →
      x ∈ levelSites L N K Ω i := by
    intro x hx hxc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine (mem_levelSites_towerIndex_iff hΩ (by omega) y).2 ⟨hy, ?_⟩
    by_contra hne
    have hy1 : y ∈ Ω (K - i + 1) :=
      (hΩ.mem_iff_le_layer (by have := Multiscale.layer_le K Ω y; omega) hy).2 (by omega)
    rcases hp.2 with h | ⟨h1, h2, h3, h4⟩
    · have := Multiscale.layer_le K Ω y
      omega
    · have himg : towerIndex L N K i y ∈ (Ω (K - i + 1)).image (towerIndex L N K i) :=
        Finset.mem_image_of_mem _ hy1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxc
      rcases hxc with h | h | h | h <;> rw [h] at himg <;> tauto
  exact (mem_retainedBonds).2 ⟨hz.imp (fun h ↦ hls _ h hbs) (fun h ↦ hls _ h hbt),
    hcorner _ hbs, hcorner _ hbt⟩

end Cones

section Links

variable {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The mixed data of a field read the averages of the field** (CMP 102b (7), for one-step maps
`A` that read, on a coarse link, only the links with both end points in the blocks of its end
points): on a retained bond, or on a bond whose read cone (those links) lies in the data of the
next level, the mixed link of the data of `U` is the average of `U` (as `mixedLink_mixedData`). -/
theorem mixedLinkOf_mixedData_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (U U' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → U l = U' l) → A j U c = A j U' c)
    {U : LevelField ι n L N K} {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i ∨ ∃ hi : (i : ℕ) + 1 ≤ K,
      ∀ l : LatticeLink (ι → ZMod (towerSize L N ((i : ℕ) + 1))) ι,
        (torusBlockIndex L (towerSize L N i) l.site = b.site ∨
          torusBlockIndex L (towerSize L N i) l.site = b.site + Pi.single b.dir 1) →
        (torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = b.site ∨
          torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) =
            b.site + Pi.single b.dir 1) →
        l ∈ retainedBonds L N K Ω ⟨(i : ℕ) + 1, by omega⟩) :
    LargeField.mixedLinkOf Ω (fun i b ↦ LargeField.mixedData Ω U i b A) A i b =
      LargeField.finestAverage L N i U b A := by
  unfold LargeField.mixedLinkOf
  by_cases h : b ∈ retainedBonds L N K Ω i
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    obtain ⟨hi, hcone⟩ := hb.resolve_left h
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    refine (hA i b _ _ fun l h₁ h₂ ↦ ?_).trans
      (congrFun (LargeField.finestAverage_succ hi U A) b).symm
    exact dite_eq_left_of_eq_true (eq_true (hcone l h₁ h₂))

end Links

section Member

variable {n : Type*} [Fintype n] [DecidableEq n] {L M₀ : ℕ} [NeZero L]

/-- **(7) for the data of a field on a domain sequence, for every member of `IsBlockAverage`**
(CMP 102b (7), the hypothesis of Theorem 1; CMP 98 Proposition 2 (53)/(54) TRANSFERRED to every
member, level by level; CMP 109 p. 263: "`|∂Ū^p − 1| < 2α₀′(L^nξ)²`"). Not at the flat background:
`V` is any `SU(n)` field of the finest torus. There are `C₀ ≥ 0`, `ϖ₀ > 0` (those of (51) for the
member, chosen before the torus, the depth, the domains and the field) such that on every domain
sequence of separation `ϱ ≥ 2 d L` — with `Ω₀` ANY union of cubes, not necessarily the torus —
whose domains `Ω_j` are empty beyond `j = m`, whose populated levels have side `≥ M₀` and `≥ 3`
(the side of the level `K - m`), and for every field `V` whose plaquettes on `Ω₀` (the four links
meeting `Ω₀`, `LatticePlaquette.IsOn`) are within `θ` of `1`, with `C₀ L^{2m} θ ≤ 1/3` and
`2 L^{2m} θ ≤ ϖ₀`: the mixed data of `V` by `𝓐` (`mixedData`, `mixedHolonomyOf` with the maps of
`𝓐`) have curvature within `a + 2 C₀ a² ≤ 2 a`, `a = L^{2j} θ`, on every plaquette of `Λ_j`,
`j = K - i ≥ 1`, and on every plaquette of `Λ_0` whose four corners are in `Ω₀`. With `θ = α₀′ ξ²`
and `n = j` this is the print's `2 α₀′ (L^n ξ)²` (with `≤` for `<`); (7) in the print's form at
`ε₁ > 2 L^{2m} θ` on these plaquettes.

NOT COVERED, by design (a statement-level finding): the plaquettes of `Λ_0` on the OUTER boundary
of `Ω₀` with a corner outside `Ω₀`. On a bond of such a plaquette with no end point in `Ω₀` the
carrier's `mixedLinkOf` puts `1`; the print's explanation of (7) ("then it means that
`y, z ∈ Λ_{j−1}`") has no `Λ_{−1}` and defines nothing there. With `1` on such a bond the mixed
holonomy is not gauge invariant, and no bound on the plaquettes of `V` implies it (a pure gauge
field has all plaquettes `1`); so `MixedCurvatureSmallOf` in full is not implied by small plaquettes
when `Ω₀` is a proper subset of the torus. On the torus (`Ω₀ = univ`) every plaquette of `Λ_0` has
its corners in `Ω₀` and the statement covers every plaquette of every `Λ_j`. -/
theorem IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      M₀ ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
        LargeField.IsMixedPlaquette Ω i p →
        ((i : ℕ) < K ∨ ∀ x ∈ p.corners (Pi.single · 1), x ∈ (Ω 0).image (towerIndex L N K i)) →
        ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι n L N (j + 1)) ↦
                𝓐 (towerSize L N j) W)
            (fun j (W : LevelField ι n L N (j + 1)) ↦
              𝓐 (towerSize L N j) W) i p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ +
            2 * C₀ * ((L : ℝ) ^ (2 * (K - (i : ℕ))) * θ) ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
    h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀,
    fun N _ K Mc ϱ Ω hΩ hϱ m hmK hm hM hM3 V θ hθ hCθ hϖθ hV i p hp hcase ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hKi : K - (i : ℕ) ≤ m := by
    by_contra hlt
    push Not at hlt
    have hempty := hm (K - i) hlt
    rcases hp.1 with h | h | h | h <;> rw [hempty] at h <;> simp at h
  have hMi : M₀ ≤ towerSize L N i := le_towerSize_of_le hM (by omega)
  have hM3i : 3 ≤ towerSize L N i := le_towerSize_of_le hM3 (by omega)
  have hfine : ∀ x : ι → ZMod (towerSize L N K),
      towerIndex L N K i x ∈ p.corners (Pi.single · 1) → x ∈ Ω 0 := by
    intro x hx
    by_cases hlt : (i : ℕ) < K
    · exact hΩ.antitone_le (Nat.zero_le _) (by omega)
        (mem_of_towerIndex_mem_corners_of_isMixedPlaquette hΩ hϱ (by omega) hp
          (mem_cornerSet_of_mem_corners hx))
    · exact mem_of_towerIndex_mem_image hΩ hiK (by omega) ((hcase.resolve_left hlt) _ hx)
  have hl : ∀ b ∈ p.links (Pi.single · (1 : ZMod (towerSize L N i))),
      LargeField.mixedLinkOf Ω (fun i b ↦ LargeField.mixedData Ω V i b
          fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
        (fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) i b =
      LargeField.finestAverage L N i V b
        (fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) := by
    intro b hb
    refine mixedLinkOf_mixedData_of_twoBlock
      (fun j c U U' h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L N j) h) ?_
    by_cases hret : b ∈ retainedBonds L N K Ω i
    · exact Or.inl hret
    by_cases hlt : (i : ℕ) < K
    · exact Or.inr ⟨by omega, fun l h₁ h₂ ↦
        mem_retainedBonds_succ_of_isMixedPlaquette hΩ hϱ (by omega) hp hb hret l h₁ h₂⟩
    · exact Or.inl (mem_retainedBonds_of_isMixedPlaquette_of_mem_image hΩ (by omega) hp hb
        (Or.inl ((hcase.resolve_left hlt) _ ⟨b, hb, Or.inl rfl⟩)))
  have hhol : LargeField.mixedHolonomyOf Ω (fun i b ↦ LargeField.mixedData Ω V i b
          fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
        (fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) i p =
      plaquetteHolonomy (Pi.single · 1) (fun b ↦ LargeField.finestAverage L N i V b
        (fun j (W : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)) p := by
    simp only [LargeField.mixedHolonomyOf, plaquetteHolonomy, squareHolonomy]
    rw [hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links]),
      hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links])]
  rw [hhol]
  have hα : 0 ≤ (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ := by positivity
  have hα2 : (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ ≤ (L : ℝ) ^ (2 * m) * θ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hθ
  refine (H N K i hiK hMi hM3i V _ hα ((mul_le_mul_of_nonneg_left hα2 hC₀).trans hCθ)
    (by linarith) p fun q hq ↦ ?_).1
  have hqd : (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ / (L : ℝ) ^ (2 * (K - (i : ℕ))) = θ := by
    field_simp
  rw [hqd]
  have hc : ∀ l ∈ q.links (Pi.single · 1), l.site ∈ Ω 0 := fun l hl ↦
    hfine _ (hq _ ⟨l, hl, Or.inl rfl⟩)
  exact hV q ⟨Or.inl (hc ⟨q.site, q.dir1⟩ (by simp [LatticePlaquette.mem_links])),
    Or.inl (hc ⟨q.site + Pi.single q.dir1 1, q.dir2⟩ (by simp [LatticePlaquette.mem_links])),
    Or.inl (hc ⟨q.site + Pi.single q.dir2 1, q.dir1⟩ (by simp [LatticePlaquette.mem_links])),
    Or.inl (hc ⟨q.site, q.dir2⟩ (by simp [LatticePlaquette.mem_links]))⟩

/-- **Witness at the double-contour average (0.4) of CMP 109** (the member at `M₀ = 1`,
`isBlockAverage_torusSpecialUnitaryBlockAverageMap`): (7) for the data of a field on a domain
sequence with any `Ω₀`, by the average (0.4), on the plaquettes of the theorem. -/
theorem exists_norm_mixedHolonomyOf_mixedData_sub_one_le_torusSpecialUnitaryBlockAverageMap
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      1 ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
        LargeField.IsMixedPlaquette Ω i p →
        ((i : ℕ) < K ∨ ∀ x ∈ p.corners (Pi.single · 1), x ∈ (Ω 0).image (towerIndex L N K i)) →
        ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι n L N (j + 1)) ↦
                torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W)
            (fun j (W : LevelField ι n L N (j + 1)) ↦
              torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W) i p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ +
            2 * C₀ * ((L : ℝ) ^ (2 * (K - (i : ℕ))) * θ) ^ 2 :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_norm_mixedHolonomyOf_mixedData_sub_one_le hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at a threshold `ω` of `IsLieMeanThreshold`,
which exists at every rank `n ≥ 1`; `M₀ = 3`): (7) for the data of a field on a domain sequence
with any `Ω₀`, by the member `lieMeanExtendedBlockAverageMap ω L` — the maps of the steps of O6. -/
theorem exists_norm_mixedHolonomyOf_mixedData_sub_one_le_lieMeanExtendedBlockAverageMap
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      3 ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
        LargeField.IsMixedPlaquette Ω i p →
        ((i : ℕ) < K ∨ ∀ x ∈ p.corners (Pi.single · 1), x ∈ (Ω 0).image (towerIndex L N K i)) →
        ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι n L N (j + 1)) ↦
                lieMeanExtendedBlockAverageMap ω L (towerSize L N j) W)
            (fun j (W : LevelField ι n L N (j + 1)) ↦
              lieMeanExtendedBlockAverageMap ω L (towerSize L N j) W) i p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ +
            2 * C₀ * ((L : ℝ) ^ (2 * (K - (i : ℕ))) * θ) ^ 2 :=
  IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT) hL

end Member

end LatticeGauge
