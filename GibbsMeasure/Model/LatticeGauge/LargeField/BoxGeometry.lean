/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear

/-!
# The finite geometry of the large-field box: read cones and retained links

Two of the box leaves of the large-field operation (research note RS11 `solution.md` §2.5–2.6,
`box_average.md` §§3–4), in the generic form in which they hold for every collar and every set
of sites; their instantiation needs the physical regions `Λ`, `Ω′_k` of CMP 122 (1989) 175,
(1.73)–(1.75), which are not carrier objects.

* **The cone radius** (RS11 (2.14), `box_average.md` (4.1)–(4.2)). One averaging step reads links
  within `ρ = 2 (d + 1) L` of the centre of the block of the coarse link
  (`torusDist_site_le_of_mem_blockAverageReadLinks`). Hence every link of the read cone
  `R_k(T)` of `M^k` (`levelReadLinks`) lies within `ρ (1 + L + ⋯ + L^{k-1})` of the iterated block
  centre `levelCenter` of a link of `T`
  (`exists_torusDist_site_levelCenter_le_of_mem_levelReadLinks`), that is within
  `ρ (L^k - 1) / (L - 1)` in finest units.
* **Collar contains the cone** (RS11 Lemma 2.4, `coreCone_subset_guard` in generic form,
  `levelReadLinks_subset_of_collar`): if every finest link within `(M - 2) L^k` of the iterated
  block centre of a link of `T` lies in a set `G` and `ρ ≤ (M - 2) (L - 1)`, the read cone lies in
  `G`. The numerical condition alone does not suffice (RS11 §4, the empty guard).
* **The links of a plaquette are retained** (`corePlaquetteLinks_mem_retainedBonds` in generic
  form, `mem_retainedBonds_of_mem_links`): if no corner lies inside `Ω_{k-i+1}` and two diagonal
  corners of a plaquette of level `i`
  lie in `Λ_{k-i}` (`levelSites`), its four links are retained bonds (CMP 99 (1.12)–(1.13)).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The read cone of the iterated average -/

section Cone

/-- **One averaging step reads links near the block centre**: within `2 (d + 1) L` of the centre
of the block of the coarse link. -/
theorem torusDist_site_le_of_mem_blockAverageReadLinks {L N : ℕ} [NeZero L] [NeZero N]
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ blockAverageReadLinks L N c) :
    torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * (Fintype.card ι + 1) * L := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  rcases hl with hl | ⟨t, ht, hl⟩
  · refine (torusDist_le_of_mem_pathLinks hl).trans ?_
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    refine (torusDist_le_of_mem_pathLinks hl).trans ?_
    have h := Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
    calc ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ)
        ≤ ((2 * Fintype.card ι * L + 2 * L : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * (Fintype.card ι + 1) * L := by push_cast; ring

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The read cone of `M^k` lies near the iterated block centres** (RS11 (2.14)): every link of
`R_k(T)` lies within `2 (d + 1) L (1 + L + ⋯ + L^{k-1})` of the iterated block centre of a link
of `T`. -/
theorem exists_torusDist_site_levelCenter_le_of_mem_levelReadLinks (m k : ℕ)
    {T : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι)}
    {l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι} (hl : l ∈ levelReadLinks L N m k T) :
    ∃ c ∈ T, torusDist l.site (levelCenter L N m k c.site) ≤
      2 * (Fintype.card ι + 1) * L * ∑ j ∈ range k, (L : ℝ) ^ j := by
  induction k with
  | zero => exact ⟨l, hl, by simp [levelCenter, torusDist_self]⟩
  | succ k ih =>
    obtain ⟨c', hc', hl'⟩ := Set.mem_iUnion₂.1 hl
    obtain ⟨c, hc, hdist⟩ := ih hc'
    refine ⟨c, hc, ?_⟩
    have h1 := torusDist_site_le_of_mem_blockAverageReadLinks hl'
    have h2 := torusDist_torusBlockCenter_le (L := L) (N := towerSize L N (m + k)) c'.site
      (levelCenter L N m k c.site)
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    calc torusDist l.site (levelCenter L N m (k + 1) c.site)
        ≤ torusDist l.site (torusBlockCenter L (towerSize L N (m + k)) c'.site) +
          torusDist (torusBlockCenter L (towerSize L N (m + k)) c'.site)
            (levelCenter L N m (k + 1) c.site) := torusDist_triangle _ _ _
      _ ≤ 2 * (Fintype.card ι + 1) * L +
          L * (2 * (Fintype.card ι + 1) * L * ∑ j ∈ range k, (L : ℝ) ^ j) :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hdist hL))
      _ = 2 * (Fintype.card ι + 1) * L * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
          have hs : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
            rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
            exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
          rw [hs]
          ring

/-- **The collar contains the read cone** (RS11 Lemma 2.4, the generic form of
`coreCone_subset_guard`): if every finest link within `(M - 2) L^k` of the iterated block centre
of a link of `T` lies in `G`, and `2 (d + 1) L ≤ (M - 2) (L - 1)`, the read cone `R_k(T)` of
`M^k` lies in `G`. -/
theorem levelReadLinks_subset_of_collar (m k : ℕ) {M : ℝ}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι)}
    {G : Set (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)}
    (hcollar : ∀ c ∈ T, ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist l.site (levelCenter L N m k c.site) ≤ (M - 2) * (L : ℝ) ^ k → l ∈ G)
    (hM : 2 * (Fintype.card ι + 1) * (L : ℝ) ≤ (M - 2) * (L - 1)) :
    levelReadLinks L N m k T ⊆ G := by
  intro l hl
  obtain ⟨c, hc, hdist⟩ := exists_torusDist_site_levelCenter_le_of_mem_levelReadLinks m k hl
  refine hcollar c hc l (hdist.trans ?_)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hS : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := Finset.sum_nonneg fun j _ ↦ by positivity
  have hgeom : (∑ j ∈ range k, (L : ℝ) ^ j) * (L - 1) = (L : ℝ) ^ k - 1 := geom_sum_mul _ _
  have hM2 : 0 ≤ M - 2 := by
    by_contra h
    push Not at h
    have : (M - 2) * (L - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by linarith)
    have : (0 : ℝ) < 2 * (Fintype.card ι + 1) * L := by positivity
    linarith
  calc 2 * (Fintype.card ι + 1) * L * ∑ j ∈ range k, (L : ℝ) ^ j
      ≤ (M - 2) * (L - 1) * ∑ j ∈ range k, (L : ℝ) ^ j := mul_le_mul_of_nonneg_right hM hS
    _ = (M - 2) * ((L : ℝ) ^ k - 1) := by rw [← hgeom]; ring
    _ ≤ (M - 2) * (L : ℝ) ^ k := by nlinarith

end Cone

/-! ### Retained links -/

section Retained

variable {L N k : ℕ} [NeZero L] [NeZero N]

/-- **The links of a plaquette with two diagonal corners in `Λ_{k-i}` and no corner inside
`Ω_{k-i+1}` are retained** (the generic form of `corePlaquetteLinks_mem_retainedBonds`): every link
of the plaquette has its source at the base or its target at the opposite corner, and its end
points are corners. -/
theorem mem_retainedBonds_of_mem_links {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    {i : Fin (k + 1)} {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι}
    (h₀ : p.site ∈ levelSites L N k Ω i)
    (h₁ : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ levelSites L N k Ω i)
    (hin : ∀ q, (q = p.site ∨ q = p.site + Pi.single p.dir1 1 ∨ q = p.site + Pi.single p.dir2 1 ∨
      q = p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) → q ∉ levelInnerSites L N k Ω i)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ p.links (Pi.single · 1)) :
    b ∈ retainedBonds L N k Ω i := by
  rw [mem_retainedBonds]
  rcases LatticePlaquette.mem_links.1 hb with rfl | rfl | rfl | rfl
  · refine ⟨Or.inl h₀, hin _ (Or.inl rfl), hin _ (Or.inr (Or.inl ?_))⟩
    simp only [LatticeLink.target_mk]
  · refine ⟨Or.inr h₁, hin _ (Or.inr (Or.inl rfl)), hin _ (Or.inr (Or.inr (Or.inr ?_)))⟩
    simp only [LatticeLink.target_mk]
  · refine ⟨Or.inr ?_, hin _ (Or.inr (Or.inr (Or.inl rfl))), hin _ (Or.inr (Or.inr (Or.inr ?_)))⟩
    · simp only [LatticeLink.target_mk]
      rwa [add_right_comm]
    · simp only [LatticeLink.target_mk]
      rw [add_right_comm]
  · refine ⟨Or.inl h₀, hin _ (Or.inl rfl), hin _ (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp only [LatticeLink.target_mk]

end Retained

end LatticeGauge.LargeField
