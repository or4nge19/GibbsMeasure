/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean

/-!
# The Lie-mean `𝓜` reads only the two blocks of a coarse link; its read cone

D2 at [CA]'s `𝓜` (`lieMeanExtendedBlockAverageMap`), locality. Every object read by `𝓜` on a
coarse link `c` lies in the two blocks of the end points of `c`: the plaquettes of `S_c(ω)`
(`doubleBlockSmallSet`, corners in the two blocks), the contours and straight transports of the
loop on the means (`lieMeanBlockLoop`, CMP 109 (0.12)) and the loops of the double-contour
branch, all among the links read by the double-contour average (`blockAverageReadLinks`).

* `contourLieMean_congr`: the averaged contour variable on the mean reads only its contours.
* `lieMeanExtendedBlockAverageMap_apply_congr`: **`𝓜` on `c` reads only the links with both end
  points in the two blocks of `c`**, at every threshold `ω`.
* `LargeField.levelAverage_apply_congr_of_twoBlock`: for one-step maps with this two-block
  locality, the `k`-fold average on a link `b` reads only the links whose end points lie in the
  blocks of the end points of `b` (the read cone of RS11 Corollary 3.2 for any such maps).
* `LargeField.finestAverage_apply_congr_of_meets_of_twoBlock`,
  `LargeField.mixedData_congr_of_meets_of_twoBlock`: DATA-X for such maps (CMP 109 (iv)): on a
  domain sequence with separation `ϱ ≥ L`, the mixed data read the finest field only on the links
  meeting `Ω₀`; `LargeField.mixedData_lieMean_congr_of_meets`: at `𝓜`, every threshold.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

section Congr

variable {X ι A R : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [Semiring R] [Module R A]
  [AddCommGroup X]

/-- **The averaged contour variable on the mean reads only the links of its contours.** -/
theorem contourLieMean_congr (𝔤 : Submodule R A) {e : ι → X} {U U' : LatticeLink X ι → unitary A}
    {y : X} {n : ι → ℤ} (h : ∀ Γ ∈ contourFamily n, ∀ l ∈ pathLinks e y Γ, U l = U' l) :
    contourLieMean 𝔤 e U y n = contourLieMean 𝔤 e U' y n := by
  unfold contourLieMean
  congr 1
  funext Γ
  rw [pathHolonomy_congr (h Γ Γ.2)]

end Congr

section Local

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- **The contours from the centre are read by the double-contour average.** -/
theorem mem_blockAverageReadLinks_of_mem_contourFamily {c : LatticeLink (ι → ZMod N) ι}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site) Γ) :
    l ∈ blockAverageReadLinks L N c := by
  refine Or.inr ⟨⟨m, Γ, Γ⟩, mem_loopIndex.2 ⟨hm, hΓ, hΓ⟩, ?_⟩
  simp only [blockLoopWord, pathLinks_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl hl))

/-- **The straight transport from the site `x = c₋ + m` is read by the double-contour average**
(the middle of its loops). -/
theorem mem_blockAverageReadLinks_of_mem_pathLinks_replicate {c : LatticeLink (ι → ZMod N) ι}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site +
      ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true))) :
    l ∈ blockAverageReadLinks L N c := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ ∈ contourFamily m := ⟨_, axialWord_mem_contourFamily (ι := ι) m⟩
  refine Or.inr ⟨⟨m, Γ, Γ⟩, mem_loopIndex.2 ⟨hm, hΓ, hΓ⟩, ?_⟩
  simp only [blockLoopWord, pathLinks_append, List.mem_append, pathEnd_of_mem_contourFamily hΓ]
  exact Or.inl (Or.inl (Or.inr hl))

/-- **The reversed contours from `x' = c₋ + m + L e_μ` are read by the double-contour average**
(the return half of its loops). -/
theorem mem_blockAverageReadLinks_of_mem_contourFamily_neg {c : LatticeLink (ι → ZMod N) ι}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily (-m)) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site +
      ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ) :
    l ∈ blockAverageReadLinks L N c := by
  have hΓ' : FreeGroup.invRev Γ ∈ contourFamily m := by
    rw [← invRev_mem_contourFamily_iff, FreeGroup.invRev_invRev]
    exact hΓ
  obtain ⟨Γ₀, hA⟩ : ∃ Γ₀, Γ₀ ∈ contourFamily m := ⟨_, axialWord_mem_contourFamily (ι := ι) m⟩
  refine Or.inr ⟨⟨m, Γ₀, FreeGroup.invRev Γ⟩, mem_loopIndex.2 ⟨hm, hA, hΓ'⟩, ?_⟩
  simp only [blockLoopWord, pathLinks_append, List.mem_append, pathEnd_append,
    pathEnd_of_mem_contourFamily hA, pathEnd_replicate, FreeGroup.invRev_invRev]
  exact Or.inl (Or.inr hl)

/-- **The loop of (0.12) on the means reads only the links of the double-contour average.** -/
theorem lieMeanBlockLoop_congr {c : LatticeLink (ι → ZMod N) ι} {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ)}
    (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L U
        (torusBlockCenter L N c.site) c.dir m =
      lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L U'
        (torusBlockCenter L N c.site) c.dir m := by
  have h₁ : contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) U
      (torusBlockCenter L N c.site) m = contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
        (Pi.single · 1) U' (torusBlockCenter L N c.site) m :=
    contourLieMean_congr _ fun Γ hΓ l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)
  have h₂ : contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) U
      (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N))) (-m) =
      contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) U'
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) (-m) :=
    contourLieMean_congr _ fun Γ hΓ l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily_neg hm hΓ hl)
  have h₃ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site +
      ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L N c.site +
        ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ h l (mem_blockAverageReadLinks_of_mem_pathLinks_replicate hm hl)
  have h₄ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)
  unfold lieMeanBlockLoop
  rw [h₁, h₂, h₃, h₄]

/-- **Membership in `S_c(ω)` reads only the links with both end points in the two blocks of
`c`** (the plaquettes of `S_c(ω)` have their corners there, `plaquetteHolonomy_congr_of_links`). -/
theorem mem_doubleBlockSmallSet_congr {ω : ℝ} {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    U ∈ doubleBlockSmallSet n L N ω c ↔ U' ∈ doubleBlockSmallSet n L N ω c := by
  have hp (p : LatticePlaquette (ι → ZMod (L * N)) ι)
      (hc : p.corners (Pi.single · 1) ⊆ {x | torusBlockIndex L N x = c.site ∨
        torusBlockIndex L N x = c.target (Pi.single · 1)}) :
      plaquetteHolonomy (Pi.single · 1) U p = plaquetteHolonomy (Pi.single · 1) U' p :=
    plaquetteHolonomy_congr_of_links fun l hl ↦
      h l (hc ⟨l, hl, Or.inl rfl⟩) (hc ⟨l, hl, Or.inr rfl⟩)
  constructor
  · intro hU p hc
    have hq := hU p hc
    rwa [hp p hc] at hq
  · intro hU p hc
    have hq := hU p hc
    rwa [← hp p hc] at hq

/-- **[CA]'s Lie-mean `𝓜` on a coarse link reads only the links with both end points in the two
blocks of the link** ([CA] I:L828–842; CMP 109 (0.10)–(0.12) and (0.4)), at every threshold `ω`:
`S_c(ω)` reads the plaquettes with corners there (`mem_doubleBlockSmallSet_congr`), branch (a)
the contours and straight transports of the loops on the means (`lieMeanBlockLoop_congr`), branch
(b) and its domain the loops of (0.4), and the factor `U(c)` the straight transport, all among the
links read by the double-contour average (`torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem lieMeanExtendedBlockAverageMap_apply_congr [NeZero L] [NeZero N] {ω : ℝ}
    {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    lieMeanExtendedBlockAverageMap ω L N U c = lieMeanExtendedBlockAverageMap ω L N U' c := by
  have hr : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l := fun l hl ↦
    h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2
  have hu : ∀ l ∈ blockAverageReadLinks L N c, toUnitaryField U l = toUnitaryField U' l :=
    fun l hl ↦ by simp only [toUnitaryField, hr l hl]
  have hS := mem_doubleBlockSmallSet_congr (ω := ω) h
  have hgen : lieMeanBlockGenerator L N U c = lieMeanBlockGenerator L N U' c := by
    unfold lieMeanBlockGenerator
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [lieMeanBlockLoop_congr hm hu]
  have hloop (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) (Γ : List (ι × Bool))
      (hΓ : Γ ∈ contourFamily m) (Γ' : List (ι × Bool)) (hΓ' : Γ' ∈ contourFamily m) :
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ') =
        pathHolonomy (Pi.single · 1) U' (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') :=
    pathHolonomy_congr fun l hl ↦ hr l (Or.inr ⟨⟨m, Γ, Γ'⟩, mem_loopIndex.2 ⟨hm, hΓ, hΓ'⟩, hl⟩)
  have hD : U ∈ intrinsicBlockAverageDomain n L N c ↔ U' ∈ intrinsicBlockAverageDomain n L N c := by
    constructor
    · intro hU m hm Γ hΓ Γ' hΓ'
      rw [← hloop m hm Γ hΓ Γ' hΓ']
      exact hU m hm Γ hΓ Γ' hΓ'
    · intro hU m hm Γ hΓ Γ' hΓ'
      rw [hloop m hm Γ hΓ Γ' hΓ']
      exact hU m hm Γ hΓ Γ' hΓ'
  have hgenb :
      intrinsicBlockAverageGenerator L N U c = intrinsicBlockAverageGenerator L N U' c := by
    unfold intrinsicBlockAverageGenerator
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ' hΓ' ↦ ?_
    rw [hloop m hm Γ hΓ Γ' hΓ']
  have hstr : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ hr l (Or.inl hl)
  simp only [lieMeanExtendedBlockAverageMap, hgen, hgenb, hstr]
  by_cases h₁ : U ∈ doubleBlockSmallSet n L N ω c
  · rw [ite_eq_left h₁, ite_eq_left (hS.1 h₁)]
  · rw [ite_eq_right h₁, ite_eq_right (mt hS.2 h₁)]
    by_cases h₂ : U ∈ intrinsicBlockAverageDomain n L N c
    · rw [ite_eq_left h₂, ite_eq_left (hD.1 h₂)]
    · rw [ite_eq_right h₂, ite_eq_right (mt hD.2 h₂)]

end Local

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The read cone of two-block-local one-step maps** (RS11 Corollary 3.2 for any such maps):
if each `A j` on a coarse link reads only the links with both end points in the two blocks of the
link, the `k`-fold average on `b` reads only the links of level `m + k` whose end points lie in
the blocks of the end points of `b` (`towerIndex_succ_eq_towerIndex_torusBlockIndex`). -/
theorem levelAverage_apply_congr_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (m : ℕ) :
    ∀ (k : ℕ) {U U' : LevelField ι n L N (m + k)} {b : LatticeLink (ι → ZMod (towerSize L N m)) ι},
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
        (towerIndex L N (m + k) m l.site = b.site ∨
          towerIndex L N (m + k) m l.site = b.site + Pi.single b.dir 1) →
        (towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = b.site ∨
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
        U l = U' l) →
      levelAverage L N m k U b A = levelAverage L N m k U' b A
  | 0, _, _, b, h => h b (Or.inl (towerIndex_self (k := m) b.site))
      (Or.inr (towerIndex_self (k := m) _))
  | k + 1, U, U', b, h => by
    have key (y : ι → ZMod (towerSize L N (m + (k + 1)))) : towerIndex L N (m + (k + 1)) m y =
        towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (t := m) (i := m + k) (Nat.le_add_right m k) y
    refine levelAverage_apply_congr_of_twoBlock hA m k (U := A (m + k) U) (U' := A (m + k) U')
      fun l' h₁ h₂ ↦ hA (m + k) l' U U' fun l g₁ g₂ ↦ h l ?_ ?_
    · rw [key]
      rcases g₁ with g | g
      · have e := congrArg (towerIndex L N (m + k) m) g
        exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
      · have e := congrArg (towerIndex L N (m + k) m) g
        exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
    · rw [key]
      rcases g₂ with g | g
      · have e := congrArg (towerIndex L N (m + k) m) g
        exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
      · have e := congrArg (towerIndex L N (m + k) m) g
        exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'

/-- **DATA-X for two-block-local one-step maps** (CMP 109 (iv)): on a domain sequence with
separation `ϱ ≥ L`, the average on a bond of level `i` with an end point in `Λ_{K-i}` reads the
finest field only on the links meeting `Ω₀` (`mem_zero_of_towerIndex_eq_or_eq_add_single`). -/
theorem finestAverage_apply_congr_of_meets_of_twoBlock {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {i : ℕ} (hi : i ≤ K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i)
    {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    finestAverage L N i U b A = finestAverage L N i U' b A := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  have key : levelAverage L N i k U b A = levelAverage L N i k U' b A := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · change U b = U' b
      refine h b ?_
      have hself (x : ι → ZMod (towerSize L N (i + 0))) : towerIndex L N (i + 0) i x = x :=
        towerIndex_self (k := i) x
      rcases hb with hb | hb <;> obtain ⟨x, hx, hxb⟩ := Finset.mem_image.1 hb <;>
        rw [hself] at hxb <;> have hx0 := (Finset.mem_filter.1 hx).1 <;> rw [hxb] at hx0
      exacts [Or.inl hx0, Or.inr hx0]
    · exact levelAverage_apply_congr_of_twoBlock hA i k fun l h₁ _ ↦
        h l (Or.inl (mem_zero_of_towerIndex_eq_or_eq_add_single hΩ hϱ (by omega) hb h₁))
  simp only [LargeField.finestAverage, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ) (hk : i + k = i + k'),
      levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U) b A =
        levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U') b A := by
    intro k' hk
    obtain rfl : k = k' := Nat.add_left_cancel hk
    simpa only [cast_eq] using key
  exact gen (i + k - i) (Nat.add_sub_cancel' hi).symm

/-- **DATA-X for two-block-local one-step maps, all bonds**: on a domain sequence with separation
`ϱ ≥ L`, two finest fields equal on the links meeting `Ω₀` have the same mixed data. -/
theorem mixedData_congr_of_meets_of_twoBlock {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    (fun i b ↦ mixedData Ω U i b A) = fun i b ↦ mixedData Ω U' i b A := by
  funext i b
  exact finestAverage_apply_congr_of_meets_of_twoBlock hΩ hϱ hA (Nat.le_of_lt_succ i.2)
    ((mem_retainedBonds).1 b.2).1 h

/-- **DATA-X at [CA]'s `𝓜`** (CMP 109 (iv) for the Lie-mean average, every threshold `ω`): on a
domain sequence with separation `ϱ ≥ L`, two finest fields equal on the links meeting `Ω₀` have the
same mixed data by `𝓜` (`lieMeanExtendedBlockAverageMap_apply_congr`). -/
theorem mixedData_lieMean_congr_of_meets {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (ω : ℝ) {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    (fun i b ↦ mixedData Ω U i b fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j)) =
      fun i b ↦ mixedData Ω U' i b fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j) :=
  mixedData_congr_of_meets_of_twoBlock hΩ hϱ
    (A := fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j))
    (fun j _ _ _ hV ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L N j) hV) h

end LargeField

end LatticeGauge
