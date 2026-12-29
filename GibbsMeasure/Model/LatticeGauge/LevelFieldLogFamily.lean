/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionRelative
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound

/-!
# The averaged fields and the log tower agree on a read-closed family of links

Said first: the objects are the carrier's averaged fields `levelFieldN` (the block average (0.4)
of T. Bałaban, CMP 109 (1987), iterated: a READING of the print's `Ūⁿ` of CMP 98 (42)) and the
complex log tower `levelLogCN` (the constraint `coarseLogC` level by level), at HERMITIAN fields;
the gradient of the curl-aware ball is the plain lattice curl. CMP 99b (3.35) (extract A.md:289,
PDF p. 396) bounds the field of a cube `□` in a gauge ON `□` only ("these regularity conditions do
not impose any constraints on `U` outside the domain `Ω₀`"); the statements below ask the field
on a family of links closed under the reading of one block average, and nothing outside it. That
the family of a link lies in a cube of (3.35) is not proved in this file.

* `coarseLogC_apply_eq_of_eqOn_blockAverageReadLinks`: the constraint on a coarse link reads the
  links of the double-contour average on it (`blockAverageReadLinks`) only;
* `exists_torusBlockAverageMap_apply_eq_exp_coarseLogC_of_readLinks`: one block average of
  `exp (i W)` is `exp (i coarseLogC W)` on a link `c` when `W` is Hermitian and at most `R` on the
  links read on `c` (the uniform radius of `exists_torusBlockAverageMap_unitaryField_of_norm_le`);
* `exists_levelFieldN_apply_eq_exp_levelLogCN_of_eqOn`: **the identification on a read-closed
  family**: if `U = exp (i Z)` on the fine links of a family `S` closed under the reading of one
  block average, `Z` Hermitian there, and the levels of the log tower of `Z` are at most `R` on
  `S`, then `Ūʲ(U) = exp (i levelLogCN Z j)` on `S j` at every level `j ≤ K`;
* `exists_levelFieldN_apply_eq_exp_levelLogCN_of_region`: the same with the levels bounded from
  the curl-aware ball ON A REGION (links based in the region or one step above it at most `η t`,
  curls based in the region at most `η² t`): `‖levelLogCN Z j‖ ≤ C t L^{K-j} η` on `S j`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section ReadLinks

variable {L : ℕ}

/-- **The constraint reads only the links of the block average**: two fields equal on the links
read by the double-contour average (0.4) on `c` (`blockAverageReadLinks`: the straight transport
and the loops from the centre of the block of `c`) have the same constraint on `c`. -/
theorem coarseLogC_apply_eq_of_eqOn_blockAverageReadLinks {N : ℕ}
    (c : LatticeLink (ι → ZMod N) ι) {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l ∈ blockAverageReadLinks L N c, Z l = Z' l) :
    coarseLogC L N Z c = coarseLogC L N Z' c := by
  have he : ∀ l ∈ blockAverageReadLinks L N c, expField Z l = expField Z' l :=
    fun l hl ↦ by simp only [expField, h l hl]
  have hav : averageLogC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir =
      averageLogC (Pi.single · 1) L Z' (torusBlockCenter L N c.site) c.dir := by
    unfold averageLogC
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [pathHolonomy_congr fun l hl ↦ he l (Or.inr ⟨t, ht, hl⟩)]
  have hst : pathHolonomy (Pi.single · 1) (expField Z) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) (expField Z')
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ he l (Or.inl hl)
  simp only [coarseLogC, blockAverageC, hav, hst]

variable [NeZero L]

variable (A L) in
/-- Said first: the carrier's block average (0.4) of CMP 109 (`torusBlockAverageMap`) and its
constraint `coarseLogC`, at a field HERMITIAN on the links read on `c`; the radius `R` is that of
`exists_torusBlockAverageMap_unitaryField_of_norm_le` and depends on `d`, `L` and the colour
algebra only.

**One block average in logarithmic coordinates, read on one link**: there is `R > 0` such that for
every torus, every coarse link `c`, every field `W` Hermitian and at most `R` on the links read by
the block average on `c`, and every unitary field `U` equal to `exp (i W)` on those links, the
constraint `coarseLogC W c` is Hermitian and `M(U)(c) = exp (i coarseLogC W c)`. Nothing is asked
of `U` or `W` off the links read on `c`. -/
theorem exists_torusBlockAverageMap_apply_eq_exp_coarseLogC_of_readLinks :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N] (W : LatticeLink (ι → ZMod (L * N)) ι → A)
      (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod N) ι),
      (∀ l ∈ blockAverageReadLinks L N c, star (W l) = W l) →
      (∀ l ∈ blockAverageReadLinks L N c, ‖W l‖ ≤ R) →
      (∀ l ∈ blockAverageReadLinks L N c, (U l : A) = NormedSpace.exp (I • W l)) →
      star (coarseLogC L N W c) = coarseLogC L N W c ∧
        (torusBlockAverageMap L N U c : A) = NormedSpace.exp (I • coarseLogC L N W c) := by
  obtain ⟨R, hR, H⟩ := exists_torusBlockAverageMap_unitaryField_of_norm_le (ι := ι) A L
  refine ⟨R, hR, fun N _ W U c hs hn hU ↦ ?_⟩
  set W' := (blockAverageReadLinks L N c).indicator W with hW'
  have hW'mem : ∀ l ∈ blockAverageReadLinks L N c, W' l = W l := fun l hl ↦
    Set.indicator_of_mem hl W
  have hW'out : ∀ l ∉ blockAverageReadLinks L N c, W' l = 0 := fun l hl ↦
    Set.indicator_of_notMem hl W
  have hW'star : fieldStar W' = W' := by
    funext l
    rw [fieldStar_apply]
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · rw [hW'mem l hl, hs l hl]
    · rw [hW'out l hl, star_zero]
  have hW'n : ∀ l, ‖W' l‖ ≤ R := fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · rw [hW'mem l hl]
      exact hn l hl
    · rw [hW'out l hl, norm_zero]
      exact hR.le
  obtain ⟨hstar, heq⟩ := H N W' hW'star hW'n
  have hc : coarseLogC L N W' c = coarseLogC L N W c :=
    coarseLogC_apply_eq_of_eqOn_blockAverageReadLinks c hW'mem
  have hM : torusBlockAverageMap L N U c =
      torusBlockAverageMap L N (unitaryField W' hW'star) c :=
    torusBlockAverageMap_apply_congr fun l hl ↦ Subtype.ext (by
      rw [coe_unitaryField, hW'mem l hl, hU l hl])
  have hs' := congrFun hstar c
  rw [fieldStar_apply] at hs'
  refine ⟨by rw [← hc]; exact hs', ?_⟩
  rw [hM, heq, coe_unitaryField, hc]

end ReadLinks

section Family

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- Said first: A REDUCTION. PREMISE, named first: every level `j ≤ K` of the log tower
`levelLogCN Z j` is at most `R` on `S j` (on the curl-aware ball of a region the premise is
supplied by `exists_levelFieldN_apply_eq_exp_levelLogCN_of_region`). The objects: the carrier's
averaged fields `levelFieldN` (the block average (0.4) of CMP 109
iterated, a READING of the print's `Ūⁿ`) and the log tower `levelLogCN`, at a field HERMITIAN on
the fine links of the family; the levels of the log tower are ASKED to be at most `R` on the
family (supplied on the curl-aware ball of a region by
`exists_levelFieldN_apply_eq_exp_levelLogCN_of_region`). The radius `R` depends on `d`, `L` and the
colour algebra only.

**The two towers agree on a read-closed family** (CMP 98 Proposition 4, extract D.md:225, read
link by link): there is `R > 0` such that for every family `S` of links of the levels closed under
the reading of one block average (`S j` read in `S (j + 1)`, as in `levelFieldN_apply_congr`),
every fine field `Z` Hermitian on `S K`, every unitary field `U` equal to `exp (i Z)` on `S K`,
if every level `j ≤ K` of the log tower of `Z` is at most `R` on `S j`, then on `S j` the level
`j` of the log tower is Hermitian and `Ūʲ(U) = exp (i levelLogCN Z j)`. Nothing is asked of `U`
or `Z` off `S K`. -/
theorem exists_levelFieldN_apply_eq_exp_levelLogCN_of_eqOn :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N] (K : ℕ)
      (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)),
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ l ∈ S K, star (Z l) = Z l) →
      (∀ l ∈ S K, (U l : A) = NormedSpace.exp (I • Z l)) →
      (∀ j ≤ K, ∀ l ∈ S j, ‖levelLogCN A L N K Z j l‖ ≤ R) →
      ∀ j ≤ K, ∀ l ∈ S j, star (levelLogCN A L N K Z j l) = levelLogCN A L N K Z j l ∧
        (levelFieldN A L N K U j l : A) = NormedSpace.exp (I • levelLogCN A L N K Z j l) := by
  obtain ⟨R, hR, H⟩ := exists_torusBlockAverageMap_apply_eq_exp_coarseLogC_of_readLinks
    (ι := ι) A L
  refine ⟨R, hR, fun N _ K S hS U Z hZs hU hb j hj ↦ ?_⟩
  induction hj using Nat.decreasingInduction with
  | self =>
    intro l hl
    rw [levelLogCN_self, levelFieldN_self]
    exact ⟨hZs l hl, hU l hl⟩
  | of_succ j hjK ih =>
    intro c hc
    rw [levelLogCN_of_lt Z hjK, levelFieldN_succ U hjK]
    exact H (towerSize L N j) (levelLogCN A L N K Z (j + 1)) (levelFieldN A L N K U (j + 1)) c
      (fun l hl ↦ (ih l (hS j hjK c hc l hl)).1)
      (fun l hl ↦ hb (j + 1) hjK l (hS j hjK c hc l hl))
      (fun l hl ↦ (ih l (hS j hjK c hc l hl)).2)

variable (A L) in
/-- Said first: the carrier's averaged fields `levelFieldN` (a READING of the print's `Ūⁿ`) and
the log tower `levelLogCN`, at a field HERMITIAN on the fine links of the family; the curl-aware
ball (links at most `η t`, curls at most `η² t`, the plain lattice curl where CMP 99b (3.35),
A.md:289, PDF p. 396, has `∇^η`) ON A REGION of sites `Rg K` only, in the place of (3.35) per cube
(the print bounds the field of the cube on the cube only); `L^K η ≤ 1`; the constants depend on
`d`, `L` and the colour algebra only and are chosen before the volume, the depth, the spacing,
the region, the family and the fields. That the family of a link lies in a cube of (3.35) is not
proved here.

**The two towers agree on a read-closed family, from the curl-aware ball on a region**: for
`L ≥ 2` there are `r > 0` and `C ≥ 0` such that for every family of regions `Rg` closed under the
reading of one step (sites within `R + 2` of the centre of the block of a site of `Rg j` lie in
`Rg (j + 1)`, `R = coarsePlaquetteRadius`), every read-closed family `S` of links based in `Rg`,
every fine field `Z` Hermitian on `S K` whose links based in `Rg K` or one step above it are at
most `η t` and whose curls based in `Rg K` are at most `η² t`, `t ≤ r`, and every unitary `U`
equal to `exp (i Z)` on `S K`: on `S j`, `j ≤ K`, `‖levelLogCN Z j‖ ≤ C t L^{K-j} η`, the level is
Hermitian and `Ūʲ(U) = exp (i levelLogCN Z j)`. -/
theorem exists_levelFieldN_apply_eq_exp_levelLogCN_of_region (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      (∀ j < K, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)),
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      (∀ j ≤ K, ∀ l ∈ S j, l.site ∈ Rg j) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (t : ℝ), 0 < t → t ≤ r →
      (∀ l ∈ S K, star (Z l) = Z l) →
      (∀ l ∈ S K, (U l : A) = NormedSpace.exp (I • Z l)) →
      (∀ l ∈ regionLinks (towerSize L N K) (Rg K), ‖Z l‖ ≤ η * t) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Rg K →
        ‖curlC (Pi.single · 1) Z p‖ ≤ η ^ 2 * t) →
      ∀ j ≤ K, ∀ l ∈ S j,
        ‖levelLogCN A L N K Z j l‖ ≤ C * t * ((L : ℝ) ^ (K - j) * η) ∧
        star (levelLogCN A L N K Z j l) = levelLogCN A L N K Z j l ∧
        (levelFieldN A L N K U j l : A) = NormedSpace.exp (I • levelLogCN A L N K Z j l) := by
  obtain ⟨R, hR, HI⟩ := exists_levelFieldN_apply_eq_exp_levelLogCN_of_eqOn (ι := ι) A L
  obtain ⟨rS, hrS, CS, hCS, HS⟩ := exists_norm_regionLevelLogC_apply_le (ι := ι) A L hL
  refine ⟨min rS (R / (CS + 1)), lt_min hrS (by positivity), CS, hCS,
    fun N _ hN K η hη hσ Rg hRg S hS hSR U Z t ht htr hZs hU hZl hZc ↦ ?_⟩
  have htS : t ≤ rS := htr.trans (min_le_left _ _)
  have htR : t ≤ R / (CS + 1) := htr.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hσj (j : ℕ) : (L : ℝ) ^ (K - j) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ
  have hbd : ∀ j ≤ K, ∀ l ∈ S j,
      ‖levelLogCN A L N K Z j l‖ ≤ CS * t * ((L : ℝ) ^ (K - j) * η) := by
    intro j hj l hl
    have h := HS N Rg hN K ⟨j, Nat.lt_succ_of_le hj⟩ ⟨l.site, hSR j hj l hl⟩
      (fun j' _ hj'K ↦ hRg j' hj'K) η hη (hσj j) Z t ht htS hZl hZc
    have e := regionLevelLogC_apply_of_mem Rg K ⟨j, Nat.lt_succ_of_le hj⟩
      (fun j' _ hj'K ↦ hRg j' hj'K) Z l (hSR j hj l hl)
    rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj), ← e]
    exact h.2 l (hSR j hj l hl)
  have hCR : CS * t ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left htR hCS
    have h2 : CS * (R / (CS + 1)) ≤ R := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hR.le]
    linarith
  have hbR : ∀ j ≤ K, ∀ l ∈ S j, ‖levelLogCN A L N K Z j l‖ ≤ R := by
    intro j hj l hl
    have h1 := hbd j hj l hl
    have h2 : CS * t * ((L : ℝ) ^ (K - j) * η) ≤ CS * t :=
      mul_le_of_le_one_right (by positivity) (hσj j)
    linarith
  intro j hj l hl
  exact ⟨hbd j hj l hl, HI N K S hS U Z hZs hU hbR j hj l hl⟩

end Family

end LatticeGauge
