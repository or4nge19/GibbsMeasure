/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare

/-!
# The one-step comparison near the flat field, from the field near the block only

Said first: the objects are the carrier's one-step block-sum average `stepBlockSumAverage
contourFamily` and its averaged link `torusBlockAverageMap`, over the block average (0.4) of
T. Bałaban, CMP 109 (1987), with the contour family: a READING of the print's one-step `Q(V₀)` of
CMP 98 (1985), 17, (124), (139), which is over (42). The bounds are in the supremum norm (the
print's (139)–(140) and CMP 99 (1985), 389, (3.79) are dominations `O(1) sup |B| Q'' |B'|`); the
constant `stepBlockSumConst` depends on `d`, `L` and the colour algebra ("of `d` and `L` only" is
PART).

The one-step comparison `norm_stepBlockSumAverage_sub_one_le_of_pair` (and
`norm_stepBlockSumAverage_sub_one_le_of_le`) assumes EVERY plaquette of the background small. Its
proof reads that hypothesis only through the loops of the double-contour average of the coarse
link `c` from the centre of its block (in the root comparison and in the averaged link). This file
states the comparison under that local hypothesis: the form of the locality remark of CMP 98, after
(53) (extract B.md:141, "it is enough to assume (52) for `p ⊂ B^k(x) ∪ ⋯`") at one step.

* `norm_torusBlockAverageMap_sub_one_le_of_loop`: the averaged link is within `π / 2 η + L a` of
  `1` if the loops of `c` are within `η` and the straight transport within `a` of `1` (the loop form
  of `norm_torusBlockAverageMap_sub_one_le_of_near`; no volume hypothesis);
* `norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop`: the one-step comparison from the loops of
  `c` (within `(2 (d + 1) L)² δ`) and the links of the two blocks of `c`;
* `norm_stepBlockSumAverage_sub_one_le_of_pair_of_near`: the same from the plaquettes within
  `2 (d + 1) L + 1` of the centre of the block of `c`;
* `norm_stepBlockSumAverage_sub_one_le_of_le_of_near`: the form of
  `norm_stepBlockSumAverage_sub_one_le_of_le` with those plaquettes only.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero M] in
/-- Said first: about the carrier's averaged link `torusBlockAverageMap` (the block average (0.4) of
CMP 109, a READING of the print's average over CMP 98 (42)); no colour-algebra dependence.

**One averaging step from the loops of the coarse link**: if every loop of the double-contour
average of `c` from the centre of its block is within `η` of `1` and the `L` links of the straight
transport along `c` are within `a` of `1`, the coarse link is within `π / 2 η + L a` of `1`.
Nothing is assumed on the field away from those loops and that path. -/
theorem norm_torusBlockAverageMap_sub_one_le_of_loop
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (c : LatticeLink (ι → ZMod M) ι)
    {η a : ℝ}
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ η)
    (hlink : ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M c.site)
      (List.replicate L (c.dir, true)), ‖((V l : unitary A) : A) - 1‖ ≤ a) :
    ‖((torusBlockAverageMap L M V c : unitary A) : A) - 1‖ ≤ π / 2 * η + L * a := by
  have hL : 0 < L := NeZero.pos L
  have hY := norm_blockAverageGenerator_le_of_loop (e := fun μ ↦ Pi.single μ (1 : ZMod (L * M)))
    (U := V) hL (torusBlockCenter L M c.site) c.dir hloop
  have hS := norm_pathHolonomy_sub_one_le hlink
  rw [List.length_replicate] at hS
  rw [torusBlockAverageMap, blockAverage]
  have h3 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le
    (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V
      (torusBlockCenter L M c.site) c.dir⟩)
    (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)))
    1
  rw [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h3
  refine h3.trans (add_le_add ?_ hS)
  exact (Unitary.norm_expUnitary_sub_one_le _).trans hY

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's
`Q(V₀)` of CMP 98 (124), (139) over (42)); the supremum form, not the domination of (139)–(140);
`stepBlockSumConst` depends on the colour algebra ("of `d` and `L` only" is PART). STRONGER in the
hypothesis than `norm_stepBlockSumAverage_sub_one_le_of_pair`: the loops of `c` only, not every
plaquette, and no volume hypothesis.

**One step of the block-sum average near the flat field, from the loops of the coarse link** (the
remainder `Q''(V₀)` of CMP 98 (124), (139); the locality remark after (53), extract B.md:141, at
one step): if every loop of the double-contour average of `c` from the centre of its block is
within `(2 (d + 1) L)² δ` of `1`, `δ < stepCompareRadius`, and the links with both ends in the two
blocks of `c` are within `ε` of `1`, then for `‖Y‖ ≤ η`
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) η`. -/
theorem norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {δ ε η : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < stepCompareRadius ι A L)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η := by
  have hstr0 (l : LatticeLink (ι → ZMod (L * M)) ι)
      (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true))) :
      ‖((W l : unitary A) : A) - 1‖ ≤ ε :=
    hε l (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).1
      (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).2
  have hbar0 := norm_torusBlockAverageMap_sub_one_le_of_loop (V := W) c hloop hstr0
  rw [stepBlockSumConst]
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  set Cq := stepCompareConst ι A L with hCq
  set y := torusBlockCenter L M c.site with hy
  set e : ι → ι → ZMod (L * M) := (Pi.single · 1) with he
  have hCq0 : 0 ≤ Cq := stepCompareConst_nonneg L
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨0, c.dir⟩)
  have hstr (l : LatticeLink (ι → ZMod (L * M)) ι)
      (hl : l ∈ pathLinks e y (List.replicate L (c.dir, true))) :
      ‖((W l : unitary A) : A) - 1‖ ≤ ε := hstr0 l hl
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hstr ⟨y, c.dir⟩ (by
    rw [mem_pathLinks_replicate_true]
    exact ⟨0, NeZero.pos L, by simp⟩))
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  have hLR : (L : ℝ) ≤ R := by
    rw [hR]
    exact_mod_cast (show L ≤ 2 * (Fintype.card ι + 1) * L by nlinarith)
  -- the root part, from the loops of `c`
  have hq := norm_stepAverageDeriv_sub_linearAverageC_le_of_loop W c hδ hδρ hloop (ε := R * ε)
    (fun t ht k _ ↦ norm_pathHolonomy_take_sub_one_le_of_mem (by
      have h := length_blockLoopWord_le_of_mem ht c.dir
      rw [hR]
      exact_mod_cast h) hε0 (fun l hl ↦ hε l
        (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
        (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2) k)
    (fun k _ ↦ norm_pathHolonomy_take_sub_one_le_of_mem (by simpa using hLR) hε0 hstr k) Y hY
  rw [← coe_stepAverageDeriv_one] at hq
  -- the contour potentials at the two ends
  have hax (z : ι → ZMod M) (hz : z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
      (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n)
      (l : LatticeLink (ι → ZMod (L * M)) ι) (hl : l ∈ pathLinks e (torusBlockCenter L M z) Γ) :
      ‖((W l : unitary A) : A) - 1‖ ≤ ε := by
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    exact hε l (h1 ▸ hz) (h2 ▸ hz)
  have hΛ₀ := norm_stepContourPotential_sub_one_le isContourChoice_contourFamily W hY hη hε0
    c.site (hax c.site (by simp))
  have hΛ₁ := norm_stepContourPotential_sub_one_le isContourChoice_contourFamily W hY hη hε0
    (c.site + Pi.single c.dir 1) (hax _ (by simp))
  rw [← hdL] at hΛ₀ hΛ₁
  -- the averaged link, from the loops of `c`
  have hbar : ‖((torusBlockAverageMap L M W c : unitary A) : A) - 1‖ ≤
      Real.pi / 2 * (R ^ 2 * δ) + L * ε := hbar0
  have hlam : ‖(stepContourPotential contourFamily L M
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y (c.site + Pi.single c.dir 1) : A)‖ ≤
      dL * η := by
    refine norm_contourAverage_le isContourChoice_contourFamily fun n hn Γ hΓ ↦
      (norm_pathHolonomyDeriv_le _ _ Y hY _ Γ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hη
    rw [hdL]
    exact_mod_cast length_le_of_mem_contourFamily hn hΓ
  -- the decomposition
  set Wc := torusBlockAverageMap L M W c
  set a₀ := (stepContourPotential contourFamily L M W Y c.site : A)
  set b₀ := (stepContourPotential contourFamily L M
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c.site : A)
  set a₁ := (stepContourPotential contourFamily L M W Y (c.site + Pi.single c.dir 1) : A)
  set b₁ := (stepContourPotential contourFamily L M
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y (c.site + Pi.single c.dir 1) : A)
  have hexp : (stepBlockSumAverage contourFamily W Y c : A) -
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
        A) = ((stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)) - (a₀ - b₀) +
      (unitaryConj Wc (a₁ - b₁) + (unitaryConj Wc b₁ - b₁)) := by
    rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply,
      AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, coe_gaugeDirection_apply,
      coe_gaugeDirection_apply, torusBlockAverageMap_one, map_sub, unitaryConj_apply,
      unitaryConj_apply]
    simp only [Pi.one_apply, OneMemClass.coe_one, one_mul, star_one, mul_one]
    change _ - (a₀ - (Wc : A) * a₁ * star (Wc : A)) - (_ - (b₀ - b₁)) = _
    noncomm_ring
  rw [hexp]
  have hconj := norm_unitaryConj_sub_le Wc b₁
  calc ‖((stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)) - (a₀ - b₀) +
        (unitaryConj Wc (a₁ - b₁) + (unitaryConj Wc b₁ - b₁))‖
      ≤ ‖(stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)‖ + ‖a₀ - b₀‖ +
          (‖a₁ - b₁‖ + 2 * ‖(Wc : A) - 1‖ * ‖b₁‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans le_rfl) ?_)
        refine (norm_add_le _ _).trans (add_le_add (norm_unitaryConj_apply _ _).le hconj)
    _ ≤ Cq * (δ + R * ε) * η + 2 * dL ^ 2 * ε * η +
          (2 * dL ^ 2 * ε * η + 2 * (Real.pi / 2 * (R ^ 2 * δ) + L * ε) * (dL * η)) := by
        gcongr
    _ ≤ (Cq * (1 + R) + 4 * dL ^ 2 + 2 * dL * (Real.pi / 2 * R ^ 2 + L)) * (δ + ε) * η := by
        have h1 : δ + R * ε ≤ (1 + R) * (δ + ε) := by nlinarith
        have h2 : Real.pi / 2 * (R ^ 2 * δ) + L * ε ≤ (Real.pi / 2 * R ^ 2 + L) * (δ + ε) := by
          have : 0 ≤ Real.pi / 2 * R ^ 2 * ε + L * δ := by positivity
          nlinarith
        have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCq0 hη)
        have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg zero_le_two hdL0) hη)
        have h3 : 4 * dL ^ 2 * ε * η ≤ 4 * dL ^ 2 * (δ + ε) * η := by
          have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * dL ^ 2) hδ) hη
          nlinarith
        nlinarith

/-- Said first: about the carrier's one-step block-sum average (a READING, see
`norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop`); the supremum form; `stepBlockSumConst`
depends on the colour algebra. STRONGER in the hypothesis than
`norm_stepBlockSumAverage_sub_one_le_of_pair`: the plaquettes near the block of `c` only.

**One step near the flat field, from the plaquettes near the block** (CMP 98 (124), (139) with the
locality remark after (53), extract B.md:141, at one step): on the torus `(ℤ/LM)^ι`,
`L M ≥ 2 (2 (d + 1) L + 1)`, if the plaquettes within `2 (d + 1) L + 1` of the centre of the block
of `c` are within `δ < stepCompareRadius` of `1` and the links with both ends in the two blocks of
`c` within `ε` of `1`, then for `‖Y‖ ≤ η`
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) η`. -/
theorem norm_stepBlockSumAverage_sub_one_le_of_pair_of_near
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {δ ε η : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < stepCompareRadius ι A L)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M) (c : LatticeLink (ι → ZMod M) ι)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η :=
  norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop hδ hδρ c
    (fun _ ht ↦ norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ _ hRM hW c.dir ht) hε Y
    hY

/-- Said first: about the carrier's one-step block-sum average (a READING, see
`norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop`); the supremum form; `stepBlockSumConst`
depends on the colour algebra. STRONGER in the hypothesis than
`norm_stepBlockSumAverage_sub_one_le_of_le`: the plaquettes near the block of `c` only.

**One step near the flat field, reading only the two blocks, from the plaquettes near the block**:
under the hypotheses of `norm_stepBlockSumAverage_sub_one_le_of_le` with the plaquette bound `δ`
only on the plaquettes within `2 (d + 1) L + 1` of the centre of the block of `c`, if `‖B‖ ≤ η` on
the links with both ends in the two blocks of `c`, then
`‖Q^B(W) B (c) - Q^B(1) B (c)‖ ≤ stepBlockSumConst (δ + ε) η`. -/
theorem norm_stepBlockSumAverage_sub_one_le_of_le_of_near
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ ε η : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    (c : LatticeLink (ι → ZMod M) ι)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusDist l.site (torusBlockCenter L M c.site) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    {B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} (hη : 0 ≤ η)
    (hB : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖B l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W B c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) B c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η := by
  classical
  set S : Finset (ι → ZMod M) := {c.site, c.site + Pi.single c.dir 1} with hS
  set B' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A := fun l ↦
    if torusBlockIndex L M l.site ∈ S ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    then B l else 0 with hB'
  have hBB' : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site ∈ S →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S → B l = B' l := fun l h1 h2 ↦ by
    simp only [hB', ite_eq_left (And.intro h1 h2)]
  have hB'η : ∀ l, ‖B' l‖ ≤ η := fun l ↦ by
    by_cases h : torusBlockIndex L M l.site ∈ S ∧
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    · simp only [hB', ite_eq_left h]
      exact hB l h.1 h.2
    · simp only [hB', ite_eq_right h, norm_zero]
      exact hη
  rw [stepBlockSumAverage_congr isContourChoice_contourFamily hBB',
    stepBlockSumAverage_congr isContourChoice_contourFamily (W := 1) hBB']
  exact norm_stepBlockSumAverage_sub_one_le_of_pair_of_near hδ hδρ hRM c hW (fun l h1 _ ↦ hε l
    ((torusDist_torusBlockCenter_le_of_mem_pair h1).trans (by
      exact_mod_cast (show (Fintype.card ι + 1) * L ≤ 2 * (Fintype.card ι + 1) * L by
        nlinarith)))) B' hB'η

end Step

end LatticeGauge
