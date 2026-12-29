/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompareLocal

/-!
# One step of the block-sum average near the flat field, in the domination form

Said first: the objects are the carrier's one-step block-sum averages `stepBlockSumAverage` over
the block average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of the
one-step `Q(V₀)` of CMP 98 (1985), 17, (124) over (42)). The remainder is measured against the
FLAT average `Q^B(1)` in a frame where the links of the two blocks are within `ε` of `1`, not
against the transported main term `Q_{V₀}` of (125): weaker than (139) in that hypothesis. The set
`R(c)` of the links with both end points in the two blocks of the coarse link `c` is the carrier's
reading of the bonds of `B(c-) ∪ B(c+)` of (140); `stepBlockSumConst` depends on the colour
algebra ("`C₁'` depends on `d` and `L`" is PART).

This is the first step of CMP 98 (146)–(147) (extract D.md:311–317): the print derives the entry
bound (147) from the DOMINATION induction (143)–(145) (D.md:287–299), whose one-step input is
the second inequality of (139), `|Q''(V₀) A| ≤ C₁' L² α₀ Q'' |A|`,
`(Q'' A)_c = ∑_{b ∈ B(c-) ∪ B(c+)} L^{-d} A_b` (extract D.md:263, :269). The compiled supremum form
(`norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop`) gives it by linearity over `R(c)`:

* `stepBlockSumAverage_single_apply_eq_zero`: the support: a row `c` does not read an elementary
  field `δ_l X` with `l ∉ R(c)`, at every background and every contour choice;
* `norm_stepBlockSumAverage_single_sub_one_le_of_pair_of_loop`: the entries of the remainder,
  `‖(Q^B(W) - Q^B(1)) (δ_l X) (c)‖ ≤ C_B (δ + ε) ‖X‖`;
* `norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop`: THE DOMINATION,
  `‖(Q^B(W) - Q^B(1)) Y (c)‖ ≤ C_B (δ + ε) ∑_{l ∈ R(c)} ‖Y l‖ = C_B (δ + ε) L^d (Q'' ‖Y‖)(c)`.

The induction (143)–(145) along the tower, the composition inequalities (142) and the bounds (146),
(147) are compiled in other files of the carrier: the induction
`norm_towerBlockSumAverageNormalized_le_of_step`, (143) under the global (52)
`norm_towerBlockSumAverageNormalized_le`, (146) and (147) at level `0`
`norm_towerBlockSumAverageNormalized_zero_le` and `norm_towerBlockSumAverageNormalized_single_le`
(file `BlockSumBound`); (142) and the two counts after (144) (extract D.md:295)
`blockPairSum_towerPairMajorant_le`, `torusLineAverage_towerPairMajorant_le` and
`blockPairSum_towerLineMajorant_le` (file `BlockSumMajorantTower`); (143), (146), (147) at a row of
a layer `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_frame` and
`Multiscale.norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer_frame` (file
`MultiscaleRowFrame`). This file gives a one-step input in the domination form. -/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V₀)`
of CMP 98 (124) over (42)); the support of (124), at every background and every contour choice.

**A row does not read the elementary fields away from its two blocks**: if a fine link `l` does
not have both end points in the two blocks of the coarse link `c`, then
`Q^B(W) (Pi.single l X) (c) = 0`. -/
theorem stepBlockSumAverage_single_apply_eq_zero {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : ¬ (torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)))
    (X : selfAdjoint A) : stepBlockSumAverage F W (Pi.single l X) c = 0 := by
  have h : stepBlockSumAverage F W (Pi.single l X) c = stepBlockSumAverage F W 0 c :=
    stepBlockSumAverage_congr hF fun l' h1 h2 ↦ by
      have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
      rw [Pi.single_apply, ite_eq_right hne, Pi.zero_apply]
  rw [h, map_zero, Pi.zero_apply]

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V₀)`
of CMP 98 (124), (139) over (42)); against the flat average in a frame where the links of the two
blocks are within `ε` of `1` (not against the transported main term (125)); `stepBlockSumConst`
depends on the colour algebra.

**The entries of the one-step remainder**: under the hypotheses of
`norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop`, for every fine link `l` and `X`,
`‖Q^B(W) (Pi.single l X) (c) - Q^B(1) (Pi.single l X) (c)‖ ≤ stepBlockSumConst (δ + ε) ‖X‖`. -/
theorem norm_stepBlockSumAverage_single_sub_one_le_of_pair_of_loop
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (l : LatticeLink (ι → ZMod (L * M)) ι) (X : selfAdjoint A) :
    ‖(stepBlockSumAverage contourFamily W (Pi.single l X) c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single l X) c : A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * ‖X‖ :=
  norm_stepBlockSumAverage_sub_one_le_of_pair_of_loop hδ hδρ c hloop hε (Pi.single l X)
    fun l' ↦ by
      rw [Pi.single_apply]
      split_ifs <;> simp

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V₀)` of
CMP 98 (124), (139)–(140) over (42)); the remainder against the flat average `Q^B(1)` in a frame
where the links of the two blocks are within `ε` of `1` (weaker than (139), whose remainder is
against the transported main term `Q_{V₀}` (125) and whose hypothesis is the plaquette bound of
(109) only, extract D.md:9); `R(c)`, the links with both end points in the two blocks of `c`, is the
carrier's reading of the bonds of `B(c-) ∪ B(c+)`; `stepBlockSumConst` depends on the colour
algebra.

**One step of the block-sum average near the flat field, in the domination form** (the second
inequality of CMP 98 (139), extract D.md:263, with `Q''` of (140), D.md:269): if every loop of the
double-contour average of `c` from the centre of its block is within `(2 (d + 1) L)² δ` of `1`,
`δ < stepCompareRadius`, and the links of `R(c)` are within `ε` of `1`, then for every field `Y`,
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) ∑_{l ∈ R(c)} ‖Y l‖`, i.e.
`C_B (δ + ε) L^d (Q'' ‖Y‖)(c)`. -/
theorem norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          Y c : A)‖ ≤
      stepBlockSumConst ι A L * (δ + ε) *
        ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
          torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖Y l‖ := by
  set R := univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
    torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
    torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _)) with hR
  set Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A :=
    ∑ l ∈ R, Pi.single l (Y l) with hY'
  have hYY : ∀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      stepBlockSumAverage contourFamily V Y c = stepBlockSumAverage contourFamily V Y' c :=
    fun V ↦ stepBlockSumAverage_congr isContourChoice_contourFamily fun l h1 h2 ↦ by
      rw [hY', Finset.sum_apply, Finset.sum_pi_single,
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)]
  set D : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →ₗ[ℝ] selfAdjoint A :=
    LinearMap.proj c ∘ₗ (stepBlockSumAverage contourFamily W -
      stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))
    with hD
  have hDa : ∀ Z, ‖D Z‖ = ‖(stepBlockSumAverage contourFamily W Z c : A) -
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
        Z c : A)‖ := fun Z ↦ rfl
  rw [hYY W, hYY 1, ← hDa, hY', map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [hDa]
  exact norm_stepBlockSumAverage_single_sub_one_le_of_pair_of_loop hδ hδρ c hloop hε l (Y l)

end Step

end LatticeGauge
