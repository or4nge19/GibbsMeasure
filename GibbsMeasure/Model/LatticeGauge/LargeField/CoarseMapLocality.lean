/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality

/-!
# The linearised corrected average on the retained rows reads only the links meeting `Ω₀`

The coarse part of the quadratic form of the background problem on `Ω₀` (T. Bałaban, CMP 102
(1985), 277; CMP 99 (1985), 389, (3.13)–(3.15)) is built from the linear maps `P_i(U)`
(`towerBlockSumAverageNormalized`), the derivative at `0` of the corrected nonlinear average of
CMP 98 (1985), 17, (89)–(92) with both contour normalisers (`exists_hasFDerivAt_towerNewCoord_smul`
in `NewAverage`), on the rows of level `i` with an end point in `Λ_{K-i}` (the retained bonds,
`retainedBonds`, satisfy this). On a domain sequence with separation `ϱ ≥ L` (CMP 99 (1.4)):

* `towerBlockSumAverageNormalized_apply_congr_of_meets`: such a row of `P_i(U)` reads only the
  fine links meeting `Ω₀` (an end point in `Ω₀`): at level `i = K` it is the identity on a link
  meeting `Ω₀`; above it the row reads only links with both end points in the two blocks of the
  row (`towerBlockSumAverage_apply_congr_of_towerIndex`), and these lie in `Ω₀`
  (`mem_zero_of_towerIndex_eq_or_eq_add_single`).
* `towerBlockSumAverageNormalized_apply_eq_zero_of_meets`: hence `P_i(U) z = 0` on these rows for
  every `z` vanishing on the links meeting `Ω₀` (research note rs75 (2.5), `P_j z = 0` for
  `e* z = 0`), at every background, every contour choice, every depth and volume: the coarse-mass
  term of the exterior residual (rs75 (2.3)) vanishes before any estimate, and `P = P e e*`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **A retained row of the linearised corrected average reads only the links meeting `Ω₀`**
(rs75 (2.5), `P_i = P_i e e*`): on a domain sequence with separation `ϱ ≥ L`, for a bond `b` of
level `i ≤ K` with an end point in `Λ_{K-i}`, at every background `U` and for every contour
choice, two fine fields equal on the links with an end point in `Ω₀` have the same row `b` of
`P_i(U) = L^{-(K-i)} Q^B_i(U)`. -/
theorem towerBlockSumAverageNormalized_apply_congr_of_meets
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hiK : i ≤ K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i)
    {Y Y' : FineField ι A L N K}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0 → Y l = Y' l) :
    towerBlockSumAverageNormalized F U i Y b = towerBlockSumAverageNormalized F U i Y' b := by
  rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Pi.smul_apply, Pi.smul_apply]
  congr 1
  rcases eq_or_lt_of_le hiK with rfl | hlt
  · rw [towerBlockSumAverage_self]
    refine h b ?_
    rcases hb with hb | hb
    · exact Or.inl ((mem_levelSites_towerIndex_iff hΩ le_rfl b.site).1
        (by rw [towerIndex_self]; exact hb)).1
    · exact Or.inr ((mem_levelSites_towerIndex_iff hΩ le_rfl _).1
        (by rw [towerIndex_self]; exact hb)).1
  · have hmem (z : ι → ZMod (towerSize L N K))
        (hz : towerIndex L N K i z ∈ ({b.site, b.site + Pi.single b.dir 1} : Finset _)) :
        z ∈ Ω 0 := by
      refine mem_zero_of_towerIndex_eq_or_eq_add_single hΩ hϱ hlt hb ?_
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
    exact towerBlockSumAverage_apply_congr_of_towerIndex hF U hiK b fun l h1 _ ↦
      h l (Or.inl (hmem _ h1))

/-- **The linearised corrected average annihilates the exterior directions on the retained rows**
(research note rs75 (2.5), `P_j z = 0` for `e* z = 0`): on a domain sequence with separation
`ϱ ≥ L`, a fine field vanishing on every link with an end point in `Ω₀` has row `b` of
`P_i(U)` equal to zero for every bond `b` of level `i ≤ K` with an end point in `Λ_{K-i}`, at
every background `U` and for every contour choice. -/
theorem towerBlockSumAverageNormalized_apply_eq_zero_of_meets
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hiK : i ≤ K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b.site ∈ levelSites L N K Ω i ∨ b.target (Pi.single · 1) ∈ levelSites L N K Ω i)
    {z : FineField ι A L N K}
    (hz : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0 → z l = 0) :
    towerBlockSumAverageNormalized F U i z b = 0 := by
  rw [towerBlockSumAverageNormalized_apply_congr_of_meets hF hΩ hϱ U hiK hb (Y' := 0) hz,
    map_zero, Pi.zero_apply]

end LatticeGauge
