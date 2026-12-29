/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanThreshold
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OperatorNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMeanSL

/-!
# The first-branch test of the block average for `SU(2)`

The first branch of the real one-step map `𝓜` is taken on the small-field set `S_c(ω)` of the
coarse bond `c`. Three sources print this test:

* [CA] (`theorem_0_complete_account_raw_I.tex` @5d883a6, I:L815–817): the normalised
  Hilbert–Schmidt norm of `U(∂p) - 1` below `ω` on the plaquettes of the double block
  (`doubleBlockSmallSet`);
* YM3 (`YM3/YM3_main.tex` @5d883a6, L964–973 with the operator norm of L824, `ω_M = 1/(200 L²)`,
  (I-3-34)): the same set at the operator norm (`doubleBlockSmallSetOf … ‖·‖`);
* BA (`YM4/BA/YM4_BA.tex` @58f1e2e, L374–377): "every physical fine plaquette with all its
  vertices in the projected `D_c` has defect `‖U(∂p) − I‖ < 1/(200L²)`", `D_c = B(c₋) ∪ B(c₊)`,
  the operator norm (L194), including the plaquettes that close around the shortest period.

The carrier's set quantifies over the plaquettes of the fine torus whose corners all lie in the
union of the two blocks of `c` on the torus: this is BA's projected double block, wrap-around
plaquettes included. For `g ∈ SU(2)`, `(g - 1)⋆(g - 1) = (2 - tr g) • 1`, so the normalised
Hilbert–Schmidt norm of `g - 1` is its operator norm (`Matrix.norm_sub_one_eq_sqrt_fin_two`).
Hence:

* `doubleBlockSmallSet_eq_doubleBlockSmallSetOf_norm_fin_two`: for `SU(2)` the three tests are
  one set, at every `ω` and every dimension;
* `mem_doubleBlockSmallSet_meanThreshold_iff_fin_two`: at `ω_M` it is BA's printed test.

BA's analytic path formula (eq:avg-map, L379–385) on the row chart "contour diameters less than
`1/40` and `max_x ‖Z_x − I‖ < 1`" (L386–388) is the carrier's `complexBlockAverage` on
`complexBlockAverageDomain` (YM3 (I-3-53)), with BA's contour mean (lem:avg-mean, L260–277,
radii `1/40 → 1/10`, maximum `≤ 4d`) the mean `lieExpMean ⊤` of `complexContourMean` at the
printed constants (`NormedSpace.exists_units_lieExpMean_top`,
`NormedSpace.eq_lieExpMean_top_of_sum_seriesLog_eq_zero`). On `S_c(ω)`, `0 < ω ≤ ω_M`, `d ≤ 3`,
the carrier's real map is that formula (YM3-MEAN-ID (v), YM3 L1118–1120):

* `coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two`: the Lie-mean `𝓜`
  `lieMeanExtendedBlockAverageMap` (the means in `sl(2, ℂ)`, the reversed contours at `x'`,
  intrinsic logarithms) equals
  `complexBlockAverage` of the field read as units — through
  `complexContourMean_toUnits_eq_contourLieMean_sl_fin_two` (the means agree),
  `ringInverse_complexContourMean_toUnits_fin_two` (the mean of the reversed contours is the
  inverse of the mean), `complexBlockLoop_toUnits_eq_lieMeanBlockLoop_fin_two` (the loops agree)
  and `seriesLog_complexBlockLoop_toUnits_fin_two` (`log = i log_G` on loops within `7/200` of
  `1`).

So BA's first real rule and the carrier's branch (a) are one map on `S_c(ω_M)` for `SU(2)`,
`d ≤ 3`. NOT here: `d = 4` (BA's dimension; the carrier's threshold witness
`isLieMeanThreshold_fin_two_of_le_meanThreshold` needs `d ≤ 3`) and BA's rules two and three
(L389–401) against the carrier's branches (b), (c) (Divergences DEF-AVERAGE-BRANCH).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **For `SU(2)` the small-field sets of [CA], YM3 and BA are one set**: the normalised
Hilbert–Schmidt test of [CA] (I:L815–817) and the operator-norm test of YM3 (L964–973) and BA
(L374–377) on the plaquettes with all corners in the double block of `c`. -/
theorem doubleBlockSmallSet_eq_doubleBlockSmallSetOf_norm_fin_two (ω : ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    doubleBlockSmallSet (Fin 2) L N ω c =
      doubleBlockSmallSetOf (Fin 2) L N (fun Y ↦ ‖Y‖) ω c := by
  rw [doubleBlockSmallSet_eq_doubleBlockSmallSetOf]
  ext U
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  beta_reduce
  rw [Matrix.norm_sub_one_eq_sqrt_fin_two (plaquetteHolonomy (Pi.single · 1) U p).2]

/-- **BA's first-branch test** (YM4_BA L374–377) at `ω_M = 1/(200 L²)` is the carrier's
`S_c(ω_M)` for `SU(2)`: every plaquette with all its corners in the double block of `c` has
`‖U(∂p) − 1‖ < 1/(200 L²)` in the operator norm. -/
theorem mem_doubleBlockSmallSet_meanThreshold_iff_fin_two (c : LatticeLink (ι → ZMod N) ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U ∈ doubleBlockSmallSet (Fin 2) L N (LargeField.meanThreshold L) c ↔
      ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        p.corners (Pi.single · 1) ⊆
            {x | torusBlockIndex L N x = c.site ∨
              torusBlockIndex L N x = c.target (Pi.single · 1)} →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / (200 * (L : ℝ) ^ 2) := by
  rw [doubleBlockSmallSet_eq_doubleBlockSmallSetOf_norm_fin_two]
  rfl

section Agreement

open NormedSpace

/-- The `2 × 2` complex matrices. -/
local notation "𝕄₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {N : ℕ}

omit [Fintype ι] in
/-- The transports of an `SU(2)` field read as units are the unitary transports. -/
theorem coe_pathHolonomy_toUnits_toUnitaryField
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    ((pathHolonomy (Pi.single · 1) (fun l ↦ Unitary.toUnits (toUnitaryField U l)) x w :
        (𝕄₂)ˣ) : 𝕄₂) =
      ((pathHolonomy (Pi.single · 1) (toUnitaryField U) x w : unitary (𝕄₂)) : 𝕄₂) :=
  (congrArg Units.val (map_pathHolonomy (toUnitaryField U) (Unitary.toUnits :
    unitary (𝕄₂) →* (𝕄₂)ˣ) x w)).symm

omit [Fintype ι] in
/-- The inverse transports of an `SU(2)` field read as units are the unitary inverses. -/
theorem coe_pathHolonomy_toUnits_toUnitaryField_inv
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    ((((pathHolonomy (Pi.single · 1) (fun l ↦ Unitary.toUnits (toUnitaryField U l)) x w)⁻¹ :
        (𝕄₂)ˣ)) : 𝕄₂) =
      (((pathHolonomy (Pi.single · 1) (toUnitaryField U) x w)⁻¹ : unitary (𝕄₂)) : 𝕄₂) :=
  (congrArg (fun v ↦ ((v⁻¹ : (𝕄₂)ˣ) : 𝕄₂)) (map_pathHolonomy (e := (Pi.single · 1))
    (toUnitaryField U) (Unitary.toUnits : unitary (𝕄₂) →* (𝕄₂)ˣ) x w)).symm

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The averaged contour variable of an `SU(2)` field of small diameter is its Lie mean in
`sl(2, ℂ)`** (`Matrix.lieExpMean_sl_eq_lieExpMean_top_of_norm_sub_le`). -/
theorem complexContourMean_toUnits_eq_contourLieMean_sl_fin_two
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (y : ι → ZMod (L * N)) (m : ι → ℤ)
    (hd : ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) y j :
      unitary (𝕄₂)) : 𝕄₂) - pathHolonomy (Pi.single · 1) (toUnitaryField U) y k‖ ≤ 3 / 800) :
    complexContourMean (Pi.single · 1) (fun l ↦ Unitary.toUnits (toUnitaryField U l)) y m =
      contourLieMean (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1)
        (toUnitaryField U) y m := by
  have hpi : (Fintype.card (Fin 2) : ℝ) < 20 * Real.pi := by
    rw [Fintype.card_fin]
    push_cast
    linarith [Real.pi_gt_three]
  rw [complexContourMean_toUnits]
  exact (Matrix.lieExpMean_sl_eq_lieExpMean_top_of_norm_sub_le
    (fun _ ↦ coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U _ _) hpi
    (by norm_num : (3 / 800 : ℝ) ≤ 1 / 100) hd).symm

/-- **The averaged contour variable at `⊤` of a small `SU(2)` family is unitary.** -/
theorem contourLieMean_top_mem_unitary_fin_two
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (y : ι → ZMod (L * N)) (m : ι → ℤ)
    (hd : ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) y j :
      unitary (𝕄₂)) : 𝕄₂) - pathHolonomy (Pi.single · 1) (toUnitaryField U) y k‖ ≤ 3 / 800) :
    contourLieMean (⊤ : Submodule ℂ (𝕄₂)) (Pi.single · 1) (toUnitaryField U) y m ∈
      unitary (𝕄₂) := by
  have hΓ₀ : axialWord (Finset.univ : Finset ι).toList m ∈ contourFamily m :=
    axialWord_mem_contourFamily m
  refine lieExpMean_top_mem_unitary (fun Γ : contourFamily m ↦ pathHolonomy (Pi.single · 1)
    (toUnitaryField U) y Γ) ⟨_, hΓ₀⟩ fun j ↦ ?_
  have hj := hd j ⟨_, hΓ₀⟩
  generalize ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y j : unitary (𝕄₂)) : 𝕄₂) = a
    at hj ⊢
  generalize pathHolonomy (Pi.single · 1) (toUnitaryField U) y (⟨_, hΓ₀⟩ : contourFamily m) = b
    at hj ⊢
  have he : a * star (b : 𝕄₂) - 1 = (a - b) * star (b : 𝕄₂) := by
    rw [sub_mul, Unitary.mul_star_self_of_mem b.2]
  rw [he]
  calc ‖(a - b) * star (b : 𝕄₂)‖ ≤ ‖a - b‖ * ‖star (b : 𝕄₂)‖ := norm_mul_le _ _
    _ = ‖a - b‖ := by rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem b.2), mul_one]
    _ ≤ 1 / 40 := hj.trans (by norm_num)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The inverse of the averaged contour variable at `c₊` is the Lie mean of the reversed
contours** (CMP 109 (0.11) at `G(x', c₊)`): for an `SU(2)` field whose contour family from `y`
has diameter at most `3/800`, `Ring.inverse` of its averaged contour variable is the mean in
`sl(2, ℂ)` of the contours of `contourFamily (-m)` from `y + ∑ m ν e ν`
(`contourLieMean_neg`, `NormedSpace.lieExpMean_top_star_of_norm_sub_le`). -/
theorem ringInverse_complexContourMean_toUnits_fin_two
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (y : ι → ZMod (L * N)) (m : ι → ℤ)
    (hd : ∀ j k : contourFamily m, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) y j :
      unitary (𝕄₂)) : 𝕄₂) - pathHolonomy (Pi.single · 1) (toUnitaryField U) y k‖ ≤ 3 / 800) :
    Ring.inverse (complexContourMean (Pi.single · 1)
        (fun l ↦ Unitary.toUnits (toUnitaryField U l)) y m) =
      contourLieMean (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1)
        (toUnitaryField U) (y + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (-m) := by
  have hpi : (Fintype.card (Fin 2) : ℝ) < 20 * Real.pi := by
    rw [Fintype.card_fin]
    push_cast
    linarith [Real.pi_gt_three]
  have hSUs : ∀ Γ : contourFamily m, star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      y Γ : unitary (𝕄₂)) : 𝕄₂) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun Γ ↦ by
    rw [pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (star (pathHolonomy (Pi.single · 1) U y Γ)).2
  have hds : ∀ j k : contourFamily m, ‖star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
      y j : unitary (𝕄₂)) : 𝕄₂) - star ((pathHolonomy (Pi.single · 1) (toUnitaryField U)
        y k : unitary (𝕄₂)) : 𝕄₂)‖ ≤ 3 / 800 := fun j k ↦ by
    rw [← star_sub, norm_star]
    exact hd j k
  have hA := Matrix.lieExpMean_sl_eq_lieExpMean_top_of_norm_sub_le hSUs hpi
    (by norm_num : (3 / 800 : ℝ) ≤ 1 / 100) hds
  have hB := NormedSpace.lieExpMean_top_star_of_norm_sub_le
    (fun Γ : contourFamily m ↦ pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
    (by norm_num : (3 / 800 : ℝ) ≤ 1 / 100) hd
  have hC := Ring.inverse_unit
    (Unitary.toUnits ⟨_, contourLieMean_top_mem_unitary_fin_two U y m hd⟩)
  rw [contourLieMean_neg, complexContourMean_toUnits]
  exact hC.trans (hB.symm.trans hA.symm)

variable [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The loop of the complex branch is the loop on the Lie means** on `S_c(ω)`, `ω ≤ ω_M`,
`SU(2)`, `d ≤ 3`: `complexBlockLoop` of the field read as units equals `lieMeanBlockLoop` in
`sl(2, ℂ)`. -/
theorem complexBlockLoop_toUnits_eq_lieMeanBlockLoop_fin_two (hd : Fintype.card ι ≤ 3)
    {ω : ℝ} (hω : 0 < ω) (hωM : ω ≤ LargeField.meanThreshold L) {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    complexBlockLoop (Pi.single · 1) L (fun l ↦ Unitary.toUnits (toUnitaryField U l))
        (torusBlockCenter L N c.site) c.dir m =
      lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L
        (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m := by
  obtain ⟨-, -, -, -, hd₁, hdp⟩ := lieMeanBlockLoop_fin_two_of_le_meanThreshold hd hω hωM hU hm
  have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N)) =
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) +
          ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by
    abel
  have h3 := ringInverse_complexContourMean_toUnits_fin_two U _ m hdp
  rw [← hx] at h3
  unfold complexBlockLoop lieMeanBlockLoop
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (complexContourMean_toUnits_eq_contourLieMean_sl_fin_two U _ m hd₁)
    (coe_pathHolonomy_toUnits_toUnitaryField U _ _)) h3)
    (coe_pathHolonomy_toUnits_toUnitaryField_inv U _ _)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **On the loops, `log = i log_G`**: the series logarithm of the loop of the complex branch is
`i` times the intrinsic logarithm of the loop on the Lie means (within `7/200` of `1`;
`Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint`,
`Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`). -/
theorem seriesLog_complexBlockLoop_toUnits_fin_two (hd : Fintype.card ι ≤ 3)
    {ω : ℝ} (hω : 0 < ω) (hωM : ω ≤ LargeField.meanThreshold L) {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
        (fun l ↦ Unitary.toUnits (toUnitaryField U l)) (torusBlockCenter L N c.site) c.dir m) =
      Complex.I • (Matrix.intrinsicLog (lieMeanBlockLoop
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).toSubmodule (Pi.single · 1) L
          (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m) : 𝕄₂) := by
  obtain ⟨-, -, hSU, hb, -⟩ := lieMeanBlockLoop_fin_two_of_le_meanThreshold hd hω hωM hU hm
  rw [complexBlockLoop_toUnits_eq_lieMeanBlockLoop_fin_two hd hω hωM hU hm]
  let w : unitary (𝕄₂) := ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 hSU).1⟩
  have hw1 : (w : 𝕄₂) ≠ -1 := by
    intro h
    have h2 : ‖(w : 𝕄₂) - 1‖ = 2 := by
      rw [h, ← neg_add', norm_neg, ← two_smul ℝ (1 : 𝕄₂), norm_smul, norm_one]
      norm_num
    have h3 : ‖(w : 𝕄₂) - 1‖ ≤ 7 / 200 := hb
    linarith
  have hs := Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint (u := w) (hb.trans (by norm_num))
  have hi := Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two (u := w) hSU hw1
  change seriesLog ℂ (w : 𝕄₂) = Complex.I • (Matrix.intrinsicLog (w : 𝕄₂) : 𝕄₂)
  rw [hs, hi]

/-- **The first branch of the carrier's real map is the complex branch** (YM3-MEAN-ID (v), YM3
L1118–1120: "on `S_c` the real map (I-3-49) is the restriction of the holomorphic (I-3-53)";
BA eq:avg-map L379–385, first real rule L374–388), for `SU(2)`, `d ≤ 3`, `0 < ω ≤ ω_M`: on
`S_c(ω)` the Lie-mean `𝓜` (`lieMeanExtendedBlockAverageMap`: the means in `sl(2, ℂ)`, the
reversed family at `x'`, intrinsic logarithms) is `complexBlockAverage` of the field read as units
(the means at `⊤`, the inverse of the mean at `c₊`, series logarithms). -/
theorem coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two
    (hd : Fintype.card ι ≤ 3) {ω : ℝ} (hω : 0 < ω) (hωM : ω ≤ LargeField.meanThreshold L)
    {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hU : U ∈ doubleBlockSmallSet (Fin 2) L N ω c) :
    (lieMeanExtendedBlockAverageMap ω L N U c : 𝕄₂) =
      (complexBlockAverage L N (fun l ↦ Unitary.toUnits (toUnitaryField U l)) c : 𝕄₂) := by
  rw [coe_lieMeanExtendedBlockAverageMap_of_mem
    (isLieMeanThreshold_fin_two_of_le_meanThreshold hd hω hωM) hU]
  unfold lieMeanBlockAverage complexBlockAverage
  rw [Units.val_mul, coe_expUnit, coe_pathHolonomy_toUnits_toUnitaryField,
    pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary]
  congr 2
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [seriesLog_complexBlockLoop_toUnits_fin_two hd hω hωM hU hm, smul_comm]

end Agreement

end LatticeGauge
