/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerBranch
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryCoveredCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvatureEstimate

/-!
# The local curvature estimate of the complex tower and the chart hypothesis of a step

YM3_main.tex @5d883a6, Proposition I-10-101, local form (L5368–5385): under a bare curvature bound
`|∂U(p) - 1| ≤ α₀ η²` on the bare plaquettes with corners in a set `𝖹`, the iterate satisfies
`|∂𝓜^n U(p) - 1| ≤ 2 α(p) (L^n η)²` at the level-`n` plaquettes whose blocks lie over `𝖹`, and
"for the centered scheme `𝓜^n_m U = 𝓜^n U`, and the small-curvature branch (I-3-49) applies at
every participating bond of every step" (L5356–5358). Here for the complex iterate
(`finestComplexAverage`, the complex branch at every step, L3873–3876) of a real `SU(2)` field,
three directions, and its consequence, part 3 of (II-41-62) and the chart hypothesis (L38915–38934):

* `towerIndex_torusCast_eq_or_of_mem_box`, `castSite_torusCast_mem_of_covered`: the bare points of
  the tower boxes of the bonds of the box of the pair of blocks of a coarse bond `c` lie over the
  two end points of `c`; so the region hypothesis `hΞ` of
  `exists_gaugeTransform_stepBlockField_eq_expField` holds as soon as the bare blocks over both end
  points of `c` lie in `Ξ` ("`V = 𝓜^k 𝐔` on the level-`k` bonds inside `Y`", L38770–38772);
* `mem_domainSites_iff_cubeIndex_towerIndex`, `ConstructionData.covered_of_cubeIndex_mem`: on the
  bare sites of a set `X` of cubes of level `k + 1` (`domainSites`), a coarse bond whose end points
  lie in cubes of `X` is covered;
* `exists_potentialBackgroundRadius` (witness): some `a > 0` satisfies the four bounds of
  eq:potential-background-radius (L38915–38918);
* `norm_plaquetteHolonomy_finestComplexAverage_sub_one_lt_of_covered`: if the bare plaquettes
  with corners in `𝖹` have curvature at most `α L^{-2j}`, `0 < α ≤ c₂^SO`, `j ≤ K`, then for
  `m ≤ j` every covered plaquette of level `K - m` (the bare blocks over its corners in `𝖹`) of the
  complex iterate has curvature `< 2 α L^{2m} L^{-2j}`, with no assumption outside `𝖹`. The real
  tower estimate is YM3-HIST's `norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered`; every
  stage of it lies in the small-field set `S(ω_M)` of the step mean (`2 c₂^SO ≤ ω_M / 2`), so the
  complex and the real iterates agree on the covered bonds
  (`coe_finestComplexAverage_eq_finestAverage_of_covered`);
* `norm_plaquetteHolonomy_stepBlockField_sub_one_le`: **part 3 of (II-41-62)**,
  `|∂V₀ - 1| ≤ 2 L⁻² a` for `V₀ = 𝓜^k U` on the box of the pair of blocks of `c`, from the bare
  bound of the simple domain at level `k + 1` (the curvature hypothesis `hcurv`);
* `exists_gaugeTransform_stepBlockField_eq_expField_of_covered` / `_of_cubeIndex_mem`: **the chart
  hypothesis** at every coarse bond inside the region, `V^h = e^{iã}` on `𝖣_c` with
  `|ã| ≤ 2 (C_Q + 4π) L⁻¹ a ≤ ς_{0,c}`, for `0 < a` below the four radii of
  eq:potential-background-radius; `isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le`
  `_of_covered` / `_of_cubeIndex_mem`: the coefficient bounds of II-41-50 (L38837–38843) there.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The towers of the bonds of a covered coarse bond -/

section Cover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **A point of the box of a pair of blocks lies over one of the two blocks**: if `z ∈ ℤ^ι` lies in
the box `[s w, s w + s - 1 + s e_μ]` of the blocks `w`, `w + e_μ` of side `s = L^{k-i}`, its
reduction on the torus of level `k` has its site of level `i` equal to `w` or to `w + e_μ`. -/
theorem towerIndex_torusCast_eq_or_of_mem_box {k i : ℕ} (hik : i ≤ k)
    {w : ι → ZMod (towerSize L N i)} {μ : ι} {z : ι → ℤ}
    (hz : z ∈ integerBox (blockBoxLow (L ^ (k - i)) w)
      (blockBoxHigh (L ^ (k - i)) w μ (L ^ (k - i)))) :
    towerIndex L N k i (ZMod.torusCast (towerSize L N k) z) = w ∨
      towerIndex L N k i (ZMod.torusCast (towerSize L N k) z) = w + Pi.single μ 1 := by
  classical
  have hs : 0 < L ^ (k - i) := pow_pos (NeZero.pos L) _
  have hT : towerSize L N k = L ^ (k - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hik]
  have hbox : ∀ ν, ((L ^ (k - i) : ℕ) : ℤ) * (w ν).val ≤ z ν ∧
      z ν ≤ ((L ^ (k - i) : ℕ) : ℤ) * (w ν).val + (L ^ (k - i) : ℕ) - 1 +
        (Pi.single μ ((L ^ (k - i) : ℕ) : ℤ) : ι → ℤ) ν := fun ν ↦ by
    have h := hz ν
    rwa [blockBoxLow_pow_eq, blockBoxHigh_eq] at h
  have h0 : ∀ ν, 0 ≤ z ν := fun ν ↦ le_trans (by positivity) (hbox ν).1
  -- the coordinates of the reading
  have hval : ∀ ν, towerIndex L N k i (ZMod.torusCast (towerSize L N k) z) ν =
      (((z ν).toNat / L ^ (k - i) : ℕ) : ZMod (towerSize L N i)) := by
    intro ν
    have e : ((z ν : ℤ) : ZMod (towerSize L N k)) =
        (((z ν).toNat : ℕ) : ZMod (towerSize L N k)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (h0 ν)]
    change (((((z ν : ℤ) : ZMod (towerSize L N k))).val / L ^ (k - i) : ℕ) :
      ZMod (towerSize L N i)) = _
    rw [e, ZMod.val_natCast, hT, Nat.mod_mul_right_div_self, ZMod.natCast_mod]
  have hlo : ∀ ν, (w ν).val ≤ (z ν).toNat / L ^ (k - i) := by
    intro ν
    rw [Nat.le_div_iff_mul_le hs]
    have h := (hbox ν).1
    have h' : (((w ν).val * L ^ (k - i) : ℕ) : ℤ) ≤ ((z ν).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (h0 ν)]; push_cast at h ⊢; linarith
    exact_mod_cast h'
  have hhi : ∀ ν, (z ν).toNat / L ^ (k - i) < (w ν).val + 1 + if ν = μ then 1 else 0 := by
    intro ν
    rw [Nat.div_lt_iff_lt_mul hs]
    have h := (hbox ν).2
    have hsμ : (Pi.single μ ((L ^ (k - i) : ℕ) : ℤ) : ι → ℤ) ν =
        ((if ν = μ then L ^ (k - i) else 0 : ℕ) : ℤ) := by
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [hν]
    have h' : ((z ν).toNat : ℤ) <
        ((((w ν).val + 1 + if ν = μ then 1 else 0) * L ^ (k - i) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (h0 ν)]
      rw [hsμ] at h
      by_cases hν : ν = μ <;> simp only [hν, ↓reduceIte] at h ⊢ <;> push_cast at h ⊢ <;> linarith
    exact_mod_cast h'
  have hcoord : ∀ ν, ν ≠ μ → (z ν).toNat / L ^ (k - i) = (w ν).val := fun ν hν ↦ by
    have := hhi ν
    simp only [hν, ↓reduceIte, add_zero] at this
    exact le_antisymm (Nat.lt_succ_iff.1 this) (hlo ν)
  by_cases hμ : (z μ).toNat / L ^ (k - i) = (w μ).val
  · left
    funext ν
    rw [hval]
    by_cases hν : ν = μ
    · subst hν; rw [hμ, ZMod.natCast_zmod_val]
    · rw [hcoord ν hν, ZMod.natCast_zmod_val]
  · right
    funext ν
    rw [hval, Pi.add_apply]
    by_cases hν : ν = μ
    · subst hν
      have h1 := hhi ν
      simp only [↓reduceIte] at h1
      have h2 : (z ν).toNat / L ^ (k - i) = (w ν).val + 1 := by
        have := hlo ν
        omega
      rw [h2, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, Pi.single_eq_same]
    · rw [hcoord ν hν, ZMod.natCast_zmod_val, Pi.single_eq_of_ne hν, add_zero]

omit [Fintype ι] in
/-- **The region hypothesis of the chart at a covered coarse bond** (YM3 L38770–38772, L38799–38800:
`V = 𝓜^k 𝐔` on the level-`k` bonds inside `Y`; "a local supremum in this assertion is taken on that
tower"): if the bare blocks over both end points of the coarse bond `c` of level `k + 1` lie in `Ξ`,
then every bare point of the tower box of every bond of the box of the pair of blocks of `c` lies in
`Ξ` — the hypothesis `hΞ` of `exists_gaugeTransform_stepBlockField_eq_expField`. -/
theorem castSite_torusCast_mem_of_covered {K k : ℕ} (hk : k < K)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    {c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι}
    (hc : ∀ x, towerIndex L N K (K - (k + 1)) x = c.site ∨
      towerIndex L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 → x ∈ Ξ) :
    ∀ x ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow L c.site)
          (blockBoxHigh L c.site c.dir L) →
      ∀ y ∈ integerBox
          (blockBoxLow (L ^ k) (castSite ι _ (towerSize L N (K - k))
            (ZMod.torusCast (L * towerSize L N (K - (k + 1))) x)))
          (blockBoxHigh (L ^ k) (castSite ι _ (towerSize L N (K - k))
            (ZMod.torusCast (L * towerSize L N (K - (k + 1))) x)) μ (L ^ k)),
        castSite ι _ (towerSize L N K) (ZMod.torusCast (towerSize L N (K - k + k)) y) ∈ Ξ := by
  classical
  intro x hx μ hxμ y hy
  have hM : L * towerSize L N (K - (k + 1)) = towerSize L N (K - k) := by
    rw [← towerSize_succ]
    exact congrArg (towerSize L N) (by omega)
  have hT : towerSize L N (K - k + k) = towerSize L N K := congrArg (towerSize L N) (by omega)
  have hX : castSite ι _ (towerSize L N K) (ZMod.torusCast (towerSize L N (K - k + k)) y) =
      ZMod.torusCast (towerSize L N K) y := castSite_torusCast_eq hT rfl
  have hx' : castSite ι _ (towerSize L N (K - k))
      (ZMod.torusCast (L * towerSize L N (K - (k + 1))) x) =
        ZMod.torusCast (towerSize L N (K - k)) x := castSite_torusCast_eq hM rfl
  have h1 := towerIndex_torusCast_eq_or_of_mem_box (L := L) (N := N) (k := K) (i := K - k)
    (by omega) (w := ZMod.torusCast (towerSize L N (K - k)) x) (μ := μ) (z := y)
    (by rw [show K - (K - k) = k by omega, ← hx']; exact hy)
  have hc' : ∀ z ∈ integerBox (blockBoxLow L c.site) (blockBoxHigh L c.site c.dir L),
      towerIndex L N (K - k) (K - (k + 1)) (ZMod.torusCast (towerSize L N (K - k)) z) = c.site ∨
        towerIndex L N (K - k) (K - (k + 1)) (ZMod.torusCast (towerSize L N (K - k)) z) =
          c.site + Pi.single c.dir 1 := fun z hz ↦
    towerIndex_torusCast_eq_or_of_mem_box (by omega)
      (by rw [show K - k - (K - (k + 1)) = 1 by omega, pow_one]; exact hz)
  apply hc
  rw [hX, ← towerIndex_towerIndex (k := K) (j := K - k) (i := K - (k + 1)) (by omega)
    (by omega)]
  rcases h1 with h1 | h1
  · rw [h1]
    exact hc' x hx
  · rw [h1, ← ZMod.torusCast_single, ← map_add]
    exact hc' _ hxμ

omit [Fintype ι] [LinearOrder ι] in
/-- **The bare sites of a set of cubes are read on the coarse sites**: a bare site lies in the cubes
`X` of level `j` (`domainSites`, cubes of side `M L^j`) iff the cube of side `M` of its site of
level `K - j` lies in `X`. -/
theorem mem_domainSites_iff_cubeIndex_towerIndex {M K j : ℕ} (hj : j ≤ K)
    (X : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    (x : ι → ZMod (towerSize L N K)) :
    x ∈ domainSites (towerSize L N K) M L j X ↔
      cubeIndex M (cubeCount (towerSize L N K) M L j) (towerIndex L N K (K - j) x) ∈ X := by
  have e : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x =
      cubeIndex M (cubeCount (towerSize L N K) M L j) (towerIndex L N K (K - j) x) := by
    funext ν
    simp only [cubeIndex]
    rw [val_towerIndex (by omega), Nat.div_div_eq_div_mul, show K - (K - j) = j by omega,
      mul_comm]
  simp only [domainSites, cubeSites, Set.mem_preimage, Finset.mem_coe, e]

/-- **Witness of eq:potential-background-radius** (YM3_main.tex @5d883a6, L38915–38918: "Choose
`a_P° > 0`, depending only on `L`, so small that …"): for `L ≥ 2` some `a > 0` lies below `a_plain`,
`c_plain`, `c₂^SO` and `ς_{0,c}/(2 C_Q + 8π)`. -/
theorem exists_potentialBackgroundRadius (d : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ a ≤ plainAverageCurvatureRadius d L ∧
      a ≤ plainAveragePerturbationRadius d L ∧ a ≤ iteratedCurvatureRadius d L ∧
      a ≤ pivotChartRadius d L / (2 * plainAverageConstant d L + 8 * Real.pi) := by
  have : NeZero L := ⟨by omega⟩
  have h1 := plainAverageCurvatureRadius_pos d L
  have h2 := plainAveragePerturbationRadius_pos d L
  have h3 := iteratedCurvatureRadius_pos (d := d) hL
  have h4 : 0 < pivotChartRadius d L / (2 * plainAverageConstant d L + 8 * Real.pi) := by
    have := pivotChartRadius_pos d L
    have := plainAverageConstant_pos d L
    positivity
  exact ⟨min (min (plainAverageCurvatureRadius d L) (plainAveragePerturbationRadius d L))
      (min (iteratedCurvatureRadius d L)
        (pivotChartRadius d L / (2 * plainAverageConstant d L + 8 * Real.pi))),
    lt_min (lt_min h1 h2) (lt_min h3 h4), (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

end Cover

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

/-- `2 c₂^SO ≤ ω_M / 2`: twice the iterated curvature radius lies below half the mean threshold
(`ϖ′_L ≤ ϖ_L ≤ ω_M / 2`). -/
theorem two_mul_iteratedCurvatureRadius_le_meanThreshold (d L : ℕ) :
    2 * iteratedCurvatureRadius d L ≤ meanThreshold L / 2 :=
  (two_mul_iteratedCurvatureRadius_le d L).trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))

/-- **The local curvature estimate of the complex iterate** (YM3 I-10-101, local form,
L5368–5385, at the complex branch, L3873–3876, L5356–5358; `G = SU(2)`, three directions,
`L ≥ 2`, `N ≥ 3`): if the bare plaquettes with corners in `𝖹` have curvature at most
`α L^{-2j}`, `0 < α ≤ c₂^SO`, `j ≤ K`, then for `m ≤ j` every covered plaquette of level `K - m` of
the complex iterate of the field read as units has curvature `< 2 α L^{2m} L^{-2j}`. -/
theorem norm_plaquetteHolonomy_finestComplexAverage_sub_one_lt_of_covered
    (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N) {j : ℕ} (hjK : j ≤ K)
    (U : LevelField ι (Fin 2) D.L N K) {Z : Set (ι → ZMod (towerSize D.L N K))} {α : ℝ}
    (hα : 0 < α) (hαc : α ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N K)) ι,
      p.corners (Pi.single · 1) ⊆ Z →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α * ((D.L : ℝ) ^ 2)⁻¹ ^ j) :
    ∀ m ≤ j, ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - m))) ι,
      (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (K - m) x = y → x ∈ Z) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestComplexAverage D.L N K (K - m)
            (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) b) p :
              (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
          2 * α * ((D.L : ℝ) ^ 2) ^ m * ((D.L : ℝ) ^ 2)⁻¹ ^ j := by
  have hreal := D.norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered hd hL hN hjK U hα
    hαc hU
  -- the real estimate at a level written `ℓ = K - m'`
  have key : ∀ ℓ m', ℓ = K - m' → m' ≤ j →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N ℓ)) ι,
        (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K ℓ x = y → x ∈ Z) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage D.L N ℓ U b (stepMean D N)) p :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
            2 * α * ((D.L : ℝ) ^ 2) ^ m' * ((D.L : ℝ) ^ 2)⁻¹ ^ j := by
    intro ℓ m' hℓ hm' p hp
    subst hℓ
    exact hreal m' hm' p hp
  have hL2 : (1 : ℝ) ≤ (D.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D.L))
  have hpow : ∀ m' ≤ j, ((D.L : ℝ) ^ 2) ^ m' * ((D.L : ℝ) ^ 2)⁻¹ ^ j ≤ 1 := by
    intro m' hm'
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos (by positivity) _)]
    exact pow_le_pow_right₀ hL2 hm'
  -- every stage lies in the small-field set of the step mean
  have hsmall : ∀ i, K - j ≤ i → i + 1 ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
        (∀ y ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y → x ∈ Z) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage D.L N (i + 1) U b (stepMean D N)) p :
              Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
            meanThreshold D.L := by
    intro i hi hik p hp
    refine (key (i + 1) (K - (i + 1)) (by omega) (by omega) p hp).trans_le ?_
    have h1 := hpow (K - (i + 1)) (by omega)
    have h2 := two_mul_iteratedCurvatureRadius_le_meanThreshold (Fintype.card ι) D.L
    have hM := meanThreshold_pos (L := D.L) (by omega)
    calc 2 * α * ((D.L : ℝ) ^ 2) ^ (K - (i + 1)) * ((D.L : ℝ) ^ 2)⁻¹ ^ j
        = 2 * α * (((D.L : ℝ) ^ 2) ^ (K - (i + 1)) * ((D.L : ℝ) ^ 2)⁻¹ ^ j) := by ring
      _ ≤ 2 * α * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ meanThreshold D.L := by linarith
  intro m hm p hp
  have hid := coe_finestComplexAverage_eq_finestAverage_of_covered D (by omega) U hsmall m
    (K - m) (by omega) (by omega)
  have e : ((plaquetteHolonomy (Pi.single · 1)
      (fun b ↦ finestComplexAverage D.L N K (K - m)
        (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) b) p :
          (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((plaquetteHolonomy (Pi.single · 1)
        (fun b ↦ finestAverage D.L N (K - m) U b (stepMean D N)) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine coe_plaquetteHolonomy_eq_of_links fun l hl ↦ hid l fun x hx ↦ ?_
    have hc := mem_corners_of_mem_links hl
    rcases hx with hx | hx
    · exact hp _ hc.1 x hx
    · exact hp _ hc.2 x hx
  rw [e]
  exact key (K - m) m rfl hm p hp

/-- **The curvature clause of (II-41-62)** (YM3_main.tex @5d883a6, L38921–38923,
`|∂V₀ - 1| ≤ 2 L⁻² a_P°`; "the real curvature estimate is the tower estimate for `U`",
L38926–38927; `G = SU(2)`, three directions, `L ≥ 2`, `N ≥ 3`, `k < K`): for
`P ∈ 𝒬_{k+1}(Ξ; a, a, c₀)` with `0 < a ≤ c₂^SO` (the remaining bound of
eq:potential-background-radius) and a coarse bond `c` whose bonds lie with their towers in `Ξ`
(`hΞ`), the reference block field `V₀ = 𝓜^k U` has `|∂V₀ - 1| ≤ 2 L⁻² a` on the plaquettes of the
box of the pair of blocks of `c`: the hypothesis `hcurv` of
`exists_gaugeTransform_stepBlockField_eq_expField`. -/
theorem norm_plaquetteHolonomy_stepBlockField_sub_one_le (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg a c₀ : ℝ} {k : ℕ} (hk : k < K)
    {Ξ : Set (ι → ZMod (towerSize D.L N K))} (ha : 0 < a)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    {P : Triple ι (Fin 2) (ι → ZMod (towerSize D.L N K))}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hΞ : ∀ x ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L),
      ∀ μ : ι, x + Pi.single μ 1 ∈ integerBox (blockBoxLow D.L c.site)
          (blockBoxHigh D.L c.site c.dir D.L) →
      ∀ y ∈ integerBox
          (blockBoxLow (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)))
          (blockBoxHigh (D.L ^ k) (castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) x)) μ (D.L ^ k)),
        castSite ι _ (towerSize D.L N K) (ZMod.torusCast (towerSize D.L N (K - k + k)) y) ∈ Ξ) :
    ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (stepBlockField (Fin 2) D.L N K k
            ((P.1, 0, 0) : Triple ι (Fin 2) (ι → ZMod (towerSize D.L N K))))
          ⟨ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site, p.dir1, p.dir2,
            p.dir1_lt_dir2⟩ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          2 * a / (D.L : ℝ) ^ 2 := by
  intro p hp hp'
  -- the bare bound from the simple domain at level `k + 1`
  have hU : ∀ q : LatticePlaquette (ι → ZMod (towerSize D.L N K)) ι,
      q.corners (Pi.single · 1) ⊆ Ξ →
        ‖((plaquetteHolonomy (Pi.single · 1) P.1 q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a * ((D.L : ℝ) ^ 2)⁻¹ ^ (k + 1) := by
    intro q hq
    have hon : q.IsOn (Pi.single · 1) Ξ := by
      rw [corners_eq] at hq
      exact ⟨Or.inl (hq (by simp)), Or.inl (hq (by simp)), Or.inl (hq (by simp)),
        Or.inl (hq (by simp))⟩
    have h := (mem_simpleDomain_iff.1 hP).1.1 q hon
    rw [coe_plaquetteHolonomy_eq_of_links (V := P.1)
      (Z := Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
      fun l _ ↦ coe_toUnits_toUnitary (P.1 l)] at h
    refine h.le.trans (le_of_eq ?_)
    rw [levelSpacing, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  -- the corners of the read plaquette are covered
  have hcov : ∀ y ∈ (⟨castSite ι _ (towerSize D.L N (K - k))
      (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) p.site), p.dir1, p.dir2,
        p.dir1_lt_dir2⟩ : LatticePlaquette (ι → ZMod (towerSize D.L N (K - k))) ι).corners
          (Pi.single · 1), ∀ x, towerIndex D.L N K (K - k) x = y → x ∈ Ξ := by
    have hM : D.L * towerSize D.L N (K - (k + 1)) = towerSize D.L N (K - k) := by
      rw [← towerSize_succ]
      exact congrArg (towerSize D.L N) (by omega)
    have hmem {z : ι → ℤ} (h1 : p.site ≤ z)
        (h2 : z ≤ p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) :
        z ∈ integerBox (blockBoxLow D.L c.site) (blockBoxHigh D.L c.site c.dir D.L) :=
      fun μ ↦ ⟨(hp μ).1.trans (h1 μ), (h2 μ).trans (hp' μ).2⟩
    have hs (μ : ι) : (0 : ι → ℤ) ≤ Pi.single μ 1 := Pi.single_nonneg.2 zero_le_one
    have hread (z : ι → ℤ) (μ : ι) :
        castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) (z + Pi.single μ 1)) =
          castSite ι _ (towerSize D.L N (K - k))
            (ZMod.torusCast (D.L * towerSize D.L N (K - (k + 1))) z) + Pi.single μ 1 := by
      rw [map_add, ZMod.torusCast_single, castSite_add_single_of_eq hM]
    intro y hy x hx
    rw [corners_eq] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact mem_of_towerIndex_eq_of_mem_box hk hΞ (hmem le_rfl (by
        rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg (hs _) (hs _)))) hx
    · rw [← hread] at hx
      exact mem_of_towerIndex_eq_of_mem_box hk hΞ (hmem (le_add_of_nonneg_right (hs _))
        (le_add_of_nonneg_right (hs _))) hx
    · rw [← hread] at hx
      refine mem_of_towerIndex_eq_of_mem_box hk hΞ (hmem (le_add_of_nonneg_right (hs _)) ?_) hx
      rw [add_right_comm]
      exact le_add_of_nonneg_right (hs _)
    · rw [← hread, ← hread] at hx
      exact mem_of_towerIndex_eq_of_mem_box hk hΞ (hmem (by
        rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg (hs _) (hs _))) le_rfl) hx
  rw [plaquetteHolonomy_stepBlockField_zero_zero hk]
  refine (D.norm_plaquetteHolonomy_finestComplexAverage_sub_one_lt_of_covered hd hL hN
    (j := k + 1) (by omega) P.1 ha hac hU k (by omega) _ hcov).le.trans (le_of_eq ?_)
  have hL2 : ((D.L : ℝ) ^ 2) ≠ 0 := by positivity
  rw [pow_succ ((D.L : ℝ) ^ 2)⁻¹ k, ← mul_assoc, mul_assoc (2 * a), ← mul_pow,
    mul_inv_cancel₀ hL2, one_pow, mul_one, div_eq_mul_inv]

/-- **The chart hypothesis at the block field of a step** (YM3_main.tex @5d883a6, (II-41-62) and
L38915–38934, "This verifies the chart hypothesis uniformly"; `G = SU(2)`, three directions,
`L ≥ 2`, `N ≥ 3`, `k < K`): for `0 < a` below the four radii of eq:potential-background-radius
(`a_plain`, `c_plain`, `c₂^SO`, `ς_{0,c}/(2 C_Q + 8π)`), `P ∈ 𝒬_{k+1}(Ξ; a, a, c₀)` and a coarse
bond `c` of level `k + 1` whose end points have their bare blocks in `Ξ`, the block field
`V = 𝓜^k 𝐔` of the step satisfies `V^h = e^{iã}` on `𝖣_c` in the comb gauge `h` of `V₀ = 𝓜^k U`,
with
`|ã| ≤ 2 (C_Q + 4π) L⁻¹ a ≤ ς_{0,c}`. The region and curvature hypotheses of
`exists_gaugeTransform_stepBlockField_eq_expField` are discharged by
`castSite_torusCast_mem_of_covered` and `norm_plaquetteHolonomy_stepBlockField_sub_one_le`. -/
theorem exists_gaugeTransform_stepBlockField_eq_expField_of_covered (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg a c₀ : ℝ} {k : ℕ} (hk : k < K)
    {Ξ : Set (BareSite ι D.L N K)} (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hc : ∀ x, towerIndex D.L N K (K - (k + 1)) x = c.site ∨
      towerIndex D.L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 → x ∈ Ξ) :
    ∃ (h : (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ã : Form ι (Fin 2) (ι → ZMod (D.L * towerSize D.L N (K - (k + 1))))),
      ‖ã‖ ≤ 2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ∧
        2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ≤
          pivotChartRadius (Fintype.card ι) D.L ∧
      ∀ l ∈ doubleBlockLinks D.L (towerSize D.L N (K - (k + 1))) c,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) (stepBlockField (Fin 2) D.L N K k P) l =
            expField (fun l ↦ (ã l : Matrix (Fin 2) (Fin 2) ℂ)) l := by
  have hΞ := castSite_torusCast_mem_of_covered hk hc
  exact exists_gaugeTransform_stepBlockField_eq_expField D hN hd (by simp) hL hk ha.le ha₁ ha₂
    haς hP hΞ (D.norm_plaquetteHolonomy_stepBlockField_sub_one_le hd hL hN hk ha hac hP hΞ)

/-- **The coefficient bounds of II-41-50 at the block field of a step** (YM3_main.tex @5d883a6,
L38837–38843 with L38915–38934; odd `L`, `G = SU(2)`, three directions, `N ≥ 3`, `k < K`): under
the hypotheses of `exists_gaugeTransform_stepBlockField_eq_expField_of_covered`, `L m_c(V)` is
invertible and `|H_V(c)| ≤ 2 L^{d-1}` for the block field `V = 𝓜^k 𝐔` of the step. -/
theorem isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le_of_covered
    (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg a c₀ : ℝ}
    {k : ℕ} (hk : k < K) {Ξ : Set (BareSite ι D.L N K)} (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hc : ∀ x, towerIndex D.L N K (K - (k + 1)) x = c.site ∨
      towerIndex D.L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 → x ∈ Ξ) :
    IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField (Fin 2) D.L N K k P) c) ∧
      ‖pivotInverse D.L _ (stepBlockField (Fin 2) D.L N K k P) c‖ ≤
        2 * ((D.L : ℝ) ^ Fintype.card ι / D.L) := by
  obtain ⟨h, ã, hã, hςr, hVh⟩ := D.exists_gaugeTransform_stepBlockField_eq_expField_of_covered hd
    hL hN hk ha ha₁ ha₂ hac haς hP hc
  exact isUnit_pivotCoefficient_and_norm_pivotInverse_le_of_gaugeTransform hLo c
    ⟨h, ã, hã.trans hςr, hVh⟩

omit [Fintype ι] in
/-- **A coarse bond whose end points lie in cubes of `X` is covered by the bare sites of `X`**:
the bare block of a site `y` of level `K - j` lies in the cube `⌊y / M⌋` of level `j`. -/
theorem covered_of_cubeIndex_mem {M j : ℕ} (hj : j ≤ K) {X : Region ι D.L N K M j}
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - j))) ι}
    (h₀ : cubeIndex M (cubeCount (towerSize D.L N K) M D.L j) c.site ∈ X)
    (h₁ : cubeIndex M (cubeCount (towerSize D.L N K) M D.L j) (c.site + Pi.single c.dir 1) ∈ X) :
    ∀ x, towerIndex D.L N K (K - j) x = c.site ∨
      towerIndex D.L N K (K - j) x = c.site + Pi.single c.dir 1 →
        x ∈ LatticeGauge.domainSites (towerSize D.L N K) M D.L j X := by
  intro x hx
  rw [mem_domainSites_iff_cubeIndex_towerIndex hj]
  rcases hx with hx | hx <;> rw [hx]
  · exact h₀
  · exact h₁

/-- **The chart hypothesis at every coarse bond of a polymer** (YM3_main.tex @5d883a6, L38770–38772
and L38915–38934: "every `P ∈ 𝒬_{k+1}(Y; a_P°, a_P°, a_P°)` has the block field `V` used above
… This verifies the chart hypothesis uniformly"; `G = SU(2)`, three directions, `L ≥ 2`, `N ≥ 3`,
`k < K`): on the bare sites of a set `X` of cubes of level `k + 1`, at a coarse bond `c` whose end
points lie in cubes of `X`, the conclusion of
`exists_gaugeTransform_stepBlockField_eq_expField_of_covered`. -/
theorem exists_gaugeTransform_stepBlockField_eq_expField_of_cubeIndex_mem
    (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg a c₀ : ℝ} {k : ℕ} (hk : k < K)
    {X : Region ι D.L N K D.M (k + 1)} (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (h₀ : cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1)) c.site ∈ X)
    (h₁ : cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1))
      (c.site + Pi.single c.dir 1) ∈ X) :
    ∃ (h : (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ã : Form ι (Fin 2) (ι → ZMod (D.L * towerSize D.L N (K - (k + 1))))),
      ‖ã‖ ≤ 2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ∧
        2 * (plainAverageConstant (Fintype.card ι) D.L + 4 * Real.pi) * a / D.L ≤
          pivotChartRadius (Fintype.card ι) D.L ∧
      ∀ l ∈ doubleBlockLinks D.L (towerSize D.L N (K - (k + 1))) c,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) (stepBlockField (Fin 2) D.L N K k P) l =
            expField (fun l ↦ (ã l : Matrix (Fin 2) (Fin 2) ℂ)) l :=
  D.exists_gaugeTransform_stepBlockField_eq_expField_of_covered hd hL hN hk ha ha₁ ha₂ hac haς hP
    (D.covered_of_cubeIndex_mem hk h₀ h₁)

/-- **The coefficient bounds of II-41-50 at every coarse bond of a polymer** (YM3_main.tex
@5d883a6, L38837–38843 with L38915–38934; odd `L`, `G = SU(2)`, three directions, `N ≥ 3`,
`k < K`): under the hypotheses of
`exists_gaugeTransform_stepBlockField_eq_expField_of_cubeIndex_mem`, `L m_c(V)` is invertible and
`|H_V(c)| ≤ 2 L^{d-1}` for the block field `V = 𝓜^k 𝐔`. -/
theorem isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le_of_cubeIndex_mem
    (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N) {o Bcg a c₀ : ℝ}
    {k : ℕ} (hk : k < K) {X : Region ι D.L N K D.M (k + 1)} (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) a a c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (h₀ : cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1)) c.site ∈ X)
    (h₁ : cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1))
      (c.site + Pi.single c.dir 1) ∈ X) :
    IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField (Fin 2) D.L N K k P) c) ∧
      ‖pivotInverse D.L _ (stepBlockField (Fin 2) D.L N K k P) c‖ ≤
        2 * ((D.L : ℝ) ^ Fintype.card ι / D.L) :=
  D.isUnit_pivotCoefficient_stepBlockField_and_norm_pivotInverse_le_of_covered hLo hd hL hN hk ha
    ha₁ ha₂ hac haς hP (D.covered_of_cubeIndex_mem hk h₀ h₁)

end ConstructionData

end LatticeGauge.LargeField
