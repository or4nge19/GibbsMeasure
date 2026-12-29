/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLink

/-!
# The tower of the extended block average has the three tower properties

The tower map of the extended block average `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap r ε ω L`
(the average (0.12) of T. Bałaban, CMP 109 (1987), 249, extended off the small-field sets) is
`finestAverageTower L 𝓜`. This file gives its three tower properties of `TowerMap.lean`:

* `towerTorusReduce_finestAverageTower_extended`: `TowerTorusReduce L 3` at EVERY tolerance and
  threshold (no smallness), from
  `finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce`;
* `eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended`: far enough along the
  order of choice with the class constant (`EventuallyChosenAt`), at the tolerances `𝔭.rBary`,
  `𝔭.εBary` and the threshold `thresholdOfTolerance … 𝔭.εBary` (the steps of lgt's `caStepMap`),
  `TowerNearIdentity` with `n₀ = 3`, `r₀ = 4 (d + 1)`, `d = 4`, for `L ≥ 2`, from
  `eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near`;
* `eventuallyChosenAt_towerCovariant_finestAverageTower_extended`: `TowerCovariant` there, from
  the membership `eventuallyChosenAt_isBlockAverage_extended`;
* `eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness`: the three
  together with ONE pair of constants `c₀, c₁` and, at the same `c₀`, a witness of the premises of
  `TowerNearIdentity` (small fields `exp (i Z₀)` in the regime `c₀ L^{2j} 4 θ ≤ 1`).

Over the base side `2` this tower map is the tower of lgt's `caStepMap` (an `example` below, by
`rfl`, against the eta-expanded `caStepMap`). Its level `0` (side `2`) is outside the guard `3` of
`TowerTorusReduce`; every level `i ≥ 1` of the tower over the base side `2` with `L ≥ 2` has side
`2 L^i ≥ 4`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- **The tower of the extended block average descends from a covering torus** on the levels of
side at least `3`, at every tolerance `r`, `ε` and threshold `ω` (`TowerTorusReduce L 3` of
`finestAverageTower L 𝓜`;
`finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce` at `i₀ = i`; no
smallness of `r`, `ε`, `ω`). -/
theorem towerTorusReduce_finestAverageTower_extended [NeZero L] (r ε ω : ℝ) :
    TowerTorusReduce L 3
      (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n)
        r ε ω L)) := by
  intro N P _ _ h K U i hiK h3
  exact finestAverage_torusSpecialUnitaryExtendedBlockAverageMap_comp_torusReduce r ε ω h h3 U
    le_rfl hiK

/-- **The tower of the extended block average is near the identity near a small block, at the
constants of the order of choice**: for every rank `N` (fixed before the order of choice), far
enough along the order of choice with the class constant (`EventuallyChosenAt`; only the letters
`L`, `rBary`, `εBary` are read), for `L ≥ 2` there are `c₀, c₁ ≥ 0` such that the tower map
`finestAverageTower L 𝓜` of the one-step maps `𝓜 = torusSpecialUnitaryExtendedBlockAverageMap
𝔭.rBary 𝔭.εBary (thresholdOfTolerance … 𝔭.εBary) L` is a `TowerNearIdentity` with `n₀ = 3`,
`r₀ = 4 (d + 1)`, `d = 4`, read in `Matrix (Fin N) (Fin N) ℂ` through `SU(N) →* U(N)`. From
`eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near`; the constants are
chosen after `L`, `rBary`, `εBary` and before every later letter of the order. That the regime
`c₀ L^{2j} a ≤ 1` holds at a later letter of the order is NOT stated here. -/
theorem eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
        TowerNearIdentity L (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
            (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L))
          3 c₀ c₁ (4 * (Fintype.card (Fin 4) + 1)) :=
  (eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_near N).mono
    fun L 𝔭 _ _ h ↦ by
      intro hL0 hL
      obtain ⟨c₀, c₁, h0, h1, H⟩ := @h hL0 hL
      exact ⟨c₀, c₁, h0, h1, fun N' K _ hN U c j hj a ha hC hp hfine i hi hiK l hl hl' ↦
        H N' K hN U c j hj a ha hC hp hfine i hi hiK l hl hl'⟩

/-- **The tower of the extended block average is gauge covariant, at the constants of the order of
choice** (`TowerCovariant` of `finestAverageTower L 𝓜` at `𝔭.rBary`, `𝔭.εBary`,
`thresholdOfTolerance … 𝔭.εBary`; the membership `eventuallyChosenAt_isBlockAverage_extended`
with `IsBlockAverage.towerCovariant_finestAverageTower`). -/
theorem eventuallyChosenAt_towerCovariant_finestAverageTower_extended (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L],
      TowerCovariant L
        (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
          (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L)) :=
  (eventuallyChosenAt_isBlockAverage_extended N).mono fun _ _ _ _ h ↦ by
    intro hL0
    exact (@h hL0).towerCovariant_finestAverageTower

/-- **The three tower properties of the extended block average together, with a witness of the
premises of the near-identity at the same constants** (the joint premise package of the tower
map `finestAverageTower L 𝓜` at the constants of the order of choice): for every rank `N`, far
enough along the order of choice with the class constant, for `L ≥ 2` there is one pair
`c₀, c₁ ≥ 0` such that (1) `TowerNearIdentity` holds at `c₀, c₁` (`n₀ = 3`, `r₀ = 4 (d + 1)`),
(2) `TowerCovariant` and (3) `TowerTorusReduce L 3` hold, and (4) at the same `c₀`, for every scale
`j` there is `θ > 0` with the regime `c₀ L^{2j} 4 θ ≤ 1` such that on every tower (every base
torus `N'`, every depth `K`) every finest field `exp (i Z₀)`, `Z₀` traceless Hermitian with
`‖Z₀‖ ≤ θ` on every link, has every plaquette within `4 θ` of `1` and every link within
`d L^j 4 θ` of `1`, read through `SU(N) →* U(N)` as in (1): for these fields the premises of (1) at
`a = 4 θ` hold together. Regime-dependent: the regime `c₀ L^{2j} a ≤ 1` (the one premise reading
the constants; the proof's `θ = (4 (c₀ + 1) L^{2j})⁻¹` reads only `c₀`, `L` and `j`; the statement
chooses `θ` after `c₀`, `c₁` and `j`, before the torus, the depth and the field), the side guard
`3 ≤ L N'` of (1) (on the base side `N' = 2` it holds for every `L ≥ 2`) and the per-level guard
`3 ≤ towerSize L N' i` of (3), which follows from `3 ≤ L N'` for the levels `i ≥ 1` only (the
levels the funnel reads). From the membership
`eventuallyChosenAt_isBlockAverage_extended` with
`IsBlockAverage.exists_towerNearIdentity_finestAverageTower_and_witness` (at `M₀ = 3`),
`IsBlockAverage.towerCovariant_finestAverageTower` and
`towerTorusReduce_finestAverageTower_extended`. The statement quantifies over the family `Z₀`
(`Z₀ = 0` is one member); no particular non-constant field is exhibited. -/
theorem eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness
    (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
        TowerNearIdentity L (Matrix.specialUnitaryGroup.toUnitary (n := Fin N))
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
            (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L))
          3 c₀ c₁ (4 * (Fintype.card (Fin 4) + 1)) ∧
        TowerCovariant L
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
            (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L)) ∧
        TowerTorusReduce L 3
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4)
            (n := Fin N) 𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L)) ∧
        ∀ j : ℕ, ∃ θ : ℝ, 0 < θ ∧ c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 ∧
          ∀ (N' K : ℕ)
            (Z₀ : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4) →
              Matrix (Fin N) (Fin N) ℂ)
            (hZ₀ : fieldStar Z₀ = Z₀)
            (ht₀ : Z₀ ∈ tracelessFields (Fin N)
              (LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4))),
            (∀ l, ‖Z₀ l‖ ≤ θ) →
            (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
              ‖((Matrix.specialUnitaryGroup.toUnitary
                  (plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z₀ hZ₀ ht₀) p) :
                unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
                4 * θ) ∧
            ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
              ‖((Matrix.specialUnitaryGroup.toUnitary (specialUnitaryField Z₀ hZ₀ ht₀ l) :
                unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
                Fintype.card (Fin 4) * (L : ℝ) ^ j * (4 * θ) :=
  (eventuallyChosenAt_isBlockAverage_extended N).mono fun L 𝔭 _ _ h ↦ by
    intro hL0 hL
    obtain ⟨c₀, c₁, h0, h1, H, W⟩ :=
      (@h hL0).exists_towerNearIdentity_finestAverageTower_and_witness hL
    exact ⟨c₀, c₁, h0, h1, fun N' K _ hN ↦ H N' K hN, (@h hL0).towerCovariant_finestAverageTower,
      towerTorusReduce_finestAverageTower_extended _ _ _, W⟩

/-- Over the base side `2` the tower map of the extended block average at the constants of the
order of choice is the tower of the eta-expanded steps of lgt's `caStepMap` (by `rfl`). -/
example (N L : ℕ) (𝔭 : BalabanParameters) (K : ℕ) (U : LevelField (Fin 4) (Fin N) L 2 K)
    (i : ℕ) (l : LatticeLink (Fin 4 → ZMod (towerSize L 2 i)) (Fin 4)) :
    finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin N)
        𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L) 2 K U i l =
      finestAverage L 2 i U l fun j (V : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) V :=
  rfl

end LatticeGauge

/-- info:
'LatticeGauge.towerTorusReduce_finestAverageTower_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.towerTorusReduce_finestAverageTower_extended

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended

/-- info:
'LatticeGauge.eventuallyChosenAt_towerCovariant_finestAverageTower_extended'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_towerCovariant_finestAverageTower_extended

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_towerNearIdentity_finestAverageTower_extended_and_witness
