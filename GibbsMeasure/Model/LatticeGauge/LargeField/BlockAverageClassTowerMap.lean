/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassCover

/-!
# The tower of a member of `IsBlockAverage` has the three tower properties

For a member `𝓐` of the class `IsBlockAverage L M₀` of centred `SU(n)` block-averaging rules, the
averages of a finest field along the tower, `finestAverage L N j U · fun j ↦ 𝓐 (towerSize L N j)`,
form a tower map, `finestAverageTower L 𝓐 : TowerMap ι (Matrix.specialUnitaryGroup n ℂ) L`, with
the three properties of `TowerMap.lean`:

* `TowerCovariant`: `IsBlockAverage.towerCovariant_finestAverage` (on the unfolded map) and
  `IsBlockAverage.towerCovariant_finestAverageTower` (on the named map), from
  `IsBlockAverage.finestAverage_gaugeTransform` (the covariance at the finest lifts `towerLift`)
  and `LargeField.towerLift_eq_levelEmbed` (the finest lifts are the embedded sites);
* `TowerNearIdentity` with `n₀ = max M₀ 3`, `r₀ = 4 (d + 1)`, read in the matrices through the
  inclusion `SU(n) →* U(n)`, at constants `c₀, c₁ ≥ 0` depending on the member:
  `IsBlockAverage.exists_towerNearIdentity_finestAverageTower`, from
  `IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_near`; with a witness of its premises
  at the same constants (small fields `exp (i Z₀)`):
  `IsBlockAverage.exists_towerNearIdentity_finestAverageTower_and_witness`;
* `TowerTorusReduce` at the guard `M₀`: `IsBlockAverage.towerTorusReduce_finestAverageTower`, from
  `IsBlockAverage.finestAverage_comp_torusReduce` at `i₀ = i`.

The members include the double-contour average (0.4) of T. Bałaban, CMP 109 (1987), 249, on
`SU(n)` (`isBlockAverage_torusSpecialUnitaryBlockAverageMap`).
-/

@[expose] public section

namespace LatticeGauge

open LargeField
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

variable (L) in
/-- **The tower map of a block-averaging rule**: for a rule `𝓐` (one map per torus side, as in
`IsBlockAverage L M₀ 𝓐`), the field of level `j` of a finest field `U` on `(ℤ/L^K N)^ι` is its
average `finestAverage L N j U · fun j ↦ 𝓐 (towerSize L N j)` (the `K - j`-fold block average;
the constant field `1` above the finest level). The tower properties of `TowerMap.lean` at a
member of `IsBlockAverage` attach to this one object: `TowerCovariant` (P3) is
`IsBlockAverage.towerCovariant_finestAverageTower`, `TowerNearIdentity` (P2) is
`IsBlockAverage.exists_towerNearIdentity_finestAverageTower` (an `∃ c₀ c₁` form) and
`TowerTorusReduce` (P5) is `IsBlockAverage.towerTorusReduce_finestAverageTower` (all here). -/
noncomputable def finestAverageTower
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    TowerMap ι (Matrix.specialUnitaryGroup n ℂ) L :=
  fun N _ U j l ↦ finestAverage L N j U l fun j ↦ 𝓐 (towerSize L N j)

omit [NeZero L] in
@[simp]
theorem finestAverageTower_apply
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) (N K : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
    finestAverageTower L 𝓐 N K U j l = finestAverage L N j U l fun j ↦ 𝓐 (towerSize L N j) :=
  rfl

namespace IsBlockAverage

/-- **The tower of a member is gauge covariant** (the tower map of the averages of a member of
`IsBlockAverage` is a `TowerCovariant`; `finestAverage_gaugeTransform` with
`towerLift_eq_levelEmbed`). -/
theorem towerCovariant_finestAverage
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    TowerCovariant L (fun N K (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix.specialUnitaryGroup n ℂ) j l ↦
      finestAverage L N j U l fun j ↦ 𝓐 (towerSize L N j)) := by
  intro N K _ u U i hi
  have hlift : u ∘ towerLift L N K i = u ∘ levelEmbedN L N K i := by
    funext z
    simp only [Function.comp_apply]
    rw [towerLift_eq_levelEmbed hi z, levelEmbedN, dite_eq_left (Nat.lt_succ_of_le hi)]
  have h := h𝓐.finestAverage_gaugeTransform hi u U
  rw [hlift] at h
  exact h

/-- **The named tower map of a member is gauge covariant** (`towerCovariant_finestAverage` at
`finestAverageTower L 𝓐`). -/
theorem towerCovariant_finestAverageTower
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) : TowerCovariant L (finestAverageTower L 𝓐) :=
  h𝓐.towerCovariant_finestAverage

/-- **The tower of a member is near the identity near a small block** (the tower map
`finestAverageTower L 𝓐` of a member is a `TowerNearIdentity`; the bridge of
`exists_norm_finestAverage_sub_one_le_of_near` to `TowerMap.lean`): for `L ≥ 2` there are
`c₀, c₁ ≥ 0` such that `TowerNearIdentity` holds with `n₀ = max M₀ 3`, `r₀ = 4 (d + 1)`, the
norms read in `Matrix n n ℂ` (operator norm) through the inclusion `SU(n) →* U(n)`. The proof
takes the constants of `exists_norm_finestAverage_sub_one_le_of_near`; the statement chooses them
after `L` and the member. -/
theorem exists_towerNearIdentity_finestAverageTower (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      TowerNearIdentity L (Matrix.specialUnitaryGroup.toUnitary (n := n))
        (finestAverageTower L 𝓐) (max M₀ 3) c₀ c₁ (4 * (Fintype.card ι + 1)) := by
  obtain ⟨c₀, c₁, h0, h1, H⟩ := h𝓐.exists_norm_finestAverage_sub_one_le_of_near hL
  exact ⟨c₀, c₁, h0, h1, fun N K _ hN U c j hj a ha hC hp hfine i hi hiK l hl hl' ↦
    H N K (le_of_max_le_left hN) (le_of_max_le_right hN) U c j hj a ha hC hp hfine i hi hiK l
      hl hl'⟩

/-- **The tower of a member is near the identity near a small block, with a witness of the
premises at the same constants**: there are `c₀, c₁ ≥ 0` such that (1) the tower map
`finestAverageTower L 𝓐` is a `TowerNearIdentity` at `c₀, c₁` (`n₀ = max M₀ 3`,
`r₀ = 4 (d + 1)`), and (2) at the same `c₀`, for every scale `j` there is `θ > 0` with the regime
`c₀ L^{2j} 4 θ ≤ 1` such that on every tower (every base torus `N`, every depth `K`) every finest
field `exp (i Z₀)`, `Z₀` traceless Hermitian with `‖Z₀‖ ≤ θ` on every link, has every plaquette
within `4 θ` of `1` and every link within `d L^j 4 θ` of `1`, read through `SU(n) →* U(n)` as in
(1). So for these fields the premises of (1) at `a = 4 θ` hold together (the regime, the
plaquettes near any fine site `c`, the links of the block of `c`); the proof's
`θ = (4 (c₀ + 1) L^{2j})⁻¹` reads only `c₀`, `L` and `j`; the statement chooses `θ` after `c₀`, `c₁`
and `j`, before the torus, the depth and the field. From
`exists_norm_finestAverage_sub_one_le_of_near_and_witness`. The statement
quantifies over the family `Z₀` (`Z₀ = 0` is one member); no particular non-constant field is
exhibited. -/
theorem exists_towerNearIdentity_finestAverageTower_and_witness (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      TowerNearIdentity L (Matrix.specialUnitaryGroup.toUnitary (n := n))
        (finestAverageTower L 𝓐) (max M₀ 3) c₀ c₁ (4 * (Fintype.card ι + 1)) ∧
      ∀ j : ℕ, ∃ θ : ℝ, 0 < θ ∧ c₀ * ((L : ℝ) ^ (2 * j) * (4 * θ)) ≤ 1 ∧
        ∀ (N K : ℕ) (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
          (hZ₀ : fieldStar Z₀ = Z₀)
          (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)),
          (∀ l, ‖Z₀ l‖ ≤ θ) →
          (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            ‖((Matrix.specialUnitaryGroup.toUnitary
                (plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z₀ hZ₀ ht₀) p) :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 4 * θ) ∧
          ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            ‖((Matrix.specialUnitaryGroup.toUnitary (specialUnitaryField Z₀ hZ₀ ht₀ l) :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
              Fintype.card ι * (L : ℝ) ^ j * (4 * θ) := by
  obtain ⟨c₀, c₁, h0, h1, H, W⟩ := h𝓐.exists_norm_finestAverage_sub_one_le_of_near_and_witness hL
  exact ⟨c₀, c₁, h0, h1, fun N K _ hN U c j hj a ha hC hp hfine i hi hiK l hl hl' ↦
    H N K (le_of_max_le_left hN) (le_of_max_le_right hN) U c j hj a ha hC hp hfine i hi hiK l
      hl hl', W⟩

/-- **The tower of a member descends from a covering torus** on the levels of side at least `M₀`
(the tower map `finestAverageTower L 𝓐` of a member is a `TowerTorusReduce` at the guard `M₀`;
`finestAverage_comp_torusReduce` at `i₀ = i`). -/
theorem towerTorusReduce_finestAverageTower
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) : TowerTorusReduce L M₀ (finestAverageTower L 𝓐) := by
  intro N P _ _ h K U i hiK hM₀
  exact h𝓐.finestAverage_comp_torusReduce h hM₀ U le_rfl hiK

end IsBlockAverage

end LatticeGauge

/-- info:
'LatticeGauge.IsBlockAverage.towerCovariant_finestAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.towerCovariant_finestAverage

/-- info:
'LatticeGauge.finestAverageTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.finestAverageTower

/-- info:
'LatticeGauge.finestAverageTower_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.finestAverageTower_apply

/-- info:
'LatticeGauge.IsBlockAverage.towerCovariant_finestAverageTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.towerCovariant_finestAverageTower

/-- info:
'LatticeGauge.IsBlockAverage.exists_towerNearIdentity_finestAverageTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_towerNearIdentity_finestAverageTower

/-- info:
'LatticeGauge.IsBlockAverage.exists_towerNearIdentity_finestAverageTower_and_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_towerNearIdentity_finestAverageTower_and_witness

/-- info:
'LatticeGauge.IsBlockAverage.towerTorusReduce_finestAverageTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.towerTorusReduce_finestAverageTower
