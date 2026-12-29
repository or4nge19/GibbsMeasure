/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.TowerMap.Basic

/-!
# Background tower maps and three of their properties

A background tower map `𝒯 : TowerMap ι G L` assigns to every torus side `N`, depth `K` and
`G`-valued field `U` on the finest torus `(ℤ/L^K N)^ι` a `G`-valued field `𝒯 N K U j` on every
level `j` (the torus `(ℤ/L^j N)^ι`). The averaged fields of the double-contour average (0.4) of
T. Bałaban, CMP 109 (1987), 249, are one such map: `levelFieldN A L`, `G = unitary A`.

The kernel of the average of gauge transformations on a tower
(`Multiscale.gaugeAverageKernelOfTower`) is estimated from three properties of the tower:

* `TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀` (near-identity along the levels, read in a C*-algebra
  `B` through `φ : G →* unitary B`): on tori with `n₀ ≤ L N`, if the plaquettes within
  `r₀ L^j` of `c` are within `a` of `1`, `c₀ L^{2j} a ≤ 1`, and the fine links of the block of
  level `K - j` of `c` are within `d L^j a` of `1`, the links of level `i > K - j` in that block
  are within `L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1`;
* `TowerCovariant L 𝒯` (gauge covariance): a gauge transformation `u` of the finest field moves
  the level `i ≤ K` by `u` at the embedded sites `levelEmbedN L N K i`;
* `TowerTorusReduce L M₀ 𝒯` (descent from a covering torus): for `N ∣ P` the levels of side at
  least `M₀` of the pull-back of a field are the pull-backs of its levels (the guard `M₀` is the
  side from which a class member reads the same pattern on every torus, `IsBlockAverage`).

The tower `levelFieldN A L` has the three properties: `towerNearIdentity_levelFieldN` (from
`norm_levelFieldN_sub_one_le_of_near`, with `c₀ = 3 · 432 κ²`, `κ = π (d + 1) (2 d + 3)`,
`c₁ = 8 π (d + 1)²`, `r₀ = 4 (d + 1) L`, `n₀ = 2 ((2 d + 3) L + 1)`, for `L ≥ 2`),
`towerCovariant_levelFieldN` (from `levelFieldN_gaugeTransform` and `levelGaugeN_eq`) and
`towerTorusReduce_levelFieldN` (from `levelFieldN_comp_torusReduce`, at every guard `M₀`).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι G B : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B]

/-- **Near-identity of a tower along the levels, near a block** (the form of
`norm_levelFieldN_sub_one_le_of_near`, T. Bałaban, CMP 98 (1985), 17, Propositions 1–2 localised
to a block, with the constants as parameters; the norms are read in `B` through `φ`). On every
torus with `n₀ ≤ L N`: let `j ≤ K`, `a ≥ 0` with `c₀ L^{2j} a ≤ 1`; if the plaquettes of `U`
within `r₀ L^j` of `c` are within `a` of `1` and the links of `U` with both ends in the block of
level `K - j` of `c` are within `d L^j a` of `1`, then every link of level `i ∈ (K - j, K]` of the
tower with both ends in that block is within `L^{K-i} d L^j a + c₁ L^{2(K-i)} a` of `1`. -/
def TowerNearIdentity (L : ℕ) (φ : G →* unitary B) (𝒯 : TowerMap ι G L) (n₀ : ℕ)
    (c₀ c₁ r₀ : ℝ) : Prop :=
  ∀ (N K : ℕ) [NeZero N], n₀ ≤ L * N →
  ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (c : ι → ZMod (towerSize L N K))
    (j : ℕ), j ≤ K → ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ r₀ * (L : ℝ) ^ j →
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤ a) →
    (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((φ (U l) : unitary B) : B) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * a) →
    ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((φ (𝒯 N K U i l) : unitary B) : B) - 1‖ ≤
        (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
          c₁ * ((L : ℝ) ^ (2 * (K - i)) * a)

/-- **Descent of a tower from a covering torus, on the levels of side at least `M₀`**: for
`N ∣ P`, the level `i ≤ K` of the pull-back of a field along `(ℤ/L^K P)^ι → (ℤ/L^K N)^ι` is the
pull-back of its level `i`, whenever that level of the torus over `N` has side `L^i N ≥ M₀`. -/
def TowerTorusReduce (L M₀ : ℕ) (𝒯 : TowerMap ι G L) : Prop :=
  ∀ (N P : ℕ) [NeZero N] [NeZero P] (h : N ∣ P) (K : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ), i ≤ K →
    M₀ ≤ towerSize L N i →
    𝒯 P K (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h K) l.site,
      l.dir⟩) i =
      fun l ↦ 𝒯 N K U i
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h i) l.site, l.dir⟩

variable {A : Type*} [CStarAlgebra A] {L : ℕ}

/-- **The averaged fields of the levels are near the identity near a small block** (the tower
`levelFieldN A L` is a `TowerNearIdentity`, from `norm_levelFieldN_sub_one_le_of_near`), for
`L ≥ 2`, with `n₀ = 2 ((2 d + 3) L + 1)`, `c₀ = 3 · 432 κ²`, `κ = π (d + 1) (2 d + 3)`,
`c₁ = 8 π (d + 1)²` and `r₀ = 4 (d + 1) L`. -/
theorem towerNearIdentity_levelFieldN (hL : 2 ≤ L) :
    TowerNearIdentity L (MonoidHom.id (unitary A)) (levelFieldN (ι := ι) A L)
      (2 * ((2 * Fintype.card ι + 3) * L + 1))
      (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2))
      (2 * (4 * π * (Fintype.card ι + 1) ^ 2)) (4 * (Fintype.card ι + 1) * L) := by
  have : NeZero L := ⟨by omega⟩
  intro N K _ hN U c j hj a ha hC hp hfine i hi hiK l hl hl'
  exact norm_levelFieldN_sub_one_le_of_near hL hN U c hj ha rfl (by linarith) hp hfine hi hiK l
    hl hl'

/-- **The averaged fields of the levels descend from a covering torus** (the tower
`levelFieldN A L` is a `TowerTorusReduce` at every guard `M₀`, from
`levelFieldN_comp_torusReduce`). -/
theorem towerTorusReduce_levelFieldN [NeZero L] (M₀ : ℕ) :
    TowerTorusReduce L M₀ (levelFieldN (ι := ι) A L) := by
  intro N P _ _ h K U i _ _
  exact levelFieldN_comp_torusReduce h U i

end LatticeGauge

/-- info: 'LatticeGauge.TowerMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerMap

/-- info:
'LatticeGauge.TowerNearIdentity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity

/-- info:
'LatticeGauge.TowerCovariant'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerCovariant

/-- info:
'LatticeGauge.TowerTorusReduce'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerTorusReduce

/-- info:
'LatticeGauge.towerNearIdentity_levelFieldN'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.towerNearIdentity_levelFieldN

/-- info:
'LatticeGauge.towerCovariant_levelFieldN'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.towerCovariant_levelFieldN

/-- info:
'LatticeGauge.towerTorusReduce_levelFieldN'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.towerTorusReduce_levelFieldN
