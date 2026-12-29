/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# Background tower maps and gauge covariance

This file owns `TowerMap` and `TowerCovariant`, independently of the estimates on multiscale
covers. The double-contour tower `levelFieldN` is a covariant instance.
-/

@[expose] public section

namespace LatticeGauge

/-- **A background tower map**: for every torus side `N` and depth `K`, a `G`-valued field on the
finest torus `(ℤ/L^K N)^ι` gives a `G`-valued field on every level `j`, the torus
`(ℤ/L^j N)^ι`. -/
abbrev TowerMap (ι G : Type*) (L : ℕ) : Type _ :=
  ∀ (N K : ℕ), (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) →
    (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → G

variable {ι G : Type*} [Fintype ι] [LinearOrder ι] [Group G]

/-- **Gauge covariance of a tower**: a gauge transformation `u` of the finest field moves the
level `i ≤ K` by `u` at the embedded sites `levelEmbedN L N K i` (the iterated block centres). -/
def TowerCovariant (L : ℕ) (𝒯 : TowerMap ι G L) : Prop :=
  ∀ (N K : ℕ) [NeZero N] (u : (ι → ZMod (towerSize L N K)) → G)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ), i ≤ K →
    𝒯 N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ levelEmbedN L N K i) (𝒯 N K U i)

variable {A : Type*} [CStarAlgebra A] {L : ℕ}

/-- **The averaged fields of the levels are gauge covariant** (the tower `levelFieldN A L` is a
`TowerCovariant`, from `levelFieldN_gaugeTransform` and `levelGaugeN_eq`). -/
theorem towerCovariant_levelFieldN [NeZero L] : TowerCovariant L (levelFieldN (ι := ι) A L) := by
  intro N K _ u U i hi
  rw [levelFieldN_gaugeTransform u U hi]
  congr 1
  funext z
  exact levelGaugeN_eq u hi z

end LatticeGauge
