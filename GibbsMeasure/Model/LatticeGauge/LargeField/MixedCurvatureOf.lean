/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature

/-!
# The curvature of mixed data for a family of one-step averaging maps

T. Bałaban, CMP 102 (1985), 277–309; (7) on p. 278, with the averaging operation a variable: CMP 109
p. 254 and CMP 119 pp. 243, 256 state the results of CMP 102b for the averages (0.4) and (0.12),
and "any averaging operation satisfying several general properties" (lgt
`.axiomatic/work/lanes/bal-avg/note.md`, coordinator ruling 2026-11-15). The regularity
hypothesis (7) reads, on a bond of a plaquette of `Λ_j` off the data, the block average `V̄_b` of
the finer data; `mixedLink`, `mixedHolonomy` and `MixedCurvatureSmall` (`MixedCurvature`) take it
by the double-contour average (0.4) (`torusSpecialUnitaryBlockAverageMap`). The objects here take
the family `A` of one-step maps as an explicit argument — `A j` from level `j + 1` to level `j`,
the convention of `levelAverage`, `finestAverage`, `mixedData` (for a class member `𝓐`,
`A = fun j ↦ 𝓐 (towerSize L N j)`) — and are the old objects at (0.4) by `rfl`.

* `mixedLinkOf`, `mixedHolonomyOf`, `MixedCurvatureSmallOf`;
* the bridges `mixedLinkOf_torusSpecialUnitaryBlockAverageMap`,
  `mixedHolonomyOf_torusSpecialUnitaryBlockAverageMap`,
  `mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (Ω) in
/-- **The value of the mixed data on a bond, for the one-step maps `A`** (CMP 102b (1985) (7)): the
data `Φ i b` on a retained bond of level `i`; on another bond, the average `V̄_b = A i (·) b` of
the data of level `i + 1` (extended by `1`, `extendRetained`); `1` at the finest level. At the
double-contour average (0.4) it is `mixedLink`
(`mixedLinkOf_torusSpecialUnitaryBlockAverageMap`). -/
noncomputable def mixedLinkOf (Φ : MixedField ι n L N K Ω)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (i : Fin (K + 1))
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Matrix.specialUnitaryGroup n ℂ :=
  if h : b ∈ retainedBonds L N K Ω i then Φ i ⟨b, h⟩
  else if hi : (i : ℕ) + 1 ≤ K then A i (extendRetained Ω Φ ⟨i + 1, by omega⟩) b
  else 1

/-- `mixedLinkOf` at the double-contour average (0.4) is `mixedLink`. -/
theorem mixedLinkOf_torusSpecialUnitaryBlockAverageMap (Φ : MixedField ι n L N K Ω) :
    mixedLinkOf Ω Φ (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) = mixedLink Ω Φ :=
  rfl

variable (Ω) in
/-- **The holonomy of the mixed data for the one-step maps `A`** around a plaquette of level `i`:
`(∂V)(p′)` of CMP 102b (1985) (7) with `V̄_b` the average by `A`. -/
noncomputable def mixedHolonomyOf (Φ : MixedField ι n L N K Ω)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (i : Fin (K + 1))
    (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) : Matrix.specialUnitaryGroup n ℂ :=
  plaquetteHolonomy (Pi.single · 1) (mixedLinkOf Ω Φ A i) p

/-- `mixedHolonomyOf` at the double-contour average (0.4) is `mixedHolonomy`. -/
theorem mixedHolonomyOf_torusSpecialUnitaryBlockAverageMap (Φ : MixedField ι n L N K Ω) :
    mixedHolonomyOf Ω Φ (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) = mixedHolonomy Ω Φ :=
  rfl

variable (Ω) in
/-- **The curvature of the mixed data is small, for the one-step maps `A`** (CMP 102b (1985) (7)):
`|(∂V)(p′) - 1| < ε₁` on the plaquettes of every `Λ_j`, the bonds off the data read through the
average by `A`. -/
def MixedCurvatureSmallOf (ε₁ : ℝ) (Φ : MixedField ι n L N K Ω)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
    IsMixedPlaquette Ω i p →
      ‖((mixedHolonomyOf Ω Φ A i p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁

/-- `MixedCurvatureSmallOf` at the double-contour average (0.4) is `MixedCurvatureSmall`. -/
theorem mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap (ε₁ : ℝ)
    (Φ : MixedField ι n L N K Ω) :
    MixedCurvatureSmallOf Ω ε₁ Φ (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) = MixedCurvatureSmall Ω ε₁ Φ :=
  rfl

end LatticeGauge.LargeField
