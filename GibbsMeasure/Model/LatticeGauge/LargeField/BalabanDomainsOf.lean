/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains

/-!
# Axial minimisers, axial continuations and the tower condition for a family of one-step maps

T. Bałaban, CMP 102b Theorem 1 and CMP 109 (iv), p. 262, with the averaging operation a variable
(CMP 109 p. 254; CMP 119 pp. 243, 256; lgt `.axiomatic/work/lanes/bal-avg/note.md`, coordinator
ruling 2026-11-15). `IsDomainAxialMinimiser`, `IsAxialContinuation` and `TowerCondition`
(`BalabanDomains`) read the data and the averages of the minimiser through the double-contour
average (0.4) (the default of `IsDomainMinimiser`, `mixedData`, `finestAverage`). The objects here
take the family `A` of one-step maps (`A j` from level `j + 1` to level `j`; for a class member
`𝓐`, `A = fun j ↦ 𝓐 (towerSize L N j)`) as an explicit argument, everywhere the old ones read an
average, and are the old objects at (0.4) by `rfl`. The axial gauge itself — the averaged contour
variables (0.11) at the block centres, `levelContourVariable`, of the averages by `A` — is not a
parameter.

* `IsDomainAxialMinimiserOf`, `IsAxialContinuationOf`, `TowerConditionOf`;
* the bridges `isDomainAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`,
  `isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`,
  `towerConditionOf_torusSpecialUnitaryBlockAverageMap`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The axial minimisers on the domain for the one-step maps `A`** (CMP 102b Theorem 1 in the
axial gauge of CMP 99a (1.15)–(1.19)): a minimiser on the domain for the data `Φ` of the maps `A`
(`IsDomainMinimiser … A`) whose averaged contour variables (0.11) of the averages by `A` on every
level `m + 1 ≤ K` are `1` at the non-centre sites of the blocks of `Ω_{K-m}`. At the
double-contour average (0.4) it is `IsDomainAxialMinimiser`
(`isDomainAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`). -/
def IsDomainAxialMinimiserOf (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (Φ : MixedField ι n L N K Ω) (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U A ∧
    ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
      torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (fun b ↦ finestAverage L N (m + 1) U b A) x = 1

/-- `IsDomainAxialMinimiserOf` at the double-contour average (0.4) is `IsDomainAxialMinimiser`. -/
theorem isDomainAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap (ε₀ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (Φ : MixedField ι n L N K Ω)
    (U : LevelField ι n L N K) :
    IsDomainAxialMinimiserOf ε₀ Ω Φ U (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      IsDomainAxialMinimiser ε₀ Ω Φ U :=
  rfl

/-- **The axial continuations of the minimiser along a tube, for the one-step maps `A`** (CMP 109
(iv); CMP 102b Theorem 1): `F` is analytic on the tube `T`, and at every real point `B ∈ T` and
for every `SU(n)` field `V` equal to the twist `exp (i ξ B) U` on the links meeting `Ω₀`, `F B`
agrees on `domainLinks Ω₀` with an axial minimiser for the data of `V` by `A`
(`IsDomainAxialMinimiserOf`, `mixedData … A`). At the double-contour average (0.4) it is
`IsAxialContinuation` (`isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
def IsAxialContinuationOf (ε₀ ξ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n))
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  AnalyticOnNhd ℂ (fun B l ↦ (F B l : Matrix n n ℂ)) T ∧
    ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
      ∀ V : LevelField ι n L N K,
        (∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          (V l : Matrix n n ℂ) = (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : _)) →
        ∃ W, IsDomainAxialMinimiserOf ε₀ Ω (fun i b ↦ mixedData Ω V i b A) W A ∧
          ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
            (F B l : Matrix n n ℂ) = (W l : Matrix n n ℂ)

/-- `IsAxialContinuationOf` at the double-contour average (0.4) is `IsAxialContinuation`. -/
theorem isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap (ε₀ ξ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n))
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    IsAxialContinuationOf ε₀ ξ Ω U T F (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      IsAxialContinuation ε₀ ξ Ω U T F :=
  rfl

/-- **The tower condition (iv) of CMP 109 for the one-step maps `A`**: `TowerCondition` with the
axial continuations and the real axial minimisers of the maps `A` (`IsAxialContinuationOf`,
`IsDomainAxialMinimiserOf`, data `mixedData … A`) on the maximal subsequences of `Ξ`. At the
double-contour average (0.4) it is `TowerCondition`
(`towerConditionOf_torusSpecialUnitaryBlockAverageMap`). -/
def TowerConditionOf (ε₀ α₀ α₁ ϱ ξ : ℝ) (M₁ j : ℕ) (Ξ Y : Set (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  ∀ m, 1 ≤ m → m ≤ j →
    (∀ F, IsAxialContinuationOf ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) U
        (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ) F A →
      TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m) (α₀ * ξ ^ 2)
        (α₀ * ((L : ℝ) ^ m * ξ) ^ 2) Y
        (F (twistParam (Pi.single · 1) (tracelessSubmodule n) Ξ A'))) ∧
    ∀ V : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l) →
      ∀ W, IsDomainAxialMinimiserOf ε₀ (maximalDomainsUpTo L N K M₁ ϱ Ξ m)
          (fun i b ↦ mixedData (maximalDomainsUpTo L N K M₁ ϱ Ξ m) V i b A) W A →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m) (α₀ * ξ ^ 2)
          (α₀ * ((L : ℝ) ^ m * ξ) ^ 2) Y (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l))

/-- `TowerConditionOf` at the double-contour average (0.4) is `TowerCondition`. -/
theorem towerConditionOf_torusSpecialUnitaryBlockAverageMap (ε₀ α₀ α₁ ϱ ξ : ℝ) (M₁ j : ℕ)
    (Ξ Y : Set (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) :
    TowerConditionOf ε₀ α₀ α₁ ϱ ξ M₁ j Ξ Y U A' (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      TowerCondition ε₀ α₀ α₁ ϱ ξ M₁ j Ξ Y U A' :=
  rfl

end LatticeGauge.LargeField
