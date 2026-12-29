/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomainsOf

/-!
# Bałaban's spaces for a family of one-step maps

T. Bałaban, CMP 109 (1987) 249, (1.10)–(1.16) and (iv), p. 262, with the averaging operation a
variable (CMP 109 p. 254; CMP 119 pp. 243, 256; lgt `.axiomatic/work/lanes/bal-avg/note.md` §6 (d)
and the coordinator ruling of 2026-11-15, item 3). `HasUniqueAxialMinimiser`, `balabanSet` and
`balabanDomains` (`BalabanDomains`) read the tower condition (iv) through the double-contour
average (0.4) (`TowerCondition`, the defaults of `IsDomainMinimiser`, `mixedData`, `finestAverage`).
The objects here take the one-step maps as an explicit last argument and read (iv) through
`TowerConditionOf`, `IsDomainAxialMinimiserOf` (`BalabanDomainsOf`): on one tower the family
`A j` from level `j + 1` to level `j`; for the `ClassDomains` `balabanDomainsOf`, one such family
for every tower base `N` (for a class member `𝓐`, `fun N j ↦ 𝓐 (towerSize L N j)`). At (0.4) each
is the old object, by `rfl`.

* `HasUniqueAxialMinimiserOf`, `balabanSetOf`, `balabanDomainsOf`;
* the bridges `hasUniqueAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`,
  `balabanSetOf_torusSpecialUnitaryBlockAverageMap`,
  `balabanDomainsOf_torusSpecialUnitaryBlockAverageMap`;
* `balabanSetOf_subset_regularDomains` (conditions (i)–(iii)) and `balabanDomainsOf_apply`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Uniqueness of the real axial minimiser on the domain along a tube, for the one-step maps
`A`** (CMP 102b Theorem 1, localised to the links read by the action on `Ω₀`; research note
HT-C): at every real point `B` of `T`, two axial minimisers of the maps `A`
(`IsDomainAxialMinimiserOf`) for the data by `A` (`mixedData … A`) of a field equal to
`exp (i ξ B) U` on the links meeting `Ω₀` agree on `domainLinks Ω₀`. At the double-contour
average (0.4) it is `HasUniqueAxialMinimiser`
(`hasUniqueAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap`). -/
def HasUniqueAxialMinimiserOf (ε₀ ξ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) : Prop :=
  ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
    ∀ V : LevelField ι n L N K,
      (∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        (V l : Matrix n n ℂ) = (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : _)) →
      ∀ W W', IsDomainAxialMinimiserOf ε₀ Ω (fun i b ↦ mixedData Ω V i b A) W A →
        IsDomainAxialMinimiserOf ε₀ Ω (fun i b ↦ mixedData Ω V i b A) W' A →
          ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))), W l = W' l

/-- `HasUniqueAxialMinimiserOf` at the double-contour average (0.4) is
`HasUniqueAxialMinimiser`. -/
theorem hasUniqueAxialMinimiserOf_torusSpecialUnitaryBlockAverageMap (ε₀ ξ : ℝ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)) :
    HasUniqueAxialMinimiserOf ε₀ ξ Ω U T (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      HasUniqueAxialMinimiser ε₀ ξ Ω U T :=
  rfl

variable (L N K) in
/-- **Bałaban's spaces for the one-step maps `A`** (CMP 109 (1.10)–(1.16), `γ₀ = α₀`,
`G = SU(n)`): `balabanSet` with the tower condition (iv) read through the maps `A`
(`TowerConditionOf`): the union of the `SL(n, ℂ)`-orbits of the pairs with a decomposition
`𝐔 = exp (i ξ A′) U` satisfying (i)–(iii) (`IsRegularDecomposition`) and, for the same `U` and
`A′`, the tower condition (iv) of the maps `A` on `X` with `X̃^{-2}`. At the double-contour
average (0.4) it is `balabanSet` (`balabanSetOf_torusSpecialUnitaryBlockAverageMap`). -/
def balabanSetOf (ε₀ ϱ b : ℝ) (M₁ : ℕ) (side : ℕ → ℕ) (M : ℕ) (α₀ α₁ : ℝ) (j : ℕ)
    (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) :=
  {P | ∃ u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ,
    (∀ x, u x ∈ Unitary.complexification (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n)) ∧
    ∃ U A', IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' (pairGaugeTransform (Pi.single · 1) u P) ∧
      TowerConditionOf ε₀ α₀ α₁ ϱ (levelSpacing L j) M₁ j
        (domainSites (towerSize L N K) M L j Xc)
        (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j) (cubeInterior 2 (Xc : Set _)))
        U A' A}

/-- `balabanSetOf` at the double-contour average (0.4) is `balabanSet`. -/
theorem balabanSetOf_torusSpecialUnitaryBlockAverageMap (ε₀ ϱ b : ℝ) (M₁ : ℕ) (side : ℕ → ℕ)
    (M : ℕ) (α₀ α₁ : ℝ) (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      balabanSet L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc :=
  rfl

/-- **Bałaban's spaces for the one-step maps `A` lie in the regularity domains** (conditions
(i)–(iii)), for every `A`. -/
theorem balabanSetOf_subset_regularDomains (ε₀ ϱ b : ℝ) (M₁ : ℕ) (side : ℕ → ℕ) (M : ℕ)
    (α₀ α₁ : ℝ) (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc A ⊆
      regularDomains (towerSize L N K) M L (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) α₀ α₁ side b j Xc :=
  fun _ ⟨u, hu, U, A', hd, _⟩ ↦ ⟨u, hu, U, A', hd⟩

variable (ι n L) in
/-- **Bałaban's domains for the one-step maps `A`** (`ClassDomains`; CMP 109 Theorem 3 with
(1.12)): `balabanDomains` with the tower condition (iv) of the tower over `(ℤ/N)^ι` read through
the family `A N` (`balabanSetOf`): the same constants (cube-gauge cubes of side `c_S L M`, bound
`c_G L M α₀`, threshold `ε₀`, maximal domains of cubes of side `M₁` and separation `ϱ`); for
`N = 0` the regularity domains, as for `balabanDomains`. At the double-contour average (0.4) on
every tower it is `balabanDomains` (`balabanDomainsOf_torusSpecialUnitaryBlockAverageMap`). -/
noncomputable def balabanDomainsOf (ε₀ ϱ : ℝ) (M₁ cS : ℕ) (cG : ℝ)
    (A : (N : ℕ) → (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    ClassDomains ι n L :=
  fun N K M α₀ α₁ j Xc ↦
    if hN : N = 0 then
      regularDomains (towerSize L N K) M L (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) α₀ α₁ (fun i ↦ cS * L * M * L ^ i)
        (cG * L * M * α₀) j Xc
    else
      haveI : NeZero N := ⟨hN⟩
      balabanSetOf L N K ε₀ ϱ (cG * L * M * α₀) M₁ (fun i ↦ cS * L * M * L ^ i) M α₀ α₁ j Xc
        (A N)

/-- `balabanDomainsOf` at the double-contour average (0.4) on every tower is `balabanDomains`. -/
theorem balabanDomainsOf_torusSpecialUnitaryBlockAverageMap (ε₀ ϱ : ℝ) (M₁ cS : ℕ) (cG : ℝ) :
    balabanDomainsOf ι n L ε₀ ϱ M₁ cS cG (fun N j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) =
      balabanDomains ι n L ε₀ ϱ M₁ cS cG :=
  rfl

theorem balabanDomainsOf_apply (ε₀ ϱ : ℝ) (M₁ cS : ℕ) (cG : ℝ)
    (A : (N : ℕ) → (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (M : ℕ)
    (α₀ α₁ : ℝ) (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    balabanDomainsOf ι n L ε₀ ϱ M₁ cS cG A N K M α₀ α₁ j Xc =
      balabanSetOf L N K ε₀ ϱ (cG * L * M * α₀) M₁ (fun i ↦ cS * L * M * L ^ i) M α₀ α₁
        j Xc (A N) := by
  simp [balabanDomainsOf, NeZero.ne N]

end LatticeGauge.LargeField
