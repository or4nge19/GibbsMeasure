/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanSetOfLiteral
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic

/-!
# Bałaban's domains of the members of `IsBlockAverage`

The map-argument theorems on Bałaban's tower condition (iv) (`LargeField.TowerRealMinimiserOf`,
`LargeField.BalabanSetOfFlat`, `LargeField.BalabanSetOfLiteral`) take the one-step maps as an
argument and assume of them only two-block locality: on a coarse link the map reads only the links
with both end points in the two blocks of the end points of the link. Every member `𝓐` of the
class `IsBlockAverage` has it along the tower (`IsBlockAverage.apply_congr_of_twoBlock`, from the
field `congr`, on every torus, with no `M₀ ≤ M` guard). The corollaries here are those theorems at
the maps `𝓐 (towerSize L N k)` of a member, the hypothesis discharged; every other hypothesis is
verbatim.

* `IsBlockAverage.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf` (CMP 109
  (1.16); on a fixed torus, at radii small for the torus, not the uniform (1.17));
* `IsBlockAverage.regularPairsInDomainsOf_of_forall_isAxialContinuationOf` (reduction of CMP 109
  p. 262 to the continuation half of (iv), for the member; at the constants of
  `analyticityDomainsOf` (class constant `𝔭.ε₀`) its hypothesis `hb` holds for no `F` on a domain
  with a collar plaquette once `ε₀ < sin (L^{-j} α₁ / 2)` (`AxialContinuationCollar`): there `hb`
  is not CMP 102b Proposition 9, and the conclusion follows from the real half alone);
* `IsBlockAverage.flatPair_mem_analyticityDomainsOf`,
  `IsBlockAverage.isAdmissibleAt_analyticityDomainsOf_one`, `IsBlockAverage.one_mem_balabanSetOf`
  (the flat witnesses: witnesses of the set, not of the continuation clause of (iv), which holds
  there by emptiness wherever no continuation exists);
* their instances (`example`s) at the double-contour average (0.4)
  (`isBlockAverage_torusSpecialUnitaryBlockAverageMap`) and at the Lie mean `𝓜`
  (`isBlockAverage_lieMeanExtendedBlockAverageMap`, at a threshold).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

namespace IsBlockAverage

section Generic

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The real half of the tower condition (iv) for every member of `IsBlockAverage`** (CMP 109
(1.16), "the same bounds hold for `U`", with the averaging operation a member `𝓐` of the class
along the tower): `LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf`
at the maps `𝓐 (towerSize L N k)`, its two-block hypothesis `hA` discharged by the locality of the
member (`apply_congr_of_twoBlock`); every other hypothesis verbatim. On a fixed torus, at a radius
`α₀′` small for the torus (`h1`–`h4`), not the uniform (1.17). -/
theorem towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    {M₀ : ℕ}
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiserOf ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (fun i b ↦ mixedData
        (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V i b
          (fun k ↦ 𝓐 (towerSize L N k)))
      W (fun k ↦ 𝓐 (towerSize L N k))) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) :=
  LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf
    (A := fun k ↦ 𝓐 (towerSize L N k))
    (fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L N i) h) hε₀ hϱL hϱ hM hmK
    hα₀' h1 h2 h3 h4 hd hV hW

/-- **Witness of `balabanSetOf` for every member of `IsBlockAverage`**: the flat pair `(1, 0)`
lies in Bałaban's spaces whose tower condition (iv) is read through the maps `𝓐 (towerSize L N k)`
of the member, for positive constants, separation `ϱ ≥ L` and big blocks `M₁` dividing the cubes
`M L^j` of `X` (`LargeField.one_mem_balabanSetOf_of_twoBlock`, its two-block hypothesis `hA`
discharged by `apply_congr_of_twoBlock`). A witness of the set, not of the continuation clause of
(iv), which holds there by emptiness wherever no continuation exists (`AxialContinuationCollar`). -/
theorem one_mem_balabanSetOf [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ}
    {side : ℕ → ℕ} {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j)
    {M₀ : ℕ}
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc
        (fun k ↦ 𝓐 (towerSize L N k)) :=
  LargeField.one_mem_balabanSetOf_of_twoBlock hε₀ hα₀ hα₁ hb hϱ hM
    (A := fun k ↦ 𝓐 (towerSize L N k))
    fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L N i) h

end Generic

/-- **Reduction of CMP 109 p. 262 for Bałaban's domains of every member of `IsBlockAverage`**
(`RegularPairsInDomainsOf` at the maps `𝓐 (towerSize L 2 k)` of the member along the tower over
`(ℤ/2)⁴`) **to the continuation half of (iv) for those maps** (`hb`, the owed input: CMP 102b
Proposition 9 with CMP 109 (1.17)): the theorem of the same name in `BalabanParameters` with its
two-block hypothesis `hT` discharged by the locality of the member (`apply_congr_of_twoBlock`);
every other hypothesis verbatim. At the constants of `analyticityDomainsOf` (class constant `𝔭.ε₀`)
the hypothesis `hb` holds for no `F` on a domain with a collar plaquette once
`ε₀ < sin (L^{-j} α₁ / 2)` (`AxialContinuationCollar`, `AxialContinuationCollarLeaf`): there `hb`
is not CMP 102b Proposition 9, and the conclusion follows from the real half alone. -/
theorem regularPairsInDomainsOf_of_forall_isAxialContinuationOf
    {N L p M₀ : ℕ} [NeZero L] [NeZero N]
    {𝓐 : (M : ℕ) →
      (LatticeLink (Fin 4 → ZMod (L * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ) →
        LatticeLink (Fin 4 → ZMod M) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (𝔭 : BalabanParameters)
    (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F
            (fun k ↦ 𝓐 (towerSize L 2 k)) →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomainsOf N L p
      (fun k ↦ 𝓐 (towerSize L 2 k)) :=
  𝔭.regularPairsInDomainsOf_of_forall_isAxialContinuationOf (T := fun k ↦ 𝓐 (towerSize L 2 k))
    (fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L 2 i) h) hε₀ hα₀ hcG hϱL hϱ
    hm₁ hα₁' hα₁ hb

/-- **The flat pair lies in Bałaban's domains of every member of `IsBlockAverage`**
(`BalabanParameters.flatPair_mem_analyticityDomainsOf` at the maps `𝓐 (towerSize L 2 k)`, its
two-block hypothesis `hT` discharged by `apply_congr_of_twoBlock`): when `ε₀` and the constants of
(1.12)–(1.14) are positive, `L ≤ R₁` and `M₁ ≤ M`. A witness of the set, not of the continuation
clause of (iv), which holds there by emptiness wherever no continuation exists
(`AxialContinuationCollar`). -/
theorem flatPair_mem_analyticityDomainsOf {N L M₀ : ℕ} [NeZero N] [NeZero L]
    {𝓐 : (M : ℕ) →
      (LatticeLink (Fin 4 → ZMod (L * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ) →
        LatticeLink (Fin 4 → ZMod M) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L p
      (fun k ↦ 𝓐 (towerSize L 2 k)) j Xc :=
  𝔭.flatPair_mem_analyticityDomainsOf p j hε₀ h𝔭 hr₁ hm₁ (T := fun k ↦ 𝓐 (towerSize L 2 k))
    (fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L 2 i) h) Xc

/-- **The conclusion of CMP 109 p. 262 holds at the flat field for the domains of every member
of `IsBlockAverage`** (`BalabanParameters.isAdmissibleAt_analyticityDomainsOf_one` at the maps
`𝓐 (towerSize L 2 k)`, its two-block hypothesis `hT` discharged by `apply_congr_of_twoBlock`). A
witness at the flat field, not of the continuation clause of (iv), which holds there by emptiness
wherever no continuation exists (`AxialContinuationCollar`). -/
theorem isAdmissibleAt_analyticityDomainsOf_one {N L M₀ : ℕ} [NeZero N] [NeZero L]
    {𝓐 : (M : ℕ) →
      (LatticeLink (Fin 4 → ZMod (L * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ) →
        LatticeLink (Fin 4 → ZMod M) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
      (Matrix.tracelessPartCLM (Fin N))
      (𝔭.analyticityDomainsOf N L p
        (fun k ↦ 𝓐 (towerSize L 2 k))) j 1 :=
  𝔭.isAdmissibleAt_analyticityDomainsOf_one p j hε₀ h𝔭 hr₁ hm₁
    (T := fun k ↦ 𝓐 (towerSize L 2 k))
    fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L 2 i) h

end IsBlockAverage

/-! ### The instances at (0.4) and at the Lie mean -/

section Instances

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf`. -/
example [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiserOf ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (fun i b ↦ mixedData
        (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V i b
          (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N k)))
      W (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N k))) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) :=
  IsBlockAverage.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L))
    hε₀ hϱL hϱ hM hmK hα₀' h1 h2 h3 h4 hd hV hW

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf`. -/
example [Nonempty n]
    {ε₀ ϱ α₀ α₀' α₁' γ₀ b : ℝ} {M₁ M j m s : ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))}
    {ω : ℝ} (hω : IsLieMeanThreshold ι n L ω)
    (hε₀ : 0 < ε₀) (hϱL : (L : ℝ) ≤ ϱ) (hϱ : 4 ≤ ϱ) (hM : M₁ ∣ M * L ^ j) (hmK : m ≤ K)
    (hα₀' : 0 ≤ α₀') (h1 : α₀' ≤ ε₀ * levelSpacing L K ^ 2)
    (h2 : Fintype.card ι * (2 * α₀') < ε₀ * levelSpacing L K ^ 3)
    (h3 : (Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
      α₀' < α₀)
    (h4 : (L : ℝ) ^ K * (Fintype.card ι * (2 * (‖Matrix.tracelessPartCLM n‖ *
      ((Fintype.card n * Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) + 1) *
        α₀')))) < α₀)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {P : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)}
    (hd : IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
      (levelSpacing L j) α₀' α₁' γ₀ s b U A' P)
    {V W : LevelField ι n L N K}
    (hV : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
      toUnitaryLevelField V l = U l)
    (hW : IsDomainAxialMinimiserOf ε₀
      (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
      (fun i b ↦ mixedData
        (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) V i b
          (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N k)))
      W (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N k))) :
    TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
      (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
      (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))
      (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) :=
  IsBlockAverage.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)
    hε₀ hϱL hϱ hM hmK hα₀' h1 h2 h3 h4 hd hV hW

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.one_mem_balabanSetOf`. -/
example [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ}
    {side : ℕ → ℕ} {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc
        (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N k)) :=
  IsBlockAverage.one_mem_balabanSetOf
    hε₀ hα₀ hα₁ hb hϱ hM
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L))

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.one_mem_balabanSetOf`. -/
example [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ}
    {side : ℕ → ℕ} {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j)
    {ω : ℝ} (hω : IsLieMeanThreshold ι n L ω) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSetOf L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc
        (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N k)) :=
  IsBlockAverage.one_mem_balabanSetOf
    hε₀ hα₀ hα₁ hb hϱ hM
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.regularPairsInDomainsOf_of_forall_isAxialContinuationOf`. -/
example
    {N L p : ℕ} [NeZero L] [NeZero N]
    (𝔭 : BalabanParameters)
    (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F
            (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k)) →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomainsOf N L p
      (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k)) :=
  IsBlockAverage.regularPairsInDomainsOf_of_forall_isAxialContinuationOf
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L))
    𝔭 hε₀ hα₀ hcG hϱL hϱ hm₁ hα₁' hα₁ hb

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.regularPairsInDomainsOf_of_forall_isAxialContinuationOf`. -/
example
    {N L p : ℕ} [NeZero L] [NeZero N]
    {ω : ℝ} (hω : IsLieMeanThreshold (Fin 4) (Fin N) L ω)
    (𝔭 : BalabanParameters)
    (hε₀ : 0 < 𝔭.ε₀) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j ≤ p,
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F
            (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 k)) →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomainsOf N L p
      (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 k)) :=
  IsBlockAverage.regularPairsInDomainsOf_of_forall_isAxialContinuationOf
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)
    𝔭 hε₀ hα₀ hcG hϱL hϱ hm₁ hα₁' hα₁ hb

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.flatPair_mem_analyticityDomainsOf`. -/
example {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L p
      (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k)) j Xc :=
  IsBlockAverage.flatPair_mem_analyticityDomainsOf
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L))
    𝔭 p j hε₀ h𝔭 hr₁ hm₁ Xc

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.flatPair_mem_analyticityDomainsOf`. -/
example {N L : ℕ} [NeZero N] [NeZero L]
    {ω : ℝ} (hω : IsLieMeanThreshold (Fin 4) (Fin N) L ω)
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m')
    (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))) :
    flatPair _ _ _ ∈ 𝔭.analyticityDomainsOf N L p
      (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 k)) j Xc :=
  IsBlockAverage.flatPair_mem_analyticityDomainsOf
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)
    𝔭 p j hε₀ h𝔭 hr₁ hm₁ Xc

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.isAdmissibleAt_analyticityDomainsOf_one`. -/
example {N L : ℕ} [NeZero N] [NeZero L]
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
      (Matrix.tracelessPartCLM (Fin N))
      (𝔭.analyticityDomainsOf N L p
        (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k))) j 1 :=
  IsBlockAverage.isAdmissibleAt_analyticityDomainsOf_one
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L))
    𝔭 p j hε₀ h𝔭 hr₁ hm₁

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.isAdmissibleAt_analyticityDomainsOf_one`. -/
example {N L : ℕ} [NeZero N] [NeZero L]
    {ω : ℝ} (hω : IsLieMeanThreshold (Fin 4) (Fin N) L ω)
    (𝔭 : BalabanParameters) (p j : ℕ) (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') :
    IsAdmissibleAt (n := towerSize L 2 p) (M := L ^ 𝔭.m') (L := L)
      (Matrix.tracelessPartCLM (Fin N))
      (𝔭.analyticityDomainsOf N L p
        (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 k))) j 1 :=
  IsBlockAverage.isAdmissibleAt_analyticityDomainsOf_one
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)
    𝔭 p j hε₀ h𝔭 hr₁ hm₁

end Instances

end LatticeGauge
