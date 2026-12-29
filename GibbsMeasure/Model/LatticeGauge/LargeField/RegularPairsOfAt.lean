/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassOf
public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt

/-!
# The regular pairs in Bałaban's domains at the class constant `εᵥ`

The reduction of CMP 109 p. 262 (the regular pairs at smaller radii lie in Bałaban's spaces) to
the continuation half of the tower condition (iv), at the class constant `εᵥ` of the faithful
objects (`BalabanParameters.analyticityDomainsOfAt`, `BalabanParameters.RegularPairsInDomainsOfAt`)
and on [CA]'s levels `11 + m' + j ≤ p`:

* `BalabanParameters.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf`, for one-step maps
  `T` that read on a coarse link only the links with both end points in the two blocks of the link;
* `IsBlockAverage.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf`, for every member of
  `IsBlockAverage`, with its instances at the double-contour average (0.4) and at the Lie mean `𝓜`.

The proofs are those of `regularPairsInDomainsOf_of_forall_isAxialContinuationOf` with the class
constant a binder: the real half
`LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf` takes it as an
argument, and of `εᵥ` the proofs use only `0 < εᵥ` (the radius `α₀′` is chosen after `εᵥ`).

These are REDUCTIONS. Their hypothesis `hb` is the conclusion, at a fixed torus, of the faithful
continuation leaf (CMP 109 (1.17) at `εᵥ`), owed; that the continuations exist at the domains of
that leaf is the owed existence leaf (CMP 102b Proposition 9, extract G.md:175: the minimal
configuration "has an extension to an analytic function of `G^c`-valued small configurations `V'`").
On a fixed torus, at radii small for the torus. The identification of the print's class constant
with a letter chosen before `M` and the radii is INFERRED from CMP 102b Introduction L52–62 (its
constants `a₀, a₁, B₃` depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field
`ε₀` is chosen small, below the radii).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace BalabanParameters

/-- **Reduction of CMP 109 p. 262 for Bałaban's domains at the class constant `εᵥ`, on [CA]'s
levels** (`RegularPairsInDomainsOfAt`: the regular pairs at smaller radii lie in the spaces whose
tower condition (iv) reads the one-step maps `T` with minimisers of the class of constant `εᵥ`, at
the levels `j` with `11 + m' + j ≤ p` of the torus `(ℤ/2L^p)⁴`) **to the continuation half of (iv)
at `εᵥ`** (`hb`: for all small `α₀′`, at every decomposition satisfying (i)–(iii) at `α₀′, α₁′` on
such a level, every analytic continuation `U_m(V)` of the maps `T` along the twist tube with
minimisers of constant `εᵥ`, `IsAxialContinuationOf εᵥ … T`, satisfies the bounds (1.16) at the
twist `A′`: the conclusion of the faithful leaf O5, CMP 109 (1.17) at `εᵥ`, at a fixed torus,
owed), whenever each `T j` on a coarse link reads only the links with both end points in the two
blocks of the link (`hT`). It is `regularPairsInDomainsOf_of_forall_isAxialContinuationOf` with
the class constant a binder and the guard of [CA]'s levels; of `εᵥ` it uses only `0 < εᵥ`. On a
fixed torus, at radii small for the torus. The print's class constant read as a letter chosen
before `M` and the radii: INFERRED from CMP 102b Introduction L52–62 (its constants `a₀, a₁, B₃`
depend on `d` and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field `ε₀` is chosen small,
below the radii). -/
theorem regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf (𝔭 : BalabanParameters)
    {εᵥ : ℝ} {N L p : ℕ} [NeZero L] [NeZero N]
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hT : ∀ j (c : LatticeLink (Fin 4 → ZMod (towerSize L 2 j)) (Fin 4))
      (V V' : LevelField (Fin 4) (Fin N) L 2 (j + 1)),
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L 2 (j + 1))) (Fin 4),
        (torusBlockIndex L (towerSize L 2 j) l.site = c.site ∨
          torusBlockIndex L (towerSize L 2 j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L 2 j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → T j V c = T j V' c)
    (hεᵥ : 0 < εᵥ) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j, 11 + 𝔭.m' + j ≤ p →
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F T →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
          (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
            (cubeInterior 2
              (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
          (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A'))) :
    𝔭.RegularPairsInDomainsOfAt εᵥ N L p T := by
  have hC1 : 1 ≤ (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ) := by
    have : (0 : ℝ) ≤ Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) := by positivity
    linarith
  have hs : 0 < levelSpacing L p := levelSpacing_pos (NeZero.pos L) p
  obtain ⟨α₀', hb', hpos, h1, h2, h3, h4⟩ := (hb.and (eventually_mem_nhdsWithin.and
    ((LargeField.eventually_mul_lt_of_pos (A := 1) (by positivity :
      0 < εᵥ * levelSpacing L p ^ 2)).and
    ((LargeField.eventually_mul_lt_of_pos (A := Fintype.card (Fin 4) * 2) (by positivity :
      0 < εᵥ * levelSpacing L p ^ 3)).and
    ((LargeField.eventually_mul_lt_of_pos (A := (Fintype.card (Fin N) *
      Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)) hα₀).and
    (LargeField.eventually_mul_lt_of_pos (A := (L : ℝ) ^ p * (Fintype.card (Fin 4) *
      (2 * (‖Matrix.tracelessPartCLM (Fin N)‖ * (Fintype.card (Fin N) *
        Fintype.card (LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)) + 1 : ℝ)))))
      hα₀)))))).exists
  have hpos' : 0 < α₀' := hpos
  have hle : α₀' ≤ 𝔭.α₀ := by
    have := le_mul_of_one_le_left hpos'.le hC1
    linarith
  refine ⟨α₀', α₁', hpos', hα₁', fun j hj Xc P hP ↦ ?_⟩
  obtain ⟨u, hu, U, A', hd⟩ := hP
  unfold analyticityDomainsOfAt
  rw [Nat.cast_pow]
  have hbb : 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * α₀' ≤ 𝔭.cubeGauge * L * (L : ℝ) ^ 𝔭.m' * 𝔭.α₀ :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨u, hu, U, A', hd.mono subset_rfl hle hα₁ hle le_rfl hbb, fun m hm1 hmj ↦
    ⟨fun F hF ↦ hb' j hj Xc U A' _ hd m hm1 hmj F hF, fun V hV W hW ↦ ?_⟩⟩
  have hM : L ^ 𝔭.m₁' ∣ L ^ 𝔭.m' * L ^ j := (pow_dvd_pow L hm₁).trans (dvd_mul_right _ _)
  refine LargeField.towerBounds_of_isRegularDecomposition_of_isDomainAxialMinimiserOf hT hεᵥ hϱL
    hϱ hM (by omega) hpos'.le (by linarith) (by linarith) (by linarith) ?_ hd hV hW
  linarith

end BalabanParameters

open LargeField

namespace IsBlockAverage

/-- **Reduction of CMP 109 p. 262 for Bałaban's domains of every member of `IsBlockAverage`, at
the class constant `εᵥ`, on [CA]'s levels** (`RegularPairsInDomainsOfAt` at the maps
`𝓐 (towerSize L 2 k)` of the member) **to the continuation half of (iv) at `εᵥ` for those maps**
(`hb`, the conclusion of the faithful leaf O5 at a fixed torus, owed): the theorem of the same
name in `BalabanParameters` with its two-block hypothesis `hT` discharged by the locality of the
member (`apply_congr_of_twoBlock`); every other hypothesis verbatim. The print's class constant
read as `εᵥ`: INFERRED from CMP 102b Introduction L52–62 (its constants `a₀, a₁, B₃` depend on `d`
and `L` only, `ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field `ε₀` is chosen small, below the radii).
-/
theorem regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf
    {N L p M₀ : ℕ} [NeZero L] [NeZero N]
    {𝓐 : (M : ℕ) →
      (LatticeLink (Fin 4 → ZMod (L * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ) →
        LatticeLink (Fin 4 → ZMod M) (Fin 4) → Matrix.specialUnitaryGroup (Fin N) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (𝔭 : BalabanParameters) {εᵥ : ℝ}
    (hεᵥ : 0 < εᵥ) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j, 11 + 𝔭.m' + j ≤ p →
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j)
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
    𝔭.RegularPairsInDomainsOfAt εᵥ N L p
      (fun k ↦ 𝓐 (towerSize L 2 k)) :=
  𝔭.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf
    (T := fun k ↦ 𝓐 (towerSize L 2 k))
    (fun i _ _ _ h ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L 2 i) h) hεᵥ hα₀ hcG hϱL hϱ
    hm₁ hα₁' hα₁ hb

end IsBlockAverage

section Instances

/-- The instance at the double-contour average (0.4) of
`IsBlockAverage.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf`. -/
example
    {N L p : ℕ} [NeZero L] [NeZero N]
    (𝔭 : BalabanParameters) {εᵥ : ℝ}
    (hεᵥ : 0 < εᵥ) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j, 11 + 𝔭.m' + j ≤ p →
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j)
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
    𝔭.RegularPairsInDomainsOfAt εᵥ N L p
      (fun k ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k)) :=
  IsBlockAverage.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L))
    𝔭 hεᵥ hα₀ hcG hϱL hϱ hm₁ hα₁' hα₁ hb

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf`. -/
example
    {N L p : ℕ} [NeZero L] [NeZero N]
    {ω : ℝ} (hω : IsLieMeanThreshold (Fin 4) (Fin N) L ω)
    (𝔭 : BalabanParameters) {εᵥ : ℝ}
    (hεᵥ : 0 < εᵥ) (hα₀ : 0 < 𝔭.α₀)
    (hcG : 0 ≤ 𝔭.cubeGauge) (hϱL : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁') (hϱ : 4 ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') {α₁' : ℝ} (hα₁' : 0 < α₁') (hα₁ : α₁' ≤ 𝔭.α₁)
    (hb : ∀ᶠ α₀' in 𝓝[>] (0 : ℝ), ∀ j, 11 + 𝔭.m' + j ≤ p →
      ∀ (Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
        (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
          unitary (Matrix (Fin N) (Fin N) ℂ))
        (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
        (P : ConfigPair (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) (Matrix (Fin N) (Fin N) ℂ)),
        IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N))
          (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) (levelSpacing L j) α₀' α₁' α₀'
          (𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) (𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀') U A' P →
        ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j)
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
    𝔭.RegularPairsInDomainsOfAt εᵥ N L p
      (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L 2 k)) :=
  IsBlockAverage.regularPairsInDomainsOfAt_of_forall_isAxialContinuationOf
    (isBlockAverage_lieMeanExtendedBlockAverageMap hω)
    𝔭 hεᵥ hα₀ hcG hϱL hϱ hm₁ hα₁' hα₁ hb

end Instances

end LatticeGauge
