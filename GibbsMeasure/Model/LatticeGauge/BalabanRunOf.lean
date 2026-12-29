/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOf

/-!
# Bałaban's runs and first-passage sequences with the analyticity domains of their steps

`representationRun`, `runningShift` and `IsFirstPassageSequence` (`BalabanRepresentation`) read
`IsBalabanRepresentation … Dom T`, whose three analyticity clauses are on `analyticityDomains`,
the carrier's domains with the tower condition (iv) read through the double-contour average
(0.4): at `T ≠ (0.4)`, e.g. [CA]'s `𝓜`, they inherit its hybrid. The objects here have the same
bodies over `IsBalabanRepresentationOf … Dom T` (`BalabanRepresentationOf`), whose analyticity
domains are read through the same one-step maps `T` as its steps. These domains are
`analyticityDomainsOf`, at the class constant `𝔭.ε₀` of the minimisers of (iv), not Bałaban's
spaces: at that constant the continuation half of (iv) is void on every domain with a collar
plaquette (`AxialContinuationCollar`; register D2′). The binders are the old ones in the old
order under the old names, `Dom` and `T` explicit with no default. At (0.4) each is the old object
at the same `Dom`, by `rfl`.

* `representationRunOf`, `runningShiftOf`, `IsFirstPassageSequenceOf`;
* the bridges `representationRunOf_torusSpecialUnitaryBlockAverageMap`,
  `runningShiftOf_torusSpecialUnitaryBlockAverageMap`,
  `isFirstPassageSequenceOf_torusSpecialUnitaryBlockAverageMap`;
* the two branches of the choice in the run: `representationRunOf_eq_choose`,
  `representationRunOf_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Classical in
/-- **The run of a bare coupling, with the analyticity domains of its steps** ([CA] Definition
1.2:def-couplings): `representationRun` over `IsBalabanRepresentationOf`, the value at level `k`
of the run `x` of a representation of the Wilson torus at bare coupling `g₀` for the one-step
maps `T` on the domains `Dom` whose analyticity domains read the tower condition (iv) through the
same `T` (`analyticityDomainsOf`, class constant `𝔭.ε₀`), `0` if there is none, a choice. `Dom` and
`T` are explicit, with no default; [CA]'s maps; the analyticity clauses are on the carrier's
domains (register D2′). At the double-contour average (0.4) it is `representationRun` at the
same `Dom` (`representationRunOf_torusSpecialUnitaryBlockAverageMap`). As for
`representationRun`, that every representation has this run up to and including its first exit
from Bałaban's regime is conditional on the minimal configurations of the levels of the tower
(register HT-C, owed) and is not proved here. -/
def representationRunOf (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    ℝ :=
  if h : ∃ x D, IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T then h.choose k else 0

/-- **The running shift, with the analyticity domains of its steps** ([CA] (iii-c); [Y] (7.2)):
`runningShift` over `representationRunOf`, the bare inverse coupling shifted,
`g₀⁻² ↦ g₀⁻² - ζ`, `ζ_k(ζ) = x_k(g₀⁻²) - x_k(g₀⁻² - ζ)`, for the runs of the one-step maps `T`
on the domains `Dom` whose analyticity domains read (iv) through the same `T`
(`representationRunOf`); [CA]'s maps; the analyticity clauses are on the carrier's domains
(register D2′). At the double-contour average (0.4) it is `runningShift` at the same `Dom`
(`runningShiftOf_torusSpecialUnitaryBlockAverageMap`). -/
def runningShiftOf (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ) (ζ : ℝ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    ℝ :=
  representationRunOf N L 𝔭 γ g₀ k Dom T -
    representationRunOf N L 𝔭 γ (√((g₀ ^ 2)⁻¹ - ζ))⁻¹ k Dom T

/-- **The first-passage sequences, with the analyticity domains of their steps** ([CA] (ii-𝕋-b),
(ii-ℝ⁴)) for the reference coupling `g`: `IsFirstPassageSequence` over
`IsBalabanRepresentationOf`, bare couplings `g₀ j ∈ (0, g₋(g)]` (`g₋(g)⁻² = g⁻² + B♯`, [CA]
(1.2:eq-flow-constants-3), at the printed `B♯ = C_β + ς̄(γ)`, `bSharp`) with Bałaban's
representations `(x j, D j)` for the one-step maps `T` on the domains `Dom` whose analyticity
domains read (iv) through the same `T`, the first passages `K j` of `x j` below `g⁻² + B♯`,
`K j → ∞`, and torus exponents `m j ≥ m_𝕋(g₋(g))`, `m j → ∞`; [CA]'s maps; the analyticity
clauses are on the carrier's domains (register D2′). At the double-contour average (0.4) it is
`IsFirstPassageSequence` at the same `Dom`
(`isFirstPassageSequenceOf_torusSpecialUnitaryBlockAverageMap`). -/
def IsFirstPassageSequenceOf (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g : ℝ)
    (g₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (D : ℕ → (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L) (K m : ℕ → ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  (∀ j, 0 < g₀ j ∧ (g ^ 2)⁻¹ + 𝔭.bSharp γ ≤ (g₀ j ^ 2)⁻¹ ∧
    IsBalabanRepresentationOf N L 𝔭 γ (g₀ j) (x j) (D j) Dom T ∧
    IsLeast {k | x j k ≤ (g ^ 2)⁻¹ + 𝔭.bSharp γ} (K j) ∧
    𝔭.volumeFloor L ((g ^ 2)⁻¹ + 𝔭.bSharp γ) ≤ m j) ∧
  Tendsto K atTop atTop ∧ Tendsto m atTop atTop

/-! ### The bridges at the double-contour average (0.4) -/

/-- `representationRunOf` at the double-contour average (0.4) is `representationRun` at the same
domains `Dom`. -/
theorem representationRunOf_torusSpecialUnitaryBlockAverageMap (N L : ℕ) [NeZero L]
    (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))) :
    representationRunOf N L 𝔭 γ g₀ k Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) =
      representationRun N L 𝔭 γ g₀ k Dom :=
  rfl

/-- `runningShiftOf` at the double-contour average (0.4) is `runningShift` at the same domains
`Dom`. -/
theorem runningShiftOf_torusSpecialUnitaryBlockAverageMap (N L : ℕ) [NeZero L]
    (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ) (ζ : ℝ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))) :
    runningShiftOf N L 𝔭 γ g₀ k ζ Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) =
      runningShift N L 𝔭 γ g₀ k ζ Dom :=
  rfl

/-- `IsFirstPassageSequenceOf` at the double-contour average (0.4) is `IsFirstPassageSequence` at
the same domains `Dom`. -/
theorem isFirstPassageSequenceOf_torusSpecialUnitaryBlockAverageMap (N L : ℕ) [NeZero L]
    (𝔭 : BalabanParameters) (γ g : ℝ) (g₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (D : ℕ → (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L) (K m : ℕ → ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))) :
    IsFirstPassageSequenceOf N L 𝔭 γ g g₀ x D K m Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) =
      IsFirstPassageSequence N L 𝔭 γ g g₀ x D K m Dom :=
  rfl

/-! ### The two branches of the choice -/

/-- **The chosen run is the run of the chosen representation**: if the Wilson torus at `g₀` has a
representation for the one-step maps `T` on the domains `Dom` (`IsBalabanRepresentationOf`), then
`representationRunOf` is the run of the chosen one. -/
theorem representationRunOf_eq_choose {N L : ℕ} [NeZero L] {𝔭 : BalabanParameters} {γ g₀ : ℝ}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (h : ∃ x D, IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T) (k : ℕ) :
    representationRunOf N L 𝔭 γ g₀ k Dom T = h.choose k := by
  unfold representationRunOf
  rw [dite_eq_left h]

/-- **Without a representation the run is `0`**: if the Wilson torus at `g₀` has no
representation for the one-step maps `T` on the domains `Dom` (`IsBalabanRepresentationOf`), then
`representationRunOf` vanishes at every level. -/
theorem representationRunOf_eq_zero {N L : ℕ} [NeZero L] {𝔭 : BalabanParameters} {γ g₀ : ℝ}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (h : ¬ ∃ x D, IsBalabanRepresentationOf N L 𝔭 γ g₀ x D Dom T) (k : ℕ) :
    representationRunOf N L 𝔭 γ g₀ k Dom T = 0 := by
  unfold representationRunOf
  rw [dite_eq_right h]

end LatticeGauge
