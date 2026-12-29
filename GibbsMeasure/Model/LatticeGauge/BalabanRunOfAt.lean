/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt
public import GibbsMeasure.Model.LatticeGauge.BalabanRunOf

/-!
# Bałaban's runs and first-passage sequences at the class constant of (iv)

`representationRunOf`, `runningShiftOf` and `IsFirstPassageSequenceOf` (`BalabanRunOf`) read
`IsBalabanRepresentationOf … Dom T`, whose analyticity domains are `analyticityDomainsOf`, at
the class constant `𝔭.ε₀` of the minimisers of the tower condition (iv). The objects here have
the same bodies over `IsBalabanRepresentationOfAt … εᵥ … Dom T` (`BalabanRepresentationOfAt`), whose
analyticity domains are `analyticityDomainsOfAt εᵥ`: the class constant `εᵥ` is a binder, chosen
along `EventuallyChosenAt` before `M` and the radii (the identification of the print's class is
INFERRED from CMP 102b Introduction L52–62 (its constants `a₀, a₁, B₃` depend on `d` and `L` only,
`ε₀ ≤ a₀`) and CMP 109 p. 263 (the small-field `ε₀` is chosen small, below the radii)). The binders
are those of `BalabanRunOf` with `εᵥ` inserted after `𝔭`; at `εᵥ = 𝔭.ε₀` each is the object of
`BalabanRunOf`, by `rfl`.

* `representationRunOfAt`, `runningShiftOfAt`, `IsFirstPassageSequenceOfAt`;
* the bridges `representationRunOfAt_ε₀`, `runningShiftOfAt_ε₀`, `isFirstPassageSequenceOfAt_ε₀`;
* the two branches of the choice in the run: `representationRunOfAt_eq_choose`,
  `representationRunOfAt_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Classical in
/-- **The run of a bare coupling, at the class constant `εᵥ`** ([CA] Definition
1.2:def-couplings): `representationRunOf` over `IsBalabanRepresentationOfAt`, the value at level
`k` of the run `x` of a representation of the Wilson torus at bare coupling `g₀` for the one-step
maps `T` on the domains `Dom` whose analyticity domains are `analyticityDomainsOfAt εᵥ`, `0` if
there is none, a choice. At `εᵥ = 𝔭.ε₀` it is `representationRunOf`
(`representationRunOfAt_ε₀`). As for `representationRun`, that every representation has this run
up to and including its first exit from Bałaban's regime is conditional on the minimal
configurations of the levels of the tower (register HT-C, owed) and is not proved here. -/
def representationRunOfAt (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (εᵥ γ g₀ : ℝ) (k : ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    ℝ :=
  if h : ∃ x D, IsBalabanRepresentationOfAt N L 𝔭 εᵥ γ g₀ x D Dom T then h.choose k else 0

/-- **The running shift, at the class constant `εᵥ`** ([CA] (iii-c); [Y] (7.2)): `runningShiftOf`
over `representationRunOfAt`, `ζ_k(ζ) = x_k(g₀⁻²) - x_k(g₀⁻² - ζ)`. At `εᵥ = 𝔭.ε₀` it is
`runningShiftOf` (`runningShiftOfAt_ε₀`). -/
def runningShiftOfAt (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (εᵥ γ g₀ : ℝ) (k : ℕ)
    (ζ : ℝ) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    ℝ :=
  representationRunOfAt N L 𝔭 εᵥ γ g₀ k Dom T -
    representationRunOfAt N L 𝔭 εᵥ γ (√((g₀ ^ 2)⁻¹ - ζ))⁻¹ k Dom T

/-- **The first-passage sequences, at the class constant `εᵥ`** ([CA] (ii-𝕋-b), (ii-ℝ⁴)) for the
reference coupling `g`: `IsFirstPassageSequenceOf` over `IsBalabanRepresentationOfAt`, bare
couplings `g₀ j ∈ (0, g₋(g)]` with representations `(x j, D j)` whose analyticity domains are
`analyticityDomainsOfAt εᵥ`, the first passages `K j` of `x j` below `g⁻² + B♯`, `K j → ∞`, and
torus exponents `m j ≥ m_𝕋(g₋(g))`, `m j → ∞`. At `εᵥ = 𝔭.ε₀` it is `IsFirstPassageSequenceOf`
(`isFirstPassageSequenceOfAt_ε₀`). -/
def IsFirstPassageSequenceOfAt (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (εᵥ γ g : ℝ)
    (g₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (D : ℕ → (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L) (K m : ℕ → ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    Prop :=
  (∀ j, 0 < g₀ j ∧ (g ^ 2)⁻¹ + 𝔭.bSharp γ ≤ (g₀ j ^ 2)⁻¹ ∧
    IsBalabanRepresentationOfAt N L 𝔭 εᵥ γ (g₀ j) (x j) (D j) Dom T ∧
    IsLeast {k | x j k ≤ (g ^ 2)⁻¹ + 𝔭.bSharp γ} (K j) ∧
    𝔭.volumeFloor L ((g ^ 2)⁻¹ + 𝔭.bSharp γ) ≤ m j) ∧
  Tendsto K atTop atTop ∧ Tendsto m atTop atTop

/-! ### The bridges at the small-field threshold -/

/-- `representationRunOfAt` at `εᵥ = 𝔭.ε₀` is `representationRunOf`. -/
theorem representationRunOfAt_ε₀ (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ)
    (k : ℕ) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    representationRunOfAt N L 𝔭 𝔭.ε₀ γ g₀ k Dom T = representationRunOf N L 𝔭 γ g₀ k Dom T :=
  rfl

/-- `runningShiftOfAt` at `εᵥ = 𝔭.ε₀` is `runningShiftOf`. -/
theorem runningShiftOfAt_ε₀ (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g₀ : ℝ) (k : ℕ)
    (ζ : ℝ) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    runningShiftOfAt N L 𝔭 𝔭.ε₀ γ g₀ k ζ Dom T = runningShiftOf N L 𝔭 γ g₀ k ζ Dom T :=
  rfl

/-- `IsFirstPassageSequenceOfAt` at `εᵥ = 𝔭.ε₀` is `IsFirstPassageSequenceOf`. -/
theorem isFirstPassageSequenceOfAt_ε₀ (N L : ℕ) [NeZero L] (𝔭 : BalabanParameters) (γ g : ℝ)
    (g₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (D : ℕ → (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L) (K m : ℕ → ℕ)
    (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1)))
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j) :
    IsFirstPassageSequenceOfAt N L 𝔭 𝔭.ε₀ γ g g₀ x D K m Dom T =
      IsFirstPassageSequenceOf N L 𝔭 γ g g₀ x D K m Dom T :=
  rfl

/-! ### The two branches of the choice -/

/-- **The chosen run is the run of the chosen representation**: if the Wilson torus at `g₀` has a
representation at the class constant `εᵥ` (`IsBalabanRepresentationOfAt`), then
`representationRunOfAt` is the run of the chosen one. -/
theorem representationRunOfAt_eq_choose {N L : ℕ} [NeZero L] {𝔭 : BalabanParameters}
    {εᵥ γ g₀ : ℝ} {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (h : ∃ x D, IsBalabanRepresentationOfAt N L 𝔭 εᵥ γ g₀ x D Dom T) (k : ℕ) :
    representationRunOfAt N L 𝔭 εᵥ γ g₀ k Dom T = h.choose k := by
  unfold representationRunOfAt
  rw [dite_eq_left h]

/-- **Without a representation the run is `0`**: if the Wilson torus at `g₀` has no
representation at the class constant `εᵥ` (`IsBalabanRepresentationOfAt`), then
`representationRunOfAt` vanishes at every level. -/
theorem representationRunOfAt_eq_zero {N L : ℕ} [NeZero L] {𝔭 : BalabanParameters}
    {εᵥ γ g₀ : ℝ} {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (h : ¬ ∃ x D, IsBalabanRepresentationOfAt N L 𝔭 εᵥ γ g₀ x D Dom T) (k : ℕ) :
    representationRunOfAt N L 𝔭 εᵥ γ g₀ k Dom T = 0 := by
  unfold representationRunOfAt
  rw [dite_eq_right h]

end LatticeGauge
