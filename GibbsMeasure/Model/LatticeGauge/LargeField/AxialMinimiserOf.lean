/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassOf

/-!
# Axial minimisers of gauge-covariant one-step maps

The axial gauge of CMP 99a (1.15)–(1.19), as used by CMP 102b (A.md:63–66), for the minimisers
on a domain sequence whose data are those of one-step maps `A`:

* `LargeField.exists_isDomainAxialMinimiserOf_of_covariant`: for gauge-covariant maps `A`, every
  minimiser on the domains (`IsDomainMinimiser … A`, class constant `ε₀`) has a gauge transform
  that is an axial minimiser (`IsDomainAxialMinimiserOf ε₀ … A`) with the same data;
* `IsBlockAverage.exists_isDomainAxialMinimiserOf`: the same for every member of `IsBlockAverage`
  (covariance from its field `gaugeTransform`), with the instance at the Lie mean `𝓜`.

At the double-contour average (0.4) this is `LargeField.exists_axial_of_isMinimalConfiguration`.
It is step 5 of the route of the owed existence leaf O6 (lane BAL-TWIN r6 route.md): the passage
from the minimiser of CMP 102b Theorem 1 to the axial minimiser read by the continuation predicate
`IsAxialContinuationOf`. The existence of the minimiser (Theorem 1 for the step maps) is owed.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **Minimisers of gauge-covariant one-step maps in the axial gauge** (CMP 99a (1.15)–(1.19);
CMP 102b A.md:63–66): on a domain sequence `Ω`, for one-step maps `A` covariant under gauge
transformations (`A j (u • U) = (u ∘ c) • A j U`, `c` the block centres; CMP 98 (11)), every
minimiser `U` on the domains for the data `Φ` of the maps `A` with class constant `ε₀`
(`IsDomainMinimiser`) has a gauge transform `W = u • U` that is an axial minimiser with the same
data (`IsDomainAxialMinimiserOf ε₀ Ω Φ W A`): `exists_axialGauge_of_covariant` fixes the averaged
contour variables, and the class, the data and the action are gauge invariant. -/
theorem exists_isDomainAxialMinimiserOf_of_covariant {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {ε₀ : ℝ} {Φ : MixedField ι n L N K Ω} {U : LevelField ι n L N K}
    (hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U A) :
    ∃ W, IsDomainAxialMinimiserOf ε₀ Ω Φ W A := by
  obtain ⟨u, hu, hc⟩ := exists_axialGauge_of_covariant (ι := ι) (n := n) (L := L) (N := N) K M ϱ
    Ω hΩ A hA U
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U,
    ⟨(gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) u U).2 hU.1, hu.trans hU.2.1,
      fun W' hW' hM' ↦ ?_⟩, hc⟩
  rw [domainWilsonAction_gaugeTransform]
  exact hU.2.2 W' hW' hM'

end LargeField

open LargeField

namespace IsBlockAverage

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K M₀ : ℕ}
  [NeZero L] [NeZero N]

/-- **Minimisers of every member of `IsBlockAverage` in the axial gauge**:
`LargeField.exists_isDomainAxialMinimiserOf_of_covariant` at the maps `𝓐 (towerSize L N k)` of a
member, the covariance from the field `gaugeTransform` (CMP 98 (11)). -/
theorem exists_isDomainAxialMinimiserOf
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {ε₀ : ℝ} {Φ : MixedField ι n L N K Ω} {U : LevelField ι n L N K}
    (hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U
      (fun k ↦ 𝓐 (towerSize L N k))) :
    ∃ W, IsDomainAxialMinimiserOf ε₀ Ω Φ W (fun k ↦ 𝓐 (towerSize L N k)) :=
  exists_isDomainAxialMinimiserOf_of_covariant hΩ
    (fun j u U ↦ h𝓐.gaugeTransform (towerSize L N j) u U) hU

end IsBlockAverage

/-- The instance at the Lie mean `𝓜` (at a threshold `ω`) of
`IsBlockAverage.exists_isDomainAxialMinimiserOf`. -/
example {N L K : ℕ} [NeZero L] [NeZero N] {ω : ℝ} (hω : IsLieMeanThreshold (Fin 4) (Fin N) L ω)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {ε₀ : ℝ} {Φ : MixedField (Fin 4) (Fin N) L N K Ω}
    {U : LevelField (Fin 4) (Fin N) L N K}
    (hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix (Fin N) (Fin N) ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (Fin 4 → ZMod (towerSize L N K))) Φ U
      (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N k))) :
    ∃ W, IsDomainAxialMinimiserOf ε₀ Ω Φ W
      (fun k ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N k)) :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hω).exists_isDomainAxialMinimiserOf hΩ hU

end LatticeGauge
