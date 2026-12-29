/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureTorusConfiguration

/-!
# At the torus the premises of the leaf with a torus configuration are the pinned premise

T. Bałaban, CMP 102 (1985), 277–309, Theorem 1 (p. 279) with (7) on p. 278. The owed lgt leaf
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration` (text certified by review
RV114 A3, coordinator ruling 34 item 1) has the premises (P1) `MixedCurvatureSmallOnDefinedOf` at
the double-contour average (0.4) and (P2) a torus configuration carrying the data with its mixed
plaquettes of the finest level within `ε₁`, on `Ω′ = truncatedDomains Ω k`; the pinned leaf
`exists_minimalOrbit_and_unique_criticalOrbit` has the premise `MixedCurvatureSmall Ω′ ε₁ Φ`.

* `onDefinedOf_and_exists_torusConfiguration_iff_of_eq_univ`: on a domain sequence whose first
  domain is the whole torus, (P1) ∧ (P2) is equivalent to `MixedCurvatureSmall` (`⇐` is
  `MixedCurvatureSmall.onDefinedOf_and_exists_torusConfiguration`; `⇒` uses (P1) only:
  `mixedCurvatureSmallOnDefinedOf_iff_of_eq_univ`, every bond of a plaquette of `Λ_0` is data);
* `onDefinedOf_and_exists_torusConfiguration_truncatedDomains_iff_of_eq_univ`: the same in the
  leaf's objects, at `truncatedDomains Ω k` for every `k`;
* `onDefinedOf_and_exists_torusConfiguration_truncatedDomains_iff_univ`: the witness, the sequence
  equal to the whole torus at every level (`Ω_j ≠ ∅` for every `j ≤ K`).

So at the torus the new leaf and the pinned leaf have equivalent premises (their conclusions are
the same text); they differ only at a proper first domain
(`exists_flat_torusConfiguration_not_mixedCurvatureSmall`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **At the torus (P1) ∧ (P2) is the pinned premise** (CMP 102b (7); review RV114 A3): on a
domain sequence with `Ω₀` the whole torus, the two premises of the leaf with a torus configuration
hold iff `MixedCurvatureSmall Ω ε₁ Φ`. The direction `⇒` uses (P1) only. -/
theorem onDefinedOf_and_exists_torusConfiguration_iff_of_eq_univ {Mc : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (h0 : Ω 0 = univ) {ε₁ : ℝ} {Φ : MixedField ι n L N K Ω} :
    (MixedCurvatureSmallOnDefinedOf Ω ε₁ Φ
        (fun j (U : LevelField ι n L N (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
      ∃ W : LevelField ι n L N K,
        (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
            (hb : b ∈ retainedBonds L N K Ω (Fin.last K)),
          W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          IsMixedPlaquette Ω (Fin.last K) p →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ < ε₁) ↔
      MixedCurvatureSmall Ω ε₁ Φ :=
  ⟨fun h ↦ (mixedCurvatureSmallOf_torusSpecialUnitaryBlockAverageMap ε₁ Φ) ▸
      (mixedCurvatureSmallOnDefinedOf_iff_of_eq_univ hΩ h0).1 h.1,
    MixedCurvatureSmall.onDefinedOf_and_exists_torusConfiguration⟩

/-- **The equivalence in the leaf's objects** (`Ω′ = truncatedDomains Ω k`, every `k`): on a
domain sequence with `Ω₀` the whole torus, the premises (P1) ∧ (P2) of
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration` at `Ω′` are equivalent to the
premise `MixedCurvatureSmall Ω′ ε₁ Φ` of `exists_minimalOrbit_and_unique_criticalOrbit`. -/
theorem onDefinedOf_and_exists_torusConfiguration_truncatedDomains_iff_of_eq_univ {Mc : ℕ}
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (h0 : Ω 0 = univ) (k : ℕ) {ε₁ : ℝ} {Φ : MixedField ι n L N K (truncatedDomains Ω k)} :
    (MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω k) ε₁ Φ
        (fun j (U : LevelField ι n L N (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
      ∃ W : LevelField ι n L N K,
        (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
            (hb : b ∈ retainedBonds L N K (truncatedDomains Ω k) (Fin.last K)),
          W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ < ε₁) ↔
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ :=
  onDefinedOf_and_exists_torusConfiguration_iff_of_eq_univ
    (isDomainSequence_truncatedDomains hΩ k) (by simp [truncatedDomains, h0])

/-- **Witness: the equivalence at the sequence equal to the torus at every level** (every cube side
`Mc`, separation `ϱ`, truncation `k`; `Ω_j` is the whole torus, not empty, for every `j ≤ K`, so
the levels `Λ_j`, `j ≥ 1`, carry data). It shows that the hypotheses are satisfiable with data at
every level; it exhibits no data on either side and no sequence with a proper `Ω₁` (review RV117
A4). -/
theorem onDefinedOf_and_exists_torusConfiguration_truncatedDomains_iff_univ (Mc : ℕ) (ϱ : ℝ)
    (k : ℕ) {ε₁ : ℝ} {Φ : MixedField ι n L N K
      (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k)} :
    (MixedCurvatureSmallOnDefinedOf
        (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k) ε₁ Φ
        (fun j (U : LevelField ι n L N (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
      ∃ W : LevelField ι n L N K,
        (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
            (hb : b ∈ retainedBonds L N K
              (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k)
              (Fin.last K)),
          W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          IsMixedPlaquette
              (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k)
              (Fin.last K) p →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ < ε₁) ↔
      MixedCurvatureSmall
        (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k) ε₁ Φ :=
  onDefinedOf_and_exists_torusConfiguration_truncatedDomains_iff_of_eq_univ
    (isDomainSequence_univ K Mc ϱ) rfl k

end LatticeGauge.LargeField
