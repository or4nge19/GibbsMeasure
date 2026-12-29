/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlFormPairing
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapSeparated

/-!
# CMP 102b (88) and Proposition 4 S2 on a domain sequence with a non-vacuous separation

T. Bałaban, CMP 102 (1985) 277, (87)–(88) (D.md:89–97) and Proposition 4 (D.md:157): the witnesses
owed by `exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap` ((88) through the
chain rule, with its bound) and by `analyticOnNhd_fderiv_towerFlatAction_sub` (S2, the derivative of
`V` analytic on the layered ball): with their constants, for EVERY `ϱ ≥ ϱ₀` both conclusions hold on
the domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site
outside `Ω₀` and a site of `Ω₁`, so that the separation clause speaks about a pair at distance
`> ϱ`; a site of `Ω₀ ∖ Ω₁`; retained rows of both levels; the guard; a complete axial order). At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

## Main statements

* `exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap_separated`
* `analyticOnNhd_fderiv_towerFlatAction_sub_separated`
-/

@[expose] public section

open Finset Metric Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b (88) through the chain rule on a domain sequence with a non-vacuous separation**
(the witness of `exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap`; at the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): with its
`a`, `B`, `ϱ₀`, for EVERY `ϱ ≥ ϱ₀` the derivative and its bound hold on the two-layer sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated`. -/
theorem exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap_separated
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ,
        ∃ ℓ : ScaledSup (layerCurlScaling A L 1 N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun B' l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o B')) ⟨b.1.1, b.1.2⟩)) ℓ A' ∧
          (∀ δ, ℓ δ =
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun A' l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' δ)) ⟨b.1.1, b.1.2⟩) +
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
              ScaledSup.toFun δ l' *
              ∑ b : ((ι → ZMod (towerSize L N 1)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) 1) :
                  Matrix (((ι → ZMod (towerSize L N 1)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N 1)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o A')) ⟨b.1.1, b.1.2⟩)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap (ι := ι) (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

/-- **CMP 102b Proposition 4, S2, on a domain sequence with a non-vacuous separation** (the
witness of `analyticOnNhd_fderiv_towerFlatAction_sub`; at the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed): with its `a₃`, `ϱ₀`, for EVERY `ϱ ≥ ϱ₀` the
derivative of `V` is analytic on the layered ball of radius `a₃` of the two-layer sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated`, for every `τ` and every weight `c`. -/
theorem analyticOnNhd_fderiv_towerFlatAction_sub_separated [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ c
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o B))) -
            ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
            (ball 0 a₃) := by
  obtain ⟨a₃, ha₃, ϱ₀, H⟩ := analyticOnNhd_fderiv_towerFlatAction_sub (ι := ι) (A := A) hL
  refine ⟨a₃, ha₃, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end LatticeGauge
