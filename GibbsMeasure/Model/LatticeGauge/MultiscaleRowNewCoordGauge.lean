/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge

/-!
# The new coordinates of a row on gauge directions

The linearised new coordinates of a row intertwine the fine covariant difference with the
covariant difference of the averaged field and the tower gauge average, under local plaquette
bounds.
-/

@[expose] public section

open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace Multiscale

variable {L : ℕ} [NeZero L]

/-- **The derivative of a row of the new coordinates on gauge directions, at a row of a layer**:
there is `r > 0` such that, under the local plaquette bound of
`exists_hasFDerivAt_towerNewCoord_apply_of_layer`, the derivative `f` at `0` of
`Y ↦ Q_{K-i}(U, Y)(c)` satisfies `f (D(U) ω) = (D(Ū^i(U)) Q'_i(U) ω)(c)` for every `ω`. -/
theorem exists_hasFDerivAt_towerNewCoord_apply_gaugeDirection_of_layer (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i → ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ f : FineField ι A L N K →L[ℝ] selfAdjoint A,
      HasFDerivAt (fun Y ↦ towerNewCoord F U i Y c) f 0 ∧
        ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
          f (gaugeDirection (Pi.single · 1) U ω) =
            gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
              (towerGaugeAverage F U i ω) c := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_hasFDerivAt_towerNewCoord_apply_of_layer (ι := ι) (A := A) hL
  obtain ⟨r₂, hr₂, H₂⟩ :=
    exists_towerBlockSumAverage_gaugeDirection_apply_of_layer (ι := ι) (A := A) hL
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hεr F hF i hiK c hji s hs
    hU ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ := H₁ N K hN hkK Ω U hε₀ hC (hεr.trans_le (min_le_left _ _)) hF hiK c hji
    hs hU
  exact ⟨f, hf, fun ω ↦ (hfeq _).trans (H₂ N K hN hkK Ω U hε₀ hC
    (hεr.trans_le (min_le_right _ _)) hF hiK c hji hs hU ω)⟩

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_gaugeDirection_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_gaugeDirection_of_layer
