/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepIntegration

/-!
# The determinant identity and the inverse of the coarse operator of the photon tower

The coarse operator `𝒟 = b_k - b_k² 𝓡 B⁻¹ 𝓡^*` and the blocked operator
`B = L^k 𝒟_0 + b_k 𝓡^* 𝓡` of the photon tower satisfy
`det 𝒟 · det B = b_k^{n} det (L^k 𝒟_0)` (QED3_supplement.tex l.4556), and for a positive lattice
mass `𝒟⁻¹ = b_k⁻¹ + 𝓡 (L^k 𝒟_0)⁻¹ 𝓡^*` (l.4533–4534). This file owns:

* `AbelianGauge.det_towerBlockedOperator_mul_det_towerCoarseOperator`: the determinant identity
  at every depth, where `det B` is a unit;
* `AbelianGauge.towerCoarseOperator_inv`: the inverse of the coarse operator at a positive
  lattice mass, at every depth `k ≥ 1`, every terminal field and every fluctuation;
* `AbelianGauge.towerCoarseOperator_of_det_towerBlockedOperator_eq_zero`: where `det B = 0`
  the coarse operator of the definition is `b_k • 1` (the matrix inverse of a singular matrix
  is `0`); the source defines `𝒟` off this set (QED3_supplement.tex l.5161).

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 3 and 5 (l.4517–4534, l.4549–4557).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

section Inverse

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The determinant identity of the tower** (QED3_supplement.tex l.4556,
`det 𝒟 · det B = b_⋆^{4 n} det (L^{k} 𝒟_0)`): at every depth `k`, terminal field and
fluctuation at which `det B` is a unit, the product of the determinants of the blocked and of
the coarse operator is `b_k` to the number of coarse modes times the determinant of
`L^k (∑ᵢ Δᵢ + m)` at the fine link field. -/
theorem det_towerBlockedOperator_mul_det_towerCoarseOperator (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det) :
    (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det *
        (towerCoarseOperator L γ w ρ k N q αχ m A ζ).det =
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × s) *
        ((L : ℂ) ^ k • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
          (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1)).det := by
  rw [towerBlockedOperator_eq] at hB ⊢
  rw [towerCoarseOperator_eq, ChamberDirac.det_terminalCoarseMaps hB, mul_div_assoc',
    mul_div_cancel_left₀ _ hB.ne_zero]

/-- **The inverse of the coarse operator of the tower at a positive lattice mass**
(QED3_supplement.tex l.4533–4534, `𝒟_{k}⁻¹ = b_k⁻¹ + L^{-k} 𝓡 𝒟_0⁻¹ 𝓡^*`): for a Hermitian spin
family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`, at every terminal
field and every fluctuation, `𝒟⁻¹ = b_k⁻¹ + 𝓡 (L^k (∑ᵢ Δᵢ + m))⁻¹ 𝓡^*`, with the block average
and its reverse of the tower's site phases. -/
theorem towerCoarseOperator_inv (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) :
    (towerCoarseOperator L γ w ρ k N q αχ m A ζ)⁻¹ =
      ((((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ))⁻¹ • 1 :
          Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ) +
        blockAverageUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ A ζ v.1) *
          ((L : ℂ) ^ k • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
            (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v.1)
            (fun v ↦ towerSitePhase L k N q αχ A ζ v.1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  obtain ⟨hB, hD⟩ := isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb
    hρ hL hk N q αχ hm A ζ
  have h := hB.mul hD
  rw [det_towerBlockedOperator_mul_det_towerCoarseOperator L γ w ρ k N q αχ m A ζ hB] at h
  have hR := isUnit_of_mul_isUnit_right h
  rw [towerBlockedOperator_eq] at hB
  rw [towerCoarseOperator_eq, ChamberDirac.inv_terminalCoarseMaps hb hR hB]

/-- **The coarse operator of the tower where the blocked determinant vanishes**: the matrix
inverse of a singular matrix is `0`, so where `det B(ζ) = 0` the coarse operator of the
definition is `b_k • 1`. The source defines `𝒟` off the null set `{det B = 0}`
(QED3_supplement.tex l.5161); no statement on the tower reads this value. -/
theorem towerCoarseOperator_of_det_towerBlockedOperator_eq_zero (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det = 0) :
    towerCoarseOperator L γ w ρ k N q αχ m A ζ =
      (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) • 1 :
        Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ) := by
  rw [towerBlockedOperator_eq] at hB
  rw [towerCoarseOperator_eq]
  exact ChamberDirac.terminalCoarseMaps_of_det_eq_zero hB

end Inverse

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_towerBlockedOperator_mul_det_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_mul_det_towerCoarseOperator

/-- info:
'AbelianGauge.towerCoarseOperator_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_inv

/-- info:
'AbelianGauge.towerCoarseOperator_of_det_towerBlockedOperator_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_of_det_towerBlockedOperator_eq_zero
