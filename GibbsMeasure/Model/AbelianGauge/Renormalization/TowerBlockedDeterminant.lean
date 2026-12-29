/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorPositiveMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedOperatorDeterminant

/-!
# The blocked determinant of the photon tower at a positive lattice mass

For the doubled spins `γ_μ = diag(σ_μ, -σ_μ)` the blocked operator `B = L^k 𝒟_0 + b_k 𝓡^* 𝓡` of
the photon tower splits into a block and its adjoint, so `det B = |det B⁺|²`
(QED3_supplement.tex l.4562–4568). At a positive lattice mass `B⁺` is invertible, hence `det B`
is a positive real number at every terminal field and every fluctuation. This file owns:

* `AbelianGauge.det_towerBlockedOperator_pos`: the blocked determinant of the tower is positive
  (from `AffineSignedPerm.det_blockedOperatorC_pos_of_circle`).

## References

* QED3_supplement.tex: Theorem 5.16 (a) (l.4458–4466) and its proof, Step 6 (l.4555–4571).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

section Tower

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The blocked determinant of the tower is positive at a positive lattice mass**
(QED3_supplement.tex l.4458–4460, l.4562–4568): for the doubled spins `γ_μ = diag(σ_μ, -σ_μ)`
with Hermitian `σ`, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and a positive
lattice mass, `det B(ζ)` is a positive real number at every charge, boundary character, terminal
field and fluctuation. -/
theorem det_towerBlockedOperator_pos {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    0 < (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
      ζ).det := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  rw [towerBlockedOperator, hu]
  exact det_blockedOperatorC_pos_of_circle (ZMod.torusCast (towerSize L N k)) hσ hw0 hwb hρ
    (towerBlockMap L k N) hη hb.le hμ u (towerSitePhase L k N q αχ A ζ)
    (norm_towerSitePhase L q αχ k N A ζ)

end Tower

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_towerBlockedOperator_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_pos
