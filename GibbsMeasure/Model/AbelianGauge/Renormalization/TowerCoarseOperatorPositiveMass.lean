/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZero

/-!
# The coarse operator of the photon tower at a positive lattice mass, and at charge zero

For a positive lattice mass the fine chamber operator at a real link field is strictly accretive
(QED3_supplement.tex l.4517–4531, Step 3: `Re 𝒟_0 ≥ μ_N`), the site phases of the tower have
modulus one and its fine link field is a `U(1)` field. Hence the blocked operator `B(ζ)`, the
coarse operator `𝒟(ζ)` and the fine operator `G_j = 𝒟_j + b_L R_j^* R_j` of a step
(l.4507–4515) are invertible at every terminal field and every fluctuation, and the step of the
tower holds without an invertibility premise. At charge zero the link field and the site phases
are trivial: the coarse operator is the free one, whatever the fields, and acts on a vector that
is constant in the site as `b_k μ / (μ + b_k)`, `μ = L^k m`. This file owns:

* `AbelianGauge.norm_towerStepPhase`, `AbelianGauge.norm_towerSitePhase`,
  `AbelianGauge.exists_circle_towerSeamLinkField`: the phases and the link field of the tower
  are unimodular;
* `AbelianGauge.isUnit_det_towerBlockedOperator_and_towerCoarseOperator`,
  `AbelianGauge.isUnit_det_terminalFineMaps_towerCoarseOperator`,
  `AbelianGauge.towerCoarseOperator_succ_of_pos`: invertibility at a positive lattice mass and
  the step of the tower without an invertibility premise;
* `AbelianGauge.towerCoarseOperator_charge_zero`, `AbelianGauge.towerBlockedOperator_charge_zero`,
  `AbelianGauge.towerCoarseOperator_charge_zero_mulVec_const`: the tower at charge zero.

## References

* QED3_supplement.tex: Theorem 5.16 and its proof, Steps 1–3 (l.4410–4531).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

/-! ### The phases of a step: modulus one, and charge zero -/

section GaugePhase

variable (L k N : ℕ) {T : ℕ}

/-- **The gauge at the centres of the unit blocks has modulus one.** -/
theorem norm_chamberUnitGaugePhase (q : ℝ) (ω : (Fin 3 → ZMod T) → ℝ)
    (z : Fin 3 → ZMod (L * N)) : ‖(chamberUnitGaugePhase L k N q ω z : ℂ)‖ = 1 := by
  rw [chamberUnitGaugePhase, coe_toUnits, Circle.norm_coe]

/-- **The gauge at the centres of the unit blocks is one at charge zero.** -/
theorem chamberUnitGaugePhase_charge_zero (ω : (Fin 3 → ZMod T) → ℝ)
    (z : Fin 3 → ZMod (L * N)) : chamberUnitGaugePhase L k N 0 ω z = 1 := by
  rw [chamberUnitGaugePhase, zero_mul, Circle.exp_zero, map_one]

/-- **The one-step block phases are one at charge zero.** -/
theorem chamberBlockPhase_charge_zero (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (z : Fin 3 → ZMod (L * N)) : chamberBlockPhase L k N 0 B z = 1 := by
  apply Units.ext
  simp only [chamberBlockPhase, coe_expPhaseC, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, Units.val_one]

end GaugePhase

/-! ### The phases and the link field of the tower are unimodular -/

section Modulus

variable (L : ℕ) [NeZero L]

/-- **The phases of an averaging map of the tower have modulus one** (QED3_supplement.tex
l.4493–4494: the backgrounds `𝓑_j` and the gauges `ω_j` are real). -/
theorem norm_towerStepPhase (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (y : Fin 3 → ZMod (L * N)) :
    ‖(towerStepPhase L k N q αχ A y : ℂ)‖ = 1 := by
  have h : L ^ k * (L * N) = L ^ (k + 1) * N := by ring
  have hB : ∀ l, ((chamberPhotonField L (k + 1) N h A +
      chamberSeamField (L ^ k * (L * N)) αχ) l).im = 0 := fun l ↦ by
    simp only [Pi.add_apply, Complex.add_im, chamberPhotonField, chamberSeamField,
      Complex.ofReal_im, add_zero]
  rw [towerStepPhase_eq L k N rfl h q αχ A, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val,
    norm_inv, norm_chamberBlockPhase_of_im_eq_zero L k N q hB y, norm_chamberUnitGaugePhase,
    inv_one, mul_one]

/-- **The site phases of the tower have modulus one** (QED3_supplement.tex l.4493–4500), at
every terminal field and every fluctuation. -/
theorem norm_towerSitePhase (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∀ (k N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ζ : TowerFluct (Fin 3) L N k) (x : Fin 3 → ZMod (towerSize L N k)),
      ‖(towerSitePhase L k N q αχ A ζ x : ℂ)‖ = 1
  | 0, _, _, _, _, _ => by
    rw [towerSitePhase_zero, Units.val_one, norm_one]
  | k + 1, N, _, _, _, _ => by
    rw [towerSitePhase_succ, Units.val_mul, norm_mul, norm_towerStepPhase,
      norm_towerSitePhase q αχ k (L * N), mul_one]

/-- **The fine link field of the tower is a `U(1)` field** (QED3_supplement.tex l.4439–4442: the
fine field and the boundary character are real). -/
theorem exists_circle_towerSeamLinkField (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) :
    ∃ u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle,
      towerSeamLinkField L k N q αχ A ζ = fun c ↦ (u c : ℂ) := by
  have hr : (fun l ↦ (towerField (Fin 3) L k N A ζ l : ℂ)) +
      chamberSeamField (towerSize L N k) αχ =
      fun l ↦ ((towerField (Fin 3) L k N A ζ l +
        CubicalCochain.seam (n := fun _ ↦ towerSize L N k) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    simp only [Pi.add_apply, chamberSeamField, Complex.ofReal_add]
  refine ⟨fun c ↦ Circle.exp (q * (towerField (Fin 3) L k N A ζ
    (LatticeLink.equivCubicalCell.symm c) +
      CubicalCochain.seam (n := fun _ ↦ towerSize L N k) αχ
        (LatticeLink.equivCubicalCell (LatticeLink.equivCubicalCell.symm c)))), ?_⟩
  rw [towerSeamLinkField, hr, linkPhaseC_ofReal_eq_circle]

/-- **Every site of the coarse torus is the block of a fine site.** -/
theorem towerBlockMap_surjective (k N : ℕ) [NeZero N] :
    Function.Surjective (towerBlockMap L k N) := fun z ↦
  ⟨(siteCast (towerSize_eq k)).symm (torusBlockCenter (L ^ k) N z), by
    rw [towerBlockMap, Equiv.apply_symm_apply, torusBlockIndex_torusBlockCenter]⟩

end Modulus

/-! ### Invertibility at a positive lattice mass -/

section Invertible

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The blocked and the coarse operator of the tower are invertible at a positive lattice
mass** (QED3_supplement.tex l.4444–4447, l.4517–4531: `Re 𝒟_0 ≥ μ_N > 0`): for a Hermitian spin
family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1` and `k ≥ 1`, at every terminal field and
every fluctuation. -/
theorem isUnit_det_towerBlockedOperator_and_towerCoarseOperator (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det ∧
      IsUnit (towerCoarseOperator L γ w ρ k N q αχ m A ζ).det := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have H := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb hρ (towerBlockMap L k N) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
    (towerSitePhase L k N q αχ A ζ) (norm_towerSitePhase L q αχ k N A ζ)
  rw [towerBlockedOperator, towerCoarseOperator, hu]
  exact ⟨H.2.1, H.2.2⟩

/-- **The fine operator of a step of the tower is invertible at a positive lattice mass**
(QED3_supplement.tex l.4507–4509, `G_j = 𝒟_j + b_L R_j^* R_j`; l.4517–4531): for the coarse
operator of a tower of `k ≥ 1` steps above `(ℤ/L N)³`, at every terminal field and fluctuation,
with the averaging map of the step to `(ℤ/N)³` at any terminal field `A`. -/
theorem isUnit_det_terminalFineMaps_towerCoarseOperator (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ)
    (ζ' : TowerFluct (Fin 3) L (L * N) k) :
    IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m A' ζ')
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k (L * N) q αχ A' ζ'
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hN' : ∀ e', #{e : Fin 3 → ZMod (L * N) | torusBlockIndex L N e = e'} = L ^ 3 := by
    intro e'
    have h := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl e'
    simp only [siteCast_rfl] at h
    exact h
  have H := isUnit_det_terminalFineMaps_coarseOperatorC_of_circle
    (ZMod.torusCast (towerSize L (L * N) k)) hγ hw0 hwb hρ (towerBlockMap L k (L * N)) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
    (towerSitePhase L k (L * N) q αχ A' ζ') (norm_towerSitePhase L q αχ k (L * N) A' ζ')
    (torusBlockIndex L N) (towerStepPhase L k N q αχ A) (norm_towerStepPhase L k N q αχ A)
    (pow_ne_zero 3 (NeZero.ne L)) hN' (one_div_nonneg.2 (Nat.cast_nonneg L))
  rw [towerCoarseOperator, hu]
  exact H

/-- **The step of the tower at a positive lattice mass** (QED3_supplement.tex l.4507–4515,
`𝒟_{j+1} = L [b_L - b_L² R_j G_j⁻¹ R_j^*]`, with l.4517–4531): for a Hermitian spin family,
nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and a positive lattice mass, the coarse
operator of the tower of `k + 1` steps above `(ℤ/N)³` is `L` times the coarse operator of the
block step over the coarse operator of the tower of `k` steps above `(ℤ/L N)³`, at every terminal
field and every fluctuation, with no invertibility premise. -/
theorem towerCoarseOperator_succ_of_pos (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalCoarseMaps
        (towerCoarseOperator L γ w ρ k (L * N) q αχ m
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
        (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (1 / (L : ℝ)) :=
  towerCoarseOperator_succ L γ w ρ hL hk N q αχ m A ζ
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk
      (L * N) q αχ hm _ _).1
    (isUnit_det_terminalFineMaps_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk N q αχ hm A _
      _)

end Invertible

/-! ### The tower at charge zero -/

section ChargeZero

variable (L : ℕ) [NeZero L]

/-- **The phases of an averaging map of the tower are one at charge zero.** -/
theorem towerStepPhase_charge_zero (k N : ℕ) [NeZero N] (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (y : Fin 3 → ZMod (L * N)) :
    towerStepPhase L k N 0 αχ A y = 1 := by
  have h : L ^ k * (L * N) = L ^ (k + 1) * N := by ring
  simp only [towerStepPhase_eq L k N rfl h 0 αχ A, chamberBlockPhase_charge_zero,
    chamberUnitGaugePhase_charge_zero, inv_one, mul_one]

/-- **The site phases of the tower are one at charge zero**, at every terminal field and every
fluctuation. -/
theorem towerSitePhase_charge_zero (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∀ (k N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ζ : TowerFluct (Fin 3) L N k) (x : Fin 3 → ZMod (towerSize L N k)),
      towerSitePhase L k N 0 αχ A ζ x = 1
  | 0, _, _, _, _, _ => rfl
  | k + 1, N, _, _, _, _ => by
    simp only [towerSitePhase_succ, towerStepPhase_charge_zero,
      towerSitePhase_charge_zero αχ k (L * N), mul_one]

/-- **The fine link field of the tower is one at charge zero.** -/
theorem towerSeamLinkField_charge_zero (k N : ℕ) [NeZero N]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) : towerSeamLinkField L k N 0 αχ A ζ = fun _ ↦ 1 := by
  funext c
  simp only [towerSeamLinkField, linkPhaseC, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero]

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The coarse operator of the tower at charge zero is the free one** (QED3_supplement.tex
l.4444–4447 at `q = 0`): it does not depend on the boundary character, on the terminal field or
on the fluctuations. -/
theorem towerCoarseOperator_charge_zero (k N : ℕ) [NeZero N]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    towerCoarseOperator L γ w ρ k N 0 αχ m A ζ =
      coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) (fun _ ↦ 1)
        (fun _ ↦ 1) := by
  rw [towerCoarseOperator, towerSeamLinkField_charge_zero,
    show towerSitePhase L k N 0 αχ A ζ = fun _ ↦ 1 from
      funext (towerSitePhase_charge_zero L αχ k N A ζ)]

/-- **The blocked operator of the tower at charge zero is the free one** (QED3_supplement.tex
l.4444–4447 at `q = 0`). -/
theorem towerBlockedOperator_charge_zero (k N : ℕ) [NeZero N]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    towerBlockedOperator L γ w ρ k N 0 αχ m A ζ =
      blockedOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) (fun _ ↦ 1)
        (fun _ ↦ 1) := by
  rw [towerBlockedOperator, towerSeamLinkField_charge_zero,
    show towerSitePhase L k N 0 αχ A ζ = fun _ ↦ 1 from
      funext (towerSitePhase_charge_zero L αχ k N A ζ)]

/-- **The coarse operator of the tower at charge zero on a vector constant in the site**
(QED3_supplement.tex l.4577–4580 at `q = 0`): for a Hermitian spin family, nonnegative balanced
weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and a positive lattice mass, at every terminal field and every
fluctuation, the coarse operator of the tower sends `1 ⊗ u` to `b_k μ / (μ + b_k)` times itself,
`μ = L^k m`. -/
theorem towerCoarseOperator_charge_zero_mulVec_const (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (u : s → ℂ) :
    towerCoarseOperator L γ w ρ k N 0 αχ m A ζ *ᵥ (fun e : (Fin 3 → ZMod N) × s ↦ u e.2) =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
          fun e : (Fin 3 → ZMod N) × s ↦ u e.2 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  rw [towerCoarseOperator_charge_zero]
  exact coarseOperatorC_one_mulVec_const (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb hρ
    (towerBlockMap L k N) (towerBlockMap_surjective L k N) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u

end ChargeZero

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerCoarseOperator_succ_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_succ_of_pos

/-- info:
'AbelianGauge.towerCoarseOperator_charge_zero_mulVec_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_charge_zero_mulVec_const
