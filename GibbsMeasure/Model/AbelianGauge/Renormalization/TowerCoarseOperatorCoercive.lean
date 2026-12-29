/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber
public import GibbsMeasure.Model.ChamberDirac.BlockOperatorCoercive

/-!
# Harmonic coercivity of the coarse operator of the photon tower

QED3_supplement.tex l.4465 (Theorem 5.16 (a), last sentence): "If `𝛍_N > 0`, then
`Re 𝒟(ζ) ≥ (b_⋆⁻¹ + (L^{k⋆} 𝛍_N)⁻¹)⁻¹` for every `ζ`", proved in Step 3 (l.4517–4534). The fine
accretivity (`Re 𝒟_0 ≥ 𝛍_N` at a `U(1)` connection) and the contraction of the normalized chamber
average in the fiber weight are discharged here, at the existing operators:

* `AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle`: the chamber
  coarse operator at a `U(1)` connection, every mesh `η > 0`, penalty `b > 0`, mass `μ > 0`, equal
  blocks and phases of modulus one: `Re ⟨v, D v⟩ ≥ (b⁻¹ + μ⁻¹)⁻¹ ‖v‖²`;
* `AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator`: the coarse operator of the
  tower of `k ≥ 1` steps at a positive lattice mass `m`, every charge, boundary character,
  terminal field and fluctuation: the constant `(b_k⁻¹ + (L^k m)⁻¹)⁻¹`,
  `b_k = blockPenaltyCoeff L k`;
* `AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_chamberGamma_standard`: the
  same at the chamber spin matrices and the standard weights, for every `ρ ≥ 0`.

The lattice mass of the tower is the print's total mass `𝛍_N`; the bound is pointwise in the
fluctuation. Its mean over the box is not taken here.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4410–4466) and its proof, Steps 1–3 (l.4493–4534).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The chamber coarse operator at a `U(1)` connection is coercive with the harmonic constant**
(QED3_supplement.tex l.4465, l.4517–4534; QED3.tex 31a47c5 l.10304–10331 for the accretivity of
the fine operator): for a Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, mesh
`η > 0`, penalty `b > 0`, mass `μ > 0`, blocks of `N ≠ 0` sites and phases of modulus one,
`Re ⟨v, D v⟩ ≥ (b⁻¹ + μ⁻¹)⁻¹ ‖v‖²` for every coarse `v`. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle
    (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) {η b μ : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) (v : B × s → ℂ) :
    (b⁻¹ + μ⁻¹)⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ *ᵥ v)).re := by
  have hR : ∀ x, μ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
      (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1) *ᵥ x)).re := fun x ↦ by
    have h := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη
      u x
    rw [RCLike.re_to_complex] at h
    have h2 : (star x ⬝ᵥ x).re = ∑ a, ‖x a‖ ^ 2 := Matrix.re_star_dotProduct_self x
    rw [h2]
    exact h
  have hC : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    Nat.mul_ne_zero hN0 Fintype.card_ne_zero
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1) hC
    (card_filter_chamber_eq β hN)
  have hsurj : Function.Surjective (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) := by
    intro e
    have hne : ({x | β x = e} : Finset X).Nonempty := by
      rw [← Finset.card_pos, hN e]
      exact Nat.pos_of_ne_zero hN0
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, 1), (Finset.mem_filter.1 hx).2⟩
  have hQQ := blockAverageUnits_mul_blockLiftUnits (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) hsurj
  rw [hQ] at hQQ
  have hc : (0 : ℝ) < ((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero hC)
  dsimp only [coarseOperatorC]
  rw [hQ]
  exact ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps _ _ hb hc hμ hR hQQ v

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section Tower

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Harmonic coercivity of the coarse operator of the tower** (QED3_supplement.tex l.4465,
"If `𝛍_N > 0`, then `Re 𝒟(ζ) ≥ (b_⋆⁻¹ + (L^{k⋆} 𝛍_N)⁻¹)⁻¹` for every `ζ`"; Step 3,
l.4517–4534): for a Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`,
`k ≥ 1` and a positive lattice mass `m`, at every charge, boundary character, terminal field,
fluctuation and coarse vector `v`, `Re ⟨v, 𝒟(ζ) v⟩ ≥ (b_k⁻¹ + (L^k m)⁻¹)⁻¹ ‖v‖²` with the
penalty `b_k = blockPenaltyCoeff L k` of the tower. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (v : (Fin 3 → ZMod N) × s → ℂ) :
    ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v)).re := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  rw [towerCoarseOperator, hu]
  exact inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle
    (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb hρ (towerBlockMap L k N) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
    (towerSitePhase L k N q αχ A ζ) (norm_towerSitePhase L q αχ k N A ζ) v

end Tower

section ChamberData

variable (L : ℕ) [NeZero L]

/-- **Harmonic coercivity of the coarse operator of the tower at the chamber spin matrices and
the standard weights** (QED3_supplement.tex l.4412, l.4465): for `ρ ≥ 0` (in particular
`0 < ρ < 1`), `L > 1`, `k ≥ 1` and a positive lattice mass `m`, at every charge, boundary
character, terminal field, fluctuation and coarse vector,
`Re ⟨v, 𝒟(ζ) v⟩ ≥ (b_k⁻¹ + (L^k m)⁻¹)⁻¹ ‖v‖²`. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_chamberGamma_standard {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ *ᵥ
        v)).re :=
  inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N q αχ hm A ζ v

end ChamberData

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle

/-- info:
'AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator

/-- info:
'AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_chamberGamma_standard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_chamberGamma_standard
