/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorCoercive
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur

/-!
# The coarse operator of the photon tower as a Gaussian block-spin coarse operator

The terminal coarse operator of the chamber, `D = b - b² Q (R + b Q♯Q)⁻¹ Q♯` with the reverse
map `Q♯ = c Qᴴ`, is the block-spin coarse operator `Matrix.penaltySchur (c⁻¹ R) Q b`
(`ChamberDirac.terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur`); at phases of modulus
one and blocks of `N` sites the chamber coarse operator is the block-spin coarse operator of its
fine operator in the fibre weight `(N |SignedPerm|)⁻¹`
(`AffineSignedPerm.coarseOperatorC_eq_penaltySchur`). The harmonic coercivity of the
photon tower (QED3_supplement.tex l.4465, Theorem 5.16 (a), last sentence; Step 3,
l.4517–4534) is then the general block-spin coercivity
`Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec` at the normalised
average `Q Qᴴ = c⁻¹` and the fine operator `c⁻¹ R` (accretive with constant `c⁻¹ μ`), whose
constant is `(b⁻¹ + c⁻¹ (c⁻¹ μ)⁻¹)⁻¹ = (b⁻¹ + μ⁻¹)⁻¹`:

* `ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur`,
* `AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur`,
* `AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_of_penaltySchur`:
  `Re ⟨v, 𝒟(ζ) v⟩ ≥ (b_k⁻¹ + (L^k m)⁻¹)⁻¹ ‖v‖²`.

Each is stated alongside the landed statement of `GibbsMeasure.Model.ChamberDirac.
BlockOperatorCoercive` and `…TowerCoarseOperatorCoercive`; the final examples assert
definitional equality of the three new theorem types with the corresponding existing theorem
types, at common universes.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4410–4466) and its proof, Step 3 (l.4517–4534).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The terminal coarse operator is a block-spin coarse operator**: with the reverse map
`c Qᴴ`, `c ≠ 0`, `terminalCoarseMaps R Q (c Qᴴ) b = penaltySchur (c⁻¹ R) Q b`. -/
theorem terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur (R : Matrix ι ι ℂ)
    (Q : Matrix κ ι ℂ) (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b = penaltySchur (((c⁻¹ : ℝ) : ℂ) • R) Q b := by
  rw [terminalCoarseMaps_eq, terminalFineMaps, Complex.ofReal_inv]
  exact sub_smul_mul_inv_mul_smul_conjTranspose_eq_penaltySchur R Q b
    (Complex.ofReal_ne_zero.2 hc)

/-- **Harmonic coercivity of the terminal coarse operator, from the general block-spin
coercivity**: the statement of `inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps`, proved by
`Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec` at `c⁻¹ R`,
accretive with constant `c⁻¹ μ`, and the contraction `Q Qᴴ = c⁻¹`. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur
    (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) {b c μ : ℝ} (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ)
    (hR : ∀ x, μ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (R *ᵥ x)).re)
    (hQ : Q * ((c : ℂ) • Qᴴ) = 1) (v : κ → ℂ) :
    (b⁻¹ + μ⁻¹)⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re := by
  rw [terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur R Q b hc.ne']
  have hQQ := mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one Q hc hQ
  have hA : ∀ x, c⁻¹ * μ * RCLike.re (star x ⬝ᵥ x) ≤
      RCLike.re (star x ⬝ᵥ ((((c⁻¹ : ℝ) : ℂ) • R) *ᵥ x)) := fun x ↦ by
    rw [RCLike.re_to_complex, RCLike.re_to_complex, smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR x) (inv_nonneg.2 hc.le)
  have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb
    (mul_pos (inv_pos.2 hc) hμ) (inv_nonneg.2 hc.le) hA
    (re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq (inv_nonneg.2 hc.le) hQQ) v
  have hconst : c⁻¹ * (c⁻¹ * μ)⁻¹ = μ⁻¹ := by
    rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hconst, re_star_dotProduct_self, RCLike.re_to_complex] at H
  exact H

end ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The chamber coarse operator is a block-spin coarse operator**: for phases of modulus one
and blocks of `N ≠ 0` sites, the coarse operator `D_k(B)` of the chamber is
`penaltySchur (C⁻¹ F) Q b`, with `F = η⁻¹ ∑ᵢ Δᵢ(z) + μ` the fine operator, `Q` the chamber
block average and `C = N |SignedPerm|` the fibre count. -/
theorem coarseOperatorC_eq_penaltySchur (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B]
    [Fintype B] (β : X → B) (η b μ : ℝ) {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    coarseOperatorC p γ w ρ β η b μ z ψ = penaltySchur
      (((((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) b := by
  have hC : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    Nat.mul_ne_zero hN0 Fintype.card_ne_zero
  dsimp only [coarseOperatorC]
  rw [blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1) hC
    (card_filter_chamber_eq β hN)]
  exact ChamberDirac.terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur _ _ _
    (Nat.cast_ne_zero.2 hC)

/-- **The chamber coarse operator at a `U(1)` connection is coercive, from the general
block-spin coercivity**: the statement of
`inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle`, with the last step through
`ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur`. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur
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
  exact ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur _ _
    hb hc hμ hR hQQ v

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section Tower

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Harmonic coercivity of the coarse operator of the tower, from the general block-spin
coercivity** (QED3_supplement.tex l.4465; Step 3, l.4517–4534): the statement of
`inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator`,
`Re ⟨v, 𝒟(ζ) v⟩ ≥ (b_k⁻¹ + (L^k m)⁻¹)⁻¹ ‖v‖²`, through the chamber statement
`AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur`
derived from the general block-spin coercivity. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_of_penaltySchur
    (hγ : ∀ ν, (γ ν).IsHermitian)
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
  exact inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur
    (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb hρ (towerBlockMap L k N) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
    (towerSitePhase L k N q αχ A ζ) (norm_towerSitePhase L q αχ k N A ζ) v

end Tower

end AbelianGauge

/-! ### The derived statements are the landed ones (at common universes) -/

universe u v w

open ChamberDirac in
example :
    type_of% @inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps.{u, v} =
      type_of% @inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur.{u, v} :=
  rfl

example :
    type_of% @inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle.{u, v, w} =
      type_of%
        @inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur.{u, v, w}
    := rfl

open AbelianGauge in
example :
    type_of% @inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator.{u} =
      type_of% @inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_of_penaltySchur.{u} :=
  rfl

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_of_penaltySchur' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_add_inv_mul_sum_norm_sq_le_re_towerCoarseOperator_of_penaltySchur

/-- info:
'AffineSignedPerm.coarseOperatorC_eq_penaltySchur' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.coarseOperatorC_eq_penaltySchur

/-- info:
'ChamberDirac.terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.terminalCoarseMaps_smul_conjTranspose_eq_penaltySchur

/-- info:
'ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps_of_penaltySchur

/-- info:
'AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AffineSignedPerm.inv_add_inv_mul_sum_norm_sq_le_re_coarseOperatorC_of_circle_of_penaltySchur
