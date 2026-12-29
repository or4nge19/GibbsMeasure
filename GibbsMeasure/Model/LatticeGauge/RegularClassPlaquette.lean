/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# Plaquette bounds at a constant regularity threshold

A plaquette meeting the region forces a positive threshold. If it also meets the
domain of layer `J`, the bound at that scale follows by monotonicity of the squared
spacing. The link thresholds can vary arbitrarily.
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {ι : Type*} [LinearOrder ι]

/-- **A plaquette meeting `Ω_J` is within `α L^{-2J}` of `1`** on the regularity class at the
constant plaquette threshold `α`. The largest layer of its corners is at least `J`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_const {X A : Type*}
    [AddCommGroup X] [DecidableEq X] [CStarAlgebra A] {e : ι → X}
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {L k : ℕ} (hL : 1 ≤ L) {α : ℝ}
    (hα : 0 ≤ α) {εl : ℕ → ℝ} {Ω : ℕ → Finset X} {Y : Set X} {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e S L (fun _ ↦ α) εl Ω k Y) {J : ℕ} (hJ : J ≤ k)
    {p : LatticePlaquette X ι} (hpY : p.Meets e Y) (hp : p.Meets e (Ω J : Set X)) :
    ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ α * ((L : ℝ) ^ 2)⁻¹ ^ J := by
  have hle : J ≤ plaquetteLayer e k Ω p := le_plaquetteLayer_of_mem e hJ hp
  have hs : levelSpacing L J ^ 2 = ((L : ℝ) ^ 2)⁻¹ ^ J := by
    rw [levelSpacing, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [← hs]
  exact (hU.1 p hpY).le.trans (antitone_const_mul_levelSpacing_pow hL hα 2 hle)

/-- **A field of the regularity class at a constant plaquette threshold `α`, on a region met by a
plaquette, has `0 < α`**. -/
theorem pos_of_mem_domainRegularSet_const {X A : Type*} [AddCommGroup X] [DecidableEq X]
    [CStarAlgebra A] {e : ι → X} {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    {L k : ℕ} (hL : 1 ≤ L) {α : ℝ} {εl : ℕ → ℝ} {Ω : ℕ → Finset X} {Y : Set X}
    {U : LatticeLink X ι → unitary A} (hU : U ∈ domainRegularSet e S L (fun _ ↦ α) εl Ω k Y)
    {p : LatticePlaquette X ι} (hp : p.Meets e Y) : 0 < α := by
  exact pos_of_mul_pos_left ((norm_nonneg _).trans_lt (hU.1 p hp))
    (pow_pos (levelSpacing_pos hL _) 2).le

end LatticeGauge.LargeField
