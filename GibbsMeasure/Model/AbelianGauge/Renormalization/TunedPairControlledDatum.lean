/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairMassDatum

/-!
# The frame of the tuned pair's identification at a displayed datum

QED3.tex 31a47c5: the parameter choice (l.13358–13380) and `P_N(e)` (l.13738–13747) at displayed
values:

* `chamberTunedPair_controlled_frame_at_datum`: every hypothesis of
  `eventually_exists_chargeCeiling_chamberTunedPair_controlled` (the closed block of parameters,
  a ceiling `0 < e₁ ≤ ē` with `e₁ ≤ 1/3`, `0 < m̄ ≤ 1`, `e > 0` with `e √h ≤ e₁`, `N + log_L h ≥ 3`
  and the defining equations of `v_K`, `T`, `K` and `e_j`) together, with a level below the stop,
  for every block exponent `n` and every ceiling `ē > 0`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): l.13358–13380, thm:rgfl-terminal-zero-pair (l.13647–13667), `P_N(e)`
  (l.13738–13747).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- NOT shown, said first: a value of `m_{0,N}(e)` different from zero; the datum shows that the
hypotheses of the identification hold together, not that the named mass is non-zero. The choice
of `v_K`, `r`, `m̄`, `N` is not the print's, and the block exponent `n` and the ceiling `ē` are
arbitrary, so the datum holds at the exponent threshold and the ceiling that statement chooses.

**WITNESS of the frame of the identification of `P_N(e)`** (QED3.tex 31a47c5 l.13738–13747 with
the parameter choice l.13358–13380). The non-arithmetic binders as in
`chamberTunedPair_mass_frame_at_datum` (the basis by choice, the order families inhabited);
`ρ = 1`, `L = 3^800`, `α = 399/400`, `κ_d = 7 κ_0 + 7`, `ε = 1/200`, `p₀ = 1`, `r = 2`,
`m̄ = 1` (so `h = 1`), the cutoff `N = 3`, and for every `n` and `ē > 0`: `e₁ = min(ē, 1/3)`,
`q = (1 - L^{-ε/2})/16/(c_fl + 2)`, `w = min(e₁, q^{200})`, `v_K = 31 L + 17 + |log w|`,
`e = exp(-v_K)`, `T = n + i_0`, `K = N + log_L h`, `e_j = exp(-v̂_{K-j})`. Conjuncts: the closed
block of parameters; `0 < e₁ ≤ ē`, `e₁ ≤ 1/3`; `m̄ ≤ 1`; `0 < e`, `e √h ≤ e₁`, `N + log_L h ≥ 3`;
the four defining equations; and `k_* ≥ 1`, so that the clauses over the levels below the stop
are not vacuous. Proof: `chamberTunedPair_mass_frame_at_datum` at the ceiling `e₁`. -/
theorem chamberTunedPair_controlled_frame_at_datum (n : ℕ) {ē : ℝ} (hē : 0 < ē) :
    let ρ : ℝ := 1
    let L : ℕ := 3 ^ 800
    let α : ℝ := 399 / 400
    let bE := Classical.choose (exists_isReflectionEigenbasis (ι := Fin 3) (L := L)
      (Odd.pow (⟨1, rfl⟩ : Odd (3 : ℕ))))
    let κd : ℝ := 7 * decay₀ + 7
    let ε : ℝ := 1 / 200
    let p0 : ℝ := 1
    let r : ℕ := 2
    let e₁ : ℝ := min ē (1 / 3)
    let c : ℝ := 61 * (sizeConst * count₀)
    let q : ℝ := (1 - (L : ℝ) ^ (-ε / 2)) / 16 / (c + 2)
    let w : ℝ := min e₁ (q ^ 200)
    let vK : ℝ := 31 * L + 17 + |Real.log w|
    let e : ℝ := Real.exp (-vK)
    let mbar : ℝ := 1
    let N : ℕ := 3
    let H : ℕ := (Int.log L mbar⁻¹).toNat
    let T : ℕ := n + depthSizeExp L r vK 0
    let K : ℕ := N + H
    let ej : ℕ → ℝ := fun j ↦ Real.exp (-depthLogCharge L vK (K - j))
    ((0 < ρ ∧ ρ ≤ 1) ∧ (NeZero L ∧ Odd L) ∧ (0 ≤ α ∧ α < 1) ∧
      0 < Module.finrank ℝ (blockAxialKernel (Fin 3) L) ∧ IsReflectionEigenbasis bE ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      Nonempty (∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))) ∧
      Nonempty (∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))) ∧
      Nonempty (∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))) ∧
      (7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1) ∧
      (0 < ε ∧ ε ≤ 1 / 200 ∧ 1 - ε < α) ∧ 2 ≤ r ∧ 1 ≤ p0 ∧ 0 < mbar) ∧
    (0 < e₁ ∧ e₁ ≤ ē ∧ e₁ ≤ 1 / 3) ∧ mbar ≤ 1 ∧
    (0 < e ∧ e * √(L ^ H : ℕ) ≤ e₁ ∧ 3 ≤ N + H) ∧
    (vK = -Real.log (e * √(L ^ H : ℕ)) ∧ T = n + depthSizeExp L r vK 0 ∧ K = N + H ∧
      ej = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)))) ∧
    1 ≤ stopLevel L n r T K vK := by
  intro ρ L α bE κd ε p0 r e₁ c q w vK e mbar N H T K ej
  obtain ⟨hblock, ⟨he, hceil, hK3, hvK⟩, ⟨-, -, -, -, -, -, -, -, -, hlev⟩, -⟩ :=
    chamberTunedPair_mass_frame_at_datum n (lt_min hē (by norm_num : (0 : ℝ) < 1 / 3))
  exact ⟨hblock, ⟨lt_min hē (by norm_num), min_le_left _ _, min_le_right _ _⟩, le_rfl,
    ⟨he, hceil, hK3⟩, ⟨hvK.symm, rfl, rfl, rfl⟩, hlev⟩

end AbelianGauge
