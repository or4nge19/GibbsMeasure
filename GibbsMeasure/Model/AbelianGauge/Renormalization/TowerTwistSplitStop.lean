/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerTwistSplit

/-!
# The photon decomposition of the fine field at the letters of the stop

QED3_supplement.tex l.5182-5183 (Proposition 6.2, proof, Step 1 (iv)): "`A_0 = H_θ + 𝐚 + Ã - dλ`,
where `H_θ` is the constant one-cochain of the twist `θ` and `𝐚 := (H_{k⋆} A)_{L^{k⋆}}`; moreover
`q |𝐚|_∞ = e_⋆ L^{-k⋆} |H_{k⋆} A|_∞`". In the carrier the terminal field of the tower is
`(L^k)^{1/2} (A + c)` in the units of the fine lattice, the minimizer is
`lineLandauMinimizer L N k` in those units, and `L^k • lineLandauMinimizer L N k` is the
minimizer which preserves constant fields (`lineLandauMinimizer_dirConst`; the print's `H_k`,
l.4578). The charges are `q = e^{-v̂_K}` and `e_⋆ = e^{-v̂_{K-k}} = q L^{k/2}`
(`exp_neg_depthLogCharge_mul_rpow_eq`).

* `AbelianGauge.exists_towerField_stop_eq_and_charge_mul_norm`: both clauses of (iv), with
  `𝐚 = lineLandauMinimizer L N k ((L^k)^{1/2} A)`, `Ã = A_0(0, ζ)` and the sup norm.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-- **The photon decomposition (iv) at the letters of the stop** (QED3_supplement.tex
l.5182-5183): for odd `L`, depth `k ≤ K`, every terminal field `A`, constant `c` along the
directions and fluctuations `ζ`: (1) the fine field above `(L^k)^{1/2} (A + c)` is
`L^{-k} (L^k)^{1/2} c + 𝐚 + A_0(0, ζ) + ∇χ` with `𝐚 = H_k ((L^k)^{1/2} A)`; (2)
`q ‖𝐚‖_∞ = e_⋆ L^{-k} ‖L^k • H_k A‖_∞`, with `q = e^{-v̂_K}`, `e_⋆ = e^{-v̂_{K-k}}`, `H_k` the
carrier's `lineLandauMinimizer L N k` and `L^k • H_k` its normalisation which preserves constant
fields. -/
theorem exists_towerField_stop_eq_and_charge_mul_norm {L : ℕ} [NeZero L] (hL : Odd L) (vK : ℝ)
    {K k : ℕ} (hk : k ≤ K) (N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (c : Fin 3 → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    (∃ χ : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      towerField (Fin 3) L k N (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • (A + fun l ↦ c l.dir)) ζ =
        (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
            ((L : ℝ) ^ k)⁻¹ * (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * c l.dir)) +
          lineLandauMinimizer L N k (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • A) +
          towerField (Fin 3) L k N 0 ζ + gradient (Pi.single · 1) χ) ∧
      Real.exp (-depthLogCharge L vK K) *
          ‖lineLandauMinimizer L N k (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • A)‖ =
        Real.exp (-depthLogCharge L vK (K - k)) * ((L : ℝ) ^ k)⁻¹ *
          ‖(L : ℝ) ^ k • lineLandauMinimizer L N k A‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hs : (0 : ℝ) ≤ ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLk.le _
  constructor
  · have hsplit : ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • (A + fun l ↦ c l.dir) =
        ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • A +
          fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
            (fun μ ↦ ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * c μ) l.dir := by
      rw [smul_add]
      rfl
    rw [hsplit]
    exact exists_towerField_add_dirConst_eq_add_lineLandauMinimizer hL k N _
      (fun μ ↦ ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * c μ) ζ
  · have hq := exp_neg_depthLogCharge_mul_rpow_eq (NeZero.pos L) vK (Nat.zero_le k) hk
    rw [Nat.sub_zero, Nat.sub_zero] at hq
    have hpow : ((L : ℝ) ^ k) ^ (1 / 2 : ℝ) = (L : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      ring
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hLk.le,
      hpow, ← hq]
    have key : ∀ a b n x : ℝ, x ≠ 0 → a * (b * n) = a * b * x⁻¹ * (x * n) := fun a b n x hx ↦ by
      rw [mul_assoc (a * b), inv_mul_cancel_left₀ hx, mul_assoc]
    exact key _ _ _ _ hLk.ne'

end AbelianGauge

/-- info:
'AbelianGauge.exists_towerField_stop_eq_and_charge_mul_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_towerField_stop_eq_and_charge_mul_norm
