/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFineOperatorSiteCast

/-!
# The weight identity across a level of the photon tower

A block integration of the tower produces the factor `det G_k`, `G_k = 𝒟_k + b_L R_k^* R_k`
(QED3_supplement.tex l.4507–4515), and the weight of the mixture is `det B` up to a constant
(l.4549–4557, `𝗐 ∝ ∏ⱼ det Gⱼ`, `𝗐 = C_N det B`). Level by level this is

  `det B_k · det G_k = c · det B_{k+1}`,  `c = b_k^{n'} / (b_{k+1}^{n} L^{d})`,

for the tower of `k + 1` steps above `(ℤ/N)³` and its sub-tower of `k` steps above `(ℤ/L N)³` at
the terminal field `A^min(A) + Sq ζ₀` and the remaining fluctuations: `n` and `n'` are the numbers
of modes on `(ℤ/N)³` and on `(ℤ/L N)³`, `d` is the number of fine modes. The constant does not
depend on the terminal field, on the fluctuation, on the charge or on the mass. This file owns:

* `AbelianGauge.det_smul_fineOperator_towerSeamLinkField_succ`: the determinant of the fine
  operator of the tower of `k + 1` steps is that of the sub-tower (a relabelling of the side);
* `AbelianGauge.det_terminalFineMaps_mul_det_towerCoarseOperator_succ`:
  `det G_k · det 𝒟_{k+1} = det 𝒟_k`, where `det B_k` and `det G_k` are units;
* `AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps`: the weight identity without
  a division, `b_{k+1}^{n} L^{d} det B_k det G_k = b_k^{n'} det B_{k+1}`, where `det B_k`,
  `det G_k`, `det B_{k+1}` and `det 𝒟_{k+1}` are units;
* `AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos`: the weight identity
  at a positive lattice mass, with no invertibility premise;
* `AbelianGauge.blockPenaltyCoeff_pow_div_ne_zero`,
  `AbelianGauge.blockPenaltyCoeff_one_pow_div`: the constant is not zero for `k ≥ 1`, and at
  `k = 1` it is `(L + 1)^{n} / L^{n + d}`.

WHERE THE MASS ENTERS. The three identities above the last one use invertibility only; the
positive lattice mass is used in `…_of_pos` alone, through the carrier's three statements that
`det B`, `det 𝒟` and `det G` are units at a positive mass. The weight identity is proved here by
cancelling `det 𝒟_{k+1}`: where the fine operator is singular (`det 𝒟_{k+1} = 0`) it is not
proved, although both sides are polynomial there.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 2 and 5 (l.4507–4515, l.4549–4557).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

section WeightIdentity

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The fine operator of the tower of `k + 1` steps is that of its sub-tower, relabelled**:
the determinant of `c (∑ᵢ Δᵢ + m)` at the fine link field of the tower of `k + 1` steps above
`(ℤ/N)³` is its determinant at the fine link field of the tower of `k` steps above `(ℤ/L N)³`
at the terminal field `A^min(A) + Sq ζ₀` and the remaining fluctuations. -/
theorem det_smul_fineOperator_towerSeamLinkField_succ (c : ℂ) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    (c • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (k + 1))) γ w ρ
        (towerSeamLinkField L (k + 1) N q αχ A ζ) i + (m : ℂ) • 1)).det =
      (c • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * N) k)) γ w ρ
        (towerSeamLinkField L k (L * N) q αχ
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail) i +
            (m : ℂ) • 1)).det :=
  det_smul_sum_bondDifferenceC_add_siteCast γ w ρ (towerSize_succ' k) c (m : ℂ) q αχ
    (towerField (Fin 3) L k (L * N)
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)

/-- **The determinant of the coarse operator across a level** (QED3_supplement.tex l.4507–4515,
`𝒟_{k+1} = L [b_L - b_L² R_k G_k⁻¹ R_k^*]`): for `1 ≤ k`, where the blocked operator of the
sub-tower and the fine operator `G_k` of the step are invertible,
`det G_k · det 𝒟_{k+1} = det 𝒟_k`. Invertibility only: no sign of the mass. -/
theorem det_terminalFineMaps_mul_det_towerCoarseOperator_succ (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1))
    (hF : IsUnit (towerBlockedOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det) :
    (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det * (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ).det =
      (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hc : ∀ n : ℕ, ((L : ℝ) : ℂ) ^ n * ((1 / (L : ℝ) : ℝ) : ℂ) ^ n = 1 := fun n ↦ by
    rw [← mul_pow, ← Complex.ofReal_mul, mul_one_div_cancel hL0, Complex.ofReal_one, one_pow]
  have key : ∀ g a b d : ℂ, g ≠ 0 → a * b = 1 → g * (a * (b * d / g)) = d := by
    intro g a b d hg hab
    calc g * (a * (b * d / g)) = a * b * d * (g / g) := by ring
      _ = d := by rw [hab, one_mul, div_self hg, mul_one]
  rw [towerCoarseOperator_succ L γ w ρ hL hk N q αχ m A ζ hF hK, Matrix.det_smul,
    ChamberDirac.det_terminalCoarseMaps hK]
  exact key _ _ _ _ hK.ne_zero (hc _)

/-- **The weight identity across a level, without a division** (QED3_supplement.tex
l.4549–4557, `𝗐 ∝ ∏ⱼ det Gⱼ` and `𝗐 = C_N det B`, level by level): for `1 ≤ k`,
`b_{k+1}^{n} L^{d} · det B_k · det G_k = b_k^{n'} · det B_{k+1}`, with `B_{k+1}` the blocked
operator of the tower of `k + 1` steps above `(ℤ/N)³`, `B_k` that of its sub-tower above
`(ℤ/L N)³`, `G_k` the fine operator of the step, `n` and `n'` the numbers of modes on `(ℤ/N)³`
and `(ℤ/L N)³` and `d` the number of fine modes; where `det B_k`, `det G_k`, `det B_{k+1}` and
`det 𝒟_{k+1}` are units. The two powers of the penalties and the power of `L` do not depend on
the terminal field or on the fluctuation. Invertibility only: no sign of the mass. -/
theorem det_towerBlockedOperator_mul_det_terminalFineMaps (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k)
    (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1))
    (hF : IsUnit (towerBlockedOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det)
    (hB : IsUnit (towerBlockedOperator L γ w ρ (k + 1) N q αχ m A ζ).det)
    (hD : IsUnit (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ).det) :
    ((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × s) *
        (L : ℂ) ^ Fintype.card
          (((Fin 3 → ZMod (towerSize L (L * N) k)) × SignedPerm (Fin 3)) × s) *
        ((towerBlockedOperator L γ w ρ k (L * N) q αχ m
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det *
          (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
              (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
            (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
            (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
            (1 / (L : ℝ))).det) =
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * N)) × s) *
        (towerBlockedOperator L γ w ρ (k + 1) N q αχ m A ζ).det := by
  have h1 := det_towerBlockedOperator_mul_det_towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ
    hB
  rw [det_smul_fineOperator_towerSeamLinkField_succ L γ w ρ ((L : ℂ) ^ (k + 1)) k N q αχ m A ζ,
    pow_succ', mul_smul, Matrix.det_smul] at h1
  have h3 := det_towerBlockedOperator_mul_det_towerCoarseOperator L γ w ρ k (L * N) q αχ m
    (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail hF
  have h4 := det_terminalFineMaps_mul_det_towerCoarseOperator_succ L γ w ρ hL hk N q αχ m A ζ
    hF hK
  have key : ∀ x y g d₁ d₀ c₁ c₀ l X : ℂ, d₁ ≠ 0 → y * d₁ = c₁ * (l * X) → x * d₀ = c₀ * X →
      g * d₁ = d₀ → c₁ * l * (x * g) = c₀ * y := by
    intro x y g d₁ d₀ c₁ c₀ l X hd e₁ e₃ e₄
    refine mul_right_cancel₀ hd ?_
    linear_combination (c₁ * l * x) * e₄ + (c₁ * l) * e₃ - c₀ * e₁
  exact key _ _ _ _ _ _ _ _ _ hD.ne_zero h1 h3 h4

/-- **The constant of the weight identity is not zero**: for `L > 1` and `k ≥ 1`, whatever the
three exponents. -/
theorem blockPenaltyCoeff_pow_div_ne_zero (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (a b c : ℕ) :
    ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ a /
      (((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^ b * (L : ℂ) ^ c) ≠ 0 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : ∀ j : ℕ, 1 ≤ j → 0 < blockPenaltyCoeff (L : ℝ) j := fun j hj ↦
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hj)
  exact div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hb k hk).ne'))
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hb (k + 1) (by omega)).ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))))

omit [NeZero L] in
/-- **The constant of the weight identity at the first level**: for `k = 1` (`b_1 = 1`,
`b_2 = L / (L + 1)`) it is `(L + 1)^{n} / L^{n + d}`. -/
theorem blockPenaltyCoeff_one_pow_div (hL : 1 < L) (a b c : ℕ) :
    ((blockPenaltyCoeff (L : ℝ) 1 : ℝ) : ℂ) ^ a /
        (((blockPenaltyCoeff (L : ℝ) (1 + 1) : ℝ) : ℂ) ^ b * (L : ℂ) ^ c) =
      ((L : ℂ) + 1) ^ b / (L : ℂ) ^ (b + c) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have h2 : blockPenaltyCoeff (L : ℝ) (1 + 1) = (L : ℝ) / ((L : ℝ) + 1) :=
    blockPenaltyCoeff_two hL1
  rw [blockPenaltyCoeff_one hL1.ne', h2, Complex.ofReal_one, one_pow, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, div_pow,
    div_mul_eq_mul_div, one_div, inv_div, pow_add]

/-- **The weight identity across a level at a positive lattice mass** (QED3_supplement.tex
l.4549–4557, level by level): for a Hermitian spin family, nonnegative balanced weights,
`ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`, at every terminal field and every fluctuation,
`det B_k · det G_k = c · det B_{k+1}` with the constant
`c = b_k^{n'} / (b_{k+1}^{n} L^{d})`, which does not depend on the terminal field, on the
fluctuation, on the charge, on the character or on the mass, and is not zero
(`blockPenaltyCoeff_pow_div_ne_zero`). The positive mass enters through the invertibility of
`B_k`, `G_k`, `B_{k+1}` and `𝒟_{k+1}` alone. -/
theorem det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    (towerBlockedOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det *
      (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
        (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
        (1 / (L : ℝ))).det =
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * N)) × s) /
          (((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^
              Fintype.card ((Fin 3 → ZMod N) × s) *
            (L : ℂ) ^ Fintype.card
              (((Fin 3 → ZMod (towerSize L (L * N) k)) × SignedPerm (Fin 3)) × s)) *
        (towerBlockedOperator L γ w ρ (k + 1) N q αχ m A ζ).det := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) (k + 1) :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (by omega))
  have hc : ((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^
        Fintype.card ((Fin 3 → ZMod N) × s) *
      (L : ℂ) ^ Fintype.card
        (((Fin 3 → ZMod (towerSize L (L * N) k)) × SignedPerm (Fin 3)) × s) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hb.ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  have hU := isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL
    (Nat.le_succ_of_le hk) N q αχ hm A ζ
  have h := det_towerBlockedOperator_mul_det_terminalFineMaps L γ w ρ hL hk N q αχ m A ζ
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk
      (L * N) q αχ hm _ _).1
    (isUnit_det_terminalFineMaps_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk N q αχ hm A _
      _) hU.1 hU.2
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  exact (mul_comm _ _).trans h

end WeightIdentity

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_smul_fineOperator_towerSeamLinkField_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_smul_fineOperator_towerSeamLinkField_succ

/-- info:
'AbelianGauge.det_terminalFineMaps_mul_det_towerCoarseOperator_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_terminalFineMaps_mul_det_towerCoarseOperator_succ

/-- info:
'AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps

/-- info:
'AbelianGauge.blockPenaltyCoeff_pow_div_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockPenaltyCoeff_pow_div_ne_zero

/-- info:
'AbelianGauge.blockPenaltyCoeff_one_pow_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockPenaltyCoeff_one_pow_div

/-- info:
'AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos
