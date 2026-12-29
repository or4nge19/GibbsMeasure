/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauBlockSpin
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates

/-!
# A norm bound for the `k`-step straight-line average; the block-spin step at its natural average

The straight-line average of `k` blockings `Q_k = iterLineAverage L N k`, from the links of
`(ℤ/L^k N)^ι` to the links of `(ℤ/N)^ι` (`d = #ι`), is the average of the `k`-step Landau-gauge
form `𝒜_k = landauFormOf …` of `LandauBlockSpin`. In counting coordinates:

* `sum_sq_iterLineAverage_le` proves `‖Q_kw‖²≤(L²/L^d)^k‖w‖²` in counting coordinates by
  induction from `sum_sq_torusLineAverage_le`; this is nonexpansion for `d≥2` and can be expansion
  for `d=1`.
* `inv_add_pow_mul_inv_mul_le_penaltySchur_iterLineAverage`:
  the scaled block-spin bound at the `k`-step Landau form
  (`inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter`) at its natural
  average `Q_k`: `(β⁻¹ + (L² L^{-d})^k γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩`,
  `γ = landauCoercivityConst ι a`, `D = penaltySchur 𝒜_k Q_k (β L^{-2k})`;
* `inv_add_inv_mul_le_penaltySchur_iterLineAverage`: for
  `d ≥ 2`, `L² ≤ L^d`, so `(β⁻¹ + γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩` uniformly in `k` and `N`.

The background is flat (`U = 1`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- The `k`-step straight-line average has the counting-norm bound `‖Q_kw‖²≤(L²/L^d)^k‖w‖²`; it
is nonexpansive when `d≥2`. -/
theorem sum_sq_iterLineAverage_le (k : ℕ)
    (w : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    ∑ c, iterLineAverage L N k w c ^ 2 ≤
      ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k * ∑ l, w l ^ 2 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_of_eq rfl
  | succ k ih =>
    have hY := sum_sq_torusLineAverage_le (ι := ι) (L := L) (N := towerSize L N k) w
    have hA := ih (torusLineAverage L (towerSize L N k) w)
    have hq : 0 ≤ ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k := by positivity
    calc ∑ c, iterLineAverage L N (k + 1) w c ^ 2
        = ∑ c, iterLineAverage L N k (torusLineAverage L (towerSize L N k) w) c ^ 2 := rfl
      _ ≤ ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k *
            ∑ c, torusLineAverage L (towerSize L N k) w c ^ 2 := hA
      _ ≤ ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k *
            ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l, w l ^ 2) :=
          mul_le_mul_of_nonneg_left hY hq
      _ = ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (k + 1) * ∑ l, w l ^ 2 := by ring

/-- **The block-spin step at the `k`-step Landau form and its natural average**: with the
`k`-step line average `Q_k` and the penalty `β L^{-2k}`, `a, β > 0`,
`(β⁻¹ + (L² L^{-d})^k γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩`, `γ = landauCoercivityConst ι a`. -/
theorem inv_add_pow_mul_inv_mul_le_penaltySchur_iterLineAverage
    (k : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (v : LatticeLink (ι → ZMod N) ι → ℝ) :
    (β⁻¹ + ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k *
        (landauCoercivityConst ι a)⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
      (((L ^ k : ℕ) : ℝ)) ^ 2 * (v ⬝ᵥ (penaltySchur (landauFormOf
        (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4))
          (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
          (β * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹) *ᵥ v)) :=
  inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter k
    (c := ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k) ha hβ (by positivity)
    (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)) (fun x ↦ by
      simpa only [LinearMap.toMatrix'_mulVec, dotProduct, ← sq] using
        sum_sq_iterLineAverage_le k x) v

/-- **Uniformly in `k` and `N`, for `d ≥ 2`**: the line average does not expand,
`L² L^{-d} ≤ 1`, so `(β⁻¹ + γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩` at the `k`-step Landau form, its
`k`-step line average and the penalty `β L^{-2k}`, `γ = landauCoercivityConst ι a`. -/
theorem inv_add_inv_mul_le_penaltySchur_iterLineAverage
    (hd : 2 ≤ Fintype.card ι) (k : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (v : LatticeLink (ι → ZMod N) ι → ℝ) :
    (β⁻¹ + (landauCoercivityConst ι a)⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
      (((L ^ k : ℕ) : ℝ)) ^ 2 * (v ⬝ᵥ (penaltySchur (landauFormOf
        (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4))
          (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
          (β * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹) *ᵥ v)) := by
  have hL : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hL0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hq : (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hL0, one_mul]
    exact pow_le_pow_right₀ hL hd
  have hq0 : 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  have H := inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter k ha hβ
    zero_le_one (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)) (fun x ↦ by
      have h := sum_sq_iterLineAverage_le (L := L) (N := N) k x
      have hS : 0 ≤ ∑ l, x l ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) hq0 hq) hS
      simp only [LinearMap.toMatrix'_mulVec, dotProduct, ← sq]
      linarith) v
  simpa only [one_mul] using H

end LatticeGauge.Abelian

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.sum_sq_iterLineAverage_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_sq_iterLineAverage_le

/-- info:
'LatticeGauge.Abelian.inv_add_pow_mul_inv_mul_le_penaltySchur_iterLineAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.inv_add_pow_mul_inv_mul_le_penaltySchur_iterLineAverage

/-- info:
'LatticeGauge.Abelian.inv_add_inv_mul_le_penaltySchur_iterLineAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.inv_add_inv_mul_le_penaltySchur_iterLineAverage
