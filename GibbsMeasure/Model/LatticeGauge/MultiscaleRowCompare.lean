/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompareLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge

/-!
# The comparison of the block-sum averages with the flat average, from the field near a row

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban,
CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 99 (1985), 389, over
CMP 98 (1985), 17, (42)). The comparison with the flat average is CMP 99 (3.80)–(3.81) at the
TRIVIAL DECOMPOSITION `U = 1` (the field here is the print's `U'`), in the SUPREMUM form: weaker
than the domination `|F_{2,j}(A) A'| ≤ O(1) α₁ Q''_j |A'|` of (3.81) (extract B.md:333–341), and
the composition inequality is the telescoping product of
`norm_towerBlockSumAverageNormalized_sub_one_le_of_step` (no printed counterpart). The constant
`Θ = blockSumCompareConst` depends on `d`, `L`, the colour algebra, `α₀` and `β` ("of `d` and `L`
only" is PART). The hypotheses are on a ball around the row in the place of CMP 99 (3.35) and
(3.37); the volume hypotheses stay.

`norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist` (`BlockSumCompare`) reads
the global plaquette hypothesis (52) only through the plaquettes of the levels `t` within
`r_t + 2 (d + 1) L + 1` of the site of the corner `z₀` of the row,
`r_t = (3 d + 2) L (L^{t-i} - 1) / (L - 1)`. This file states it with the fine plaquettes on the
ball of radius `(6 d + 6 + (5 d + 5) L) L^{K-i}` around `z₀` only, at a scale `λ`:

* `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball_scale`: fine plaquettes within
  `α₀ (λ L^{-K})²` and fine links within `β λ L^{-K}` of `1` on the ball, `0 < λ ≤ L^i`; the
  comparison at `Θ λ L^{-i} e^Θ`. The level plaquettes come from
  `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near` (CMP 98 (53) localised), the
  level links from `norm_levelFieldN_sub_one_le_of_torusDist_of_near` (Proposition 1 localised),
  the steps from `norm_stepBlockSumAverage_sub_one_le_of_le_of_near`;
* `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball`: `λ = 1`, the local form of
  `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist`;
* `exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone_of_ball`: in a local frame, at
  a row with small cone loops, with the local plaquettes (the local form of
  `exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone`);
* `Multiscale.exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer`: AT A ROW OF A
  LAYER, from the fine plaquette bound `ε₀ ℓ(z₀)⁻²` on the ball of radius
  `(d + 1) (3 s + 5 L + 2) ℓ(z₀)` around the corner alone (the hypothesis of
  `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`), `λ = L^{K-j(z₀)}`: in
  the gauge of that statement, the comparison at `Θ L^{K-j(z₀)} L^{-i} e^Θ`. Nothing is assumed
  away from the ball of the corner.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] in
/-- **The radius of the rows read by a row is at most linear in the side**: for `L ≥ 2`,
`(3 d + 2) L (L^m - 1) / (L - 1) ≤ (6 d + 4) L^m` (`L / (L - 1) ≤ 2`). -/
theorem rowRadius_le_mul_pow (hL : 2 ≤ L) (d m : ℕ) :
    (3 * (d : ℝ) + 2) * L * (((L : ℝ) ^ m - 1) / (L - 1)) ≤ (6 * (d : ℝ) + 4) * (L : ℝ) ^ m := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hq : ((L : ℝ) ^ m - 1) / (L - 1) * (L - 1) = (L : ℝ) ^ m - 1 :=
    div_mul_cancel₀ _ hL1.ne'
  have hq0 : 0 ≤ ((L : ℝ) ^ m - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
  have hLq : (L : ℝ) * (((L : ℝ) ^ m - 1) / (L - 1)) ≤ 2 * ((L : ℝ) ^ m - 1) := by
    nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ L - 2)]
  have h3 : (0 : ℝ) ≤ 3 * d + 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hLq h3
  nlinarith

omit [NeZero L] in
/-- The scale of a level: `L^{2(k-t)} α (λ L^{-k})² = α (λ L^{-t})²` for `t ≤ k`. -/
theorem pow_mul_sub_mul_mul_inv_pow_sq (hL : 0 < L) {k t : ℕ} (ht : t ≤ k) (α lam : ℝ) :
    (L : ℝ) ^ (2 * (k - t)) * (α * (lam * ((L : ℝ) ^ k)⁻¹) ^ 2) =
      α * (lam * ((L : ℝ) ^ t)⁻¹) ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 : (L : ℝ) ^ k = (L : ℝ) ^ (k - t) * (L : ℝ) ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have e2 : (L : ℝ) ^ (2 * (k - t)) = ((L : ℝ) ^ (k - t)) ^ 2 := by
    rw [mul_comm 2 (k - t), pow_mul]
  have h1 : (L : ℝ) ^ (k - t) ≠ 0 := pow_ne_zero _ hL0.ne'
  have e3 : (L : ℝ) ^ (k - t) * ((L : ℝ) ^ k)⁻¹ = ((L : ℝ) ^ t)⁻¹ := by
    rw [e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  rw [e2]
  calc ((L : ℝ) ^ (k - t)) ^ 2 * (α * (lam * ((L : ℝ) ^ k)⁻¹) ^ 2) =
      α * (lam * ((L : ℝ) ^ (k - t) * ((L : ℝ) ^ k)⁻¹)) ^ 2 := by ring
    _ = α * (lam * ((L : ℝ) ^ t)⁻¹) ^ 2 := by rw [e3]

/-- Said first: about the carrier's `levelFieldN` (a READING of the print's `Ū^n` over CMP 98
(42)); CMP 98 (1985), 17, (53) and Proposition 1 localised to a ball
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near` at the cell side `L^{K-i}`); the
constant `2` does not depend on the colour algebra.

**The plaquettes of the levels read by a row, from the fine plaquettes near the row, at a scale**:
on the tower, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, `0 < λ ≤ L^i`, `432 κ² α₀ ≤ 1/3`: if the fine
plaquettes within `(6 d + 6 + (5 d + 5) L) L^{K-i}` of the fine site `z₀` are within
`α₀ (λ L^{-K})²` of `1`, then for every level `t`, `i ≤ t ≤ K`, every plaquette of level `t` within
`(6 d + 4) L^{t-i} + 2 (d + 1) L + 1` of the site of level `t` of `z₀` is within
`2 α₀ (λ L^{-t})²` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_ball_scale (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (z₀ : ι → ZMod (towerSize L N K))
    {α₀ lam : ℝ} (hα₀ : 0 ≤ α₀)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    {i : ℕ} (hi : i ≤ K) (hlam : 0 < lam) (hlami : lam ≤ (L : ℝ) ^ i)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site z₀ ≤
        (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)
    {t : ℕ} (hit : i ≤ t) (htK : t ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N t)) ι)
    (hp : torusDist p.site (towerIndex L N K t z₀) ≤
      (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ (t - i) + (2 * (Fintype.card ι + 1) * L + 1)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U t) p : unitary A) : A) - 1‖ ≤
      2 * α₀ * (lam * ((L : ℝ) ^ t)⁻¹) ^ 2 := by
  have hLn : 0 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLn
  have hP0 : 0 < (L : ℝ) ^ i := pow_pos hL0 i
  have hxi : lam * ((L : ℝ) ^ i)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hP0]
    exact hlami
  have hxi0 : 0 ≤ lam * ((L : ℝ) ^ i)⁻¹ := (mul_pos hlam (inv_pos.2 hP0)).le
  have ha : 0 ≤ α₀ * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2 := by positivity
  have hε : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ (2 * (K - i)) * (α₀ * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)) ≤ 1 / 3 := by
    rw [pow_mul_sub_mul_mul_inv_pow_sq hLn hi]
    have h1 : (lam * ((L : ℝ) ^ i)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hxi0 hxi
    have hC0 : (0 : ℝ) ≤ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := by
      positivity
    have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα₀ h1) hC0
    linarith
  have hp' : torusDist p.site (towerIndex L N K t z₀) ≤
      (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ (t - (K - (K - i))) +
        (2 * (Fintype.card ι + 1) * L + 1) := by
    rw [show t - (K - (K - i)) = t - i by omega]
    exact hp
  have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near hL hN U z₀
    (j := K - i) (by omega) ha rfl hε (s := 6 * (Fintype.card ι : ℝ) + 4)
    (fun q hq ↦ hU q (hq.trans (le_of_eq (by ring)))) (by omega) htK p hp'
  refine h.trans (le_of_eq ?_)
  rw [pow_mul_sub_mul_mul_inv_pow_sq hLn htK]
  ring

/-- Said first: about the carrier's normalised block-sum averages (a READING of `Q_j(U)` of
CMP 99 (1985), 389, over CMP 98 (42)); CMP 99 (3.80)–(3.81) at the trivial decomposition `U = 1`
in the SUPREMUM form (weaker than the domination (3.81); the composition is the telescoping
product, no printed counterpart); `Θ = blockSumCompareConst` depends on the colour algebra ("of
`d` and `L` only" is PART); the hypothesis is on a ball around the corner of the row, in the place
of (52) on every plaquette and of CMP 99 (3.35). STRONGER in the plaquette hypothesis than
`norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist` (the ball only), and
general in the scale `λ`.

**The block-sum averages near the flat field, from the field on a ball around the row, at a
scale**: on the tower of tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, let `c` be a link of level
`i ≤ K`, `z₀` its fine corner, `0 < λ ≤ L^i`, `2 α₀ < stepCompareRadius` and `432 κ² α₀ ≤ 1/3`. If
the fine plaquettes within `(6 d + 6 + (5 d + 5) L) L^{K-i}` of `z₀` are within `α₀ (λ L^{-K})²`
of `1` and the fine links within `r_K = (3 d + 2) L (L^{K-i} - 1) / (L - 1)` of `z₀` within
`β λ L^{-K}` of `1`, then for `‖Y‖ ≤ ρ` on the links of the same ball,
`‖Q_j(U) Y (c) - Q_j(1) Y (c)‖ ≤ Θ λ L^{-i} e^Θ ρ`, `j = K - i`, uniformly in `N` and `K`. -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball_scale (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ β lam : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 0 ≤ β) (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    {i : ℕ} (hi : i ≤ K) (hlam : 0 < lam) (hlami : lam ≤ (L : ℝ) ^ i)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤
        (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
      ‖((U l : unitary A) : A) - 1‖ ≤ β * (lam * ((L : ℝ) ^ K)⁻¹))
    (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
        (towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      blockSumCompareConst ι A L α₀ β * (lam * ((L : ℝ) ^ i)⁻¹) *
        Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  set x : ℕ → ℝ := fun j ↦ lam * ((L : ℝ) ^ j)⁻¹ with hx
  have hx0 : ∀ j, 0 < x j := fun j ↦ mul_pos hlam (inv_pos.2 (pow_pos hL0 j))
  have hx1 : ∀ j, i ≤ j → x j ≤ 1 := fun j hj ↦ by
    have hP : (L : ℝ) ^ i ≤ (L : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj
    have hPj : 0 < (L : ℝ) ^ j := pow_pos hL0 j
    change lam * ((L : ℝ) ^ j)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one hPj]
    linarith
  have hxs : ∀ j, x j = L * x (j + 1) := fun j ↦ by
    have e : (L : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹ = ((L : ℝ) ^ j)⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm ((L : ℝ) ^ j)⁻¹, ← mul_assoc, mul_inv_cancel₀ hL0.ne',
        one_mul]
    change lam * ((L : ℝ) ^ j)⁻¹ = L * (lam * ((L : ℝ) ^ (j + 1))⁻¹)
    rw [← e]
    ring
  have hxle : ∀ j ≤ K, x K ≤ x j := fun j hj ↦
    mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hL0 j) (pow_le_pow_right₀ (by linarith) hj))
      hlam.le
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set A' : ℝ := π * R ^ 2 * α₀ / (L * (L - 1)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set b : ℕ → ℝ := fun j ↦ β * x j + A' * (x j ^ 2 - x j * x K) with hb
  have hb0 : ∀ j ≤ K, 0 ≤ b j := fun j hj ↦ by
    have h1 : 0 ≤ x j ^ 2 - x j * x K := by nlinarith [hx0 j, hxle j hj]
    exact add_nonneg (mul_nonneg hβ (hx0 j).le) (mul_nonneg hA'0 h1)
  have hbx : ∀ j, i ≤ j → b j ≤ (β + A') * x j := fun j hj ↦ by
    have h1 : x j ^ 2 - x j * x K ≤ x j := by nlinarith [hx0 j, hx0 K, hx1 j hj]
    have := mul_le_mul_of_nonneg_left h1 hA'0
    simp only [hb]
    linarith
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right L (by omega)
    omega
  set z₀ := towerCorner L N K i c.site with hz₀
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  set r : ℕ → ℝ := fun t ↦
    (3 * (Fintype.card ι : ℝ) + 2) * L * (((L : ℝ) ^ (t - i) - 1) / (L - 1)) with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t ↦ by
    have : (1 : ℝ) ≤ (L : ℝ) ^ (t - i) := one_le_pow₀ (by linarith)
    have : 0 ≤ ((L : ℝ) ^ (t - i) - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
    positivity
  have hrs : ∀ t, i ≤ t →
      r (t + 1) = L * r t + (3 * (Fintype.card ι : ℝ) + 2) * L := fun t ht ↦ by
    simp only [hr]
    rw [show t + 1 - i = t - i + 1 by omega, pow_succ]
    field_simp
    ring
  have hrle : ∀ t, r t ≤ (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ (t - i) := fun t ↦
    rowRadius_le_mul_pow hL (Fintype.card ι) (t - i)
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  -- the plaquettes of the levels near the corner, from the fine plaquettes on the ball
  have hδlev : ∀ t, i ≤ t → t ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N t)) ι,
      torusDist p.site (towerIndex L N K t z₀) ≤
        (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ (t - i) + (2 * (Fintype.card ι + 1) * L + 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U t) p : unitary A) : A) - 1‖ ≤
        2 * α₀ * x t ^ 2 := fun t hit htK p hp ↦
    norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_ball_scale hL hN U z₀ hα₀ hκ hi hlam hlami
      hU hit htK p hp
  have hlinks : ∀ j, i ≤ j → j ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      torusDist l.site (towerIndex L N K j z₀) ≤ r j →
      ‖((levelFieldN A L N K U j l : unitary A) : A) - 1‖ ≤ b j :=
    fun j hij hj l hl ↦ norm_levelFieldN_sub_one_le_of_torusDist_of_near hRM U z₀
      (δ := fun j ↦ 2 * α₀ * x j ^ 2) (ρ := r) (i₀ := i) (fun _ _ _ ↦ by positivity)
      (fun l hl ↦ by
        have h := hV l hl
        simp only [hb, sub_self, mul_zero, add_zero, ← sq]
        simpa [hx] using h)
      (fun j hij hj p hp ↦ hδlev (j + 1) (by omega) hj p (by
        have := hrle (j + 1)
        linarith))
      (fun j hij _ ↦ by
        rw [hrs j hij]
        nlinarith) (fun i _ _ ↦ by
        refine le_of_eq ?_
        simp only [hb, hA']
        rw [hxs i]
        field_simp
        ring) hij hj l hl
  -- the rows read by a row of level `t` lie in the ball of level `t + 1`
  have hS : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      torusDist c'.site (towerIndex L N K t z₀) ≤ r t →
      ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
      torusBlockIndex L (towerSize L N t) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1) := by
    intro t hit htK c' hc' l hl
    have h := torusDist_towerIndex_succ_le_of_mem z₀ htK c' l hl
    have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
    rw [hrs t hit]
    nlinarith
  have hstep : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      torusDist c'.site (towerIndex L N K t z₀) ≤ r t →
      ∀ (B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A) (η' : ℝ), 0 ≤ η' →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N (t + 1))) ι,
          torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1) → ‖B l‖ ≤ η') →
        ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
            (levelFieldN A L N K U (t + 1)) B c' : A) -
          (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily 1 B c' :
            A)‖ ≤
          (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η' := by
    intro t hit htK c' hc' B η' hη' hB
    have hRMt : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N t :=
      hRM.trans (Nat.mul_le_mul_left L (le_towerSize t))
    have hε : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusDist l.site (torusBlockCenter L (towerSize L N t) c'.site) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((levelFieldN A L N K U (t + 1) l : unitary A) : A) - 1‖ ≤ b (t + 1) := by
      intro l hl
      refine hlinks (t + 1) (by omega) htK l ?_
      have h := torusDist_towerIndex_succ_le_of_torusDist_le z₀ htK c' l hl
      have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
      rw [hRc] at h
      change torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1)
      rw [hrs t hit]
      nlinarith
    have hWloc : ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N t)) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N t) c'.site) ≤
          2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1)) p : unitary A) :
          A) - 1‖ ≤ 2 * α₀ * x (t + 1) ^ 2 := by
      intro p hp
      have h : torusDist p.site (towerIndex L N K (t + 1) z₀) ≤
          (2 * (Fintype.card ι + 1) * L + 1) + (Fintype.card ι : ℝ) * L +
            L * torusDist c'.site (towerIndex L N K t z₀) :=
        torusDist_towerIndex_succ_le_of_torusDist_le z₀ htK c' ⟨p.site, c'.dir⟩ hp
      have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
      have h5 := hrle (t + 1)
      rw [hrs t hit] at h5
      refine hδlev (t + 1) (by omega) htK p (le_trans h ?_)
      linarith [mul_nonneg hd0 hL0.le]
    have hδt : 2 * α₀ * x (t + 1) ^ 2 < stepCompareRadius ι A L := by
      have : x (t + 1) ^ 2 ≤ 1 := pow_le_one₀ (hx0 _).le (hx1 _ (by omega))
      nlinarith
    have h := norm_stepBlockSumAverage_sub_one_le_of_le_of_near
      (W := levelFieldN A L N K U (t + 1)) (by positivity) hδt hRMt c' hWloc hε hη'
      (fun l h1 _ ↦ hB l (hS t hit htK c' hc' l h1))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le)]
    calc (L : ℝ)⁻¹ * ‖_‖ ≤ (L : ℝ)⁻¹ * (stepBlockSumConst ι A L *
          (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η') :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hL0.le)
      _ = (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η' := by
        ring
  have hc : torusDist c.site (towerIndex L N K i z₀) ≤ r i := by
    rw [hz₀, towerIndex_towerCorner hi, torusDist_self]
    exact hr0 i
  have h := (norm_towerBlockSumAverageNormalized_sub_one_le_of_step
    (D := fun t l ↦ torusDist l.site (towerIndex L N K t z₀) ≤ r t)
    (d := fun t ↦ (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)))
    (i₀ := i) (fun t _ ht ↦ by have := hb0 (t + 1) ht; positivity)
    (fun t hit htK c' hc' B η' hη' hB ↦ norm_inv_smul_stepBlockSumAverage_one_le_of_le hη'
      fun l h1 _ ↦ hB l (hS t hit htK c' hc' l h1))
    hstep le_rfl hi Y hη (fun l hl ↦ hY l (by rw [towerIndex_self] at hl; exact hl)) c hc).2
  refine h.trans ?_
  set Θ := blockSumCompareConst ι A L α₀ β with hΘ
  have hΘ0 : 0 ≤ Θ := by
    simp only [hΘ, blockSumCompareConst]
    positivity
  -- the one-step coefficients telescope
  have hd : ∀ t, i ≤ t → t < K →
      (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) ≤
        Θ * (x t - x (t + 1)) := fun t hit _ ↦ by
    have h1 : 2 * α₀ * x (t + 1) ^ 2 ≤ 2 * α₀ * x (t + 1) := by
      have hsq : x (t + 1) ^ 2 ≤ x (t + 1) :=
        pow_le_of_le_one (hx0 (t + 1)).le (hx1 (t + 1) (by omega)) two_ne_zero
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : 2 * α₀ * x (t + 1) ^ 2 + b (t + 1) ≤ (2 * α₀ + β + A') * x (t + 1) := by
      have := hbx (t + 1) (by omega)
      linarith
    have e : Θ * (x t - x (t + 1)) =
        (L : ℝ)⁻¹ * stepBlockSumConst ι A L * ((2 * α₀ + β + A') * x (t + 1)) := by
      rw [hxs t, hΘ, blockSumCompareConst, hA', hR]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hxi : x i = lam * ((L : ℝ) ^ i)⁻¹ := rfl
  rw [← hxi]
  exact mul_le_mul_of_nonneg_right (prod_Ico_one_add_sub_one_le hi hΘ0
    (fun t _ ht ↦ by have := hb0 (t + 1) ht; positivity) (fun t hit ht ↦ hd t hit ht) (hx0 K).le
    (hx0 i).le (hx1 i le_rfl)) hη

/-- Said first: as `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball_scale` (a
READING; CMP 99 (3.80)–(3.81) at `U = 1` in the supremum form; `Θ` depends on the colour
algebra); the plaquette hypothesis on the ball of radius `(6 d + 6 + (5 d + 5) L) L^{K-i}` around
the corner in the place of (52) on every plaquette.

**The local form of `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist`**: the
same conclusion `‖Q_j(U) Y (c) - Q_j(1) Y (c)‖ ≤ Θ L^{-i} e^Θ ρ`, with the fine plaquettes within
`α₀ η²` of `1`, `η = L^{-K}`, only on the ball of radius `(6 d + 6 + (5 d + 5) L) L^{K-i}` around
the fine corner of `c` (the scale `λ = 1`). -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 0 ≤ β) (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤
        (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
      ‖((U l : unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹)
    (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
        (towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      blockSumCompareConst ι A L α₀ β * ((L : ℝ) ^ i)⁻¹ *
        Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h := norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball_scale hL hN hα₀ hβ hρ
    hκ hi one_pos (one_le_pow₀ hL1) c (fun p hp ↦ by rw [one_mul]; exact hU p hp)
    (fun l hl ↦ by rw [one_mul]; exact hV l hl) Y hη hY
  rwa [one_mul] at h

end Tower

/-! ### The frame comparison with the local plaquettes, at a row and at a row of a layer -/

section Frame

variable {L : ℕ} [NeZero L]

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)); NO PRINTED COUNTERPART for
the comparison in a frame; the telescoping bound is CMP 99 (3.80)–(3.81) at `U = 1` in the
supremum form (weaker than the domination (3.81); steps (a)+(d) of P4 only);
`Θ = blockSumCompareConst` depends on the colour algebra ("of `d` and `L` only" is PART); as stated
`r` is chosen after `L`. STRONGER in the hypotheses than
`exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone`: the plaquettes on the ball of
radius `(6 d + 6 + (5 d + 5) L) L^{K-i}` around the corner only (not (52) on every plaquette), and
a scale `λ`.

**The block-sum averages in a local frame, at a row with small cone loops, from the plaquettes
near the row**: there is `r > 0` such that on every tower, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`,
for every row `c` of level `i ≤ K` with fine corner `z₀`, every `0 < λ ≤ L^i`,
`2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, every field whose fine plaquettes within
`(6 d + 6 + (5 d + 5) L) L^{K-i}` of `z₀` are within `α₀ (λ L^{-K})²` of `1` and whose cone of `c`
has its loops within `r` of `1`, and every gauge `u` in which the fine links within
`(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of `z₀` are within `β λ L^{-K}` of `1`,
`‖Q_j(U) Y (c) - Ad(ū(c))⁻¹ Q_j(1) (Ad(u) Y) (c)‖ ≤ Θ λ L^{-i} e^Θ sup ‖Y‖`, `j = K - i`, the
supremum over the links of the same ball, uniformly in `N` and `K`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone_of_ball (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ α₀ β lam : ℝ, 0 ≤ α₀ → 0 ≤ β → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      ∀ i, i ≤ K → 0 < lam → lam ≤ (L : ℝ) ^ i →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K i c.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          α₀ * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
        towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
          (torusBlockCenter L (towerSize L N t) c'.site)
          (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
      ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤ β * (lam * ((L : ℝ) ^ K)⁻¹)) →
      ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
          unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c : A)‖ ≤
        blockSumCompareConst ι A L α₀ β * (lam * ((L : ℝ) ^ i)⁻¹) *
          Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone (ι := ι)
    (A := A) (L := L)
  refine ⟨r, hr, fun N K _ hN U α₀ β lam hα₀ hβ hρ hκ i hi hlam hlami c hUp hUc u hu Y η hη hY ↦
    ?_⟩
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'
  have hcov := H N K U u isContourChoice_contourFamily hi c hUc Y'
  rw [hY', frameConjInv_frameConjInv_inv] at hcov
  have hP : (towerBlockSumAverageNormalized contourFamily U i Y c : A) =
      unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
        (towerBlockSumAverageNormalized contourFamily V i Y' c : A) := by
    rw [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverageNormalized_eq_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, selfAdjoint.val_smul, hcov, map_smul, unitaryConj_inv_unitaryConj]
  rw [hP, ← map_sub, norm_unitaryConj_apply]
  exact norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_ball_scale hL hN hα₀ hβ hρ hκ
    hi hlam hlami c
    (fun p hp ↦ by rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]; exact hUp p hp) hu Y'
    hη (fun l hl ↦ by
      change ‖((frameConjInv (fun x ↦ (u x)⁻¹) Y l : selfAdjoint A) : A)‖ ≤ η
      rw [coe_frameConjInv_apply, inv_inv, ← unitaryConj_apply, norm_unitaryConj_apply]
      exact hY l hl)

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)); NO PRINTED COUNTERPART for
the comparison in a frame; the telescoping bound is CMP 99 (3.80)–(3.81) at the trivial
decomposition `U = 1` in the supremum form (weaker than the domination (3.81)); the hypothesis is
the fine plaquette bound `ε₀ ℓ(z₀)⁻²` on the ball of radius `(d + 1) (3 s + 5 L + 2) ℓ(z₀)` around
the corner `z₀` of the row, in the place of CMP 99 (3.35) (by hand, not compiled: (3.35) implies it
for `M` large, with `ε₀ = O(1) L² M α₀` at sites whose ball reaches the layer below);
`Θ = blockSumCompareConst` depends on the colour algebra ("of `d` and `L` only" is PART); as stated
`r` is chosen after `L`; no separation of the layers is used (one row); the volume hypotheses stay.

**The block-sum averages of a row of a layer in a local frame, from the field near the corner of
the row alone**: there is `r > 0` such that on every tower, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`,
for every geometry `Ω` of depth `k ≤ K`, every field `U`, `0 ≤ ε₀` with `432 κ² ε₀ ≤ 1/3`,
`2 ε₀ < stepCompareRadius` and `8 (d + 1)² ε₀ < r`, every `s ≥ 8 d + 6` with `2 (s + 1) ≤ N`,
and every row `c` of level `i ≤ K` whose fine corner `z₀` has `K - j(z₀) ≤ i`: if the fine
plaquettes within `(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of `z₀` are within `ε₀ ℓ(z₀)⁻²` of `1`, there is
a gauge `u` (the axial gauge of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`) with
`‖Q_j(U) Y (c) - Ad(ū(c))⁻¹ Q_j(1) (Ad(u) Y) (c)‖ ≤ Θ L^{K-j(z₀)} L^{-i} e^Θ sup ‖Y‖`,
`Θ = blockSumCompareConst ε₀ ((2 d (s + 1) + 8 π (d + 1)²) ε₀)`, the supremum over the links within
`(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of `z₀`, uniformly in `N` and `K`. Nothing is assumed on the
field away from the ball of `z₀`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A, ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
          unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c : A)‖ ≤
        blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
          ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
          Real.exp (blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)) *
          η := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone_of_ball
    (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs8 hs i hi c hji hU ↦ ?_⟩
  set z₀ := towerCorner L N K i c.site with hz₀
  set j := layer k Ω z₀ with hj
  have hjK : j ≤ K := (layer_le k Ω z₀).trans hkK
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hscale : layerScale L k Ω z₀ = (L : ℝ) ^ j := rfl
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hℓ1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hs8' : (8 * (Fintype.card ι : ℝ) + 6) ≤ s := by exact_mod_cast hs8
  obtain ⟨-, u, hu⟩ := exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer hL hN
    hkK Ω U hε₀ hC hs z₀ hU
  refine ⟨u, fun Y η hη hY ↦ ?_⟩
  have hKj : (L : ℝ) ^ K = (L : ℝ) ^ (K - j) * (L : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjK]
  have hlam0 : (0 : ℝ) < (L : ℝ) ^ (K - j) := pow_pos hL0 _
  have hlamK : (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ = ((L : ℝ) ^ j)⁻¹ := by
    rw [hKj, mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul]
  have hPi : (L : ℝ) ^ (K - i) ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL1 (by omega)
  have hβ0 : (0 : ℝ) ≤
      (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ :=
    mul_nonneg (by positivity) hε₀
  refine H N K hN U ε₀ _ ((L : ℝ) ^ (K - j)) hε₀ hβ0 hρ hC i hi hlam0
    (pow_le_pow_right₀ hL1 (by omega)) c (fun p hp ↦ ?_) (fun t hit htK c' h1 h2 τ hτ ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone hL hN hkK Ω U hε₀ hC c hji
        (by omega) hU t hit htK c' h1 h2 τ hτ).trans_lt hεr) u (fun l hl ↦ ?_) Y η hη hY
  · -- the plaquettes of the ball of the row lie in the ball of the corner
    have hX : (6 * (Fintype.card ι : ℝ) + 6 + (5 * Fintype.card ι + 5) * L) ≤
        (Fintype.card ι + 1) * (3 * s + 5 * L + 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hs8' (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)]
    have hX0 : (0 : ℝ) ≤ 6 * (Fintype.card ι : ℝ) + 6 + (5 * Fintype.card ι + 5) * L := by
      positivity
    have hball : (6 * (Fintype.card ι : ℝ) + 6 + (5 * Fintype.card ι + 5) * L) *
        (L : ℝ) ^ (K - i) ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω z₀ := by
      rw [hscale]
      exact (mul_le_mul_of_nonneg_left hPi hX0).trans (mul_le_mul_of_nonneg_right hX hℓ0.le)
    refine (hU p (hp.trans hball)).trans_eq ?_
    rw [hscale, hlamK, inv_pow, div_eq_mul_inv]
  · -- the links of the ball of the row, in the gauge `u`
    have hrK : (3 * (Fintype.card ι : ℝ) + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) ≤
        s * (L : ℝ) ^ (K - (K - j)) - 2 * (Fintype.card ι + 1) := by
      rw [show K - (K - j) = j by omega]
      have h1 := rowRadius_le_mul_pow hL (Fintype.card ι) (K - i)
      have h2 : (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ (K - i) ≤
          (6 * (Fintype.card ι : ℝ) + 4) * (L : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hPi (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hs8' hℓ0.le,
        mul_le_mul_of_nonneg_left hℓ1 (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι + 2)]
    have h := hu K (by omega) le_rfl l (by rw [towerIndex_self]; exact hl.trans hrK)
    rw [levelFieldN_self] at h
    refine h.trans_eq ?_
    rw [Nat.sub_self, pow_zero, hscale, hlamK, one_div]

end Multiscale

end Frame

end LatticeGauge
