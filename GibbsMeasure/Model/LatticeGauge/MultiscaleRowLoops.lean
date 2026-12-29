/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBound

/-!
# The loops of the levels read by a row of a layer

Said first: about the carrier's averaged fields `levelFieldN` and the loops of its double-contour
average (the block average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family, a READING
of the print's averages over CMP 98 (1985), 17, (42)); NO PRINTED COUNTERPART as stated. The
constants depend on `d` only (any C⋆-algebra, in its own norm); no separation of the layers is
used. These are the first of the row-local exact statements (the hypotheses, at one row of level
`j`, of the identification (3.14)–(3.15), extract A.md:123–129, of (3.115), D.md:63, and of the
gauge-term identity): the local form, at the levels read by a row of a layer, of the global
hypothesis `TowerLoopsNear` under which the
carrier proves the derivative identification (`exists_hasFDerivAt_towerNewCoord`), (3.115) and
the gauge-term identity (`exists_towerBlockSumAverage_eq_sub`). The local forms of those
statements themselves are NOT here.

* `norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near`: near a site `c` whose fine
  plaquettes within `(s + (5 d + 5) L + 2) L^j` are within `a` of `1`, the loops of the
  double-contour average of level `i + 1` from the block centres of the links of level `i`,
  `K - j ≤ i < K`, within `s L^{i-(K-j)} - d` of the site of `c` are within
  `(2 (d + 1) L)² · 2 L^{2(K-i-1)} a` of `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`
  and `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near`);
* `Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer`: at the scale
  `ℓ(c)` of the multiscale geometry, the same loops are within `8 (d + 1)² ε₀` of `1`, uniformly in
  the depth, under the hypothesis of
  `Multiscale.exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`;
* `exists_analyticAt_stepCoord_apply_of_loops`: the coordinate of one coarse link of the one-step
  average is analytic at `0` when the loops of that link are small;
* `Multiscale.exists_analyticAt_stepCoord_levelFieldN_apply_of_layer`: hence the coordinates of
  the step averages read by a row of a layer are analytic, for `8 (d + 1)² ε₀` below a radius
  of the algebra.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- Said first: about the carrier's `levelFieldN` and its double-contour loops (a READING of the
print's averages over CMP 98 (42)); NO PRINTED COUNTERPART as stated; the constant does not depend
on the colour algebra.

**The loops of the levels near a site, at the scale of a cell.** Let `j ≤ K`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `L^{2j} a = ε₀` and `432 κ² ε₀ ≤ 1/3`. If the fine plaquettes within
`(s + (5 d + 5) L + 2) L^j` of `c` are within `a` of `1`, then for every level `i`,
`K - j ≤ i < K`, every link `c'` of level `i` within `s L^{i-(K-j)} - d` of the site of level `i`
of `c` and every loop of the double-contour average, the loop of the field of level `i + 1` from
the block centre of `c'` is within `(2 (d + 1) L)² · 2 L^{2(K-(i+1))} a` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {s : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (s + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a)
    {i : ℕ} (hji : K - j ≤ i) (hiK : i < K) (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc' : torusDist c'.site (towerIndex L N K i c) ≤
      s * (L : ℝ) ^ (i - (K - j)) - Fintype.card ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a)) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ towerSize L N (i + 1) := by
    have h1 : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
    calc 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := h1
      _ ≤ L ^ (i + 1) * N := Nat.mul_le_mul_right N (Nat.le_self_pow (by omega) L)
      _ = towerSize L N (i + 1) := (towerSize_eq _).symm
  refine norm_pathHolonomy_blockLoopWord_sub_one_le_of_near (by positivity) _ hRM
    (fun p hp' ↦ ?_) c'.dir ht
  refine norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near hL hN V c hjK ha hLa hC hp
    (by omega) (by omega) p ?_
  have h1' : torusDist (torusBlockCenter L (towerSize L N i) c'.site :
        ι → ZMod (towerSize L N (i + 1))) (towerIndex L N K (i + 1) c) ≤
      Fintype.card ι * L + L * torusDist c'.site (towerIndex L N K i c) := by
    have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N i)
      (towerIndex L N K (i + 1) c) c'.site
    rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ c'.site] at h1
    exact (torusDist_comm _ _).trans_le h1
  have h3 := torusDist_triangle p.site
    (torusBlockCenter L (towerSize L N i) c'.site : ι → ZMod (towerSize L N (i + 1)))
    (towerIndex L N K (i + 1) c)
  have h5 : (L : ℝ) * torusDist c'.site (towerIndex L N K i c) ≤
      L * (s * (L : ℝ) ^ (i - (K - j)) - Fintype.card ι) := mul_le_mul_of_nonneg_left hc' hL0
  rw [show i + 1 - (K - j) = (i - (K - j)) + 1 by omega, pow_succ]
  calc torusDist p.site (towerIndex L N K (i + 1) c) ≤
        torusDist p.site (torusBlockCenter L (towerSize L N i) c'.site :
          ι → ZMod (towerSize L N (i + 1))) +
        torusDist (torusBlockCenter L (towerSize L N i) c'.site :
          ι → ZMod (towerSize L N (i + 1))) (towerIndex L N K (i + 1) c) := h3
    _ ≤ (2 * (Fintype.card ι + 1) * L + 1) +
        (Fintype.card ι * L + L * torusDist c'.site (towerIndex L N K i c)) := add_le_add hp' h1'
    _ ≤ s * ((L : ℝ) ^ (i - (K - j)) * L) + (2 * (Fintype.card ι + 1) * L + 1) := by linarith

/-- Said first: about the carrier's one-step coordinate `stepCoord` of the block average (0.4) of
CMP 109 (a READING of the print's one-step average over CMP 98 (42)); NO PRINTED COUNTERPART as
stated; `r` depends on the colour algebra; as stated `r` is chosen after `L`.

**The coordinate of one coarse link is analytic when its own loops are small** (the row-local form
of the analyticity in `exists_differentiableAt_stepCoord_levelFieldN`, whose hypothesis is on the
loops of every link of every level): there is `r > 0` such that for every background `W` of the
torus `(ℤ/LM)^ι` and every coarse link `c` whose loops of the double-contour average are within `r`
of `1`, the coordinate `Y ↦ stepCoord L M W Y c` is analytic at `0`. -/
theorem exists_analyticAt_stepCoord_apply_of_loops : ∃ r > 0, ∀ {M : ℕ} [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι),
    (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
      AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun {M} _ W c hc ↦ ?_⟩
  change AnalyticAt ℝ (fun Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦
    Unitary.argSelfAdjoint (torusBlockAverageMap L M (twistField W Y) c *
      (torusBlockAverageMap L M W c)⁻¹)) 0
  refine AnalyticAt.of_coe_selfAdjoint ?_
  refine H (f := fun Y ↦ torusBlockAverageMap L M (twistField W Y) c *
    (torusBlockAverageMap L M W c)⁻¹) ?_ ?_
  · simp only [Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ analyticAt_const
    exact analyticAt_coe_blockAverage_of_arg (Pi.single · 1) (fun hf h₀ ↦ H hf h₀) L
      (fun l ↦ analyticAt_coe_twistField W l 0) _ _ (fun t ht ↦ by
        rw [twistField_zero]
        exact hc t ht)
  · rw [twistField_zero, mul_inv_cancel]
    simpa using hr

namespace Multiscale

/-- Said first: about the carrier's `levelFieldN` and its double-contour loops (a READING of the
print's averages over CMP 98 (42)); NO PRINTED COUNTERPART as stated; the hypothesis is that of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` (the fine plaquette bound on
a ball in the place of CMP 99 (1985), 389, (3.35)); the constant `8 (d + 1)²` does not depend on
the colour algebra, on the depth, on `K`, `N` or the field; no separation of the layers is used.

**The loops of the levels read by a row of a layer are small** (the local form of
`TowerLoopsNear` at the levels `K - j(c) ≤ i < K` and the links of level `i` within
`s L^{i-(K-j)} - d` of the site of `c`): under the plaquette bound `ε₀ ℓ(c)⁻²` on the ball of
radius `(d + 1) (3 s + 5 L + 2) ℓ(c)` around `c`, every loop of the double-contour average of
level `i + 1` from the block centre of such a link is within `8 (d + 1)² ε₀` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {s : ℕ} (c : ι → ZMod (towerSize L N K))
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2)
    {i : ℕ} (hji : K - layer k Ω c ≤ i) (hiK : i < K)
    (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc' : torusDist c'.site (towerIndex L N K i c) ≤
      s * (L : ℝ) ^ (i - (K - layer k Ω c)) - Fintype.card ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
      8 * (Fintype.card ι + 1) ^ 2 * ε₀ := by
  have hjK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hscale : layerScale L k Ω c = (L : ℝ) ^ layer k Ω c := rfl
  rw [hscale] at hU
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ layer k Ω c := by positivity
  have hℓne : (L : ℝ) ^ layer k Ω c ≠ 0 := hℓ0.ne'
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ha : 0 ≤ ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2 := by positivity
  have hLa : (L : ℝ) ^ (2 * layer k Ω c) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) = ε₀ := by
    rw [mul_comm 2 (layer k Ω c), pow_mul]
    field_simp
  have hp' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ layer k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2 := fun p hp ↦ hU p (hp.trans (by
    have hz : (0 : ℝ) ≤ (3 * Fintype.card ι * s + 2 * s + 2 * Fintype.card ι) *
        (L : ℝ) ^ layer k Ω c := by positivity
    linarith))
  refine (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near hL hN V c hjK ha hLa hC
    (s := (s : ℝ)) hp' hji hiK c' hc' ht).trans ?_
  have hPL : (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i + 1))) ≤ ((L : ℝ) ^ layer k Ω c) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hL1 (by omega)
  have key : (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i + 1))) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) ≤
      ε₀ := by
    calc (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i + 1))) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) ≤
        ((L : ℝ) ^ layer k Ω c) ^ 2 * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) :=
          mul_le_mul_of_nonneg_right hPL ha
      _ = ε₀ := by field_simp
  have h8 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * (Fintype.card ι + 1) ^ 2)
  calc ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2))) =
      8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * (K - (i + 1))) *
        (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2)) := by
        push_cast
        ring
    _ ≤ 8 * (Fintype.card ι + 1) ^ 2 * ε₀ := h8

/-- Said first: about the carrier's one-step coordinates of the averaged fields `levelFieldN` (the
block average (0.4) of CMP 109, a READING of the print's averages over CMP 98 (42)); NO PRINTED
COUNTERPART as stated; the hypothesis is that of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` (the fine plaquette bound on a
ball in the place of CMP 99 (1985), 389, (3.35)); as stated `r` is chosen after `L`, `N`, `K` (the
form with `r` bound before `N` and `K` is
`exists_analyticAt_stepCoord_levelFieldN_apply_of_layer_uniform`); `r` depends on the colour
algebra, the smallness `8 (d + 1)² ε₀ < r` on `d` and the algebra; no separation of the layers is
used.

**The step coordinates read by a row of a layer are analytic** (the first row-local exact statement:
the differentiability of the step coordinates read by one row, which the identification
(3.14)–(3.15), extract A.md:123–129, needs): there is `r > 0` such that under the plaquette bound
`ε₀ ℓ(c)⁻²` on the ball of radius `(d + 1) (3 s + 5 L + 2) ℓ(c)` around `c` with
`8 (d + 1)² ε₀ < r`, for every level `i`, `K - j(c) ≤ i < K`, and every link `c'` of level `i`
within `s L^{i-(K-j)} - d` of the site of `c`, the coordinate at `c'` of the one-step coordinate
of the averaged field of level `i + 1` is analytic at `0`. The derivative identification, (3.115),
the covariance (3.32) and the gauge-term identity at the row are NOT stated here. -/
theorem exists_analyticAt_stepCoord_levelFieldN_apply_of_layer (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) : ∃ r > 0, ∀ {k : ℕ}, k ≤ K →
    ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r → ∀ {s : ℕ} (c : ι → ZMod (towerSize L N K)),
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2) →
    ∀ {i : ℕ}, K - layer k Ω c ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    torusDist c'.site (towerIndex L N K i c) ≤
      s * (L : ℝ) ^ (i - (K - layer k Ω c)) - Fintype.card ι →
    AnalyticAt ℝ (fun Y ↦ stepCoord L (towerSize L N i) (levelFieldN A L N K V (i + 1)) Y c')
      0 := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun {k} hkK Ω V ε₀ hε₀ hC hεr s c hU i hji hiK c' hc' ↦ H _ c' fun t ht ↦ ?_⟩
  exact (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer hL hN hkK Ω V hε₀ hC c hU
    hji hiK c' hc' ht).trans_lt hεr

/-- Said first: as `exists_analyticAt_stepCoord_levelFieldN_apply_of_layer` (a READING of the
print's one-step average over CMP 98 (42); NO PRINTED COUNTERPART as stated; the hypothesis a ball
in the place of CMP 99 (1985), 389, (3.35)); as stated `r` is chosen after `L` and BEFORE `N`, `K`
(it is the radius of `exists_analyticAt_stepCoord_apply_of_loops`); the smallness
`8 (d + 1)² ε₀ < r` on `d` and the algebra; no separation of the layers is used.

**The step coordinates read by a row of a layer are analytic, uniformly in the volume and the
depth**: the form of `exists_analyticAt_stepCoord_levelFieldN_apply_of_layer` with `r` bound before
`N` and `K`, so that the hypothesis and the radius are uniform in the volume and the depth. -/
theorem exists_analyticAt_stepCoord_levelFieldN_apply_of_layer_uniform (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r → ∀ {s : ℕ} (c : ι → ZMod (towerSize L N K)),
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2) →
    ∀ {i : ℕ}, K - layer k Ω c ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    torusDist c'.site (towerIndex L N K i c) ≤
      s * (L : ℝ) ^ (i - (K - layer k Ω c)) - Fintype.card ι →
    AnalyticAt ℝ (fun Y ↦ stepCoord L (towerSize L N i) (levelFieldN A L N K V (i + 1)) Y c')
      0 := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ hN k hkK Ω V ε₀ hε₀ hC hεr s c hU i hji hiK c' hc' ↦
    H _ c' fun t ht ↦ ?_⟩
  exact (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer hL hN hkK Ω V hε₀ hC c hU
    hji hiK c' hc' ht).trans_lt hεr

end Multiscale

end LatticeGauge
