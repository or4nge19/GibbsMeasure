/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCompare
public import GibbsMeasure.Model.LatticeGauge.TowerLineLift

/-!
# One frame for a column of rows of a layer

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban,
CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 99 (1985), 389, over
CMP 98 (1985), 17, (42)). The comparison with the flat average is CMP 99 (3.80)–(3.81) at the
TRIVIAL DECOMPOSITION `U = 1` (the field here is the print's `U'`), in the SUPREMUM form: weaker
than the domination `|F_{2,j}(A) A'| ≤ O(1) α₁ Q''_j |A'|` of (3.81) (extract B.md:333–341); the
composition is the telescoping product (no printed counterpart). The constant
`Θ = blockSumCompareConst` depends on `d`, `L`, the colour algebra, `ε₀` and `s` ("of `d` and `L`
only" is PART). The hypothesis is the fine plaquette bound on ONE ball around the corner of one
row, in the place of CMP 99 (3.35) (by hand, not compiled: (3.35) implies it for `M` large, with
`ε₀ = O(1) L² M α₀` at sites whose ball reaches the layer below); the volume hypotheses stay.

`exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le` (`BlockSumCompare`) gives one axial
frame for the rows of a level within `s L^{K-i}` of a row, under the GLOBAL hypotheses
`TowerLoopsNear` and (52) on every plaquette. This file gives its local form at a row of a layer:

* `torusDist_towerIndex_towerCorner_le_of_mem_of_le`: the cone of a row `c'` whose site is within
  `σ` of the site of `c` lies within `(σ + d + 1) L^{t-i} - d` of the sites of level `t` of the
  fine corner of `c` (geometry; no printed counterpart);
* `Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_column`: the cones of all
  rows of the column have small loops, from the ball of the corner of `c` alone;
* `Multiscale.exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column`: ONE gauge
  `u` (that of `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at the
  corner `z₀` of `c`) for every row `c'` of level `i` whose corner is within `σ L^{K-i}` of `z₀`,
  `σ + 8 d + 6 ≤ s`, at the one scale `L^{K-j(z₀)}` of the layer of `z₀`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart); the
generalisation of `torusDist_towerIndex_towerCorner_le_of_mem` from the row `c` to a row `c'` of
the same level.

**The cone of a row of a column lies near the corner of the column**: if the site of the link
`c'` of level `i` is within `σ` of the site of the link `c` of level `i`, a site of level `t ≥ i`
whose site of level `i` is an end point of `c'` is within `(σ + d + 1) L^{t-i} - d` of the site of
level `t` of the fine corner of `c`. -/
theorem torusDist_towerIndex_towerCorner_le_of_mem_of_le {i t : ℕ} (hit : i ≤ t) (htK : t ≤ K)
    (c c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) {σ : ℝ}
    (hσ : torusDist c'.site c.site ≤ σ) {x : ι → ZMod (towerSize L N t)}
    (hx : towerIndex L N t i x ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
    torusDist x (towerIndex L N K t (towerCorner L N K i c.site)) ≤
      (σ + Fintype.card ι + 1) * (L : ℝ) ^ (t - i) - Fintype.card ι := by
  classical
  have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hit x
    (towerIndex L N K t (towerCorner L N K i c.site))
  have hy : towerIndex L N t i (towerIndex L N K t (towerCorner L N K i c.site)) = c.site := by
    rw [LargeField.towerIndex_towerIndex hit htK, towerIndex_towerCorner (hit.trans htK)]
  have h1 : torusDist (towerIndex L N t i x)
      (towerIndex L N t i (towerIndex L N K t (towerCorner L N K i c.site))) ≤ σ + 1 := by
    rw [hy]
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]
      linarith
    · rw [Finset.mem_singleton.1 hx]
      have e1 := torusDist_triangle (c'.site + Pi.single c'.dir 1) c'.site c.site
      have e3 : torusDist (c'.site + Pi.single c'.dir 1) c'.site ≤ 1 :=
        (torusDist_comm _ _).trans_le (torusDist_add_single_le c'.site c'.dir)
      linarith
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (t - i) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hL
  linarith

namespace Multiscale

/-- Said first: about the carrier's `levelFieldN` and its double-contour loops (a READING of the
print's averages over CMP 98 (42)); NO PRINTED COUNTERPART as stated; the hypothesis is that of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at the corner of ONE row `c`
(the fine plaquette bound on a ball in the place of CMP 99 (1985), 389, (3.35)); the constant
`8 (d + 1)²` does not depend on the colour algebra, on the depth, on `K`, `N` or the field; no
separation of the layers is used.

**The cones of the rows of a column have small loops**: if the fine plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of the corner `z₀` of a link `c` of level `i` are within
`ε₀ ℓ(z₀)⁻²` of `1`, `K - j(z₀) ≤ i`, and the site of the link `c'` of level `i` is within `σ` of
the site of `c` with `σ + d + 1 ≤ s`, then every loop of every link of the cone of `c'` (levels
`i ≤ t < K`) is within `8 (d + 1)² ε₀` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_column (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {i : ℕ} (c c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i) {σ s : ℕ}
    (hs : σ + Fintype.card ι + 1 ≤ s) (hσ : torusDist c'.site c.site ≤ σ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :
    ∀ t, i ≤ t → t < K → ∀ c'' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c''.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      towerIndex L N t i (c''.site + Pi.single c''.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c''.site)
        (blockLoopWord L c''.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ ≤
          8 * (Fintype.card ι + 1) ^ 2 * ε₀ := by
  intro t hit htK c'' h1 _ τ hτ
  refine norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer hL hN hkK Ω U hε₀ hC
    (towerCorner L N K i c.site) hU (by omega) htK c'' ?_ hτ
  have hd := torusDist_towerIndex_towerCorner_le_of_mem_of_le hit htK.le c c' hσ h1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    pow_le_pow_right₀ hL1 (by omega)
  have e2 : (σ : ℝ) + Fintype.card ι + 1 ≤ s := by exact_mod_cast hs
  have e3 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t - i) ≤
      s * (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    mul_le_mul e2 e1 (by positivity) (by positivity)
  linarith

end Multiscale

end Tower

/-! ### One frame for a column of rows of a layer -/

section Frame

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)); NO PRINTED COUNTERPART for
the comparison in a frame; the telescoping bound is CMP 99 (3.80)–(3.81) at the trivial
decomposition `U = 1` in the SUPREMUM form (weaker than the domination (3.81)); ONE scale
`L^{K-j(z₀)}` for the whole column (a row `c'` whose corner lies in a deeper layer gets the bound
of the layer of `z₀`, not that of its own layer); the hypothesis is the fine plaquette bound
`ε₀ ℓ(z₀)⁻²` on the ball of radius `(d + 1) (3 s + 5 L + 2) ℓ(z₀)` around the corner `z₀` of ONE
row `c`, in the place of CMP 99 (3.35) (by hand, not compiled: (3.35) implies it for `M` large,
with `ε₀ = O(1) L² M α₀` at sites whose ball reaches the layer below);
`Θ = blockSumCompareConst ε₀ ((2 d (s + 1) + 8 π (d + 1)²) ε₀)` depends on the colour algebra ("of
`d` and `L` only" is PART). AS STATED: `r` is bound after `L` and before `N`, `K`, the geometry,
the field, `ε₀`, `σ`, `s` and the rows; the gauge `u` is bound after the row `c` and BEFORE the
rows `c'` of the column; no separation of the layers is used; the volume hypotheses stay.
STRONGER in the hypotheses than `exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`
(no `TowerLoopsNear`, no plaquette bound away from the ball of `z₀`).

**One frame for a column of rows of a layer** (the local form of
`exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le` at a row of a layer): there is
`r > 0` such that on every tower, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, for every geometry `Ω` of
depth `k ≤ K`, every field `U`, `0 ≤ ε₀` with `432 κ² ε₀ ≤ 1/3`, `2 ε₀ < stepCompareRadius` and
`8 (d + 1)² ε₀ < r`, all `σ s : ℕ` with `σ + 8 d + 6 ≤ s` and `2 (s + 1) ≤ N`, and every row `c` of
level `i ≤ K` whose fine corner `z₀` has `K - j(z₀) ≤ i`: if the fine plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of `z₀` are within `ε₀ ℓ(z₀)⁻²` of `1`, there is ONE gauge `u` in
which the fine links within `s ℓ(z₀) - 2 (d + 1)` of `z₀` are within
`(2 d (s + 1) + 8 π (d + 1)²) ε₀ / ℓ(z₀)` of `1`, and such that for EVERY row `c'` of level `i`
whose corner is within `σ L^{K-i}` of `z₀`,
`‖Q_j(U) Y (c') - Ad(ū(c'))⁻¹ Q_j(1) (Ad(u) Y) (c')‖ ≤ Θ L^{K-j(z₀)} L^{-i} e^Θ sup ‖Y‖`,
`j = K - i`, the supremum over the links within `(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of the corner
of `c'`, uniformly in `N` and `K`. Nothing is assumed on the field away from the ball of `z₀`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {σ s : ℕ}, σ + 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site)) ∧
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤
        σ * (L : ℝ) ^ (K - i) →
      ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c'.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c' : A) -
          unitaryConj (levelGaugeN A L N K u i c'.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c' : A)‖ ≤
        blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
          ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
          Real.exp (blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)) *
          η := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone_of_ball
    (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr σ s hs8 hs i hi c hji hU ↦ ?_⟩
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
  have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hs8' : ((σ : ℝ) + 8 * Fintype.card ι + 6) ≤ s := by exact_mod_cast hs8
  obtain ⟨-, u, hu⟩ := exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer hL hN
    hkK Ω U hε₀ hC hs z₀ hU
  refine ⟨u, fun l hl ↦ ?_, fun c' hc' Y η hη hY ↦ ?_⟩
  · -- the fine links near the corner, in the gauge `u` (the level-`K` clause of the gauge)
    rw [hscale] at hl
    have h := hu K (by omega) le_rfl l (by
      rw [towerIndex_self, show K - (K - j) = j by omega]
      exact hl)
    rw [levelFieldN_self] at h
    refine h.trans_eq ?_
    rw [Nat.sub_self, pow_zero, mul_one_div]
  have hKj : (L : ℝ) ^ K = (L : ℝ) ^ (K - j) * (L : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjK]
  have hlam0 : (0 : ℝ) < (L : ℝ) ^ (K - j) := pow_pos hL0 _
  have hlamK : (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ = ((L : ℝ) ^ j)⁻¹ := by
    rw [hKj, mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul]
  have hPi : (L : ℝ) ^ (K - i) ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL1 (by omega)
  have hβ0 : (0 : ℝ) ≤
      (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ :=
    mul_nonneg (by positivity) hε₀
  have hc'0 : torusDist c'.site c.site ≤ σ := by
    have h := hc'
    rw [hz₀, torusDist_towerCorner hi, mul_comm (σ : ℝ)] at h
    exact le_of_mul_le_mul_left h (pow_pos hL0 _)
  refine H N K hN U ε₀ _ ((L : ℝ) ^ (K - j)) hε₀ hβ0 hρ hC i hi hlam0
    (pow_le_pow_right₀ hL1 (by omega)) c' (fun p hp ↦ ?_) (fun t hit htK c'' h1 h2 τ hτ ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_column hL hN hkK Ω U hε₀ hC c c'
        hji (by omega) hc'0 hU t hit htK c'' h1 h2 τ hτ).trans_lt hεr) u (fun l hl ↦ ?_) Y η hη hY
  · -- the plaquettes of the ball of the row `c'` lie in the ball of the corner `z₀`
    have hX : (σ : ℝ) + (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) ≤
        (Fintype.card ι + 1) * (3 * s + 5 * L + 2) := by
      nlinarith [mul_nonneg hd0 hs0]
    have hX0 : (0 : ℝ) ≤ (σ : ℝ) + (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) := by
      positivity
    have hball : (6 * (Fintype.card ι : ℝ) + 6 + (5 * Fintype.card ι + 5) * L) *
        (L : ℝ) ^ (K - i) + σ * (L : ℝ) ^ (K - i) ≤
        (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω z₀ := by
      rw [hscale]
      have e : (6 * (Fintype.card ι : ℝ) + 6 + (5 * Fintype.card ι + 5) * L) *
          (L : ℝ) ^ (K - i) + σ * (L : ℝ) ^ (K - i) =
          ((σ : ℝ) + (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L)) *
            (L : ℝ) ^ (K - i) := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left hPi hX0).trans (mul_le_mul_of_nonneg_right hX hℓ0.le)
    have hp' : torusDist p.site z₀ ≤
        (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω z₀ :=
      ((torusDist_triangle _ _ _).trans (add_le_add hp hc')).trans hball
    refine (hU p hp').trans_eq ?_
    rw [hscale, hlamK, inv_pow, div_eq_mul_inv]
  · -- the links of the ball of the row `c'`, in the gauge `u`
    have hrK : (3 * (Fintype.card ι : ℝ) + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) +
        σ * (L : ℝ) ^ (K - i) ≤ s * (L : ℝ) ^ (K - (K - j)) - 2 * (Fintype.card ι + 1) := by
      rw [show K - (K - j) = j by omega]
      have h1 := rowRadius_le_mul_pow hL (Fintype.card ι) (K - i)
      have h2 : (6 * (Fintype.card ι : ℝ) + 4 + σ) * (L : ℝ) ^ (K - i) ≤
          (6 * (Fintype.card ι : ℝ) + 4 + σ) * (L : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hPi (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hs8' hℓ0.le,
        mul_le_mul_of_nonneg_left hℓ1 (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι + 2)]
    have hl' : torusDist l.site z₀ ≤ s * (L : ℝ) ^ (K - (K - j)) - 2 * (Fintype.card ι + 1) :=
      ((torusDist_triangle _ _ _).trans (add_le_add hl hc')).trans hrK
    have h := hu K (by omega) le_rfl l (by rw [towerIndex_self]; exact hl')
    rw [levelFieldN_self] at h
    refine h.trans_eq ?_
    rw [Nat.sub_self, pow_zero, hscale, hlamK, one_div]

end Multiscale

end Frame

end LatticeGauge
