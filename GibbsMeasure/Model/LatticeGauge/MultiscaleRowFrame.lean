/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepFrame
public import GibbsMeasure.Model.LatticeGauge.BlockSumConeInduction
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLoops

/-!
# Bałaban's bounds (143), (146), (147) at a row of a layer, in the frame of each link

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on
HERMITIAN fields (no complex form is stated), for the field `U` itself. WEAKER than (143), (146),
(147) (extract D.md:287, :311, :317): the constant is `stepMajorantConst` of the colour algebra
(Bałaban's `C₁' L²` of (139), read as the `C₁'` of (143)–(146), D.md:293–297); the hypothesis is
the fine plaquette bound `ε₀ ℓ(z₀)⁻²` on ONE ball of radius `(s + (5 d + 5) L + 2) ℓ(z₀)` around the
corner `z₀` of the row, in the place of (52) and of CMP 99 (1985), 389, (3.35) (by hand, not
compiled); one scale `ℓ(z₀)` serves a column of rows; the volume hypothesis on `N` stays. The
coefficient is the print's form `E (L^{K-i} / ℓ(z₀))²` (`E ≥ 2 C ε₀`, the print's `2 C₁' α₀`), and
the closing condition is the print's `16 d C₁' L⁻⁴ α₀ ≤ 1`, i.e. `8 d E ≤ L⁴`, at every `L ≥ 2`.

The one-step input at a link of the cone of the row is
`norm_inv_smul_stepBlockSumAverage_le_of_near` in the axial frame of THAT link from the centre of
its block: its remainder reads the plaquettes of the averaged field near the link only,
`2 L^{2(K-t-1)} a` at level `t + 1` (`norm_plaquetteHolonomy_levelFieldN_succ_sub_one_le_of_near`),
quadratic in the scale. Hence the
factor per step of the induction is the print's `2 L⁻² + L⁻² + 4 d C₁' α₀ L⁻⁴` of (145)
(D.md:297), with the carrier's count `Q Q_j'' ≤ 2 Q_{j+1}''`.

* `norm_plaquetteHolonomy_levelFieldN_succ_sub_one_le_of_near`: the plaquettes of level `i + 1`
  near the centre of the block of a link of level `i` near the corner;
* `two_mul_add_add_mul_mul_le_sq_of_two_le`: the coefficient step of (145);
* `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_frame`: (143) at every row of a
  column of a layer, for `U` itself;
* `Multiscale.norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer_frame`: (146) and
  (147) at a row of a layer, at every level of the layer of its corner.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Level

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- Said first: about the carrier's `levelFieldN` (a READING of the print's averages over CMP 98
(42)); the localisation is the locality remark after CMP 98 (53) (extract B.md:141), and the Lean
region is LARGER than the print's; the constant `2` does not depend on the colour algebra.

**The plaquettes of level `i + 1` near the block of a link of level `i`** (CMP 98 (53) and
Proposition 1, localised; the intermediate step of
`norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near`): under the hypotheses of that
statement, every plaquette of level `i + 1` within `2 (d + 1) L + 1` of the centre of the block
of the link `c'` of level `i` is within `2 L^{2(K-(i+1))} a` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_succ_sub_one_le_of_near (hL : 2 ≤ L)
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
    (p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι)
    (hp' : torusDist p.site (torusBlockCenter L (towerSize L N i) c'.site :
      ι → ZMod (towerSize L N (i + 1))) ≤ 2 * (Fintype.card ι + 1) * L + 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1)) p : unitary A) : A) -
        1‖ ≤ 2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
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

end Level

/-- Said first: real arithmetic (no printed counterpart); the coefficient step of CMP 98 (145)
(extract D.md:297) at the QUADRATIC scale, `R_t = E (L X)²`, `R_{t+1} = e_t = E X²`, under the
print's closing condition `16 d C₁' L⁻⁴ α₀ ≤ 1` written `8 d E ≤ L⁴` (`E = 2 C₁' α₀`).

**The coefficient step at the quadratic scale**: if `2 ≤ L`, `0 ≤ E`, `0 ≤ X`, `L X ≤ 1` and
`8 d E ≤ L⁴`, then `2 (E X²) + E X² + 2 d (E X²) (E X²) ≤ E (L X)²`. -/
theorem two_mul_add_add_mul_mul_le_sq_of_two_le {L d E X : ℝ} (hL : 2 ≤ L) (hE : 0 ≤ E)
    (hX : 0 ≤ X) (hLX : L * X ≤ 1) (hdE : 8 * d * E ≤ L ^ 4) :
    2 * (E * X ^ 2) + E * X ^ 2 + 2 * d * (E * X ^ 2) * (E * X ^ 2) ≤ E * (L * X) ^ 2 := by
  have hY0 : 0 ≤ X ^ 2 := sq_nonneg X
  have hP0 : 0 ≤ E * X ^ 2 := mul_nonneg hE hY0
  have hLX0 : 0 ≤ L * X := mul_nonneg (by linarith only [hL]) hX
  have hLY : (L * X) ^ 2 ≤ 1 := pow_le_one₀ hLX0 hLX
  have hL4 : 4 ≤ L ^ 2 := by nlinarith only [hL]
  have h1 : 8 * d * E * X ^ 2 ≤ L ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_right hdE hY0
  have h2 : L ^ 4 * X ^ 2 ≤ L ^ 2 :=
    calc L ^ 4 * X ^ 2 = L ^ 2 * (L * X) ^ 2 := by ring
      _ ≤ L ^ 2 * 1 := mul_le_mul_of_nonneg_left hLY (sq_nonneg L)
      _ = L ^ 2 := mul_one _
  have h5 := mul_le_mul_of_nonneg_right (h1.trans h2) hP0
  have h6 := mul_le_mul_of_nonneg_right hL4 hP0
  have e : 2 * (E * X ^ 2) + E * X ^ 2 + 2 * d * (E * X ^ 2) * (E * X ^ 2) =
      3 * (E * X ^ 2) + 8 * d * E * X ^ 2 * (E * X ^ 2) / 4 := by ring
  have e' : E * (L * X) ^ 2 = L ^ 2 * (E * X ^ 2) := by ring
  rw [e, e']
  linarith only [h5, h6]

section Column

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on Hermitian fields, of the field
`U` itself; the constant `C = stepMajorantConst` depends on `d`, `L` and the colour algebra (the
print's `C₁'` of (143)–(146) read as the `C₁' L²` of (139)); the hypothesis is the fine plaquette
bound `ε₀ ℓ(z₀)⁻²` on the ball of radius `(s + (5 d + 5) L + 2) ℓ(z₀)` around the corner `z₀` of
ONE row `c`, in the place of (52) and of CMP 99 (1985), 389, (3.35) (by hand, not compiled); one
scale `ℓ(z₀)` for the rows `c'` within `σ` of `c`; the volume hypothesis on `N` stays. AS STATED:
no constant is chosen and nothing is existential; every hypothesis is bound before `c'` and `Y`.

THE FORM IS THE PRINT'S, THE CONSTANT IS A READING: `C = stepMajorantConst` (of `d`, `L` and the
colour algebra) stands in the place of `C₁'` and is the `C₁' L²` of (139); the print's (144)
(p. 40; (139) at p. 39) writes `C₁'` where (139) with the plaquette bound of D.md:149 gives
`C₁' L²`. The
smallness conditions `432 κ² ε₀ ≤ 1/3` and `2 ε₀ < stepCompareRadius` are the print's `α₀` small,
the second of the colour algebra. Only the levels `i` of the layer of the corner (`K - j(z₀) ≤ i`).
NOT WITNESSED: a compiled field at which the remainder term is not zero.

**Bałaban's bound (143) at a column of rows of a layer, with the print's form of the coefficient**
(T. Bałaban, CMP 98 (1985), 17, (143)–(145), extract D.md:287–299): let `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `k ≤ K`, `0 ≤ ε₀`, `432 κ² ε₀ ≤ 1/3`, `2 ε₀ < stepCompareRadius`,
`σ + d + 1 ≤ s`, `2 C ε₀ ≤ E`, `8 d E ≤ L⁴`, and let `c` be a link of level `i ≤ K` whose corner
`z₀` has `K - j(z₀) ≤ i`. If the fine plaquettes within `(s + (5 d + 5) L + 2) ℓ(z₀)` of `z₀` are
within `ε₀ ℓ(z₀)⁻²` of `1`, then for every link `c'` of level `i` with `d(c', c) ≤ σ` and every `Y`,
`|Q_{K-i}(U) Y (c')| ≤ Q_{K-i} |Y| (c') + E (L^{K-i} / ℓ(z₀))² Q''_{K-i} |Y| (c')`. -/
theorem norm_towerBlockSumAverageNormalized_le_of_layer_frame (hL : 2 ≤ L) {N K : ℕ} [NeZero N]
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {σ s : ℕ} (hs : σ + Fintype.card ι + 1 ≤ s) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hiK : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤
        ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2)
    (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hc' : torusDist c'.site c.site ≤ σ)
    (Y : FineField ι A L N K) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c' : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
          Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c'.dir
            (towerCorner L N K i c'.site) +
        E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2 *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c') := by
  set z₀ := towerCorner L N K i c.site with hz₀
  set j := layer k Ω z₀ with hj
  have hjK : j ≤ K := (layer_le k Ω z₀).trans hkK
  have hscale : layerScale L k Ω z₀ = (L : ℝ) ^ j := rfl
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hs' : (σ : ℝ) + Fintype.card ι + 1 ≤ s := by exact_mod_cast hs
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (stepMajorantConst_nonneg (ι := ι) (A := A) L)) hε₀) hE
  set a : ℝ := ε₀ / ((L : ℝ) ^ j) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hLa : (L : ℝ) ^ (2 * j) * a = ε₀ := by
    rw [ha, mul_comm 2 j, pow_mul]
    field_simp
  -- the fine plaquettes on the ball of `z₀`
  have hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site z₀ ≤ ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ a := fun p hp' ↦
    le_of_le_of_eq (hU p (hp'.trans_eq (by rw [hscale]))) (by rw [hscale])
  -- the geometry of the cones of the rows of the column
  have hgeo : ∀ {t' : ℕ}, i ≤ t' → t' ≤ K → ∀ y : ι → ZMod (towerSize L N t'),
      towerIndex L N t' i y ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusDist y (towerIndex L N K t' z₀) ≤
        ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t' - i) - Fintype.card ι :=
    fun hi' ht' y hy ↦ torusDist_towerIndex_towerCorner_le_of_mem_of_le hi' ht' c c' hc' hy
  refine norm_towerBlockSumAverageNormalized_le_of_step_of_cone (U := U) c'
    (e := fun t ↦ E * ((L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j) ^ 2)
    (R := fun t ↦ E * ((L : ℝ) ^ (K - t) / (L : ℝ) ^ j) ^ 2)
    (fun t ↦ mul_nonneg hE0 (sq_nonneg _)) (fun t ↦ mul_nonneg hE0 (sq_nonneg _))
    ?_ ?_ Y hiK le_rfl c' (by rw [towerIndex_self]; exact mem_insert_self _ _)
    (by rw [towerIndex_self]; exact mem_insert_of_mem (mem_singleton_self _))
  · -- the one-step bound at the links of the cone, each in its own frame
    intro t hit htK c'' h1 h2 B
    have hjt : K - j ≤ t := le_trans hji hit
    set X : ℝ := (L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j with hX
    have hc''d : torusDist c''.site (towerIndex L N K t z₀) ≤
        (s : ℝ) * (L : ℝ) ^ (t - (K - j)) - Fintype.card ι := by
      have hd := hgeo hit htK.le c''.site h1
      have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - j)) := pow_le_pow_right₀ hL1 (by omega)
      have e2 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t - i) ≤
          s * (L : ℝ) ^ (t - (K - j)) :=
        mul_le_mul hs' e1 (by positivity) (by positivity)
      linarith only [hd, e2]
    have hV := fun p hp' ↦ norm_plaquetteHolonomy_levelFieldN_succ_sub_one_le_of_near hL hN U z₀
      hjK ha0 hLa hC (s := (s : ℝ)) hp hjt htK c'' hc''d p hp'
    have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N t := by
      have h1 : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
      calc 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := h1
        _ ≤ L ^ (t + 1) * N := Nat.mul_le_mul_right N (Nat.le_self_pow (by omega) L)
        _ = towerSize L N (t + 1) := (towerSize_eq _).symm
    have hδρ : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) < stepCompareRadius ι A L := by
      have e : (L : ℝ) ^ (2 * (K - (t + 1))) * a ≤ ε₀ := by
        rw [← hLa]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0
      linarith only [e, hρ]
    have hstep := norm_inv_smul_stepBlockSumAverage_le_of_near (M := towerSize L N t)
      (V := levelFieldN A L N K U (t + 1)) hRM
      (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hL0.le _) ha0)) hδρ c'' hV B
    have hδX : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) = 2 * ε₀ * X ^ 2 := by
      rw [ha, hX, mul_comm 2 (K - (t + 1)), pow_mul]
      ring
    have hco : stepMajorantConst ι A L * (2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a)) ≤
        E * X ^ 2 := by
      rw [hδX]
      calc stepMajorantConst ι A L * (2 * ε₀ * X ^ 2) =
          (2 * stepMajorantConst ι A L * ε₀) * X ^ 2 := by ring
        _ ≤ E * X ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg X)
    refine hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hco
      (mul_nonneg (by positivity) (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c''))))
  · -- the coefficient step at the quadratic scale
    intro t hit htK
    have hjt : K - j ≤ t := le_trans hji hit
    set X : ℝ := (L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j with hX
    have hX0 : 0 ≤ X := div_nonneg (pow_nonneg hL0.le _) hℓ0.le
    have hRt : (L : ℝ) ^ (K - t) / (L : ℝ) ^ j = L * X := by
      rw [hX, show K - t = K - (t + 1) + 1 by omega, pow_succ]
      ring
    have hXL : (L : ℝ) * X ≤ 1 := by
      rw [← hRt]
      exact (div_le_one hℓ0).2 (pow_le_pow_right₀ hL1 (by omega))
    rw [hRt]
    exact two_mul_add_add_mul_mul_le_sq_of_two_le hLR hE0 hX0 hXL hdE

/-- Said first: as `norm_towerBlockSumAverageNormalized_le_of_layer_frame` (a READING over the
block average (0.4) of CMP 109, Hermitian fields, the field `U` itself, `C = stepMajorantConst` of
the colour algebra, a ball in the place of (52) and of CMP 99 (3.35), the volume hypothesis;
nothing existential). STRONGER than `norm_towerBlockSumAverageNormalized_single_le` in the level:
every level `i` of the layer of the corner, not only level `0`, and the ball in the place of the
global (52).

THE FORM IS THE PRINT'S, THE CONSTANT IS A READING: `C = stepMajorantConst` (of `d`, `L` and the
colour algebra) stands in the place of `C₁'` and is the `C₁' L²` of (139); the print's (144)
(p. 40; (139) at p. 39) writes `C₁'` where (139) with the plaquette bound of D.md:149 gives
`C₁' L²`. The
smallness conditions `432 κ² ε₀ ≤ 1/3` and `2 ε₀ < stepCompareRadius` are the print's `α₀` small,
the second of the colour algebra. Only the levels `i` of the layer of the corner (`K - j(z₀) ≤ i`).
NOT WITNESSED: a compiled field at which the remainder term is not zero. (147) is for Hermitian `y`;
for a complex `y` the bound holds with the constant doubled (by hand).

**Bałaban's bounds (146) and (147) at a row of a layer, with the print's form of the constant** (T.
Bałaban, CMP 98 (1985), 17, extract D.md:311, :317): under the hypotheses of
`norm_towerBlockSumAverageNormalized_le_of_layer_frame` at the row `c`, for every `Y`,
`|Q_{K-i}(U) Y (c)| ≤ (1 + E (L^{K-i} / ℓ(z₀))²) Q''_{K-i} |Y| (c)`, and for every fine link `b` and
`y`, in Bałaban's normalisation of functional derivatives by `L^{d (K - i)}`,
`L^{d (K-i)} |Q_{K-i}(U) (δ_b y)(c)| ≤ (1 + E (L^{K-i} / ℓ(z₀))²) |y|`; at the coarsest level of the
layer (`K - i = j(z₀)`) the constant is `1 + E`, the print's `1 + 2 C₁' α₀`. -/
theorem norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer_frame (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ}
    (hkK : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {s : ℕ} (hs : Fintype.card ι + 1 ≤ s) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hiK : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤
        ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :
    (∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) ∧
    ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (y : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * (K - i)) *
          ‖(towerBlockSumAverageNormalized contourFamily U i (Pi.single b y) c : A)‖ ≤
        (1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
          ‖y‖ := by
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (stepMajorantConst_nonneg (ι := ι) (A := A) L)) hε₀) hE
  have hR0 : 0 ≤ E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2 :=
    mul_nonneg hE0 (sq_nonneg _)
  have hpair : ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := fun Y ↦ by
    have h := norm_towerBlockSumAverageNormalized_le_of_layer_frame hL hN hkK Ω U hε₀ hC hρ
      (σ := 0) (by omega) hE hdE hiK c hji hU c (by rw [torusDist_self]; simp) Y
    have hle := towerLineMajorant_le_towerPairMajorant hiK (fun l ↦ norm_nonneg (Y l)) c
    linarith only [h, hle]
  refine ⟨hpair, fun b y ↦ ?_⟩
  have hS : blockPairSum (towerIndex L N K i)
      (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c ≤ ‖y‖ := by
    rw [blockPairSum_apply]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun l _ _ ↦ norm_nonneg _).trans (le_of_eq ?_)
    rw [sum_eq_single b (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, norm_zero])
      (fun h ↦ absurd (mem_univ b) h), Pi.single_eq_same]
  have hpos : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * (K - i)) := by positivity
  calc (L : ℝ) ^ (Fintype.card ι * (K - i)) *
        ‖(towerBlockSumAverageNormalized contourFamily U i (Pi.single b y) c : A)‖
      ≤ (L : ℝ) ^ (Fintype.card ι * (K - i)) *
          ((1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c)) :=
        mul_le_mul_of_nonneg_left (hpair _) hpos.le
    _ = (1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
          blockPairSum (towerIndex L N K i)
            (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c := by
        field_simp
    _ ≤ (1 + E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) ^ 2) *
          ‖y‖ := mul_le_mul_of_nonneg_left hS (by linarith only [hR0])

end Multiscale

end Column

end LatticeGauge
