/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumOverlapSharp
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEntryBound

/-!
# Bałaban's bounds (143), (146), (147) at a row of a layer, for every `L ≥ 2`

Said first: the objects are those of `MultiscaleColumnDomination` and `MultiscaleRowEntryBound`:
the carrier's normalised block-sum averages `towerBlockSumAverageNormalized contourFamily` over the
block average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of `Q_j(U₀)`
of CMP 98 (1985), 17, over (42)), on HERMITIAN fields. Every caveat of those statements stands
(the coefficient is LINEAR in the scale; constants of the colour algebra and of `s`; a ball in the
place of (52) and of CMP 99 (3.35); the volume hypotheses), except the hypothesis `3 ≤ L`.

Those statements assume `3 ≤ L`: their induction uses the count `Q Q_j'' ≤ 2 Q_{j+1}''`, which at
the linear scale of a gauge closes only for `L ≥ 3`. With the count `2 - L⁻¹` of CMP 98 (154)
(`BlockSumOverlapSharp`) it closes for every `L ≥ 2`, with a coefficient `ρ` subject to
`(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L`: `ρ = 4` with `d E ≤ 1/4` at every `L ≥ 2`
(`two_sub_inv_mul_four_add_one_add_le_of_two_le`), `ρ = 3` with `d E ≤ 1` at `L ≥ 3`
(`two_sub_inv_mul_three_add_one_add_le_of_three_le`; these are the existing statements).

* `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff`: (143) at a column
  of rows of a layer, in the gauge of the column, with the coefficient `ρ E L^{K-i} / ℓ(z₀)`;
* `Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff`: (143) at a row of a
  layer, at the field itself;
* `Multiscale.exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff`: (146) and
  the entry bound (147) with the constant `1 + ρ E L^{K-i} / ℓ(z₀)`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Column

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- **Bałaban's bound (143) at a column of rows of a layer, every `L ≥ 2`, with a coefficient
`ρ`**: as `norm_towerBlockSumAverageNormalized_le_of_layer_column`, with `2 ≤ L` in the place of
`3 ≤ L`, the coefficient `ρ E L^{K-i} / ℓ(z₀)` in the place of `3 E L^{K-i} / ℓ(z₀)`, and the
hypothesis `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the place of `d E ≤ 1`; the induction runs with
the count `Q Q_j'' ≤ (2 - L⁻¹) Q_{j+1}''` of CMP 98 (154). -/
theorem norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff (hL : 2 ≤ L) {N K : ℕ}
    [NeZero N]
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {σ s : ℕ} (hs : σ + 2 * Fintype.card ι + 3 ≤ s)
    (hsN : 2 * (s + 1) ≤ N) {E : ℝ}
    (hE : stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcoef : (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L)
    {i : ℕ} (hiK : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι, torusDist c'.site c.site ≤ σ →
      ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c' : A)‖ ≤
        ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
            Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c'.dir
              (towerCorner L N K i c'.site) +
          ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c') := by
  set z₀ := towerCorner L N K i c.site with hz₀
  set j := layer k Ω z₀ with hj
  have hjK : j ≤ K := (layer_le k Ω z₀).trans hkK
  have hscale : layerScale L k Ω z₀ = (L : ℝ) ^ j := rfl
  have hL2 : 2 ≤ L := hL
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
  have hs' : (σ : ℝ) + 2 * Fintype.card ι + 3 ≤ s := by exact_mod_cast hs
  set Cs : ℝ := 2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  obtain ⟨-, u, hu⟩ := exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer hL2 hN
    hkK Ω U hε₀ hC hsN z₀ hU
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  refine ⟨u, fun c' hc' Y ↦ ?_⟩
  set a : ℝ := ε₀ / ((L : ℝ) ^ j) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hLa : (L : ℝ) ^ (2 * j) * a = ε₀ := by
    rw [ha, mul_comm 2 j, pow_mul]
    field_simp
  -- the fine plaquettes of `u · U` on the ball of `z₀`
  have hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site z₀ ≤ ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a := fun p hp' ↦ by
    rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]
    refine hU p (hp'.trans ?_)
    rw [hscale]
    have hz : (0 : ℝ) ≤ (3 * Fintype.card ι * s + 2 * s + 2 * Fintype.card ι) * (L : ℝ) ^ j := by
      positivity
    linarith only [hz]
  -- the geometry of the cones of the rows of the column
  have hgeo : ∀ {t' : ℕ}, i ≤ t' → t' ≤ K → ∀ y : ι → ZMod (towerSize L N t'),
      towerIndex L N t' i y ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusDist y (towerIndex L N K t' z₀) ≤
        ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t' - i) - Fintype.card ι :=
    fun hi' ht' y hy ↦ torusDist_towerIndex_towerCorner_le_of_mem_of_le hi' ht' c c' hc' hy
  have hN2 : 2 ≤ N := by
    by_contra hN2
    have h1 : L * N ≤ L * 1 := Nat.mul_le_mul_left L (by omega)
    nlinarith [Nat.zero_le (Fintype.card ι * L)]
  have hn : 2 ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact hN2.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
  refine norm_towerBlockSumAverageNormalized_le_of_step_of_cone_two_sub_inv (U := V) hn c'
    (e := fun t ↦ E * ((L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j))
    (R := fun t ↦ ρ * E * ((L : ℝ) ^ (K - t) / (L : ℝ) ^ j))
    (fun t ↦ mul_nonneg hE0 (div_nonneg (pow_nonneg hL0.le _) hℓ0.le))
    (fun t ↦ mul_nonneg (mul_nonneg hρ0 hE0) (div_nonneg (pow_nonneg hL0.le _) hℓ0.le))
    ?_ ?_ Y hiK le_rfl c' (by rw [towerIndex_self]; exact mem_insert_self _ _)
    (by rw [towerIndex_self]; exact mem_insert_of_mem (mem_singleton_self _))
  · -- the one-step bound at the links of the cone
    intro t hit htK c'' h1 h2 B
    have hjt : K - j ≤ t := le_trans hji hit
    set X : ℝ := (L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j with hX
    have hX0 : 0 ≤ X := div_nonneg (pow_nonneg hL0.le _) hℓ0.le
    have hXL : (L : ℝ) * X ≤ 1 := by
      have e : (L : ℝ) * X = (L : ℝ) ^ (K - (t + 1) + 1) / (L : ℝ) ^ j := by
        rw [hX, pow_succ]
        ring
      rw [e]
      exact (div_le_one hℓ0).2 (pow_le_pow_right₀ hL1 (by omega))
    have hX1 : X ≤ 1 := by linarith only [hXL, mul_le_mul_of_nonneg_right hL1 hX0]
    -- the loops of level `t + 1`
    have hc''d : torusDist c''.site (towerIndex L N K t z₀) ≤
        (s : ℝ) * (L : ℝ) ^ (t - (K - j)) - Fintype.card ι := by
      have hd := hgeo hit htK.le c''.site h1
      have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - j)) := pow_le_pow_right₀ hL1 (by omega)
      have e2 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t - i) ≤
          s * (L : ℝ) ^ (t - (K - j)) :=
        mul_le_mul (by linarith only [hs']) e1 (by positivity) (by positivity)
      linarith only [hd, e2]
    have hloop := fun τ (hτ : τ ∈ loopIndex L) ↦
      norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near hL2 hN V z₀ hjK ha0 hLa hC
        (s := (s : ℝ)) hp hjt htK c'' hc''d hτ
    -- the links of level `t + 1` in the gauge of the column
    have hε : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusBlockIndex L (towerSize L N t) l.site ∈
          ({c''.site, c''.site + Pi.single c''.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
          ({c''.site, c''.site + Pi.single c''.dir 1} : Finset _) →
        ‖((levelFieldN A L N K V (t + 1) l : unitary A) : A) - 1‖ ≤ Cs * ε₀ * X := by
      intro l hl1 _
      have hm := towerIndex_mem_pair_of_cone hit h1 h2 hl1
      have hd := hgeo (t' := t + 1) (by omega) htK l.site hm
      refine hu (t + 1) (by omega) htK l ?_
      have e1 : (L : ℝ) ^ (t + 1 - i) ≤ (L : ℝ) ^ (t + 1 - (K - j)) :=
        pow_le_pow_right₀ hL1 (by omega)
      have e0 : (1 : ℝ) ≤ (L : ℝ) ^ (t + 1 - (K - j)) := one_le_pow₀ hL1
      have e2 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t + 1 - i) ≤
          ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t + 1 - (K - j)) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      have e3 : ((σ : ℝ) + 2 * Fintype.card ι + 3) * (L : ℝ) ^ (t + 1 - (K - j)) ≤
          s * (L : ℝ) ^ (t + 1 - (K - j)) := mul_le_mul_of_nonneg_right hs' (by positivity)
      have e4 : ((Fintype.card ι : ℝ) + 2) * 1 ≤
          ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ (t + 1 - (K - j)) :=
        mul_le_mul_of_nonneg_left e0 (by positivity)
      linarith only [hd, e2, e3, e4]
    -- one step, and its coefficient
    have hδρ : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) < stepCompareRadius ι A L := by
      have e : (L : ℝ) ^ (2 * (K - (t + 1))) * a ≤ ε₀ := by
        rw [← hLa]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0
      linarith only [e, hρ]
    have hstep := norm_inv_smul_stepBlockSumAverage_le_of_pair_of_loop (M := towerSize L N t)
      (W := levelFieldN A L N K V (t + 1))
      (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hL0.le _) ha0)) hδρ c'' hloop hε B
    have hδX : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) = 2 * ε₀ * X ^ 2 := by
      rw [ha, hX, mul_comm 2 (K - (t + 1)), pow_mul]
      ring
    have hco : stepBlockSumConst ι A L * (2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) + Cs * ε₀ * X) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E * X := by
      rw [hδX]
      have hX2 : X ^ 2 ≤ X := by
        rw [pow_two]
        linarith only [mul_le_mul_of_nonneg_left hX1 hX0]
      have hq : 2 * ε₀ * X ^ 2 + Cs * ε₀ * X ≤ (2 + Cs) * ε₀ * X := by
        linarith only [mul_le_mul_of_nonneg_left hX2 hε₀]
      have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
      have hLd : 0 ≤ (L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹ := by positivity
      calc _ ≤ stepBlockSumConst ι A L * ((2 + Cs) * ε₀ * X) *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCB) hLd
        _ = (stepBlockSumConst ι A L * (2 + Cs) * ε₀ *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) * X := by ring
        _ ≤ E * X := mul_le_mul_of_nonneg_right hE hX0
    refine hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hco
      (mul_nonneg (by positivity) (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c''))))
  · -- the coefficient step at the linear scale of the gauge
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
    exact two_sub_inv_mul_add_add_mul_mul_le hL0 hE0 hX0 hXL
      (mul_nonneg hρ0 (mul_nonneg (Nat.cast_nonneg _) hE0)) hcoef

end Multiscale

namespace Multiscale

/-- **Bałaban's bound (143) at a row of a layer, every `L ≥ 2`, with a coefficient `ρ`**: as
`exists_norm_towerBlockSumAverageNormalized_le_of_layer`, with `2 ≤ L` in the place of `3 ≤ L`, the
coefficient `ρ E L^{K-i} / ℓ(z₀)` in the place of `3 E L^{K-i} / ℓ(z₀)` and the hypothesis
`(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the place of `d E ≤ 1`
(`norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff`). `r` is bound after `L` and
before `N`, `K`, `ρ`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff (hL : 2 ≤ L) :
    ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
            Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
              (towerCorner L N K i c.site) +
          ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_layer (ι := ι)
    (A := A) (L := L) (by omega)
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hiK c hji hU
    Y ↦ ?_⟩
  obtain ⟨u, hu⟩ := norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff hL hN hkK Ω U
    hε₀ hC hρ (σ := 0) (by omega) hsN hE hρ0 hcoef hiK c hji hU
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'
  have hYY : frameConjInv u Y' = Y := by
    funext l
    refine Subtype.ext ?_
    rw [coe_frameConjInv_apply, hY', coe_frameConjInv_apply, inv_inv]
    simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
      Unitary.star_mul_self_of_mem (u l.site).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u l.site).2, mul_one]
  have hn : ∀ l, ‖Y' l‖ = ‖Y l‖ := fun l ↦ by
    change ‖(Y' l : A)‖ = ‖(Y l : A)‖
    rw [hY', coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  have hcov := H N K hN hkK Ω U hε₀ hC hεr u isContourChoice_contourFamily hiK c hji (s := s)
    (by omega) hU Y'
  rw [hYY] at hcov
  have hnorm : ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ =
      ‖(towerBlockSumAverageNormalized contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y' c :
          A)‖ := by
    rw [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverageNormalized_eq_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, selfAdjoint.val_smul, norm_smul, norm_smul, hcov,
      norm_unitaryConj_apply]
  have h := hu c (by rw [torusDist_self, Nat.cast_zero]) Y'
  have hf : (fun l ↦ ‖Y' l‖) = fun l ↦ ‖Y l‖ := funext hn
  have hf' : (fun μ x ↦ ‖Y' ⟨x, μ⟩‖) = fun μ x ↦ ‖Y ⟨x, μ⟩‖ :=
    funext fun μ ↦ funext fun x ↦ hn _
  rw [hf, hf'] at h
  rw [hnorm]
  exact h

/-- **Bałaban's bounds (146) and (147) at a row of a layer, every `L ≥ 2`, with a coefficient
`ρ`**: as `exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer`, with `2 ≤ L`,
the constant `1 + ρ E L^{K-i} / ℓ(z₀)` and the hypothesis `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L`
in the place of `3 ≤ L`, `1 + 3 E L^{K-i} / ℓ(z₀)` and `d E ≤ 1`. -/
theorem exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    (∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) ∧
    ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (y : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * (K - i)) *
          ‖(towerBlockSumAverageNormalized contourFamily U i (Pi.single b y) c : A)‖ ≤
        (1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          ‖y‖ := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff (ι := ι)
    (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hiK c hji hU ↦
    ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hR0 : 0 ≤ ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) :=
    mul_nonneg (mul_nonneg hρ0 hE0)
      (div_nonneg (pow_nonneg hL0.le _) (pow_nonneg hL0.le _))
  have hpair : ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := fun Y ↦ by
    have h := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hρ0 hcoef hiK c hji hU Y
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
          ((1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c)) :=
        mul_le_mul_of_nonneg_left (hpair _) hpos.le
    _ = (1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          blockPairSum (towerIndex L N K i)
            (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c := by
        field_simp
    _ ≤ (1 + ρ * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          ‖y‖ := mul_le_mul_of_nonneg_left hS (by linarith only [hR0])

end Multiscale

end Column

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms norm_towerBlockSumAverageNormalized_le_of_layer_column_of_coeff

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff

/-- info:
'LatticeGauge.Multiscale.exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff

end LatticeGauge
