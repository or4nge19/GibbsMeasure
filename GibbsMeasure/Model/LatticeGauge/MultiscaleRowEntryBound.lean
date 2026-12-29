/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnDomination
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge

/-!
# Bałaban's bounds (143), (146), (147) at a row of a layer

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on
HERMITIAN fields (no complex form is stated), at the field `U` itself: the gauge of the column of
`Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_column` is removed by the covariance
(CMP 99 (3.32)) at the row, `exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_layer`, whose
`r` (the radius of analyticity of the coordinates, of the colour algebra) is bound after `L` and
before `N`, `K`. WEAKER than (143), (146), (147) (extract D.md:287, :311, :317): the coefficient
`3 E L^{K-i} / ℓ(z₀)` is LINEAR in the scale; `3 ≤ L`; the constants depend on the colour algebra
and on `s`; the hypothesis is the fine plaquette bound on ONE ball around the corner `z₀` of the
row, in the place of (52) and of CMP 99 (3.35) (by hand, not compiled); the volume hypotheses stay.
STRONGER: the bounds hold at every level `i` of the layer of `z₀` (`K - j(z₀) ≤ i`), not only at
the coarsest level (`norm_towerBlockSumAverageNormalized_single_le` is at level `0` under the global
bound (52)).

* `Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_layer`: (143) at a row of a layer;
* `Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer`: (146) and
  the entry bound (147), `L^{d (K-i)} |Q_{K-i}(U) (δ_b y)(c)| ≤ (1 + 3 E L^{K-i} / ℓ(z₀)) |y|`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Row

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on Hermitian fields, at the field
`U` itself; WEAKER than (143) (extract D.md:287): the coefficient `3 E L^{K-i} / ℓ(z₀)` is linear in
the scale (the print's `2 C₁' α₀ (L^j η)²` is quadratic), `3 ≤ L` is not the print's, `E` bounds
`C_B (2 + C_s) ε₀ L^{d-1}` (`C_B = stepBlockSumConst` of the colour algebra,
`C_s = 2 d (s + 1) + 8 π (d + 1)²`), the hypothesis is the fine plaquette bound on ONE ball around
the corner `z₀` of the row in the place of (52) and of CMP 99 (3.35) (by hand, not compiled), the
volume hypotheses stay. AS STATED: `r` is bound after `L` and before `N`, `K`, the geometry, the
field, `ε₀`, `s`, `E` and the row; the coefficient is the closed formula.

**Bałaban's bound (143) at a row of a layer**: there is `r > 0` such that for `L ≥ 3`, on every
tower with `2 ((2 d + 3) L + 1) ≤ L N`, for every geometry `Ω` of depth `k ≤ K`, every field `U`,
`0 ≤ ε₀` with `432 κ² ε₀ ≤ 1/3`, `2 ε₀ < stepCompareRadius` and `8 (d + 1)² ε₀ < r`, every `s` with
`2 d + 3 ≤ s` and `2 (s + 1) ≤ N`, every `E` with `C_B (2 + C_s) ε₀ L^d L⁻¹ ≤ E` and `d E ≤ 1`, and
every row `c` of level `i ≤ K` whose corner `z₀` has `K - j(z₀) ≤ i`: if the fine plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of `z₀` are within `ε₀ ℓ(z₀)⁻²` of `1`, then for every `Y`,
`|Q_{K-i}(U) Y (c)| ≤ Q_{K-i} |Y| (c) + 3 E (L^{K-i} / ℓ(z₀)) Q''_{K-i} |Y| (c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_of_layer (hL : 3 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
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
          3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_layer (ι := ι)
    (A := A) (L := L) (by omega)
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hiK c hji hU Y ↦ ?_⟩
  obtain ⟨u, hu⟩ := norm_towerBlockSumAverageNormalized_le_of_layer_column hL hN hkK Ω U hε₀ hC
    hρ (σ := 0) (by omega) hsN hE hdE hiK c hji hU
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

/-- Said first: as `exists_norm_towerBlockSumAverageNormalized_le_of_layer` (a READING over the
block average (0.4) of CMP 109, Hermitian fields, the field `U` itself, the coefficient linear in
the scale, `3 ≤ L`, constants of the colour algebra and of `s`, a ball in the place of (52) and of
CMP 99 (3.35), the volume hypotheses; `r` bound after `L`, before `N`, `K`). STRONGER than
`norm_towerBlockSumAverageNormalized_single_le` in the level: every level `i` of the layer of the
corner, not only level `0`. (147) is for Hermitian `y`; for a complex `y` the bound holds with the
constant doubled (by hand).

**Bałaban's bounds (146) and (147) at a row of a layer** (T. Bałaban, CMP 98 (1985), 17, extract
D.md:311, :317): under the hypotheses of `exists_norm_towerBlockSumAverageNormalized_le_of_layer`,
for every `Y`, `|Q_{K-i}(U) Y (c)| ≤ (1 + 3 E L^{K-i} / ℓ(z₀)) Q''_{K-i} |Y| (c)`, and for every
fine link `b` and `y`, in Bałaban's normalisation of functional derivatives by `L^{d (K - i)}`,
`L^{d (K-i)} |Q_{K-i}(U) (δ_b y)(c)| ≤ (1 + 3 E L^{K-i} / ℓ(z₀)) |y|`; at the coarsest level of the
layer (`K - i = j(z₀)`) the constant is `1 + 3 E`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer (hL : 3 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    (∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)) ∧
    ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (y : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * (K - i)) *
          ‖(towerBlockSumAverageNormalized contourFamily U i (Pi.single b y) c : A)‖ ≤
        (1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          ‖y‖ := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_le_of_layer (ι := ι) (A := A)
    hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hiK c hji hU ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hR0 : 0 ≤ 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) :=
    mul_nonneg (mul_nonneg (by norm_num) hE0)
      (div_nonneg (pow_nonneg hL0.le _) (pow_nonneg hL0.le _))
  have hpair : ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := fun Y ↦ by
    have h := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE hiK c hji hU Y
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
          ((1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i)
              (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c)) :=
        mul_le_mul_of_nonneg_left (hpair _) hpos.le
    _ = (1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          blockPairSum (towerIndex L N K i)
            (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c := by
        field_simp
    _ ≤ (1 + 3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site))) *
          ‖y‖ := mul_le_mul_of_nonneg_left hS (by linarith only [hR0])

end Multiscale

end Row

end LatticeGauge
