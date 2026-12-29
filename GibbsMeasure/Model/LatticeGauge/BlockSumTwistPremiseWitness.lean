/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistRowPremises
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistBound
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryPerturbation

/-!
# Witnesses for CMP 99b (3.79) and (3.81): premises at depth two, every scale, a curved background

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of the print's `Q_j(U)`),
on HERMITIAN fields, at the colour algebra of the complex `2 × 2` matrices (the `L²` operator
norm), `d = 2`, `L = 2`.

* `exists_twistField_sub_le_of_layers_premises`: a WITNESS that the hypotheses and the remaining
  local premises of the (3.81) reduction
  `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers` (CMP 99b extract
  B.md:339) hold together at depth `K = 2` with a non-zero twist and a positive `ε₀`, and so does
  its conclusion;
* `forall_exists_stepBlockSumAverage_twistField_one_ne`: (3.79) has a non-zero left side at every
  scale `r > 0` of the twist (at the trivial background);
* `norm_coe_mul_sub_one_le`, `norm_plaquetteHolonomy_sub_one_le_four_mul`: unitaries near `1`;
  `plaquetteHolonomy_single_link_eq`: a field that is `w` on one link has a plaquette `w`;
* `exists_stepBlockSumAverage_gaugeTransform_curved_sub_ne_zero`: (3.79) at a background with a
  plaquette different from `1`, with a non-zero left side.
-/

@[expose] public section

open Finset Complex Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Said first: a WITNESS for the reduction
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers` (CMP 99b (3.81), extract
B.md:339), applied there at the colour algebra of the complex `2 × 2` matrices (the `L²` operator
norm), `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`, depth `K = 2`, spacing `η = 1/4` (so
`L^K η = 1`), the level `i = 0`, the background `Z₀ = 0`, ONE layer (every domain the whole
torus, the layer index `n` at the level `n` and `2` at the finest level). It does NOT show: a
non-zero left side; a background with curvature (every plaquette of every averaged background and
of `exp (i Y')` is `1` here, `Y'` being constant); several layers; a non-central twist (`Y'` is a
real multiple of the identity); sharpness.

**The premises of the local (3.81) reduction hold together at depth two**: with the constants `r`,
`C`, `C_B` of the reduction there are `s` with `0 < s ≤ r`, `ε₀ > 0`, `E` and the non-zero
constant Hermitian field `Y' = (s / 4) 1` such that, at `Z₀ = 0` and every coarse link `c`, the
twist lies in the curl-aware ball (the bounds of `Z₀ = 0` are trivial and are not repeated), the
smallness conditions of the row bound hold, the layer hypotheses and plaquette bounds at the corner
of `c` and on its cone hold, and so does the conclusion of the reduction for every `Y`. -/
theorem exists_twistField_sub_le_of_layers_premises :
    ∃ (r C CB s ε₀ E : ℝ) (Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2),
      0 < r ∧ 0 ≤ C ∧ 0 ≤ CB ∧ 0 < s ∧ s ≤ r ∧ Y' ≠ 0 ∧ 0 < ε₀ ∧
      (∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s) ∧
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * s) ∧
      432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 ∧
      2 * stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 * ε₀ ≤ E ∧
      8 * Fintype.card (Fin 2) * E ≤ ((2 : ℕ) : ℝ) ^ 4 ∧
      ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      (∀ n ∈ Finset.Ico 0 2, n ≤ n ∧
        n - Multiscale.layer n (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
          (towerCorner 2 15 n 0 c.site) ≤ 0 ∧
        ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 n)) (Fin 2),
          torusDist p.site (towerCorner 2 15 n 0 c.site) ≤
            (((Fintype.card (Fin 2) + 1 : ℕ) : ℝ) + (5 * Fintype.card (Fin 2) + 5) *
              ((2 : ℕ) : ℝ) + 2) * Multiscale.layerScale 2 n
                (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
                (towerCorner 2 15 n 0 c.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)
                2 15 2) l)) n) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                  Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            ε₀ / Multiscale.layerScale 2 n
              (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
              (towerCorner 2 15 n 0 c.site) ^ 2) ∧
      (∀ n ∈ Finset.Ico 0 2, ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 (n + 1))) (Fin 2),
        2 - Multiscale.layer 2 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
          (towerCorner 2 15 2 (n + 1) l.site) ≤ n + 1 ∧
        ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 2)) (Fin 2),
          torusDist p.site (towerCorner 2 15 2 (n + 1) l.site) ≤
            (((Fintype.card (Fin 2) + 1 : ℕ) : ℝ) + (5 * Fintype.card (Fin 2) + 5) *
              ((2 : ℕ) : ℝ) + 2) * Multiscale.layerScale 2 2
                (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
                (towerCorner 2 15 2 (n + 1) l.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') p :
                unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            ε₀ / Multiscale.layerScale 2 2
              (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
              (towerCorner 2 15 2 (n + 1) l.site) ^ 2) ∧
      ∀ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2,
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') 0 Y c : Matrix (Fin 2) (Fin 2) ℂ) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
                (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) 0 Y c‖ ≤
          (2 * Fintype.card (Fin 2)) ^ 2 * (1 + E) ^ 2 * C *
            (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) * ((2 : ℕ) : ℝ)⁻¹) *
            (CB * s * (1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 0))) *
            ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 0)))⁻¹ *
              blockPairSum (towerIndex 2 15 2 0) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, hr, C, hC, CB, hCB, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2 le_rfl
  set M := stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hM
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρdef
  set κ : ℝ := 432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2
    with hκ
  have hM0 : 0 ≤ M := stepMajorantConst_nonneg (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hρ0 : 0 < ρ := stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set ε₀ : ℝ := min (ρ / 4) (min (1 / (3 * κ + 3)) (1 / (2 * M + 1))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (lt_min (one_div_pos.2 (by linarith))
    (one_div_pos.2 (by linarith)))
  have hε₀ρ : ε₀ ≤ ρ / 4 := min_le_left _ _
  have hε₀κ : ε₀ ≤ 1 / (3 * κ + 3) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀M : ε₀ ≤ 1 / (2 * M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hκε : κ * ε₀ ≤ 1 / 3 := by
    have h1 : κ * ε₀ ≤ κ * (1 / (3 * κ + 3)) := mul_le_mul_of_nonneg_left hε₀κ hκ0
    have h2 : κ * (1 / (3 * κ + 3)) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans h2
  have hME : 2 * M * ε₀ ≤ 1 := by
    have h1 : 2 * M * ε₀ ≤ 2 * M * (1 / (2 * M + 1)) :=
      mul_le_mul_of_nonneg_left hε₀M (by linarith)
    have h2 : 2 * M * (1 / (2 * M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    exact h1.trans h2
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  set s : ℝ := min r 1 with hs
  have hs0 : 0 < s := lt_min hr one_pos
  have hsr : s ≤ r := min_le_left _ _
  set t : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := (s / 4) • (1 : selfAdjoint _) with ht
  have htn : ‖(t : Matrix (Fin 2) (Fin 2) ℂ)‖ = s / 4 := by
    rw [ht, selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, CStarRing.norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have ht0 : t ≠ 0 := by
    intro h
    have := htn
    rw [h, ZeroMemClass.coe_zero, norm_zero] at this
    linarith
  set Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2 := fun _ ↦ t with hY'
  have hY'0 : Y' ≠ 0 := fun h ↦ ht0 (congrFun h ⟨0, 0⟩)
  have hYl : ∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s := fun _ ↦ by
    change ‖(t : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s
    rw [htn]
    linarith
  have hYc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
      (1 / 4) ^ 2 * s := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p = 0 := by
      simp [curlC_eq_sub, hY']
    rw [e, norm_zero]
    exact mul_nonneg (by norm_num) hs0.le
  have hZ0 : (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)
      2 15 2) l)) = 1 := by
    funext l
    rw [Pi.zero_apply, selfAdjoint.expUnitary_zero, Pi.one_apply]
  have hlay : ∀ (m k : ℕ) [NeZero m] (x : Fin 2 → ZMod m),
      Multiscale.layer k (fun _ ↦ (univ : Finset (Fin 2 → ZMod m))) x = k := by
    intro m k _ x
    exact Nat.findGreatest_eq (mem_univ x)
  have hconst : ∀ (m : ℕ) (v : unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (q : LatticePlaquette (Fin 2 → ZMod m) (Fin 2)),
      plaquetteHolonomy (Pi.single · 1)
        (fun _ : LatticeLink (Fin 2 → ZMod m) (Fin 2) ↦ v) q = 1 := by
    intro m v q
    simp [plaquetteHolonomy, squareHolonomy]
  have hTw : twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y' = fun _ ↦ selfAdjoint.expUnitary t := by
    funext l
    simp only [twistField, hY', Pi.zero_apply, selfAdjoint.expUnitary_zero, mul_one]
  have hb : ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      ∀ n ∈ Finset.Ico 0 2, n ≤ n ∧
        n - Multiscale.layer n (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
          (towerCorner 2 15 n 0 c.site) ≤ 0 ∧
        ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 n)) (Fin 2),
          torusDist p.site (towerCorner 2 15 n 0 c.site) ≤
            (((Fintype.card (Fin 2) + 1 : ℕ) : ℝ) + (5 * Fintype.card (Fin 2) + 5) *
              ((2 : ℕ) : ℝ) + 2) * Multiscale.layerScale 2 n
                (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
                (towerCorner 2 15 n 0 c.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)
                2 15 2) l)) n) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                  Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            ε₀ / Multiscale.layerScale 2 n
              (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
              (towerCorner 2 15 n 0 c.site) ^ 2 := by
    intro c n _
    refine ⟨le_rfl, ?_, fun p _ ↦ ?_⟩
    · rw [show Multiscale.layer n (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
          (towerCorner 2 15 n 0 c.site) = n from Nat.findGreatest_eq (mem_univ _)]
      omega
    · rw [hZ0, levelFieldN_one]
      have e : plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 n)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) p = 1 := by
        simp [plaquetteHolonomy, squareHolonomy]
      rw [e]
      simp only [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₀0.le (by positivity)
  have hc : ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      ∀ n ∈ Finset.Ico 0 2, ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 (n + 1))) (Fin 2),
        2 - Multiscale.layer 2 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
          (towerCorner 2 15 2 (n + 1) l.site) ≤ n + 1 ∧
        ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 2)) (Fin 2),
          torusDist p.site (towerCorner 2 15 2 (n + 1) l.site) ≤
            (((Fintype.card (Fin 2) + 1 : ℕ) : ℝ) + (5 * Fintype.card (Fin 2) + 5) *
              ((2 : ℕ) : ℝ) + 2) * Multiscale.layerScale 2 2
                (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
                (towerCorner 2 15 2 (n + 1) l.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') p :
                unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
            ε₀ / Multiscale.layerScale 2 2
              (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2))))
              (towerCorner 2 15 2 (n + 1) l.site) ^ 2 := by
    intro c n _ l
    refine ⟨?_, fun p _ ↦ ?_⟩
    · rw [hlay]
      omega
    · rw [hTw, hconst]
      simp only [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₀0.le (sq_nonneg _)
  have hρ' : 2 * ε₀ < ρ := by linarith
  have hE : 2 * M * ε₀ ≤ 2 * M * ε₀ := le_rfl
  have hdE : 8 * (Fintype.card (Fin 2) : ℝ) * (2 * M * ε₀) ≤ ((2 : ℕ) : ℝ) ^ 4 := by
    rw [hcard]
    norm_num
    linarith [hME]
  have hσ : ((2 : ℕ) : ℝ) ^ 2 * (1 / 4) ≤ 1 := by norm_num
  have hZl : ∀ l, ‖(((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l :
      selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * r := fun l ↦ by
    rw [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]
    exact mul_nonneg (by norm_num) hr.le
  have hZc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * r := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
        (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p =
          0 := by
      simp [curlC_eq_sub]
    rw [e, norm_zero]
    exact mul_nonneg (by norm_num) hr.le
  refine ⟨r, C, CB, s, ε₀, 2 * M * ε₀, Y', hr, hC, hCB, hs0, hsr, hY'0, hε₀0, hYl, hYc, hκε,
    hρ', hE, hdE, fun c ↦ ⟨hb c, hc c, fun Y ↦ ?_⟩⟩
  exact H 15 (by norm_num [coarsePlaquetteRadius]) (by norm_num) 2 (1 / 4) (by norm_num) hσ 0 Y'
    s hs0 hsr hZl hZc hYl hYc (Nat.zero_le 2) hε₀0.le hκε hρ' hE hdE c (fun n ↦ n)
    (fun n _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n)))) 2
    (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 2)))) (hb c) le_rfl
    (fun n hn _ _ _ l _ _ ↦ hc c n hn l) Y

/-- Said first: a WITNESS about the carrier's one-step block-sum averages
`Q^B(V) = stepBlockSumAverage contourFamily V` over the block average (0.4) of CMP 109 (a READING of
the print's `Q(V)` of CMP 99b, extract B.md:317–327, PDF p. 406), on HERMITIAN fields, at the colour
algebra of the complex `2 × 2` matrices (the `L²` operator norm), on `(ℤ/26)²` with `L = 2`, at the
trivial background. It does NOT show: a background with curvature (`exp (i B)` is a gauge
transformation of the trivial field); a depth above one; a layered background; the size of the
difference.

**The left side of (3.79) is not zero at every scale of the twist**: for every `r > 0` there are a
coarse link `c`, a Hermitian field `B ≠ 0` with `‖B l‖ ≤ r` on every link and a Hermitian `X` with
`Q^B(exp (i B)) X (c) ≠ Q^B(1) X (c)` for the constant field `X`. -/
theorem forall_exists_stepBlockSumAverage_twistField_one_ne {r : ℝ} (hr : 0 < r) :
    ∃ (c : LatticeLink (Fin 2 → ZMod 13) (Fin 2))
      (B : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      B ≠ 0 ∧ (∀ l, ‖B l‖ ≤ r) ∧
      (stepBlockSumAverage contourFamily
          (twistField (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) B) (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) ≠
        stepBlockSumAverage contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ ↦ X) c := by
  obtain ⟨ra, Ca, hra, hCa, harg⟩ := exists_norm_argSelfAdjoint_sub_le (Matrix (Fin 2) (Fin 2) ℂ)
  have hCa1 : (0 : ℝ) < 2 * (Ca + 1) := by linarith
  obtain ⟨δ, hδ0, hδra, hδ1, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ra ∧ δ ≤ 1 / 2 ∧
      δ * (2 * (Ca + 1)) ≤ r :=
    ⟨min (ra / 2) (min (1 / 2) (r / (2 * (Ca + 1)))),
      lt_min (half_pos hra) (lt_min (by norm_num) (div_pos hr hCa1)),
      by linarith [min_le_left (ra / 2) (min (1 / 2) (r / (2 * (Ca + 1))))],
      (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ hCa1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨g, h, hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne hδ0
  have hgh' : g⁻¹ * h ≠ h * g⁻¹ := fun hc ↦
    hgh (by simpa [mul_assoc] using (congrArg (fun x ↦ g * x * g) hc).symm)
  obtain ⟨X, hX⟩ := exists_selfAdjoint_conj_ne_of_mul_ne hgh'
  obtain ⟨c⟩ : Nonempty (LatticeLink (Fin 2 → ZMod 13) (Fin 2)) := ⟨⟨0, 0⟩⟩
  obtain ⟨u, hu1, hug, hun⟩ : ∃ u : (Fin 2 → ZMod (2 * 13)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      u (torusBlockCenter 2 13 c.site) = 1 ∧ (∀ x, x ≠ torusBlockCenter 2 13 c.site → u x = g) ∧
      ∀ x, ‖((u x : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ :=
    ⟨fun x ↦ if x = torusBlockCenter 2 13 c.site then 1 else g, by simp,
      fun x hx ↦ by simp [hx], fun x ↦ by
        dsimp only
        split_ifs <;> simp [hg, hδ0.le]⟩
  have hV : ∀ l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * δ :=
    fun l ↦ by
      have e : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l =
          u l.site * (u (l.target (Pi.single · 1)))⁻¹ := by
        change u l.site * (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) l * (u (l.target (Pi.single · 1)))⁻¹ = _
        rw [Pi.one_apply, mul_one]
      rw [e]
      linarith [norm_coe_mul_inv_sub_one_le (u l.site) (u (l.target (Pi.single · 1))),
        hun l.site, hun (l.target (Pi.single · 1))]
  -- the twist `B = arg (u · 1)`
  have hB : ∀ l, ‖Unitary.argSelfAdjoint
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)‖ ≤ r :=
    fun l ↦ by
      have h := harg (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)
        1 ((hV l).trans hδra) (by simp [hra.le])
      simp only [Unitary.argSelfAdjoint_one, ZeroMemClass.coe_zero, sub_zero,
        OneMemClass.coe_one] at h
      calc ‖Unitary.argSelfAdjoint
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)‖
          ≤ Ca * ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := h
        _ ≤ Ca * (2 * δ) := mul_le_mul_of_nonneg_left (hV l) hCa
        _ ≤ r := by nlinarith
  have hTV : twistField (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (fun l ↦ Unitary.argSelfAdjoint
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 := by
    funext l
    simp only [twistField, Pi.one_apply, mul_one]
    exact expUnitary_argSelfAdjoint (by linarith [hV l])
  -- the left side is not zero
  have hcore := coe_stepBlockSumAverage_gaugeTransform_one_ne (by norm_num) (by decide) c u g
    hu1 hug X hX
  refine ⟨c, fun l ↦ Unitary.argSelfAdjoint
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l), X,
    fun hB0 ↦ ?_, hB, ?_⟩
  · have h1V : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) =
        1 := by
      rw [← hTV, hB0, twistField_zero]
    exact hcore (by rw [h1V])
  · rw [hTV]
    exact hcore

section Curved

variable {A : Type*} [CStarAlgebra A]

/-- Said first: a fact of the unitaries of a C⋆-algebra; no printed counterpart.

**A product of unitaries near `1`**: `‖x y - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖`. -/
theorem norm_coe_mul_sub_one_le (x y : unitary A) :
    ‖((x * y : unitary A) : A) - 1‖ ≤ ‖(x : A) - 1‖ + ‖(y : A) - 1‖ := by
  have e : ((x * y : unitary A) : A) - 1 = ((x : A) - 1) * (y : A) + ((y : A) - 1) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [CStarRing.norm_mul_coe_unitary]

/-- Said first: a fact of lattice gauge fields with values in the unitaries of a C⋆-algebra; no
printed counterpart.

**A plaquette of links near `1`**: if every link is within `ε` of `1`, every plaquette is within
`4 ε` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_four_mul {ι X : Type*} [LinearOrder ι] [Add X]
    (e : ι → X) (U : LatticeLink X ι → unitary A) {ε : ℝ}
    (hU : ∀ l, ‖((U l : unitary A) : A) - 1‖ ≤ ε) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ 4 * ε := by
  simp only [plaquetteHolonomy, squareHolonomy]
  have h1 := norm_coe_mul_sub_one_le (U ⟨p.site, p.dir1⟩ * U ⟨p.site + e p.dir1, p.dir2⟩ *
    (U ⟨p.site + e p.dir2, p.dir1⟩)⁻¹) (U ⟨p.site, p.dir2⟩)⁻¹
  have h2 := norm_coe_mul_sub_one_le (U ⟨p.site, p.dir1⟩ * U ⟨p.site + e p.dir1, p.dir2⟩)
    (U ⟨p.site + e p.dir2, p.dir1⟩)⁻¹
  have h3 := norm_coe_mul_sub_one_le (U ⟨p.site, p.dir1⟩) (U ⟨p.site + e p.dir1, p.dir2⟩)
  rw [CStarRing.norm_coe_unitary_inv_sub_one] at h1 h2
  linarith [hU ⟨p.site, p.dir1⟩, hU ⟨p.site + e p.dir1, p.dir2⟩, hU ⟨p.site + e p.dir2, p.dir1⟩,
    hU ⟨p.site, p.dir2⟩]

end Curved

/-- Said first: a fact of lattice gauge fields on `(ℤ/m)²`; no printed counterpart.

**A field equal to `w` on one link and to `1` elsewhere has a plaquette equal to `w`**: if
`1 ≠ 0` in `ℤ/m`, the plaquette at `0` spanned by the directions `0 < 1` of the field equal to `w`
on the link at `0` in the direction `0` and to `1` on every other link is `w`. -/
theorem plaquetteHolonomy_single_link_eq {G : Type*} [Group G] {m : ℕ}
    (h1 : (1 : ZMod m) ≠ 0) (w : G) :
    plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod m) (Fin 2) ↦ if l = ⟨0, 0⟩ then w else 1)
      ⟨0, 0, 1, by decide⟩ = w := by
  have e3 : (⟨0, 1⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) ≠ ⟨0, 0⟩ := fun h ↦
    Fin.zero_ne_one (congrArg LatticeLink.dir h).symm
  simp [plaquetteHolonomy, squareHolonomy, e3, h1]

/-- Said first: a WITNESS for `exists_norm_stepBlockSumAverage_sub_le_sum` (CMP 99b (3.79) at two
backgrounds, extract B.md:321–327, PDF p. 406), applied there at the colour algebra of the complex
`2 × 2` matrices (the `L²` operator norm), on `(ℤ/26)²` with `L = 2`, at the background `V` equal
to a unitary `w ≠ 1` near `1` on ONE link and to `1` on every other link, and at its gauge
transform `u · V`. It does NOT show: a depth above one; a layered background; that the left side
reads the curvature (the proof compares the left side with the one at the trivial background
through (3.79) itself, so the curvature enters only as a small perturbation); a second
background that is not a gauge transform of the first; sharpness.

**(3.79) at a curved background with a non-zero left side**: with the constants `r`, `C` of
`exists_norm_stepBlockSumAverage_sub_le_sum` there are a coarse link `c`, a field `V` with a
plaquette different from `1`, a gauge transformation `u` and a constant Hermitian field `X` such
that the hypotheses of (3.79) at the backgrounds `V` and `u · V` hold with a `β ≤ r`, its
conclusion holds, and its left side is NOT zero. -/
theorem exists_stepBlockSumAverage_gaugeTransform_curved_sub_ne_zero :
    ∃ (r C β : ℝ) (c : LatticeLink (Fin 2 → ZMod 13) (Fin 2))
      (V : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (u : (Fin 2 → ZMod (2 * 13)) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (p : LatticePlaquette (Fin 2 → ZMod (2 * 13)) (Fin 2)),
      0 < r ∧ 0 ≤ C ∧ 0 ≤ β ∧ β ≤ r ∧
      plaquetteHolonomy (Pi.single · 1) V p ≠ 1 ∧
      (∀ t ∈ loopIndex 2, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter 2 13 c.site)
        (blockLoopWord 2 c.dir t.2.1 t.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r) ∧
      (∀ l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2),
        torusBlockIndex 2 13 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex 2 13 (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V l :
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - V l‖ ≤ β) ∧
      0 < ‖(stepBlockSumAverage contourFamily
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
            (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
          stepBlockSumAverage contourFamily V (fun _ ↦ X) c‖ ∧
      ‖(stepBlockSumAverage contourFamily
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
            (fun _ ↦ X) c : Matrix (Fin 2) (Fin 2) ℂ) -
          stepBlockSumAverage contourFamily V (fun _ ↦ X) c‖ ≤
        C * β * ∑ _l ∈ univ.filter (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦
          torusBlockIndex 2 13 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          torusBlockIndex 2 13 (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖X‖ := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_stepBlockSumAverage_sub_le_sum
    (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hρ0 : 0 < stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 :=
    stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρ
  -- the gauge transformation `u` (`1` at the centre of the block of `c`, `g` elsewhere) and `X`
  obtain ⟨δ, hδ0, hδr, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ r ∧ 8 * δ < ρ :=
    ⟨min (r / 2) (ρ / 16), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (r / 2) (ρ / 16)], by linarith [min_le_right (r / 2) (ρ / 16)]⟩
  obtain ⟨g, h, hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne hδ0
  have hgh' : g⁻¹ * h ≠ h * g⁻¹ := fun hc ↦
    hgh (by simpa [mul_assoc] using (congrArg (fun x ↦ g * x * g) hc).symm)
  obtain ⟨X, hX⟩ := exists_selfAdjoint_conj_ne_of_mul_ne hgh'
  obtain ⟨c⟩ : Nonempty (LatticeLink (Fin 2 → ZMod 13) (Fin 2)) := ⟨⟨0, 0⟩⟩
  obtain ⟨u, hu1, hug, hun⟩ : ∃ u : (Fin 2 → ZMod (2 * 13)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      u (torusBlockCenter 2 13 c.site) = 1 ∧ (∀ x, x ≠ torusBlockCenter 2 13 c.site → u x = g) ∧
      ∀ x, ‖((u x : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ :=
    ⟨fun x ↦ if x = torusBlockCenter 2 13 c.site then 1 else g, by simp,
      fun x hx ↦ by simp [hx], fun x ↦ by
        dsimp only
        split_ifs <;> simp [hg, hδ0.le]⟩
  -- the left side at the trivial background is not zero
  have hcore := coe_stepBlockSumAverage_gaugeTransform_one_ne (by norm_num) (by decide) c u g
    hu1 hug X hX
  have hp1 : ∀ p : LatticePlaquette (Fin 2 → ZMod (2 * 13)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
          p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 0 := by
    intro p
    simp [plaquetteHolonomy, squareHolonomy]
  have hd1 : DifferentiableAt ℝ (stepCoord 2 13
      (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))) 0 :=
    differentiableAt_stepCoord _ le_rfl hρ0 hp1
  have hdu1 : DifferentiableAt ℝ (stepCoord 2 13
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)))) 0 :=
    differentiableAt_stepCoord _ le_rfl hρ0 fun p ↦ by
      rw [plaquetteHolonomy_gaugeTransform]
      have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹
        (plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) p)
      rw [inv_inv] at e
      rw [e]
      exact hp1 p
  have hcov1 := coe_stepBlockSumAverage_gaugeTransform contourFamily u
    (V := (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)))
    rfl hd1 hdu1 (fun _ ↦ X) c
  rw [hu1, unitaryConj_apply] at hcov1
  simp only [OneMemClass.coe_one, one_mul, star_one, mul_one] at hcov1
  set W : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    frameConjInv u (fun _ ↦ X) - fun _ ↦ X with hW
  have hQ1 : (stepBlockSumAverage contourFamily
      (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) W c :
        Matrix (Fin 2) (Fin 2) ℂ) =
      (stepBlockSumAverage contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) (fun _ ↦ X) c :
          Matrix (Fin 2) (Fin 2) ℂ) -
        stepBlockSumAverage contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
          (fun _ ↦ X) c := by
    rw [hW, map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub, hcov1]
  set ν : ℝ := ‖(stepBlockSumAverage contourFamily
      (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) W c :
        Matrix (Fin 2) (Fin 2) ℂ)‖ with hν
  have hν0 : 0 < ν := by
    rw [hν, hQ1]
    exact norm_pos_iff.2 (sub_ne_zero.2 hcore)
  set S : ℝ := ∑ l ∈ univ.filter (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦
      torusBlockIndex 2 13 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      torusBlockIndex 2 13 (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖W l‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ norm_nonneg _
  -- the curved background: `w` near `1` on one link, `1` elsewhere
  have hCS : 0 ≤ C * S := mul_nonneg hC hS0
  set ε : ℝ := min (min (r / 12) (ρ / 8)) (ν / (C * S + 1) / 2) with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min (by linarith) (by linarith)) (div_pos (div_pos hν0 (by linarith)) two_pos)
  have hεr : 12 * ε ≤ r := by
    have : ε ≤ r / 12 := by
      rw [hεdef]
      exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hερ : 4 * ε < ρ := by
    have : ε ≤ ρ / 8 := by
      rw [hεdef]
      exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hεν : C * ε * S < ν := by
    have h1 : ε ≤ ν / (C * S + 1) / 2 := by
      rw [hεdef]
      exact min_le_right _ _
    have h3 : C * ε * S ≤ C * S * (ν / (C * S + 1) / 2) := by
      have := mul_le_mul_of_nonneg_left h1 hCS
      linarith [this, show C * ε * S = C * S * ε by ring]
    have h5 : C * S / (C * S + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h4 : C * S * (ν / (C * S + 1) / 2) = ν * (C * S / (C * S + 1)) / 2 := by ring
    nlinarith
  obtain ⟨w, h', hw, -, hwh⟩ := exists_unitary_fin_two_mul_ne hε0
  have hw1 : w ≠ 1 := fun h1 ↦ hwh (by rw [h1, one_mul, mul_one])
  obtain ⟨V, hV⟩ : ∃ V : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ), V = fun l ↦ if l = ⟨0, 0⟩ then w else 1 := ⟨_, rfl⟩
  have hVl : ∀ l, ‖((V l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      ε := fun l ↦ by
    rw [hV]
    dsimp only
    split_ifs
    · exact hw
    · simp [hε0.le]
  -- a curved plaquette
  -- the hypotheses at the curved background
  have hloopV : ∀ t ∈ loopIndex 2, ‖((pathHolonomy (Pi.single · 1) V
      (torusBlockCenter 2 13 c.site) (blockLoopWord 2 c.dir t.2.1 t.2.2) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r := by
    intro t ht
    refine (norm_pathHolonomy_sub_one_le fun l _ ↦ hVl l).trans ?_
    have hlen : ((blockLoopWord 2 c.dir t.2.1 t.2.2).length : ℝ) ≤ 12 := by
      have := length_blockLoopWord_le_of_mem ht c.dir
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  have hmove : ∀ l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V l :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - V l‖ ≤ 2 * δ :=
    fun l ↦ by
      change ‖((u l.site * V l * (u (l.target (Pi.single · 1)))⁻¹ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - V l‖ ≤ 2 * δ
      have h1 := CStarRing.norm_coe_unitary_mul_mul_inv_sub_le (u l.site) (V l)
        (u (l.target (Pi.single · 1)))
      linarith [hun l.site, hun (l.target (Pi.single · 1))]
  have hdV : DifferentiableAt ℝ (stepCoord 2 13 V) 0 :=
    differentiableAt_stepCoord V (by linarith : (0 : ℝ) ≤ 4 * ε) hερ
      (norm_plaquetteHolonomy_sub_one_le_four_mul _ V hVl)
  have hduV : DifferentiableAt ℝ (stepCoord 2 13
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)) 0 :=
    differentiableAt_stepCoord _ (by linarith : (0 : ℝ) ≤ 4 * ε) hερ fun q ↦ by
      rw [plaquetteHolonomy_gaugeTransform]
      have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u q.site)⁻¹
        (plaquetteHolonomy (Pi.single · 1) V q)
      rw [inv_inv] at e
      rw [e]
      exact norm_plaquetteHolonomy_sub_one_le_four_mul _ V hVl q
  -- the left side is `Q^B(V) W (c)`, within `C ε S` of `Q^B(1) W (c)`
  have hcovV := coe_stepBlockSumAverage_gaugeTransform contourFamily u (V := V) rfl hdV hduV
    (fun _ ↦ X) c
  rw [hu1, unitaryConj_apply] at hcovV
  simp only [OneMemClass.coe_one, one_mul, star_one, mul_one] at hcovV
  have hLHS : (stepBlockSumAverage contourFamily
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) (fun _ ↦ X) c :
        Matrix (Fin 2) (Fin 2) ℂ) - stepBlockSumAverage contourFamily V (fun _ ↦ X) c =
      stepBlockSumAverage contourFamily V W c := by
    rw [hW, map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub, hcovV]
  have hcmp := H 13 (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) V c hε0.le (by linarith : ε ≤ r) (fun t _ ↦ by
      rw [pathHolonomy_one]
      simp [hr.le]) (fun l _ _ ↦ by
        have := hVl l
        simpa using this) W
  refine ⟨r, C, 2 * δ, c, V, u, X, ⟨0, 0, 1, by decide⟩, hr, hC, by linarith, hδr,
    fun h ↦ hw1 ((plaquetteHolonomy_single_link_eq (m := 2 * 13) (by decide) w).symm.trans
      (by rw [hV] at h; exact h)),
    hloopV,
    fun l _ _ ↦ hmove l, ?_, H 13 V _ c (by linarith) hδr hloopV (fun l _ _ ↦ hmove l)
      (fun _ ↦ X)⟩
  rw [hLHS]
  have htri := norm_sub_norm_le (stepBlockSumAverage contourFamily
      (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) W c :
    Matrix (Fin 2) (Fin 2) ℂ) (stepBlockSumAverage contourFamily V W c)
  rw [norm_sub_rev] at htri
  have hcmp' : ‖(stepBlockSumAverage contourFamily V W c : Matrix (Fin 2) (Fin 2) ℂ) -
      stepBlockSumAverage contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
        W c‖ ≤ C * ε * S := hcmp
  linarith

end LatticeGauge
