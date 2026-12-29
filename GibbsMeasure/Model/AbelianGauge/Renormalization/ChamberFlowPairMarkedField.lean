/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTerminalDensityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopClauses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCopies

/-!
# The fine field of the marks in the classes of the stop

QED3.tex 31a47c5 eq:interacting-marked-connections (l.17154–17159): the fine field of the marks
`a(t) = e⁻¹ ∑_c t_c â_c`, `ĉ_c = e⁻¹ â_c^{[k_*]}`, `𝒞(t) = a(t)^{[k_*]} = ∑_c t_c ĉ_c`; on the
polydisc `𝔻(t_x^+)` of eq:interacting-mark-radii (l.17920–17928) its rescaled levels lie in the
spaces `𝔛_j` (l.17929–17943). Here: the stop level of `a(t)` in `𝔛_{k_*}`, its levels in the
binder form of the stop statements, the stop image as the sum of the terminal probes, and the
stop statements with one nonzero factor and the terminal ratio at the marks.

In `AbelianGauge`:

* `mem_differenceDomain_sum_mul_periodizedSource_referenceCellForm`.
* `rpow_neg_half_smul_markedField_mem_differenceDomain`.
* `forall_lt_rpow_neg_half_smul_markedField_mem_differenceDomain`.
* `rpow_neg_half_smul_linkCongr_markedField_eq_sum`.
* `exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks`.
* `exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower`.
* `exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks`.
* `exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks`.

## References

* QED3.tex 31a47c5: l.14051–14055, l.14140–14152, l.17096–17101, l.17119, l.17133–17159,
  l.17253–17256, l.17920–17943, l.18095–18107, l.18132–18136.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER THAN THE PRINT, said first: the stop level only of "all the rescaled connections
`a(t)^{[j]}` belong to `𝔛_j`" (l.17929–17930), in the reading of the stop level as the field
`N^{-1/2} a(t)` at the scale `N` on the fine torus; the clause `e_* |𝒞(t)|_∞ < e_*^{3ε}`
(l.17931) is not stated; `e_* ≤ 1` and `ε ≥ 0` are hypotheses; otherwise as
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` (the first two norms of
`|a(t)|_ext`, one bound `B` of the first and second partials, `η ≤ 1` a hypothesis).

**The marked stop field lies in `𝔛_*` at both thresholds** (QED3.tex 31a47c5 l.17932–17936:
eq:interacting-external-probe-bound and `e_* ≤ e √h` give `|a(t)|_ext < e_*^{-1+3ε}`, which
bounds the stop sup and first-difference norms by the defining thresholds of `𝔛_*`), for
independent complex marks on the polydisc `|t_c| √h C_β < e_*^{3ε}` (`𝔻(t_x^+)`,
l.17920–17928) at an admitted placement (l.17133–17138): at
`𝒞(l) = ∑_{c ∈ F} t_c e⁻¹ N^{-1/2} â_c(l)` with `C_β = 2 √h (1 + h + 3h²) B`, both
`N ‖𝒞‖` and `N ‖N (𝒞(· + e_α) - 𝒞)‖` are at most `τ C_β / e < e_*^{-1+3ε} ≤ e_*^{-1+2ε}`,
`τ` the largest `|t_c|` on `F`. -/
theorem mem_differenceDomain_sum_mul_periodizedSource_referenceCellForm {n N L p : ℕ}
    (hnp : n = L * p) (hL : 0 < L) {η e B r h es ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (he : 0 < e) (hN : 0 < N) (hB : 0 < B) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (hes0 : 0 < es)
    (hes1 : es ≤ 1) (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (t : (Fin 3 → ℕ) → ℂ)
    (ht : ∀ c ∈ F, ‖t c‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε))
    (C : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℂ)
    (hC : ∀ l, C l = ∑ c ∈ F, t c * ((e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) :
    C ∈ differenceDomain (ι := Fin 3) N (es ^ (-1 + 2 * ε)) (es ^ (-1 + 3 * ε)) := by
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN)) hah
  have hCβ : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le
  obtain ⟨τ, hτ0, hτ, hτt⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ (∀ c ∈ F, ‖t c‖ ≤ τ) ∧
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) := by
    rcases F.eq_empty_or_nonempty with hF0 | hF0
    · refine ⟨0, le_rfl, fun c hc ↦ by simp [hF0] at hc, ?_⟩
      rw [zero_mul]
      exact Real.rpow_pos_of_pos hes0 _
    · obtain ⟨c₀, hc₀, hmax⟩ := F.exists_max_image (fun c ↦ ‖t c‖) hF0
      exact ⟨‖t c₀‖, norm_nonneg _, hmax, ht c₀ hc₀⟩
  obtain ⟨hd, hs⟩ := stopClauses_norm_sum_mul_periodizedSource_referenceCellForm hnp hη hη1 he
    hN hB hr hτ0 hβ hβz hB₁ hB₂ hah v hadm F hF t hτ C hC
  have hG := (stopClauses_mul_periodizedSource_referenceCellForm (n := n) (N := N) hη he hN hB
    hβ hβz hB₁ hB₂ (separations_of_admittedPlacement hnp hL hη1 hr
      (add_le_and_le_sub_of_admittedPlacement hr hadm)).1 hah p v 0
    (fun l ↦ e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
      (LatticeLink.equivCubicalCell l)) fun _ ↦ rfl).2.2.1
  have hlt : τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) < es ^ (-1 + 3 * ε) :=
    lt_rpow_neg_one_add_of_mul_le he hes0 hesh hτ0 hCβ le_rfl hτt
  have hle : es ^ (-1 + 3 * ε) ≤ es ^ (-1 + 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)
  refine ⟨_, hlt.trans_le hle, _, hlt, fun y μ ↦ hs ⟨y, μ⟩, fun y α μ ↦ ?_⟩
  rw [norm_mul, Complex.norm_natCast]
  calc (N : ℝ) * ((N : ℝ) * ‖C ⟨y + Pi.single α 1, μ⟩ - C ⟨y, μ⟩‖)
      ≤ (N : ℝ) * ((N : ℝ) * (τ * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd μ α y) (Nat.cast_nonneg N))
          (Nat.cast_nonneg N)
    _ = τ * ((N : ℝ) ^ 2 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)))) := by ring
    _ ≤ τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := mul_le_mul_of_nonneg_left hG hτ0

/-- WEAKER THAN THE PRINT, said first: as
`mem_differenceDomain_sum_mul_periodizedSource_referenceCellForm` (the stop level only,
`e_* ≤ 1` and `ε ≥ 0` hypotheses), with the mesh bound `η L^k ≤ h`, the charge bound
`e_* ≤ e √h` and the side `n = L p_c` of the fine torus as hypotheses (in the print
`a_* = η L^{k_*} ≤ h`, `e_* = e √a_*` and `n_* = R^*/η = L p_c` with
`ℓ_c = p_c η/2 = R^*/(2L)`, l.17096–17101, l.17119, l.17137, l.17146), and the marks on a finite
set `F` of cells of `{0, …, 2L-1}³` (l.17147).

**The stop space of the fine field of the marks** (QED3.tex 31a47c5 l.17927–17936 at
`j = k_*`): the fine field `a(t) = e⁻¹ ∑_{c ∈ F} t_c â_c` of eq:interacting-marked-connections
(l.17154–17159), written inline with no hypothesis on it, at independent complex marks on the
polydisc `|t_c| √h C_β < e_*^{3ε}` and an admitted placement, has its stop level
`(L^k)^{-1/2} a(t)` in `𝔛(L^k; e_*^{-1+2ε}, e_*^{-1+3ε})`: the hypothesis on the fine field of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_mem_stop`.
-/
theorem rpow_neg_half_smul_markedField_mem_differenceDomain {L k n pc : ℕ} (hL : 0 < L)
    (hn : n = L * pc) {η e B r h es ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e)
    (hB : 0 < B) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * (L : ℝ) ^ k ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ u ∈ F, ∀ μ, u μ < 2 * L) (hes0 : 0 < es)
    (hes1 : es ≤ 1) (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (t : (Fin 3 → ℕ) → ℂ)
    (ht : ∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε)) :
    ((((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ ∑ u ∈ F, t u *
          ((e⁻¹ * periodizedSource (fun _ ↦ n) η (referenceCellForm pc η v β u)
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) ∈
      differenceDomain (ι := Fin 3) (L ^ k) (es ^ (-1 + 2 * ε)) (es ^ (-1 + 3 * ε)) := by
  have hcoef : ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = (√((L ^ k : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.rpow_neg (pow_nonneg (Nat.cast_nonneg L) k)]
  refine mem_differenceDomain_sum_mul_periodizedSource_referenceCellForm hn hL hη hη1 he
    (pow_pos hL k) hB hr hβ hβz hB₁ hB₂ (by rw [Nat.cast_pow]; exact hah) v hadm F hF hes0
    hes1 hesh hε t ht _ fun l ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hcoef]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  push_cast
  ring

/-- WEAKER THAN THE PRINT, said first: the levels `1 ≤ i + 1 ≤ k_*` of "all the rescaled
connections `a(t)^{[j]}` belong to `𝔛_j`" (l.17929–17930), in the reading of the stop
statements (the level `i + 1` on the native torus of level `i`, at the scale `L L^i` and the
charge `L^{1/2} e_i`); the level `0` and the clause `e_* |𝒞(t)|_∞ < e_*^{3ε}` (l.17931) are not
stated; `ε ≤ 1/3` for the print's `ε < 1/3` (l.17941); the probe data as in
`rpow_neg_half_smul_markedField_mem_differenceDomain`, on the top torus of the flow, with
`e_* = exp(-v̂_{K-k_*})`.

**The levels of the fine field of the marks lie in their spaces** (QED3.tex 31a47c5
l.17927–17943): on the polydisc, every level `a(t)^{[i+1]}`, `i < k_*`, lies in `𝔛_{i+1}`, in
exactly the form of the hypothesis on the fine field of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` at the
inline field `a(t)` (`e_* ≤ 1` from `v_K ≥ 0`). APPLICATION of
`forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop` and
`rpow_neg_half_smul_markedField_mem_differenceDomain`. -/
theorem forall_lt_rpow_neg_half_smul_markedField_mem_differenceDomain {L : ℕ} [NeZero L]
    {m T K : ℕ} {vK ε : ℝ} (hvK : 0 ≤ vK) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) {j : ℕ}
    (hjK : j + 1 ≤ K) {pc : ℕ}
    (hpc : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc)
    {η e B rβ h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hB : 0 < B) (hrβ : 0 ≤ rβ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * (L : ℝ) ^ (j + 1) ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
      ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ u ∈ F, ∀ μ, u μ < 2 * L)
    (hesh : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h) (t : (Fin 3 → ℕ) → ℂ)
    (ht : ∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) :
    ∀ i, i < j + 1 → ∀ h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
        towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1),
      ((((L : ℝ) ^ (i + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          (fun l ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) ∈
        differenceDomain (ι := Fin 3) (L * L ^ i)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) := by
  have hes1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos, depthLogCharge]
    exact add_nonneg hvK (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      (Real.log_natCast_nonneg L))
  exact forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop hε hjK _
    (rpow_neg_half_smul_markedField_mem_differenceDomain (NeZero.pos L) hpc hη hη1 he hB hrβ hβ
      hβz hB₁ hB₂ hah v hadm F hF (Real.exp_pos _) hes1 hesh hε0 t ht)

/-- **The stop image of the fine field of the marks is the sum of the terminal probes**
(QED3.tex 31a47c5 eq:interacting-marked-connections l.17156–17158:
`𝒞(t) = a(t)^{[k_*]} = ∑_c t_c ĉ_c`, `ĉ_c = e⁻¹ â_c^{[k_*]}`), for every finite set `F` of cells
and all complex marks: the stop level `(L^k)^{-1/2} a(t)` of the fine field
`a(t) = e⁻¹ ∑_{c ∈ F} t_c â_c` on the tower torus `towerSize L N' k`, read on `(ℤ/L^k N')³` as
in the stop statements, is `∑_{c ∈ F} t_c ĉ_c` with `ĉ_c = e⁻¹ (L^k)^{-1/2} â_c`, `â_c` the
periodized source of the copy in the cell `c` on `(ℤ/L^k N')³`. -/
theorem rpow_neg_half_smul_linkCongr_markedField_eq_sum {L N' k pc : ℕ} {η e : ℝ}
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (v : ProbeSpace) (F : Finset (Fin 3 → ℕ))
    (t : (Fin 3 → ℕ) → ℂ) :
    (((((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        fun l : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) ↦
          (fun l' : LatticeLink (Fin 3 → ZMod (towerSize L N' k)) (Fin 3) ↦
            ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N' k) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
            (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L) (N := N') k).symm)
              (Equiv.refl (Fin 3)) l)) =
      fun l ↦ ∑ u ∈ F, t u * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * N') η (referenceCellForm pc η v β u)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
  have hS : ∀ {M M' : ℕ} (hM : M = M') (g : Fin 3 → Fin 3 → ProbeSpace → ℝ)
      (l : LatticeLink (Fin 3 → ZMod M) (Fin 3)),
      periodizedSource (fun _ ↦ M') η g (LatticeLink.equivCubicalCell
        (LatticeLink.congr (siteCast (ι := Fin 3) hM) (Equiv.refl (Fin 3)) l)) =
      periodizedSource (fun _ ↦ M) η g (LatticeLink.equivCubicalCell l) := by
    intro M M' hM g l
    subst hM
    exact congrArg (fun x ↦ periodizedSource (fun _ ↦ M) η g (LatticeLink.equivCubicalCell x))
      ((Equiv.symm_apply_eq _).1 (linkCongr_siteCast_symm_rfl l)).symm
  have hcoef : ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = (√((L ^ k : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.rpow_neg (pow_nonneg (Nat.cast_nonneg L) k)]
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hS (towerSize_eq (L := L) (N := N') k).symm (referenceCellForm pc η v β u) l, hcoef]
  push_cast
  ring

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` (the data
and the frame, the factor bound by an existential, the stop density at the gauge-fixed field
`A^g + c_θ`, the continuity clause not stated), at the fine field of the marks
`a(t) = e⁻¹ ∑_{c ∈ F} t_c â_c` (l.17154–17159) written inline, with the probe data of
`rpow_neg_half_smul_markedField_mem_differenceDomain` (`η ≤ 1`, `η L^{k_*} ≤ h`,
`e_* ≤ e √h`, the side `L p_c` of the fine torus, one bound `B` of the first and second
partials of `β`, an admitted placement, a finite set `F` of cells) and the marks on the
polydisc `|t_c| √h C_β < e_*^{3ε}` (l.17927–17928). APPLICATION of that statement and of
`forall_lt_rpow_neg_half_smul_markedField_mem_differenceDomain`: the membership of the levels
is discharged at the marks. The factor `c₀ ≠ 0` is bound after the data and before the probe
data, the marks, the curvature bound, the twist and the field.

**One nonzero factor between the stop density of the marks and their iterated box density**
(QED3.tex 31a47c5 thm:term-density at `𝒞_* = a(t)^{[k_*]}`, l.14051–14055, with the
memberships of l.17927–17943; eq:term-iterated-density l.14140–14148). -/
theorem exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ t : (Fin 3 → ℕ) → ℂ,
      (∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj
  have hjK : j + 1 ≤ K := by
    rw [hj, (stopLevel_eq hL1 (by linarith) hscale hT hK).1]
    omega
  refine ⟨c₀, hc₀, fun pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF
    hesh t ht ↦ ?_⟩
  exact Hc
    (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (forall_lt_rpow_neg_half_smul_markedField_mem_differenceDomain (by linarith) hε.le
      (by linarith) hjK hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah v hadm F hF hesh t ht)

/-- REDUCTION on the stop identity at external connections, named first: `S_tower`, for every
external scalar family `𝔓'` with `𝔓'_0 = 0` and every external family `a'`, `a'_F` with the
hypotheses of `exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`, at
every `A ∈ Dom_{k_*}` the terminal density of level `k_*` with the stop activity `E_s`, the terminal
vacuum `v_*` and the terminal mass `m_*` at `(A, a'_{k_*})` is `c` times the tower fine density from
the initial pair `(m_t, ε^v)` at the external field `a'_F + A_χ` (QED3.tex 31a47c5 thm:term-density,
eq:term-iterated-density l.14140–14148 at `𝒞_* = a^{[k]}`). THE STATEMENT THAT FOLLOWS THIS ONE,
with the stop given by its tower identity: `E_s`, `v_*`, `m_*`, `m_t`, `ε^v` are binders in the
place of the pair activity along the tuned masses, the terminal vacuum `0`, the terminal mass `0`
and the tuned initial pair `chamberTunedFlowPair`; the hypotheses that only the tuning of that
statement reads (`c` with `(c + 2) e_*^ε ≤ (1 - L^{-ε/2})/16` and `61 c_X K_pol ≤ c`, `15 ≤ v_K`, `1
≤ p₀`, the window of `κ_d`, `1 - ε < α`, `ρ < 1`, the reflection eigenbasis) are not hypotheses here
(`1 ≤ v_K` is), and the statement is at every `m`. No proof reads the terminal mass or vacuum: it
holds at `m_* ≠ 0`, as at the print's reference stop (eq:rgfl-reference-terminal-input
l.13807–13812). The statement that follows is its instance at the tuned flow. Proof: that of the
statement that follows, with the twin
`exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower` in the place of the
tuned-flow statement it applies. -/
theorem exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
    {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ p0 : ℝ, ∀ m : ℕ, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (Es : chamberFlowPairSpace L m T K vK ε α κd (j + 1)) (vstop mstop : ℂ) (mt εv : ℝ),
      (∀ 𝔓' : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓' 0 X C = 0) →
      ∀ (a' : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF' : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a' (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a' i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓' (i + 1) X (a' (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓' i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF' = fun l ↦ a' 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓' (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a' (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF' + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A)) →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ t : (Fin 3 → ℕ) → ℂ,
      (∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd ε hε hεbar p0 m p
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj Es vstop mstop mt εv
    HS ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar hvK hr hscale h31 hT hK hmbar
    hstop j hj Es vstop mstop mt εv HS
  have hes1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos, depthLogCharge]
    exact add_nonneg (by linarith) (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (by norm_num)) (Real.log_natCast_nonneg L))
  refine ⟨c₀, hc₀, fun pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF
    hesh t ht ↦ ?_⟩
  exact Hc
    (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (rpow_neg_half_smul_markedField_mem_differenceDomain (NeZero.pos L) hpc hη hη1 he hB
      hrβ hβ hβz hB₁ hB₂ hah v hadm F hF (Real.exp_pos _) hes1 hesh hε.le t ht)

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower` (the data and the
frame, the factor bound by an existential, the continuity clause not stated), at the fine field
of the marks written inline, with the probe data and the polydisc of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks`.
APPLICATION of that statement and of `rpow_neg_half_smul_markedField_mem_differenceDomain`:
the stop membership is discharged at the marks. The factor `c₀ ≠ 0` is bound after the data and
before the probe data, the marks, the curvature bound, the twist and the field.

**One nonzero factor between the stop density of the marks at the ungauged field `A + c_θ` and
their iterated box density** (QED3.tex 31a47c5 eq:interacting-terminal-ratio l.18095–18098
evaluates `Y_*^x` at `A + c_θ`; l.18132–18136; thm:term-density l.14140–14152).
Lean proof: the instance at the tuned flow of the statement above (the same at a stop
given by its tower identity), its premise by
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`. -/
theorem exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ t : (Fin 3 → ℕ) → ℂ,
      (∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj ↦ ?_⟩
  exact H2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    j hj _ 0 0 _ _ fun 𝔓' h𝔓' ↦ H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
      hmbar (hstop.trans (min_le_left _ _)) 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower

/-- info:
'AbelianGauge.exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks


/-- WEAKER THAN THE PRINT, said first: the second expression of eq:interacting-terminal-ratio
(`e^{∑_X 𝔓_*(X, 𝒞(t))} Z_tm(t)/Z_tm(0)`) and the clauses nonzero, continuous, analytic and the
logarithm (l.18102–18107) are not stated; the data and the frame of
`exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div`, at the fine
field of the marks written inline, with the probe data and the polydisc of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_marks`.
APPLICATION of that statement and of `rpow_neg_half_smul_markedField_mem_differenceDomain`.

**The print's terminal ratio at the marks** (QED3.tex 31a47c5 eq:interacting-terminal-ratio
l.18095–18101, its first expression `Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)`, at
`𝒞(t) = a(t)^{[k_*]}`; l.18132–18136): for every mark on the polydisc it equals the quotient of
the tower fine densities from the tuned initial pair at `a(t) + A_χ` and `A_χ`, both at
`(L^{k_*})^{1/2}(A + c_θ)`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div_marks
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * (L : ℝ) ^ (j + 1) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ t : (Fin 3 → ℕ) → ℂ,
      (∀ u ∈ F, ‖t u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            (fun l' : LatticeLink (Fin 3 → ZMod
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
              ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
                (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
                (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
              (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) /
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 =
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          ((fun l : LatticeLink (Fin 3 → ZMod
              (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
            ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
              (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
              (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
            chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) /
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj pc
    η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh t ht ↦ ?_⟩
  have hes1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos, depthLogCharge]
    exact add_nonneg (by linarith) (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (by norm_num)) (Real.log_natCast_nonneg L))
  exact H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj
    (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (rpow_neg_half_smul_markedField_mem_differenceDomain (NeZero.pos L) hpc hη hη1 he hB
      hrβ hβ hβz hB₁ hB₂ hah v hadm F hF (Real.exp_pos _) hes1 hesh hε.le t ht)

end AbelianGauge
