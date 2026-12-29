/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCopies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# The size of the mark directions at the stop

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18630–18636): the first
derivative of the coarse quadratic term in the mark `t_c` has the bounds `8 h_G² C_K ε_c p_β` and
`4 h_G² C_K ε_c`, "with `ε_c = e_* |ĉ_c|_∞ ≤ q_x`", `q_x = 2/t_x` (l.18487–18492) and
`t_x = e_*^{3ε}/(1 + √h C_β)` (eq:interacting-mark-radii, l.17920–17925). This file proves that
bound at the stop probe of every reference cell, `ĉ_c = e⁻¹ L^{-k/2} S_c` with `S_c` the periodized
source of the cell copy (l.17143–17159), from the stop clause `L^k |ĉ_c| ≤ C_β/e` of
eq:interacting-external-probe-bound (l.17253–17255;
`stopClauses_mul_periodizedSource_referenceCellForm`): `e_* |ĉ_c(l)| ≤ √h C_β ≤ q_x`.

* `le_markRadius_of_referenceCellSource`: `0 ≤ √h C_β ≤ q_x` and `e_* |ĉ_c(l)| ≤ √h C_β` for every
  cell and link.
* `le_markRadius_of_referenceCellSource_witness`: its hypotheses together at a nonzero cell copy.

## References

* QED3.tex 31a47c5: l.17143–17159, l.17253–17255, l.17920–17925, l.18487–18492, l.18630–18636.
-/

@[expose] public section

noncomputable section

open LatticeGauge
open scoped ContDiff

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: the bound `√h C_β` is the one the frame's single `ε_c`
takes for every cell (the print's `ε_c = e_* |ĉ_c|_∞` is at most it); the separation of the
periodic copies `2 (r + 5η/2) < n η` is a hypothesis (it follows from the admitted placement,
`separations_of_admittedPlacement`); `e_* = e √(η L^k) ≤ 1` is a hypothesis (the frame's
`q_k ≤ 1`).
**`ε_c ≤ q_x` at the stop probe of the reference cells** (QED3.tex 31a47c5 l.18630–18636, with
`q_x = 2/t_x`, l.18487–18492, and `t_x = e_*^{3ε}/(1 + √h C_β)`, l.17920–17925): for a smooth
two-form `β` supported in `‖y - z‖ ≤ r` with first and second partials bounded by `B > 0`, mesh
`η > 0` with `η N ≤ h` (`N = L^k`), `2 (r + 5η/2) < n η`, every cell side `p η / 2`, placement `v`
and `ε ≥ 0`, with `e_* = e √(η N) ≤ 1`, `C_β = 2 √h (1 + h + 3h²) B` and
`ĉ_c(l) = e⁻¹ N^{-1/2} S_c(l)` (`S_c` the periodized source of `referenceCellForm p η v β c` on
`(ℤ/n)³`): `0 ≤ √h C_β`, `√h C_β ≤ 2/t_x`, and `e_* |ĉ_c(l)| ≤ √h C_β` for every cell `c` and
link `l`. With `ε_c = ε_{c'} = √h C_β` these are the premises `hεc0`, `hεc`, `hεc'0`, `hεc'` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` in the frame of the reference
roots (`hq : q_x = 2/t_x`). Proof: `N |ĉ_c| ≤ C_β/e`
(`stopClauses_mul_periodizedSource_referenceCellForm`), `√(η N) ≤ √h`, `N ≥ 1`, and
`e_*^{3ε} ≤ 1`. -/
theorem le_markRadius_of_referenceCellSource {n N : ℕ} {η e B r h ε : ℝ} (hη : 0 < η)
    (he : 0 < e) (hN : 0 < N) (hB : 0 < B) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hsep : 2 * (r + 3 * η / 2 + η) < n * η) (hah : η * N ≤ h) (p : ℕ) (v : ProbeSpace)
    (hε : 0 ≤ ε) (hq1 : e * √(η * N) ≤ 1)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l)) :
    0 ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) ∧
      √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) ≤
        2 / ((e * √(η * N)) ^ (3 * ε) / (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B))) ∧
      ∀ c l, e * √(η * N) * |ĉ c l| ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη hN0) hah
  have hCβ0 : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le
  have hS0 : 0 ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) := mul_nonneg (Real.sqrt_nonneg h) hCβ0
  have hes0 : 0 < e * √(η * N) := mul_pos he (Real.sqrt_pos.2 (mul_pos hη hN0))
  have hpow0 : 0 < (e * √(η * N)) ^ (3 * ε) := Real.rpow_pos_of_pos hes0 _
  have hpow1 : (e * √(η * N)) ^ (3 * ε) ≤ 1 := Real.rpow_le_one hes0.le hq1 (by linarith)
  have hsq : √(η * N) ≤ √h := Real.sqrt_le_sqrt hah
  refine ⟨hS0, ?_, fun c l ↦ ?_⟩
  · rw [div_div_eq_mul_div, le_div_iff₀ hpow0]
    calc √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) * (e * √(η * N)) ^ (3 * ε) ≤
          √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) * 1 :=
          mul_le_mul_of_nonneg_left hpow1 hS0
      _ ≤ 2 * (1 + √h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) := by linarith
  · have h1 := (stopClauses_mul_periodizedSource_referenceCellForm hη he hN hB hβ hβz hB₁ hB₂
      hsep hah p v c (ĉ c) (hĉ c)).2.2.2 l
    have key : e * √(η * N) * |ĉ c l| * N ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) * N :=
      calc e * √(η * N) * |ĉ c l| * N = √(η * N) * (e * (N * |ĉ c l|)) := by ring
        _ ≤ √(η * N) * (e * (2 * √h * (1 + h + 3 * h ^ 2) * B / e)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 he.le) (Real.sqrt_nonneg _)
        _ = √(η * N) * (2 * √h * (1 + h + 3 * h ^ 2) * B) := by
            rw [mul_div_cancel₀ _ he.ne']
        _ ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) := mul_le_mul_of_nonneg_right hsq hCβ0
        _ ≤ √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) * N := le_mul_of_one_le_right hS0 hN1
    exact le_of_mul_le_mul_right key hN0

/-- **Witness of `le_markRadius_of_referenceCellSource` at a nonzero cell copy** (QED3.tex 31a47c5
l.17133–17159): at `L = 5` and the stop level `k = 1`, the datum of
`exists_probeGain_stop_markedField_witness` (a smooth bump two-form, a lattice placement admitted
in the sense of l.17135–17138, the cell `0` of the marked set, mesh `η = 1/(L L^k)`, `h = 1`)
satisfies every hypothesis of the statement at `ε = 0`, with the separation from the admitted
placement (`separations_of_admittedPlacement`), and the periodized source of the cell copy `0`
is nonzero at some link. SAID FIRST: one admissible datum, `ε = 0`; the size of `ĉ_c` is not
displayed. -/
theorem le_markRadius_of_referenceCellSource_witness :
    ∃ (n N : ℕ) (η e B r h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (p : ℕ)
      (v : ProbeSpace), 0 < η ∧ 0 < e ∧ 0 < N ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) ∧
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) ∧
      2 * (r + 3 * η / 2 + η) < n * η ∧ η * N ≤ h ∧ (0 : ℝ) ≤ 0 ∧ e * √(η * N) ≤ 1 ∧
      ∃ l : LatticeLink (Fin 3 → ZMod n) (Fin 3),
        periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0)
          (LatticeLink.equivCubicalCell l) ≠ 0 := by
  obtain ⟨_CF, _γw, -, -, _m, _T, _K, -, -, -, -, -, -, -, _hlev, -, g, z, η, r, B, -, hη, hr,
    hB, hg, hgz, hB1, hB2, hη1, p, v, hnp, hadm, _F, _u, -, -, h0F, -, -, hne, _ĉ, _as, _es, h,
    _Cβ, _D, e, _t, -, -, hh, he, -, has, hash, hes, hes1, -⟩ :=
    exists_probeGain_stop_markedField_witness (L := 5) ⟨2, by norm_num⟩ le_rfl 1 0 0 1 0 one_pos
  have hsep := (separations_of_admittedPlacement hnp (by norm_num) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have hL1 : (1 : ℝ) ≤ ((5 : ℕ) : ℝ) := by norm_num
  have hah : η * ((5 ^ 1 : ℕ) : ℝ) ≤ h := by
    rw [has]
    rcases hash with hash | hash <;> rw [hash]
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hq1 : e * √(η * ((5 ^ 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [has, ← hes]
    exact hes1
  obtain ⟨l, hl⟩ := hne 0 h0F
  exact ⟨_, 5 ^ 1, η, e, B, r, h, g, z, p, v, hη, he, by norm_num, hB, hg, hgz, hB1, hB2, hsep,
    hah, le_rfl, hq1, l, hl⟩

end AbelianGauge

/-- info:
'AbelianGauge.le_markRadius_of_referenceCellSource'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.le_markRadius_of_referenceCellSource

/-- info:
'AbelianGauge.le_markRadius_of_referenceCellSource_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.le_markRadius_of_referenceCellSource_witness
