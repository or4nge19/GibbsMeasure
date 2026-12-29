/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopSource
public import GibbsMeasure.Model.AbelianGauge.ProbeCellSmooth

/-!
# The two stop clauses and the stop box at every cell copy of the placed probe

The cell copies of QED3.tex 31a47c5 l.17143–17152 at the carrier objects: the copy in the
reference cell `c` of the probe `β` placed at `v` is the two-form `referenceCellForm p η v β c`
(the wall maps of l.17149–17153 applied to `τ_v β`, cells of side `p η / 2`), its periodized bond
source on `(ℤ/n)³` is `â_c`, and the stop probe of the cell is `ĉ_c = e⁻¹ L^{-k/2} â_c` (the
carrier's reading of `ĉ_c = e⁻¹ â_c^{[k_*]}` of eq:interacting-marked-connections, as for the
first cell). "Translations and coordinate reflections preserve these norms … the same argument
applies to the cell copies" (l.17238–17240): the two stop clauses hold at EVERY cell copy with
the SAME bound `G` of the first differences and the SAME printed `C_β`, and the stop box holds
about the cell centre `W_c (z + v)`.

WEAKER than the print, said first: the clauses at each copy separately (the marked field
`a(t) = e⁻¹ ∑_c t_c â_c` of l.17150–17152 and its bound `|a(t)|_ext ≤ C_β |t|_∞ / e`, which needs
the separation of distinct copies of l.17242–17253, are not stated); as at the first cell, the
first two norms only, `6 B η^{3/2}` for `2 a_s^{3/2} |β|_{C²}`, one bound `B`, and the separation
of the periodic copies of each cell copy a hypothesis.

* `stopClauses_mul_periodizedSource_referenceCellForm`: the two clauses at `ĉ_c`.
* `forall_val_sub_le_of_mul_periodizedSource_referenceCellForm`: the stop box of `ĉ_c`.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain LatticeGauge LatticeGauge.Abelian
open scoped ContDiff

namespace AbelianGauge

section CellCopies

/-- **The two stop clauses at every cell copy** (QED3.tex 31a47c5 l.17253–17255 with
l.17143–17152 and l.17238–17240), in the premise form of the stop-level probe gain. WEAKER than
the print, said first: each copy separately (no mark, no marked sum); otherwise as
`stopClauses_mul_periodizedSource` (the first two norms, `6 B` for `2 |β|_{C²}`, one bound `B`,
the separation `2 (r + 5η/2) < n η` a hypothesis). For a smooth two-form `β` supported in
`‖y - z‖ ≤ r` with first and second partials bounded by `B > 0`, every placement `v`, cell side
`p η / 2` and cell `c`, at `ĉ_c(l) = e⁻¹ N^{-1/2} â_c(l)` (`â_c` the periodized source of
`referenceCellForm p η v β c`), with the SAME `G = e⁻¹ N^{-1/2} · 6 B η √η` and the SAME
`C_β = 2 √h (1 + h + 3h²) B` for every `c`: `|ĉ_c(x + e_ν, μ) - ĉ_c(x, μ)| ≤ G`,
`N² G ≤ C_β / e` and `N |ĉ_c| ≤ C_β / e`. -/
theorem stopClauses_mul_periodizedSource_referenceCellForm {n N : ℕ} {η e B r h : ℝ}
    (hη : 0 < η) (he : 0 < e) (hN : 0 < N) (hB : 0 < B) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hsep : 2 * (r + 3 * η / 2 + η) < n * η) (hah : η * N ≤ h) (p : ℕ) (v : ProbeSpace)
    (c : Fin 3 → ℕ) (ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l)) :
    (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
      |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ∧
    0 < e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)) ∧
    (N : ℝ) ^ 2 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ≤
      2 * √h * (1 + h + 3 * h ^ 2) * B / e ∧
    ∀ l, (N : ℝ) * |ĉ l| ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := by
  obtain ⟨hg, hg₁, hg₂⟩ := contDiff_abs_partialDeriv_le_referenceCellForm hβ hB₁ hB₂ p η v c
  exact stopClauses_mul_periodizedSource hη he hN hB hg (referenceCellForm_support hβz p η v c)
    hg₁ hg₂ hsep hah ĉ hĉ

/-- **The stop box at every cell copy** (QED3.tex 31a47c5 l.17214–17216, l.17230–17231,
l.18252–18258 at the copy; l.17242–17244: the image of the support cube under the wall map), in
the premise form of `card_probeCubes_le`, WEAKER than the print as
`forall_val_sub_le_of_mul_periodizedSource` (a forward box): for every multiple `κ â_c` of the
periodized source of the copy in the cell `c`, the endpoints of its supporting bonds lie in the
forward box of side `⌊2R/η⌋ + 1`, `R = r + 3η/2`, from `⌈(W_c (z + v) - R)/η⌉ mod n`. -/
theorem forall_val_sub_le_of_mul_periodizedSource_referenceCellForm {n : ℕ} {η : ℝ}
    (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ)
    (κ : ℝ) :
    ∀ (x : Fin 3 → ZMod n) (μ : Fin 3),
      (κ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
          (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
        κ * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
          (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0) →
      ∀ ν, (x ν - (fun i ↦ ((⌈(wallCentre p (η / 2) c (z + v) i - (r + 3 * η / 2)) / η⌉ : ℤ) :
        ZMod n)) ν).val ≤ ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 :=
  forall_val_sub_le_of_mul_periodizedSource hη (referenceCellForm_support hβz p η v c) κ

end CellCopies

end AbelianGauge
