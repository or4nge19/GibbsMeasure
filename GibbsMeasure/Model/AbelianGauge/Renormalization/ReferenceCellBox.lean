/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Fintype.PiFinsetRange
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement

/-!
# The full box of reference cells and the margin form of the admitted placement

QED3.tex 31a47c5 l.17133–17148: the cell copies of the source are indexed by
`c ∈ 𝒞_* = {0, …, 2L-1}³`, and a placement is admitted when the probe's cube lies in
`[ℓ_c/8, 7ℓ_c/8]³` (eq:interacting-admitted-placement l.17135–17138). For the generating
function of the reference cells (`ofReal_referenceCompensatedMGF_comp_symm_eq_of_split`), which
reads the marked cells through an equivalence that keeps each cell and the placement in a margin
form, this file gives the finset of all `(2L)³` cells with such an equivalence, and the margin
form from the ball form of the placement at mesh `η ≤ 1`.

* `exists_equiv_referenceCellBox`: the full cell box, its cell bound, its `(2L)³` elements and
  an equivalence with `{0, …, 2L-1}³` that keeps each cell.
* `add_two_mul_le_and_le_sub_of_admittedPlacement`: the margin form of the placement.

## References

* QED3.tex 31a47c5: l.17133–17148.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The full box of reference cells** (QED3.tex 31a47c5 l.17147, `𝒞_* = {0, …, 2L-1}³`): the
finset `F = piFinset fun _ ↦ range (2L)` of the cells `c : Fin 3 → ℕ` has every coordinate below
`2L`, has `(2L)³` elements, and has an equivalence `e_F : F ≃ (Fin 3 → Fin (2L))` that keeps each
cell, `(u : Fin 3 → ℕ) = fun i ↦ (e_F u i : ℕ)`. -/
theorem exists_equiv_referenceCellBox (L : ℕ) :
    (∀ c ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (2 * L)), ∀ μ, c μ < 2 * L) ∧
      Fintype.card ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) = (2 * L) ^ 3 ∧
      ∃ eF : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) ≃ (Fin 3 → Fin (2 * L)),
        ∀ u : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)),
          (u : Fin 3 → ℕ) = fun i ↦ (eF u i : ℕ) := by
  refine ⟨fun c hc μ ↦ Finset.mem_range.1 (Fintype.mem_piFinset.1 hc μ), ?_,
    Fintype.exists_equiv_piFinset_range (2 * L)⟩
  rw [Fintype.card_coe_piFinset_range, Fintype.card_fin]

/-- **The margin form of the admitted placement** (QED3.tex 31a47c5
eq:interacting-admitted-placement l.17135–17138): at mesh `η ≤ 1`, for cells of side
`ℓ_c = p η/2` and `r ≥ 0`, if the closed ball of radius `r + 2` about the placed centre `w` lies
in `[ℓ_c/8, 7ℓ_c/8]³`, then `ℓ_c/8 + (r + 2η) ≤ w_μ ≤ 7ℓ_c/8 - (r + 2η)` for every `μ`. Proof:
`add_le_and_le_sub_of_admittedPlacement` and `2η ≤ 2`. -/
theorem add_two_mul_le_and_le_sub_of_admittedPlacement {p : ℕ} {η r : ℝ} (hη1 : η ≤ 1)
    (hr : 0 ≤ r) {w : ProbeSpace}
    (hadm : ∀ y : ProbeSpace, ‖y - w‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) :
    ∀ μ, (p : ℝ) * (η / 2) / 8 + (r + 2 * η) ≤ w μ ∧
      w μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - (r + 2 * η) := fun μ ↦ by
  have h := add_le_and_le_sub_of_admittedPlacement (ℓ := (p : ℝ) * (η / 2)) hr hadm μ
  constructor <;> linarith [h.1, h.2]

end AbelianGauge

/-- info:
'AbelianGauge.exists_equiv_referenceCellBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_equiv_referenceCellBox

/-- info:
'AbelianGauge.add_two_mul_le_and_le_sub_of_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.add_two_mul_le_and_le_sub_of_admittedPlacement
