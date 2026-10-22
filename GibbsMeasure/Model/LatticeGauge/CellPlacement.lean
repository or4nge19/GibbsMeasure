/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CellAverage
public import GibbsMeasure.Mathlib.Data.Nat.ModMargin

/-!
# Placing sources inside the cells

On `(ℤ/2Nℓ)^d`, tiled by the cells of side `ℓ`, a site `y` lies in the cell `cellOf ℓ y`
(`⌊y_k / ℓ⌋` in each direction) at the positions `y_k mod ℓ`
(`MeasureTheory.GibbsMeasure.blockSite_cellOf`). If these
positions are at distance `≥ R + D` from the faces, every site within `R` of `y` in each direction
lies in the same cell at depth `D` (`add_mem_cellCore`).

**Placement** ([Y] Lemma 3.11, on the lattice): finitely many sites `x₁, …, x_k` can be moved by
one translation `a` so that all of them are at distance `≥ q` from the faces of the cells, provided
`2 k q < ℓ` (`exists_shift_margin`): in each direction, a site excludes at most `2q` of the `ℓ`
residues of the shift (`Nat.exists_add_mod_margin`). With `q = R + D`, the boxes of half-side `R`
about the translated sites lie at depth `D` in their cells, which is the support hypothesis of the
cell average
(`LatticeGauge.re_sum_cellConj_eq_re_sum_periodisedWeight`). [Y] then uses that the translation
leaves the Wilson measure of the torus invariant; that step is not in this file.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.6, Lemma 3.11.
-/

@[expose] public section

open MeasureTheory

namespace LatticeGauge

variable {d N ℓ : ℕ}

/-- The cell of a site: `⌊y_k / ℓ⌋` in each direction. -/
def cellOf (ℓ : ℕ) (y : Fin d → ZMod (2 * (N * ℓ))) : Fin d → ZMod (2 * N) :=
  fun k ↦ (((y k).val / ℓ : ℕ) : ZMod (2 * N))

variable [NeZero N] [NeZero ℓ]

/-- **The box about a site deep in its cell lies in the cell**: if the positions of `y` are at
distance `≥ R + D` from the faces, then `y + δ`, `|δ_k| ≤ R`, lies at depth `D` in the cell of
`y`. -/
theorem add_mem_cellCore {R D : ℕ} {y : Fin d → ZMod (2 * (N * ℓ))}
    (hy : ∀ k, R + D ≤ (y k).val % ℓ ∧ (y k).val % ℓ + R + D < ℓ) {δ : Fin d → ℤ}
    (hδ : ∀ k, |δ k| ≤ R) :
    (y + fun k ↦ (δ k : ZMod (2 * (N * ℓ)))) ∈ cellCore ℓ D (cellOf ℓ y) := by
  have hpos : ∀ k, 0 ≤ ((y k).val % ℓ : ℤ) + δ k := fun k ↦ by
    have := abs_le.1 (hδ k)
    have := (hy k).1
    omega
  refine ⟨fun k ↦ ⟨(((y k).val % ℓ : ℤ) + δ k).toNat, ?_⟩, fun k ↦ ?_, funext fun k ↦ ?_⟩
  · have := abs_le.1 (hδ k)
    have := (hy k).2
    omega
  · have := abs_le.1 (hδ k)
    have := hy k
    simp only
    omega
  · have hb := MeasureTheory.GibbsMeasure.blockSite_cellOf (N := N) (y k)
    simp only [Pi.add_apply]
    conv_lhs => rw [← hb]
    simp only [GibbsMeasure.blockSite, cellOf]
    have hc : ((((y k).val % ℓ : ℤ) + δ k).toNat : ℤ) = ((y k).val % ℓ : ℤ) + δ k :=
      Int.toNat_of_nonneg (hpos k)
    have : ((ℓ * (((y k).val / ℓ : ℕ) : ZMod (2 * N)).val +
        (((y k).val % ℓ : ℤ) + δ k).toNat : ℕ) : ZMod (2 * (N * ℓ))) =
        ((ℓ * (((y k).val / ℓ : ℕ) : ZMod (2 * N)).val + (y k).val % ℓ : ℕ) :
          ZMod (2 * (N * ℓ))) + (δ k : ZMod (2 * (N * ℓ))) := by
      rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod (2 * (N * ℓ))), ← Int.cast_add]
      congr 1
      push_cast
      rw [hc]
      ring
    exact this.symm

/-- **[Y] Lemma 3.11 on the lattice**: if `2 k q < ℓ`, one translation `a` moves the sites
`x₁, …, x_k` to positions at distance `≥ q` from the faces of their cells in every direction. -/
theorem exists_shift_margin {k : ℕ} (x : Fin k → Fin d → ZMod (2 * (N * ℓ))) (q : ℕ)
    (hq : k * (2 * q) < ℓ) :
    ∃ a : Fin d → ℕ, ∀ i μ, q ≤ ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) μ).val % ℓ ∧
      ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) μ).val % ℓ + q < ℓ := by
  choose a _ ha using fun μ : Fin d ↦ Nat.exists_add_mod_margin (fun i ↦ (x i μ).val) hq
  refine ⟨a, fun i μ ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [MeasureTheory.GibbsMeasure.val_add_natCast_mod]
  exact ha μ i

/-- **Placement in the cells**: if `2 k (R + D) < ℓ`, one translation `a` puts the boxes of
half-side `R` about the sites `x₁, …, x_k` at depth `D` in the cells of the translated sites. -/
theorem exists_shift_add_mem_cellCore {k : ℕ} (x : Fin k → Fin d → ZMod (2 * (N * ℓ)))
    {R D : ℕ} (hq : k * (2 * (R + D)) < ℓ) :
    ∃ a : Fin d → ℕ, ∀ i, ∀ δ : Fin d → ℤ, (∀ μ, |δ μ| ≤ R) →
      ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) + fun μ ↦ (δ μ : ZMod (2 * (N * ℓ)))) ∈
        cellCore ℓ D (cellOf ℓ (x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ))))) := by
  obtain ⟨a, ha⟩ := exists_shift_margin x (R + D) hq
  refine ⟨a, fun i δ hδ ↦ add_mem_cellCore (fun μ ↦ ?_) hδ⟩
  have := ha i μ
  omega

end LatticeGauge
