/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellWallImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# The wall image of the placed probe at an odd cell, at a datum where it says something

`AbelianGauge.cellProbe_eq_connectionAct_wallSymm` (QED3.tex 31a47c5 l.17147–17153) holds on
every torus for every probe; at the first cell, at a probe whose periodized source vanishes, or at
a probe fixed by the wall symmetry it reads `x = x`. Here it is APPLIED on `(ℤ/96)³` at the cell
`e_0` (odd index: the wall reflection `x_0 ↦ 32 - x_0`), at an admitted placement of the smooth
bump of `exists_smoothForm_periodizedSource_ne_zero`, where the first copy is nonzero at a link at
which the reflected copy vanishes, so that the two fields of the equation differ.

* `AbelianGauge.exists_cellProbe_wallSymm_odd_ne_of_admittedPlacement`: the application.

## References

* QED3.tex 31a47c5: l.17133–17138, l.17147–17153, l.17242–17251.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The wall image at an odd cell equates two different fields** (an APPLICATION of
`cellProbe_eq_connectionAct_wallSymm`, QED3.tex 31a47c5 l.17147–17153, at an admitted placement,
l.17133–17138). SAID FIRST: an APPLICATION, not a witness: the probe `β` (the smooth bump of
`exists_smoothForm_periodizedSource_ne_zero`, supported in the cube of radius `1/4` about its
centre `z`), the centre `z`, the lattice placement `x` and the link `l₀` are bound
existentially. DISPLAYED: the torus `(ℤ/96)³` (`L = 3` cells of side `p η / 2 = 16` in each
direction), the mesh `η = 1`, the cell period `p = 32`, the cell `e_0` (index `1`, odd, in
direction `0`: the wall reflection `x_0 ↦ 32 - x_0`, the other coordinates fixed), the factor
`a = 1`. KERNEL TEST: the conclusion reads the two link fields `P_{e_0}` and `g_{e_0} P_0` of the
image equation. Shown non-trivial: the first copy `P_0` is nonzero at `l₀`, the reflected copy
`P_{e_0}` vanishes there (the separation of distinct copies at an admitted placement), so
`g_{e_0} P_0 ≠ P_0`: the equation is not `x = x`. NOT shown: anything about `ℓ₀` or about the
values of `P_{e_0}` beyond the equation. Stated: the support and smoothness of `β`, the admitted
placement condition at the margin `r + 2`, the image equation, the two values at `l₀`, and that
`g_{e_0}` does not fix the first copy. -/
theorem exists_cellProbe_wallSymm_odd_ne_of_admittedPlacement :
    ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace), (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ 1 / 4) ∧
      ∃ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint 1 x)‖ ≤ 1 / 4 + 2 →
        ∀ μ, ((32 : ℕ) : ℝ) * (1 / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * (((32 : ℕ) : ℝ) * (1 / 2)) / 8) ∧
      (fun l : LatticeLink (Fin 3 → ZMod 96) (Fin 3) ↦ (1 : ℂ) *
          (periodizedSource (fun _ ↦ 96) 1 (referenceCellForm 32 1 (latticePoint 1 x) β
            (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) (LatticeLink.equivCubicalCell l) : ℂ)) =
        connectionAct (blockSymm 1 ⟨halfWallCoverSign (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ), 1⟩
            (fun μ ↦ if Even ((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ) then
              (((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ / 2 * 32 : ℕ) : ℤ) else
              ((((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ / 2 + 1) * 32 : ℕ) : ℤ)))
          (fun l ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ 96) 1
            (referenceCellForm 32 1 (latticePoint 1 x) β 0) (LatticeLink.equivCubicalCell l) : ℂ)) ∧
      ∃ l₀ : LatticeLink (Fin 3 → ZMod 96) (Fin 3),
        periodizedSource (fun _ ↦ 96) 1 (referenceCellForm 32 1 (latticePoint 1 x) β 0)
            (LatticeLink.equivCubicalCell l₀) ≠ 0 ∧
        periodizedSource (fun _ ↦ 96) 1 (referenceCellForm 32 1 (latticePoint 1 x) β
            (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) (LatticeLink.equivCubicalCell l₀) = 0 ∧
        connectionAct (blockSymm 1 ⟨halfWallCoverSign (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ), 1⟩
            (fun μ ↦ if Even ((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ) then
              (((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ / 2 * 32 : ℕ) : ℤ) else
              ((((Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ / 2 + 1) * 32 : ℕ) : ℤ)))
          (fun l ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ 96) 1
            (referenceCellForm 32 1 (latticePoint 1 x) β 0)
              (LatticeLink.equivCubicalCell l) : ℂ)) ≠
          fun l ↦ (1 : ℂ) * (periodizedSource (fun _ ↦ 96) 1
            (referenceCellForm 32 1 (latticePoint 1 x) β 0)
              (LatticeLink.equivCubicalCell l) : ℂ) := by
  obtain ⟨g, z, hg, hgz, -, hS⟩ :=
    exists_smoothForm_periodizedSource_ne_zero (n := 96) (by norm_num) (η := 1) one_pos
  obtain ⟨x, hx⟩ := exists_placement z (fun _ ↦ (8 : ℝ)) one_pos
  have hadm : ∀ y : ProbeSpace, ‖y - (z + latticePoint 1 x)‖ ≤ 1 / 4 + 2 →
      ∀ μ, ((32 : ℕ) : ℝ) * (1 / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * (((32 : ℕ) : ℝ) * (1 / 2)) / 8 := by
    intro y hy μ
    have hyμ := (norm_le_pi_norm (y - (z + latticePoint 1 x)) μ).trans hy
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply] at hyμ
    have hxμ : |latticePoint 1 x μ + z μ - 8| ≤ 1 / 2 := hx μ
    obtain ⟨a1, a2⟩ := abs_le.1 hyμ
    obtain ⟨b1, b2⟩ := abs_le.1 hxμ
    push_cast
    constructor <;> linarith
  have hSne : periodizedSource (fun _ ↦ 96) 1 g ≠ 0 := fun h0 ↦ hS (by simp [h0])
  obtain ⟨l₀, hl₀⟩ := exists_periodizedSource_translateForm_ne_zero x hSne
  have hl₀' : periodizedSource (fun _ ↦ 96) 1 (referenceCellForm 32 1 (latticePoint 1 x) g 0)
      (LatticeLink.equivCubicalCell l₀) ≠ 0 := by
    rw [referenceCellForm_zero]
    exact hl₀
  have hc0 : ∀ μ, (0 : Fin 3 → ℕ) μ < 2 * 3 := fun μ ↦ by simp
  have hc1 : ∀ μ, (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) μ < 2 * 3 := fun μ ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hc1ne : (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) ≠ 0 := fun h0 ↦ by
    have h' := congrFun h0 0
    simp at h'
  have hl₁ : periodizedSource (fun _ ↦ 96) 1 (referenceCellForm 32 1 (latticePoint 1 x) g
      (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) (LatticeLink.equivCubicalCell l₀) = 0 := by
    by_contra hne
    exact hc1ne (eq_of_periodizedSource_referenceCellForm_ne_zero_of_admittedPlacement
      (n := 96) (L := 3) (p := 32) (by norm_num) one_pos le_rfl (by norm_num) hgz
      (latticePoint 1 x) hadm hc0 hc1 0 (fun i ↦ by simp) (fun i ↦ by simp) hl₀' hne).symm
  have himg := cellProbe_eq_connectionAct_wallSymm (n := 96) 32 1 (latticePoint 1 x) g
    (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) 1
  refine ⟨g, z, hg, hgz, x, hadm, himg, l₀, hl₀', hl₁, fun hfix ↦ ?_⟩
  have h := congrFun (himg.trans hfix) l₀
  simp only [one_mul] at h
  rw [hl₁, Complex.ofReal_zero] at h
  exact hl₀' (Complex.ofReal_eq_zero.1 h.symm)

end AbelianGauge
