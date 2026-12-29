/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeCoeffTorus

/-!
# The reference free coefficients do not depend on the cell period

QED3.tex 31a47c5 l.16238–16240 fixes the cell period `p = n_*/L` of the reference torus
`(ℤ/n_*)³`, `n_* = R^*/η`; at the mesh `η = L^{-N}` of the cutoff `N` the period grows with `N`.
The free coefficients `c_j = N_0^{(j)}(0)` of eq:transfer-free-input (l.19834–19835) are those of
the probe placed in the base cell `c = 0`, whose wall maps are the translations by `0 · p = 0`
(`referenceCellForm_zero`). So `referenceFreeCoeff n p` does not depend on `p`, and the third
display of eq:transfer-free-input (l.19842–19859, "`C_β^fr` is independent of `e, N, T` and
placement") holds with its constant and its threshold chosen before the period.

* `referenceFreeCoeff_period_congr`
* `exists_forall_period_abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow`

## References

* QED3.tex 31a47c5: l.16238–16240, l.19834–19859.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain CubicalCell Filter
open scoped ContDiff

namespace AbelianGauge

/-- **The reference free coefficients do not depend on the cell period** (QED3.tex 31a47c5
l.19834–19835, `c_j = N_0^{(j)}(0)` for the probe placed in the base cell; the period
`p = n_*/L` of l.16240 enters only the cells `c ≠ 0`): the copy of the placed probe in the base
cell is the placed probe at every period (`referenceCellForm_zero`). -/
theorem referenceFreeCoeff_period_congr (n : ℕ) [NeZero n] (p p' : ℕ) (w : Fin 4 → ℝ)
    (ρ mbar η : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) :
    referenceFreeCoeff n p w ρ mbar η v β k = referenceFreeCoeff n p' w ρ mbar η v β k := by
  simp only [referenceFreeCoeff, referenceCellForm_zero]

/-- **[QED3] eq:transfer-free-input, the third display with the constant and the threshold
chosen before the cell period** (QED3.tex 31a47c5 l.19842–19859, "`C_β^fr` is independent of
`e, N, T` and placement", at the period `p = n_*/L` of l.16240, which grows with the cutoff): the
constant `C ≥ 0` is chosen first, from the probe; under the scale premises of
eq:transfer-volume-error at an integer reference side `R = h M r_K / L ≥ D + 1`, for
`0 < e ≤ 1` and `σ ≤ 1`, every `N_ref` admits one threshold `N_uv ≥ N_ref`; then for EVERY
cutoff `N ≥ N_uv`, EVERY cell period `p`, the torus side `n = R L^N`, the mesh `η n = R` and
every lattice placement `ηx`, `|c_4 - 3c_2² - Re b(f)| ≤ (C e^{m̄D} √h + 1) e^σ`. Proof:
`abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow` at the period `0`, whose constant and
threshold are those of `exists_uvThreshold_norm_quarticChamberResponse_sub_le` and read no
period, and `referenceFreeCoeff_period_congr`. BINDER ORDER: the probe data; `C`; the scale
data and their premises; `N_ref`; `N_uv`; `N`; `p`; `n`, `η` and their two equations; `x`. -/
theorem exists_forall_period_abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv, ∀ p : ℕ,
      ∀ (n : ℕ) [NeZero n] (η : ℝ), n = (R : ℕ) * (L : ℕ) ^ N → η * n = (R : ℕ) →
      ∀ x : ProbeLattice,
      |referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mbar η (latticePoint η x) β 4 -
        3 * referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mbar η (latticePoint η x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC0, hC⟩ :=
    abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow hρ hmbar hβ hanti hD hQ 0
  refine ⟨C, hC0, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := hC hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref
  refine ⟨Nuv, hNuv, fun N hN' p n _ η hn hη x ↦ ?_⟩
  rw [referenceFreeCoeff_period_congr n p 0, referenceFreeCoeff_period_congr n p 0]
  exact hN N hN' n η hn hη x

end AbelianGauge
