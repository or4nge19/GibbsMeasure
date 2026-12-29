/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeCoeffPeriod

/-!
# A test of the order of the constants of the third display at two cell periods

QED3.tex 31a47c5 eq:transfer-free-input (l.19842–19859) at the reference tori of two cutoffs,
whose cell periods `p = n_*/L` (l.16240) differ: one constant and one threshold serve both.

* `abs_referenceFreeCoeff_four_sub_sub_le_two_periods_witness`

## References

* QED3.tex 31a47c5: l.16238–16240, l.19842–19859.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain CubicalCell Filter
open scoped ContDiff

namespace AbelianGauge

/-- **Witness of the order of the constants of the third display** (QED3.tex 31a47c5
eq:transfer-free-input l.19842–19859, at the cell period `p = n_*/L` of l.16240): ONE constant
`C` and, under the scale premises, ONE threshold `N_uv`, such that for every `N ≥ N_uv` the
third display holds at the reference torus of side `n₁ = R L^{N+1}` with its period
`p₁ = R L^N` AND at the reference torus of side `n₂ = R L^{N+2}` with its period
`p₂ = R L^{N+1}`; shown with them: `n₁ = L p₁`, `n₂ = L p₂` and `p₁ < p₂`. The meshes are
`η_i = R/n_i`; the placements are every lattice point. SAID FIRST, what it does not show: any
value of the coefficients or of `b(f)`; it exercises the order of the quantifiers only. -/
theorem abs_referenceFreeCoeff_four_sub_sub_le_two_periods_witness {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 1) {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv,
      ((R * L ^ (N + 1) : ℕ+) : ℕ) = (L : ℕ) * ((R * L ^ N : ℕ+) : ℕ) ∧
      ((R * L ^ (N + 2) : ℕ+) : ℕ) = (L : ℕ) * ((R * L ^ (N + 1) : ℕ+) : ℕ) ∧
      ((R * L ^ N : ℕ+) : ℕ) < ((R * L ^ (N + 1) : ℕ+) : ℕ) ∧ ∀ x : ProbeLattice,
      |referenceFreeCoeff ((R * L ^ (N + 1) : ℕ+) : ℕ) ((R * L ^ N : ℕ+) : ℕ)
          ![6, 6 * √2, 6 * √2, 6] ρ mbar (((R : ℕ) : ℝ) / ((R * L ^ (N + 1) : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ (N + 1) : ℕ+) : ℕ)) x) β 4 -
        3 * referenceFreeCoeff ((R * L ^ (N + 1) : ℕ+) : ℕ) ((R * L ^ N : ℕ+) : ℕ)
          ![6, 6 * √2, 6 * √2, 6] ρ mbar (((R : ℕ) : ℝ) / ((R * L ^ (N + 1) : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ (N + 1) : ℕ+) : ℕ)) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ ∧
      |referenceFreeCoeff ((R * L ^ (N + 2) : ℕ+) : ℕ) ((R * L ^ (N + 1) : ℕ+) : ℕ)
          ![6, 6 * √2, 6 * √2, 6] ρ mbar (((R : ℕ) : ℝ) / ((R * L ^ (N + 2) : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ (N + 2) : ℕ+) : ℕ)) x) β 4 -
        3 * referenceFreeCoeff ((R * L ^ (N + 2) : ℕ+) : ℕ) ((R * L ^ (N + 1) : ℕ+) : ℕ)
          ![6, 6 * √2, 6 * √2, 6] ρ mbar (((R : ℕ) : ℝ) / ((R * L ^ (N + 2) : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ (N + 2) : ℕ+) : ℕ)) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_period_abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow hρ hmbar hβ hanti
      hD hQ
  refine ⟨C, hC0, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := hC hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref
  have hside : ∀ j : ℕ, ((R * L ^ (j + 1) : ℕ+) : ℕ) = (L : ℕ) * ((R * L ^ j : ℕ+) : ℕ) := by
    intro j
    simp only [PNat.mul_coe, PNat.pow_coe]
    ring
  have hcoe : ∀ j : ℕ, ((R * L ^ j : ℕ+) : ℕ) = (R : ℕ) * (L : ℕ) ^ j := fun j ↦ by
    rw [PNat.mul_coe, PNat.pow_coe]
  have hmesh : ∀ j : ℕ, ((R : ℕ) : ℝ) / ((R * L ^ j : ℕ+) : ℕ) * ((R * L ^ j : ℕ+) : ℕ) =
      ((R : ℕ) : ℝ) := fun j ↦
    div_mul_cancel₀ _ ((Nat.cast_pos (α := ℝ)).mpr (PNat.pos (R * L ^ j))).ne'
  refine ⟨Nuv, hNuv, fun N hN' ↦ ⟨hside N, ?_, ?_, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · simp only [PNat.mul_coe, PNat.pow_coe]
    ring
  · rw [hside N]
    exact lt_mul_of_one_lt_left (PNat.pos _) (by omega)
  · exact hN (N + 1) (by omega) ((R * L ^ N : ℕ+) : ℕ) ((R * L ^ (N + 1) : ℕ+) : ℕ)
      (((R : ℕ) : ℝ) / ((R * L ^ (N + 1) : ℕ+) : ℕ)) (hcoe (N + 1)) (hmesh (N + 1)) x
  · exact hN (N + 2) (by omega) ((R * L ^ (N + 1) : ℕ+) : ℕ) ((R * L ^ (N + 2) : ℕ+) : ℕ)
      (((R : ℕ) : ℝ) / ((R * L ^ (N + 2) : ℕ+) : ℕ)) (hcoe (N + 2)) (hmesh (N + 2)) x

end AbelianGauge
