/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeRatio

/-!
# The third display of the free input on a torus given by its side

QED3.tex 31a47c5 eq:transfer-free-input, third display (l.19842–19859):
`abs_referenceFreeCoeff_four_sub_sub_le_latticePoint` states it at the torus `(ℤ/(R L^N))³` and the
mesh `η = R/(R L^N)` written through `ℕ+`. Here the same with the torus side `n` and the mesh `η`
as variables tied to `R`, `L`, `N` by `n = R L^N` and `η n = R`, so that a torus given otherwise
(the level-zero torus of a flow, the stop torus) can be inserted.

* `abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow`

## References

* QED3.tex 31a47c5: l.16255–16256, l.19842–19859.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain CubicalCell Filter
open scoped ContDiff

namespace AbelianGauge

/-- **[QED3] eq:transfer-free-input, the third display on a torus given by its side** (QED3.tex
31a47c5 l.19842–19859): `abs_referenceFreeCoeff_four_sub_sub_le_latticePoint` with the torus
side `n` and the mesh `η` as variables, `n = R L^N` and `η n = R`; the constant `C`, the
threshold `N_uv ≥ N_ref` and the bound are those of that statement, and `N_uv` is chosen before
`n`, `η` and the placement. -/
theorem abs_referenceFreeCoeff_four_sub_sub_le_of_eq_mul_pow {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv,
      ∀ (n : ℕ) [NeZero n] (η : ℝ), n = (R : ℕ) * (L : ℕ) ^ N → η * n = (R : ℕ) →
      ∀ x : ProbeLattice,
      |referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mbar η (latticePoint η x) β 4 -
        3 * referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mbar η (latticePoint η x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC0, hC⟩ :=
    abs_referenceFreeCoeff_four_sub_sub_le_latticePoint hρ hmbar hβ hanti hD hQ p
  refine ⟨C, hC0, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := hC hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref
  refine ⟨Nuv, hNuv, fun N hN' n _ η hn hη x ↦ ?_⟩
  have hn' : ((R * L ^ N : ℕ+) : ℕ) = n := by rw [hn, PNat.mul_coe, PNat.pow_coe]
  have hn0 : (0 : ℝ) < n := by
    rw [← hn']
    exact_mod_cast PNat.pos _
  have hη' : η = ((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) := by
    rw [hn', eq_div_iff hn0.ne']
    exact hη
  subst hn'
  subst hη'
  exact hN N hN' x

end AbelianGauge
