/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale

/-!
# CMP 99a (1.56) at the chart of the new average, on the layered ball

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), PDF p. 86 (the extract `10.1007@BF01466594/sections`,
C.md:167–173): "Proposition 4 from [3] implies that `Q_j(U₀, ηA) = L^jηQ_jA + C_j(L^jηA)`,
`|C_j(L^jηA)| ≤ C₂|L^jηA|² < C₂α₂²`, (1.56) hence `L^jηQ_jA = B₁`, `B₁ = B − C_j(L^jηA)` on
`Λ_j`". Its source is T. Bałaban, CMP 98 (1985) 17 (CMP 98), Proposition 4, PDF p. 38 (the
extract `1103942283/sections`, D.md:225–235): `Q_k(U₀, ηA, c) = (1/i) log(Ū̿₁ᵏ)_c`, the NEW
average of CMP 98 (89)–(91) (PDF p. 31, a double bar on the page),
`Q_k(U₀, ηA) = Q_k(U₀)A + C_k(U₀, A)` (134) and `|C_k(U₀, A)| ≤ C₂|A|²` (135). At `U₀ = 1` its
linear part is the line sums (CMP 98 (124)–(125), PDF p. 36).

* `exists_norm_structureNewCoordC_one_sub_towerBlockSumAverage_le`: on the layered ball, the
  retained rows of the carrier's chart of the new average at `U₀ = 1` differ from their
  derivative at `0` (the block-sum averages `towerBlockSumAverage`) by at most `C₂ ‖Z‖²`; if the
  rows equal `B`, the linear rows are at most `‖B‖ + C₂ ‖Z‖²`.

WEAKER OR OTHER THAN THE PRINT, said first: the norm is the layered curl-aware norm
(`layerCurlScaling`): `‖Z‖ ≤ r` iff `‖Z(l)‖ ≤ r ℓ(l₋)⁻¹` on the links and
`‖curl Z(p)‖ ≤ r ℓ(p)⁻²` on the plaquettes. With `Z = ηA` its link part is the print's
`|L^jηA|` of (1.41) (PDF p. 83, `|A| < α₂(L^jη)⁻¹` on `Ω_j`); its curl part is neither in (1.41)
nor in the hypothesis `|A| < α₁` of CMP 98 Proposition 4 (D.md:149); the right side is the square
of the whole norm, not of the field that the row reads. The chart is the carrier's new average
built on the root average CMP 109 (0.4) with the mean over the contour choice `F` (the print's
(154) has one contour per block point). `U₀ = 1` only. The radius and `C₂` depend on `d`, `L`
and the algebra (the print: `d`, `L`). The analyticity and the locality clauses of Proposition 4
are not stated here.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated. At
the flat background (U₀ = 1). A THEOREM, certified on its statement and binders. CMP 98 (134)–(135)
(PDF p. 38) IN FORM, NOT Proposition 4: the norm is the layered curl-aware norm and the right side
is `C₂` times the square of the whole norm (the print: `C₂ |A|²` of the variables of the two
blocks); `U₀ = 1`; every level at once; every contour choice `F` at the root average CMP 109 (0.4)
(the print: one contour per block point); `ρ`, `C₂` bound after `d`, `L` and the algebra and before
`F`, the volume, the depth and the domains; no analyticity clause and no locality clause. Witness of
the hypotheses: `Z = 0`. **CMP 99a (1.56) at the chart of the new average at the flat background, on
the layered ball** (CMP 99a C.md:167–173, PDF p. 86; CMP 98 Proposition 4, (134)–(135),
D.md:225–235, PDF p. 38; the extracts). WEAKER OR OTHER THAN THE PRINT, said first: the NORM is the
layered curl-aware norm (`layerCurlScaling`: `‖Z(l)‖ ≤ r ℓ(l₋)⁻¹`, `‖curl Z(p)‖ ≤ r ℓ(p)⁻²`); with
`Z = ηA` its link part is the print's `|L^jηA|` of (1.41) (PDF p. 83), its curl part is neither in
(1.41) nor in the hypothesis `|A| < α₁` of Proposition 4 (CMP 98 D.md:149), and `C₂ ‖Z‖²` is the
square of the whole norm, not of the field that the row reads; the chart is the carrier's new
average (CMP 98 (89)–(91)) built on the root average CMP 109 (0.4) with the mean over the contour
choice `F` (the print's (154): one contour per block point); `U₀ = 1` only; `ρ`, `C₂` depend on `d`,
`L` and the algebra `A` (the print: `d`, `L`); no analyticity or locality clause. There are `ρ > 0`
and `C₂ ≥ 0`, bound after the dimension type, `L` and `A` and before the contours, the volume, the
depth, the domains, the separation and the field, such that for every contour choice `F`, volume
with `2 (R + 1) ≤ L N`, depth, domain sequence with separation `(d (d + 3) + 2) L ≤ ϱ` and complex
field `Z` of the layered ball of radius `ρ`: on every retained row `b` of every level `j`
(`retainedBonds`, the print's `Λ_{K-j}`), `‖Q_{K-j}(1, Z)_b − (Q^B_j(ℜ Z)_b + i Q^B_j(ℑ Z)_b)‖ ≤ C₂
‖Z‖²` ((134)–(135); the derivative at `0` is the block-sum average `Q^B_j = towerBlockSumAverage F 1
j`, `fderiv_structureNewCoordC_one_layer`, which at `F = contourFamily` is `L^{-d(K-j)}` times the
line sums, the print's `L^jηQ_jA`), and if the rows equal `B` then `‖Q^B_j(ℜ Z)_b + i Q^B_j(ℑ Z)_b‖
≤ ‖B_b‖ + C₂ ‖Z‖²` ((1.56): `B₁ = B − C_j`). A THEOREM, from `exists_structureNewCoordC_domain` and
the Cauchy remainder `norm_sub_sub_fderiv_zero_le`, with `ρ = r / 4` and `C₂ = 8 M / r²`. Witness of
the hypotheses: `Z = 0`. -/
theorem exists_norm_structureNewCoordC_one_sub_towerBlockSumAverage_le [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C₂ ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ Z : ScaledSup (layerCurlScaling A L K N Ω), ‖Z‖ ≤ ρ →
      (∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
        ‖structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z) j b -
          ((towerBlockSumAverage F 1 j (fun l ↦ realPart (ScaledSup.toFun Z l)) b.1 : A) +
            I • (towerBlockSumAverage F 1 j
              (fun l ↦ imaginaryPart (ScaledSup.toFun Z l)) b.1 : A))‖ ≤ C₂ * ‖Z‖ ^ 2) ∧
      ∀ Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
        structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z) = Bd →
        ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
          ‖(towerBlockSumAverage F 1 j (fun l ↦ realPart (ScaledSup.toFun Z l)) b.1 : A) +
            I • (towerBlockSumAverage F 1 j
              (fun l ↦ imaginaryPart (ScaledSup.toFun Z l)) b.1 : A)‖ ≤
            ‖Bd j b‖ + C₂ * ‖Z‖ ^ 2 := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_structureNewCoordC_domain (ι := ι) A L hL
  refine ⟨r / 4, by positivity, 8 * M / r ^ 2, by positivity,
    fun F hF N K Mc _ ϱ Ω hΩ hN hϱ Z hZ ↦ ?_⟩
  obtain ⟨han, h0, hbd⟩ := H F hF N K Mc ϱ Ω hΩ hN hϱ
  have hrem := norm_sub_sub_fderiv_zero_le hr han hbd (ρ := ‖Z‖) hZ le_rfl (x := Z) (y := 0)
    (by rw [norm_zero]; exact norm_nonneg Z)
  have hz : structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (retainedBonds L N K Ω)
      (ScaledSup.toFun (0 : ScaledSup (layerCurlScaling A L K N Ω))) = 0 := by
    rw [ScaledSup.toFun_zero]
    exact h0
  simp only [hz, sub_zero] at hrem
  rw [fderiv_structureNewCoordC_one_layer A F N K Ω (retainedBonds L N K Ω) Z] at hrem
  have hpi : ∀ (f : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
      (b : retainedBonds L N K Ω j), ‖f j b‖ ≤ ‖f‖ := fun f j b ↦
    (norm_le_pi_norm (f j) b).trans (norm_le_pi_norm f j)
  have hrow : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
      ‖structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z) j b -
        ((towerBlockSumAverage F 1 j (fun l ↦ realPart (ScaledSup.toFun Z l)) b.1 : A) +
          I • (towerBlockSumAverage F 1 j
            (fun l ↦ imaginaryPart (ScaledSup.toFun Z l)) b.1 : A))‖ ≤
        8 * M / r ^ 2 * ‖Z‖ ^ 2 := fun j b ↦
    (hpi (structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) (ScaledSup.toFun Z) -
          fun (j' : Fin (K + 1)) (b' : retainedBonds L N K Ω j') ↦
            ((towerBlockSumAverage F 1 j' (fun l ↦ realPart (ScaledSup.toFun Z l)) b'.1 : A) +
              I • (towerBlockSumAverage F 1 j'
                (fun l ↦ imaginaryPart (ScaledSup.toFun Z l)) b'.1 : A))) j b).trans
      (hrem.trans (le_of_eq (by ring)))
  refine ⟨hrow, fun Bd hB j b ↦ ?_⟩
  have h := hrow j b
  rw [hB] at h
  exact (norm_le_insert' _ (Bd j b)).trans (add_le_add le_rfl ((norm_sub_rev _ _).trans_le h))

end LatticeGauge
