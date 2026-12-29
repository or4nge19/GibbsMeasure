/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanNearOne

/-!
# The logarithm of the averaged contour variable (0.11) from a link bound: CMP 99a (1.71)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), (1.71), PDF p. 88: "Using (130) and (1.69) we obtain
`|(1/i) log(R̄ⁿ_{0,x_{n+1}} Ū̄₁ⁿ)(Γ_{x_{n+1},x})| ≦ |Q_n(U₀,ηA)|(Γ_{x_{n+1},x}) +
O((|Q_n(U₀,ηA)|(Γ_{x_{n+1},x}))²) < 2B₁(α₀+α₁)L^{n−j}dL + O((2B₁(α₀+α₁)L^{n−j}dL)²) ≦
4dB₁(α₀+α₁)L^{n+1−j}` for `α₀ + α₁` sufficiently small", at the averaged contour variable of
CMP 109 (0.11), PDF p. 253, at the unit background (`R̄₀ = 1`).

**A REDUCTION; its premise, named first, is the link bound `‖U(b) - 1‖ ≤ ε` of the field on the
links of the contours.** In the print that bound is (1.69) (PDF p. 88: "`U₁ = e^{iηA}`,
`|A| < B₁(α₀+α₁)(L^jη)⁻¹` on `Ω_j`", the inductive hypothesis of the proof, from (1.33), (1.34),
(1.66) at `k - 1`) carried to the level `n` by CMP 98 (130) (the linear term `Q_n` of the
averages (0.12)); neither is composed here. Weaker than the print, said first: the field is an
arbitrary `SU(n)`-valued field on a torus (the averages (0.12) are not composed); the linear term
is the average of the logarithms of the contour transports, not identified with the averaged path
sums `Q_n`; the constants `C`, `ρ` are existential (the print's "sufficiently small").

* `LatticeGauge.exists_norm_localLog_specialUnitaryContourLieMean_le`: there are `C ≥ 0` and
  `ρ > 0`, depending on `n`, `d` and `L` only, such that on every torus, at every site `y` and
  every block offset `q`, if the links of the contours of `q` from `y` are within `ε ≥ 0` of `1`
  and `d L ε < ρ`, then the family of contour transports lies in the domain of the mean in
  `sl(n, ℂ)` (the averaged contour variable is the mean, not its fallback), and its logarithm
  `log T` has `exp (log T) = T`, differs from the average of the contour logarithms by at most
  `C (d L ε)²`, and has `‖log T‖ ≤ 2 d L ε`: the print's `|Q| + O(|Q|²) ≤ 2 · (bound of the
  linear term)`, with `ε` in the place of the print's link bound `2B₁(α₀+α₁)L^{n−j}` and the
  contour length `d L` of `length_le_of_mem_contourFamily`.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  [Nonempty n] {L : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION: its premise, named first, is the link bound `‖U(b) - 1‖ ≤ ε` on the links of the
contours, in the print (1.69) carried to the level by CMP 98 (130) (CMP 99a PDF p. 88), not
composed here. Weaker than the print: an arbitrary `SU(n)`-valued field on a torus (the averages
(0.12) are not composed); the linear term is the average of the contour logarithms, not the
averaged path sums `Q_n`; existential constants. **CMP 99a (1.71) at the averaged contour variable
(0.11)** (PDF p. 88; CMP 109 (0.11), PDF p. 253): there are `C ≥ 0` and `ρ > 0`, chosen before the
torus, the field, the site and the offset (they depend on `n`, `d`, `L` only), such that if the
links of the contours of the offset `q ∈ blockOffsets L` from `y` are within `ε ≥ 0` of `1` and
`d L ε < ρ`, then the contour transports lie in the domain of the mean in `sl(n, ℂ)` (the averaged
contour variable `T` is the mean), `exp (log T) = T`, `log T` is the average of the contour
logarithms up to `C (d L ε)²`, and `‖log T‖ ≤ 2 d L ε`. The per-offset constants of
`Matrix.exists_mem_lieExpMeanDomain_sl_and_lieExpMean_sl_eq_top` and
`NormedSpace.exists_norm_localLog_lieExpMean_top_le_two_mul_of_norm_sub_one_le` at the index type
`contourFamily q`, summed (`C`) and minimised (`ρ`) over the finitely many offsets. -/
theorem exists_norm_localLog_specialUnitaryContourLieMean_le :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ {N : ℕ}
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (y : ι → ZMod (L * N)), ∀ q ∈ blockOffsets (ι := ι) L, ∀ ε : ℝ, 0 ≤ ε →
      (Fintype.card ι * L : ℝ) * ε < ρ →
      (∀ Γ ∈ contourFamily q, ∀ l ∈ pathLinks (Pi.single · 1) y Γ,
        ‖((U l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε) →
      (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
          (specialUnitaryContourLieMean U y q : Matrix n n ℂ)) =
        (specialUnitaryContourLieMean U y q : Matrix n n ℂ) ∧
      ‖localLog ℂ (Matrix n n ℂ) (specialUnitaryContourLieMean U y q : Matrix n n ℂ) -
          (Fintype.card (contourFamily q) : ℂ)⁻¹ • ∑ Γ : contourFamily q,
            localLog ℂ (Matrix n n ℂ) ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
        C * ((Fintype.card ι * L : ℝ) * ε) ^ 2 ∧
      ‖localLog ℂ (Matrix n n ℂ) (specialUnitaryContourLieMean U y q : Matrix n n ℂ)‖ ≤
        2 * ((Fintype.card ι * L : ℝ) * ε) := by
  have h1 := fun q : ι → ℤ ↦
    haveI : Nonempty (contourFamily q) := ⟨⟨_, axialWord_mem_contourFamily q⟩⟩
    Matrix.exists_mem_lieExpMeanDomain_sl_and_lieExpMean_sl_eq_top (n := n)
      (ι := contourFamily q)
  have h2 := fun q : ι → ℤ ↦
    haveI : Nonempty (contourFamily q) := ⟨⟨_, axialWord_mem_contourFamily q⟩⟩
    NormedSpace.exists_norm_localLog_lieExpMean_top_le_two_mul_of_norm_sub_one_le
      (B := Matrix n n ℂ) (ι := contourFamily q)
  choose ρ₁ hρ₁ hP₁ using h1
  choose C₂ ρ₂ hC₂ hρ₂ hP₂ using h2
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ q ∈ blockOffsets (ι := ι) L, ρ ≤ ρ₁ q ∧ ρ ≤ ρ₂ q := by
    rcases (blockOffsets (ι := ι) L).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q₀, -, hq₀⟩ :=
        (blockOffsets (ι := ι) L).exists_min_image (fun q ↦ min (ρ₁ q) (ρ₂ q)) h
      exact ⟨min (ρ₁ q₀) (ρ₂ q₀), lt_min (hρ₁ q₀) (hρ₂ q₀), fun q hq ↦
        ⟨(hq₀ q hq).trans (min_le_left _ _), (hq₀ q hq).trans (min_le_right _ _)⟩⟩
  refine ⟨∑ q ∈ blockOffsets (ι := ι) L, C₂ q, ρ, Finset.sum_nonneg fun q _ ↦ hC₂ q, hρ,
    fun {N} U y q hq ε hε hερ hU ↦ ?_⟩
  have : Nonempty (contourFamily q) := ⟨⟨_, axialWord_mem_contourFamily q⟩⟩
  have hFσ : ∀ Γ : contourFamily q,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ (Fintype.card ι * L : ℝ) * ε := by
    intro Γ
    have hlen : ((Γ : List (ι × Bool)).length : ℝ) ≤ (Fintype.card ι * L : ℝ) := by
      exact_mod_cast length_le_of_mem_contourFamily hq Γ.2
    refine (norm_pathHolonomy_sub_one_le (U := toUnitaryField U) (e := (Pi.single · 1))
      (x := y) (w := (Γ : List (ι × Bool))) fun l hl ↦ hU Γ Γ.2 l hl).trans ?_
    exact mul_le_mul_of_nonneg_right hlen hε
  have hdet : ∀ Γ : contourFamily q,
      (((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ)).det = 1 := fun Γ ↦
    (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U y Γ)).2
  obtain ⟨hdom, hsl⟩ := hP₁ q _ hdet fun Γ ↦
    (hFσ Γ).trans_lt (hερ.trans_le (hρle q hq).1)
  obtain ⟨-, hexp, hrem, hle⟩ := hP₂ q _ (hερ.trans_le (hρle q hq).2) _ hFσ
  have hT : (specialUnitaryContourLieMean U y q : Matrix n n ℂ) =
      lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) (fun Γ : contourFamily q ↦
        ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ)) :=
    (coe_specialUnitaryContourLieMean_of_mem hdom).trans hsl
  rw [hT]
  refine ⟨hdom, hexp, hrem.trans ?_, hle⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ hC₂ q) hq) (sq_nonneg _)

end LatticeGauge
