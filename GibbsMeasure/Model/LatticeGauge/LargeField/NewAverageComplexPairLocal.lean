/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPair
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNewAverage
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.ProjectionInvariant

/-!
# The Cauchy estimate of the pair chart, localised to the double block

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed
(the statements here are at the fields `e^{iY}` with `Y` small and complex on the double block).
T. Bałaban, CMP 98 (1985) 17, §D: the first paragraph ("the definition
of `(Ū₁^k)_c` involves only the gauge fields `U_{1,b}`, `U_{0,b}` at bonds
`b ⊂ B^k(c₋) ∪ B^k(c₊)`) and (139)–(140), the form `Q″|A|` of the remainder of the linear part.
Part (a3) of the witness chain of D3 in the LOCALISED form that (139) needs (D3 itself, the bundle
`IsStepChartAt`, is compiled in `LargeField/StepChartAt` with its witness).

* `stepNewAverageUnits_contourFamily_congr_doubleBlockLinks`: one step of the new averages on the
  print's contours (`contourFamily`, CMP 109 (0.4)) at `c` reads the background AND the field only
  on the double block `B(c₋) ∪ B(c₊)` (`LargeField.doubleBlockLinks`).
* `exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le`: the derivatives
  at `z = 0` of the pair chart `z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` at
  `Y` and at `0`, applied to `w`, differ by at most `(8 / r²) ρ ∑_{b ∈ B(c₋) ∪ B(c₊)} ‖w_b‖` when
  every link of `Y` on the double block has norm at most `ρ ≤ r / 4`.

NOT reached here: the gauge step of (139) (the background moved to the comb gauge of the double
block, where `Y` is bounded by the plaquettes) and D3 itself.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **One step of the new averages on the print's contours reads the background and the field
only on the double block** (CMP 98 §D, first paragraph: `(Ū₁)_c` "involves only the gauge fields
`U_{1,b}`, `U_{0,b}` at bonds `b ⊂ B(c₋) ∪ B(c₊)`"; CMP 109 (0.4) for the contours). If two
backgrounds and two fields agree on `LargeField.doubleBlockLinks L M c`, the steps at `c` agree:
the block average reads the two blocks of `c` and the axial contours from a block centre stay in
that block. -/
theorem stepNewAverageUnits_contourFamily_congr_doubleBlockLinks {M : ℕ} [NeZero M]
    {V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l ∈ LargeField.doubleBlockLinks L M c, V₀ l = V₀' l ∧ V l = V' l) :
    stepNewAverageUnits contourFamily L M V₀ V c =
      stepNewAverageUnits contourFamily L M V₀' V' c := by
  refine stepNewAverageUnits_apply_congr contourFamily (fun l hl ↦ (h l ?_).2)
    fun z hz n hn Γ hΓ l hl ↦ h l ?_
  · have h' := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h'
  · obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · exact ⟨Or.inl hb.1, Or.inl hb.2⟩
    · exact ⟨Or.inr hb.1, Or.inr hb.2⟩

variable (A L) in
/-- **The Cauchy estimate of the linear part of the pair chart, localised to the double block**
(the second half of CMP 98 (139), `|Q″(V₀) A| ≤ C₁′ L² α₀ Q″|A|`, with `Q″` of (140), BEFORE the
gauge step: the background enters through the sup of its links on the double block). AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀`
with the plaquette bound (109); the regular-background form is owed — the backgrounds here are
`e^{iY}` with `Y` small on the double block (complex), not the regular backgrounds of the print.
WEAKER THAN THE PRINT IN THE CONSTANT: `8 / r²` depends on `d`, `L` and the algebra `A` through the
radius `r` of `exists_analyticOnNhd_norm_le_stepNewAverageUnits_pairChart` (a READING of "depend on
d and L only", review RV117 B2); the factor `L^{-d}` of (140) is absorbed in it. For the print's
contours (`contourFamily`) there is `r > 0` such that on every torus, at every coarse link `c`, for
every `Y` whose links on the double block `B(c₋) ∪ B(c₊)` have norm at most `ρ ≤ r / 4` and every
direction `w`, the derivatives at `z = 0` of
`z ↦ -i log (S(e^{iY}, e^{iz} e^{iY})_c S(e^{iY}, e^{iY})_c⁻¹)` at `Y` and at `0`, applied to `w`,
differ by at most `(8 / r²) ρ ∑_{b ∈ B(c₋) ∪ B(c₊)} ‖w_b‖`. -/
theorem exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_sub_apply_le :
    ∃ r > 0, ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
      (Y : LatticeLink (ι → ZMod (L * M)) ι → A) (ρ : ℝ), 0 ≤ ρ → ρ ≤ r / 4 →
      (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ ρ) →
      ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
      ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
            (expField z * expField Y) c *
            (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
          0 w -
        fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField 0)
            (expField z * expField 0) c *
            (stepNewAverageUnits contourFamily L M (expField 0) (expField 0) c)⁻¹ : Aˣ) : A)))
          0 w‖ ≤
        8 / r ^ 2 * ρ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
  obtain ⟨r, hr, H⟩ := exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_le (ι := ι) A
    contourFamily L isContourChoice_contourFamily
    fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ
  refine ⟨r, hr, fun M _ c Y ρ hρ0 hρ hY w ↦ ?_⟩
  classical
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A),
      ∀ v l, P v l = if l ∈ LargeField.doubleBlockLinks L M c then v l else 0 :=
    ⟨ContinuousLinearMap.pi fun l ↦
      if l ∈ LargeField.doubleBlockLinks L M c then ContinuousLinearMap.proj l else 0,
      fun v l ↦ by
        by_cases hl : l ∈ LargeField.doubleBlockLinks L M c <;> simp [hl]⟩
  have hPP : ∀ v, P (P v) = P v := fun v ↦ funext fun l ↦ by
    rw [hP, hP]
    split_ifs <;> rfl
  have hPl : ∀ v, ∀ l ∈ LargeField.doubleBlockLinks L M c, v l = P v l := fun v l hl ↦ by
    simp [hP, hl]
  have hexp : ∀ (Y₁ Y₂ : LatticeLink (ι → ZMod (L * M)) ι → A)
      (l : LatticeLink (ι → ZMod (L * M)) ι), Y₁ l = Y₂ l → expField Y₁ l = expField Y₂ l :=
    fun Y₁ Y₂ l h ↦ Units.ext (by rw [coe_expField, coe_expField, h])
  have hf : ∀ Y₁ z : LatticeLink (ι → ZMod (L * M)) ι → A,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y₁)
          (expField z * expField Y₁) c *
          (stepNewAverageUnits contourFamily L M (expField Y₁) (expField Y₁) c)⁻¹ : Aˣ) : A)) =
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField (P Y₁))
          (expField (P z) * expField (P Y₁)) c *
          (stepNewAverageUnits contourFamily L M (expField (P Y₁)) (expField (P Y₁)) c)⁻¹ :
            Aˣ) : A)) := fun Y₁ z ↦ by
    have hY₁ : ∀ l ∈ LargeField.doubleBlockLinks L M c, expField Y₁ l = expField (P Y₁) l :=
      fun l hl ↦ hexp _ _ l (hPl Y₁ l hl)
    have hz : ∀ l ∈ LargeField.doubleBlockLinks L M c, expField z l = expField (P z) l :=
      fun l hl ↦ hexp _ _ l (hPl z l hl)
    rw [stepNewAverageUnits_contourFamily_congr_doubleBlockLinks (V₀ := expField Y₁)
        (V := expField z * expField Y₁) (V₀' := expField (P Y₁))
        (V' := expField (P z) * expField (P Y₁))
        fun l hl ↦ ⟨hY₁ l hl, by rw [Pi.mul_apply, Pi.mul_apply, hY₁ l hl, hz l hl]⟩,
      stepNewAverageUnits_contourFamily_congr_doubleBlockLinks (V₀ := expField Y₁)
        (V := expField Y₁) (V₀' := expField (P Y₁)) (V' := expField (P Y₁))
        fun l hl ↦ ⟨hY₁ l hl, hY₁ l hl⟩]
  have hPY : ‖P Y‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0).2 fun l ↦ by
    rw [hP]
    split_ifs with hl
    · exact hY l hl
    · rw [norm_zero]
      exact hρ0
  have hsum : 0 ≤ ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hPw : ‖P w‖ ≤ ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
    (pi_norm_le_iff_of_nonneg hsum).2 fun l ↦ by
      rw [hP]
      split_ifs with hl
      · exact Finset.single_le_sum (f := fun l ↦ ‖w l‖) (fun _ _ ↦ norm_nonneg _) hl
      · rw [norm_zero]
        exact hsum
  have key := norm_fderiv_zero_apply_sub_le_of_forall_eq_map
    (f := fun (Y₁ z : LatticeLink (ι → ZMod (L * M)) ι → A) ↦
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y₁)
          (expField z * expField Y₁) c *
          (stepNewAverageUnits contourFamily L M (expField Y₁) (expField Y₁) c)⁻¹ : Aˣ) : A)))
    P hPP hf (by positivity) (fun Y' hY' ↦ H M c Y' hY') hPY hρ w
  exact key.trans (mul_le_mul_of_nonneg_left hPw (by positivity))

end LatticeGauge
