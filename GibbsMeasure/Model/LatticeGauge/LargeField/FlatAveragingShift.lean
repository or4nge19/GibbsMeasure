/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingRowRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseShift
public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseConstants

/-!
# The averaging estimates of the localized maps on the constant frame

YM3/YM3_main.tex @5d883a6: on "the constant frame of height `k`: all its regions through level
`k` are the torus, and its terminal region is empty … Thus all constraint rows have level `k`, their
weights are `1`, and the bare spacing is `η_k`" (L39373–39377), the averaging estimates of
Proposition I-87-84 (hypotheses (i)–(ii) of `sec:nonlinear-response`, L26244–26271) for the
localized maps (L32906–32952, "the averaging, action and transpose estimates of I-87-84 apply with
their existing constants"), at the shift maps `shiftResponseMaps` (II-51-35).

* `layer_constantFrame`, `reducedRows_constantFrame_level`, `bondPosition_constantFrame_level`:
  every bare site has layer `k`, every row and every bond top has carrier level `0` (spacing `1`);
* `norm_le_supNorm_constantFrame`: there the sup norm of `sec:nonlinear-response` dominates the
  ambient sup norm;
* `constantFrame_averaging_estimates`: under the gauge datum of eq:regular-piece-potential at
  every row over `Y²(𝖸)`, `‖QA‖ ≤ 2 sup|A|`, `‖𝖢(A)‖ ≤ d C₂ (sup|A|)²` and
  `‖𝖢(A₁) - 𝖢(A₂)‖ ≤ 2d C₂ r sup|A₁ - A₂|` on `sup|A_i| ≤ r < c_av`, and `𝖢` is differentiable on
  `sup|A| < c_av`;
* `shiftResponseMaps_averaging_estimates`: the premises `hQ`, `hCbd`, `hClip`, `hCd` of
  `actualShiftDefined_of_unweighted` at the constructed constants `c_♭ = 36 C_Q L³`,
  `C₂ = 3 C_Q L²`, `c₄ = min {1, c_av/(2L)}`.

These are reductions of I-87-84 to eq:regular-piece-potential at the rows over `Y²(𝖸)` (the gauge
datum; `constantFrame_rowGaugeDatum` gives it from the local natural class); the transpose
estimates `hQT`, `hCT` (eq:actual-average-transpose) are not here.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Frame

variable {L N k : ℕ} [NeZero L] [NeZero N]

/-- On the constant frame of height `k` every bare site has layer `k`. -/
theorem layer_constantFrame (x : BareSite ι L N k) :
    Multiscale.layer k (constantFrame ι L N k) x = k :=
  Nat.findGreatest_eq (by simp [constantFrame])

/-- **The rows of the constant frame have carrier level `0`** (YM3 L39375–39376, "all constraint
rows have level `k`"). -/
theorem reducedRows_constantFrame_level (c : RowIndex (reducedRows L N k (constantFrame ι L N k))) :
    (c.1 : ℕ) = 0 := by
  have hc := c.1.2
  obtain ⟨hret, -⟩ := mem_reducedRows.1 c.2.2
  obtain ⟨hs, -⟩ := mem_retainedBonds.1 hret
  rcases hs with h | h <;>
  · obtain ⟨x, hx, -⟩ := mem_image.1 h
    rw [mem_filter, layer_constantFrame] at hx
    omega

/-- **The bond tops of the constant frame have carrier level `0`.** -/
theorem bondPosition_constantFrame_level
    (b : ↥(innerBonds (Pi.single · 1) (constantFrame ι L N k 0))) :
    ((bondPosition (constantFrame ι L N k) b).1 : ℕ) = 0 := by
  simp only [bondPosition, sitePosition, layer_constantFrame, Nat.sub_self]

/-- The spacing of carrier level `0` is `1`. -/
theorem levelSpacing_zero (L : ℕ) : levelSpacing L 0 = 1 := by
  simp [levelSpacing]

variable (𝔐 t w : ℕ) [NeZero (cubeCount (towerSize L N k) w L k)]
  (Yp : Set (ι → ZMod (cubeCount (towerSize L N k) w L k))) (P : Pair ι n (BareSite ι L N k))

/-- **On the constant frame the sup norm dominates the ambient sup norm**: every bond top has
spacing `1`. -/
theorem norm_le_supNorm_constantFrame
    (A : ↥(innerBonds (Pi.single · 1) (constantFrame ι L N k 0)) → tracelessSubmodule n) :
    ‖A‖ ≤ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A := by
  have hξ : ∀ y, 0 ≤ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).topSpacing y :=
    fun y ↦ (localResponseMaps_topSpacing_pos 𝔐 _ t w Yp P y).le
  refine (pi_norm_le_iff_of_nonneg (ResponseMaps.supNorm_nonneg _ hξ A)).2 fun b ↦ ?_
  have h := (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).mul_norm_le_supNorm hξ A b
  have h1 : (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).topSpacing
      ((localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondTop b) = 1 := by
    change levelSpacing L (bondPosition (constantFrame ι L N k) b).1 = 1
    rw [bondPosition_constantFrame_level, levelSpacing_zero]
  rwa [h1, one_mul] at h

variable [Nonempty n]

open Classical in
/-- **The averaging estimates of the localized maps on the constant frame** (reduction of YM3
I-87-84, hypotheses (i)–(ii) of L26244–26265 without the transposes, to the gauge datum
eq:regular-piece-potential at every row over `Y²(𝖸)`; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`; constants of
prop:flat-complex-averaging, `C₂` the source's `C_var`): if every row `c` over `Y²(𝖸)` (the rows
the localized maps read, L32906–32912) carries a unitary gauge `u` of `𝖣(c)` with
`𝐔^u = e^{iηA'}`, `‖A'‖_∞ < c_av`, then `‖QA‖ ≤ 2 sup|A|`; `‖𝖢(A)‖ ≤ d C₂ (sup|A|)²` for
`sup|A| < c_av`; `‖𝖢(A₁) - 𝖢(A₂)‖ ≤ 2d C₂ r sup|A₁ - A₂|` for `sup|A_i| ≤ r < c_av`; and `𝖢` is
differentiable on `sup|A| < c_av`. -/
theorem constantFrame_averaging_estimates (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L)
    (hgauge : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      IsRowOver (constantFrame ι L N k) (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c →
      ∃ u : (ι → ZMod (towerSize L N (c.1 + (k - c.1)))) → unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) L ∧
        ∀ l ∈ determiningLinks L N c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ P.1 (castLink _ (towerSize L N k) l)) l =
          expField (fun l ↦ ((((L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l) :
    (∀ A, ‖(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).mean A‖ ≤
      2 * (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A) ∧
    (∀ A, (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A <
        flatAveragingRadius (Fintype.card ι) L →
      ‖(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder A‖ ≤
        Fintype.card ι * flatDerivativeConstant (Fintype.card ι) L *
          (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A ^ 2) ∧
    (∀ r < flatAveragingRadius (Fintype.card ι) L, ∀ A₁ A₂,
      (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A₁ ≤ r →
      (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A₂ ≤ r →
      ‖(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder A₁ -
          (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder A₂‖ ≤
        2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * r) *
          (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm (A₁ - A₂)) ∧
    DifferentiableOn ℂ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder
      {A | (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A <
        flatAveragingRadius (Fintype.card ι) L} := by
  choose u A' hA' hloc using hgauge
  have hξ : ∀ y, 0 ≤ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).topSpacing y :=
    fun y ↦ (localResponseMaps_topSpacing_pos 𝔐 _ t w Yp P y).le
  have hS0 := ResponseMaps.supNorm_nonneg
    (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P) hξ
  have hsup := norm_le_supNorm_constantFrame (n := n) 𝔐 t w Yp P
  have hξ1 : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      levelSpacing L c.1 = 1 := fun c ↦ by
    rw [reducedRows_constantFrame_level c, levelSpacing_zero]
  have hRle : ∀ c h A, ‖rowFlatInput (constantFrame ι L N k) c (u c h) A‖ ≤ ‖A‖ := fun c h A ↦ by
    have h := norm_rowFlatInput_le (constantFrame ι L N k) c (u c h) A
    rwa [hξ1, one_mul] at h
  have hC0 := flatDerivativeConstant_nonneg (Fintype.card ι) L
  refine ⟨fun A ↦ ?_, fun A hA ↦ ?_, fun r hr A₁ A₂ h₁ h₂ ↦ ?_, fun A₀ hA₀ ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by linarith [hS0 A])).2 fun c ↦ ?_
    rw [localResponseMaps_mean_apply (constantFrame ι L N k) 𝔐 t w Yp P A c]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hχ), one_smul]
      have h := norm_fderiv_rowConstraint_apply_flat_le (constantFrame ι L N k) hn hd hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ) A (norm_nonneg A)
        fun l _ ↦ norm_innerExtend_apply_le (constantFrame ι L N k) A _
      rw [hξ1, one_mul] at h
      linarith [hsup A]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hχ), zero_smul, norm_zero]
      linarith [hS0 A]
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hC0)
      (sq_nonneg _))).2 fun c ↦ ?_
    rw [localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P A c]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hχ), one_smul]
      refine (norm_rowConstraint_sub_fderiv_flat_le (constantFrame ι L N k) hn hd hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ) A
        ((hRle c hχ A).trans_lt ((hsup A).trans_lt hA))).trans ?_
      gcongr
      exact (hRle c hχ A).trans (hsup A)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hχ), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) (sq_nonneg _)
  · have hr0 : 0 ≤ r := (hS0 A₁).trans h₁
    have hK0 : 0 ≤ 2 * Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * r) *
        (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm (A₁ - A₂) :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hC0 hr0)) (hS0 _)
    refine (pi_norm_le_iff_of_nonneg hK0).2 fun c ↦ ?_
    rw [Pi.sub_apply,
      localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P A₁ c,
      localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P A₂ c]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hχ), one_smul, one_smul]
      refine (norm_rowConstraint_sub_fderiv_flat_sub_le (constantFrame ι L N k) hn hd hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ) hr A₁ A₂
        ((hRle c hχ A₁).trans ((hsup A₁).trans h₁))
        ((hRle c hχ A₂).trans ((hsup A₂).trans h₂))).trans ?_
      rw [← map_sub]
      gcongr
      exact (hRle c hχ _).trans (hsup _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hχ), zero_smul, zero_smul, sub_zero, norm_zero]
      exact hK0
  · refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun c ↦ ?_)
    have e : (fun A ↦ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder A c) =
        fun A ↦ (if IsRowOver (constantFrame ι L N k)
          (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c then (1 : ℂ) else 0) •
          (rowConstraint L N k (constantFrame ι L N k) P.1 A c -
            fderiv ℂ (fun A ↦ rowConstraint L N k (constantFrame ι L N k) P.1 A c) 0 A) :=
      funext fun A ↦ localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P A c
    rw [e]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · simp only [hχ, ↓reduceIte, one_smul]
      exact (differentiableAt_rowConstraint_apply_flat (constantFrame ι L N k) hn hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ)
        ((hRle c hχ A₀).trans_lt ((hsup A₀).trans_lt hA₀))).sub
        (fderiv ℂ (fun A ↦ rowConstraint L N k (constantFrame ι L N k) P.1 A c) 0).differentiableAt
    · simp only [hχ, ↓reduceIte, zero_smul]
      exact differentiableAt_const _

end Frame

section Shift

variable [Nonempty n] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
  [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]

/-- **The averaging premises of `actualShiftDefined_of_unweighted` at the shift maps** (reduction
of YM3 I-87-84 (i)–(ii) without the transposes, at the constant frame of the shift, L39425–39427,
to the gauge datum eq:regular-piece-potential at every row over `Y²(𝖸)`; `#n ≤ 3`,
`1 ≤ d = #ι ≤ 3`, `L ≥ 2`):
at the construction's constructed `c_av = flatAveragingRadius` and `C_var = flatDerivativeConstant`
(read by `responseKernelBound`, `responseConstraintRadius`), the premises `hQ`, `hCbd`, `hClip`,
`hCd` hold with `c_♭ = 36 C_Q L³`, `C₂ = 3 C_Q L²`, `c₄ = min {1, c_av/(2L)}`. -/
theorem shiftResponseMaps_averaging_estimates [Nonempty ι] (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ D.L) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (hgauge : ∀ c : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)),
      IsRowOver (constantFrame ι D.L (towerSize D.L N (K - k)) k)
        (responseTops D.𝔐 (constantFrame ι D.L (towerSize D.L N (K - k)) k) k D.M
          (stepCubes D N K k Y) 2) c →
      ∃ u : (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))) →
          unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) D.L ∧
        ∀ l ∈ determiningLinks D.L (towerSize D.L N (K - k)) c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ (shiftPair D N K k Y P).1
              (castLink _ (towerSize D.L (towerSize D.L N (K - k)) k) l)) l =
          expField (fun l ↦ ((((D.L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l) :
    (∀ A, ‖(shiftResponseMaps D N K k Y P).mean A‖ ≤
      D.responseAverageBound * (shiftResponseMaps D N K k Y P).supNorm A) ∧
    (∀ A, (shiftResponseMaps D N K k Y P).supNorm A < D.responseConstraintRadius →
      ‖(shiftResponseMaps D N K k Y P).meanRemainder A‖ ≤
        D.responseQuadraticBound * (shiftResponseMaps D N K k Y P).supNorm A ^ 2) ∧
    (∀ r ≤ D.responseConstraintRadius / 4, ∀ A₁ A₂,
      (shiftResponseMaps D N K k Y P).supNorm A₁ ≤ r →
      (shiftResponseMaps D N K k Y P).supNorm A₂ ≤ r →
      ‖(shiftResponseMaps D N K k Y P).meanRemainder A₁ -
          (shiftResponseMaps D N K k Y P).meanRemainder A₂‖ ≤
        4 * D.responseQuadraticBound * r * (shiftResponseMaps D N K k Y P).supNorm (A₁ - A₂)) ∧
    DifferentiableOn ℂ (shiftResponseMaps D N K k Y P).meanRemainder
      {A | (shiftResponseMaps D N K k Y P).supNorm A < D.responseConstraintRadius} := by
  obtain ⟨e1, e2, e3, e4⟩ := constantFrame_averaging_estimates (L := D.L)
    (N := towerSize D.L N (K - k)) (k := k) D.𝔐 k D.M (stepCubes D N K k Y)
    (shiftPair D N K k Y P) hn hd hL hgauge
  have hξ : ∀ y, 0 ≤ (shiftResponseMaps D N K k Y P).topSpacing y :=
    fun y ↦ (localResponseMaps_topSpacing_pos D.𝔐 _ k D.M _ _ y).le
  have hS0 := ResponseMaps.supNorm_nonneg (shiftResponseMaps D N K k Y P) hξ
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
  have hQ1 := D.one_le_responseKernelBound
  have hCQ : flatDerivativeConstant (Fintype.card ι) D.L ≤ D.responseKernelBound :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC0 := flatDerivativeConstant_nonneg (Fintype.card ι) D.L
  have hcpos : 0 < flatAveragingRadius (Fintype.card ι) D.L :=
    flatAveragingRadius_pos Fintype.card_pos D.L
  have hc4 : D.responseConstraintRadius < flatAveragingRadius (Fintype.card ι) D.L := by
    have h1 : D.responseConstraintRadius ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L) :=
      min_le_right _ _
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hd3 : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
  have hL2 : (1 : ℝ) ≤ (D.L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hL3 : (1 : ℝ) ≤ (D.L : ℝ) ^ 3 := one_le_pow₀ hL1
  refine ⟨fun A ↦ (e1 A).trans ?_, fun A hA ↦ (e2 A (hA.trans hc4)).trans ?_,
    fun r hr A₁ A₂ h₁ h₂ ↦ ?_, e4.mono fun A hA ↦ lt_trans hA hc4⟩
  · refine mul_le_mul_of_nonneg_right ?_ (hS0 A)
    unfold ConstructionData.responseAverageBound
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold ConstructionData.responseQuadraticBound
    have : (Fintype.card ι : ℝ) * flatDerivativeConstant (Fintype.card ι) D.L ≤
        3 * D.responseKernelBound := by nlinarith
    nlinarith
  · have hr0 : 0 ≤ r := (hS0 A₁).trans h₁
    have hc4' : r < flatAveragingRadius (Fintype.card ι) D.L := by
      have := D.responseConstraintRadius_pos
      linarith
    refine (e3 r hc4' A₁ A₂ h₁ h₂).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hS0 _)
    unfold ConstructionData.responseQuadraticBound
    have : (Fintype.card ι : ℝ) * flatDerivativeConstant (Fintype.card ι) D.L ≤
        3 * D.responseKernelBound := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 this) hr0, mul_nonneg (mul_nonneg
      (by linarith : (0 : ℝ) ≤ D.responseKernelBound) hr0) (sub_nonneg.2 hL2)]

end Shift

end LatticeGauge.LargeField
