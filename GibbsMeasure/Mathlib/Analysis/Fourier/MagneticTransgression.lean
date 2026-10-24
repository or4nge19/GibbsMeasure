/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAveragingRegulator
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticJetRing

/-!
# The regulator transgression of the truncated magnetic calculus

Along the segment `W_t = (1 - t) W₀ + t W₁` (`Jet.segment`) between two infrared families, the
change of a logarithmic determinant is the integral of `Tr_□ (G_t ⋆ (W₁ - W₀))₂`,
`G_t = (H + W_t)⁻¹_⋆` (`regulatorTransgression`). In the natural norm of [CA] §10.6:

* `IsNatAdmissible.segment`: **natural admissibility is convex**: `W_t` is naturally admissible
  with the common constants `(γ, C_v, C₁)` of `W₀`, `W₁`, for `0 ≤ t ≤ 1` ([CA] proof of Lemma
  regulator-change, interpolation);
* `norm_traceCell_star_sub_le`: `|Tr_□ (G ⋆ (W₁ - W₀))₂| ≤ 6 C_G C₁ F²` for `G` bounded between
  `J` and `J` with constant `C_G`;
* `norm_regulatorTransgression_le`: **the regulator transgression estimate**
  `|𝒯₂| ≤ 6 C_G C₁ F²`, `C_G = invConst d γ⁻¹ (C_H + C_v)`, for quasi-periodic smooth jets.

* `coarseLogDetTransgression`, `norm_coarseLogDetTransgression_le`: **the coarse determinant
  transgression** `𝔏₂ = ∫₀¹ Tr_□ ((B⁰ + tD)⁻¹_⋆ ⋆ D)₂ dt` from the degree-zero part `B⁰` of a
  jet `B` to `B` (`D` its part of positive degree), bounded by `2 ‖p‖₁ C_M C_B F²` when `D` factors
  through the coarse projection `p` (RS10 (4.14), the coarse determinant of `CMP-WB`).

`𝒯₂` is an integral of jets. That it is the difference of the determinant coefficients of two
realised operator families (Jacobi's formula along a realised path and the per-cell limit) is a
separate statement, owed with the identification of Bałaban's Gaussian normaliser (assumption
register §11.2, `CMP-ID`).

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (regulator change) and its proof.
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {θ : ι → ι → ℝ} {J Ji : (ι → ℝ) → Matrix n n ℂ}

/-- The jet `(1 - t) W₀ + t W₁` of the segment from `W₀` to `W₁`. -/
noncomputable def Jet.segment (W₀ W₁ : Jet ι (Matrix n n ℂ)) (t : ℝ) : Jet ι (Matrix n n ℂ) :=
  ((1 - t : ℝ) : ℂ) • W₀ + ((t : ℝ) : ℂ) • W₁

omit [DecidableEq ι] in
theorem Jet.Smooth.segment {W₀ W₁ : Jet ι (Matrix n n ℂ)} (h₀ : W₀.Smooth) (h₁ : W₁.Smooth)
    (t : ℝ) : (Jet.segment W₀ W₁ t).Smooth :=
  (h₀.smul _).add (h₁.smul _)

omit [Fintype ι] [DecidableEq n] in
theorem Jet.QPeriodic.segment {U V : ι → Matrix n n ℂ} {W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (h₀ : W₀.QPeriodic U V) (h₁ : W₁.QPeriodic U V) (t : ℝ) :
    (Jet.segment W₀ W₁ t).QPeriodic U V :=
  ⟨(h₀.1.const_smul _).add (h₁.1.const_smul _), (h₀.2.1.const_smul _).add (h₁.2.1.const_smul _),
    (h₀.2.2.const_smul _).add (h₁.2.2.const_smul _)⟩

omit [DecidableEq ι] in
/-- The trace norm per cell of `J⁻¹ ((1 - t) X + t Y) J⁻¹` is at most the convex combination of
those of `X` and `Y`, for `0 ≤ t ≤ 1`. -/
theorem integral_traceNorm_segment_le (hJic : Continuous Ji) {X Y : (ι → ℝ) → Matrix n n ℂ}
    (hX : Continuous X) (hY : Continuous Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {c : ℝ}
    (hXc : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * X κ * Ji κ) ≤ c)
    (hYc : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * Y κ * Ji κ) ≤ c) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
      Matrix.traceNorm (Ji κ * (((1 - t : ℝ) : ℂ) • X κ + ((t : ℝ) : ℂ) • Y κ) * Ji κ) ≤ c := by
  have hd (G : (ι → ℝ) → Matrix n n ℂ) (hG : Continuous G) :
      IntegrableOn (fun κ ↦ Matrix.traceNorm (Ji κ * G κ * Ji κ)) (brillouinZone ι) :=
    integrableOn_brillouinZone (Matrix.continuous_traceNorm ((hJic.mul hG).mul hJic))
  have hpt (κ : ι → ℝ) :
      Matrix.traceNorm (Ji κ * (((1 - t : ℝ) : ℂ) • X κ + ((t : ℝ) : ℂ) • Y κ) * Ji κ) ≤
        (1 - t) * Matrix.traceNorm (Ji κ * X κ * Ji κ) +
          t * Matrix.traceNorm (Ji κ * Y κ * Ji κ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    refine (Matrix.traceNorm_add_le _ _).trans ?_
    rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  have hP : (0 : ℝ) < ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by positivity
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
        Matrix.traceNorm (Ji κ * (((1 - t : ℝ) : ℂ) • X κ + ((t : ℝ) : ℂ) • Y κ) * Ji κ)
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
          ((1 - t) * Matrix.traceNorm (Ji κ * X κ * Ji κ) +
            t * Matrix.traceNorm (Ji κ * Y κ * Ji κ)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono (hd _ (by fun_prop))
          (((hd X hX).const_mul _).add ((hd Y hY).const_mul _)) hpt) hP.le
    _ = (1 - t) * (((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * X κ * Ji κ)) +
        t * (((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * Y κ * Ji κ)) := by
        rw [integral_add ((hd X hX).const_mul _) ((hd Y hY).const_mul _), integral_const_mul,
          integral_const_mul]
        ring
    _ ≤ (1 - t) * c + t * c :=
        add_le_add (mul_le_mul_of_nonneg_left hXc (by linarith)) (mul_le_mul_of_nonneg_left hYc ht0)
    _ = c := by ring

/-- **Natural admissibility is convex** ([CA] proof of Lemma regulator-change, interpolation): for
`0 ≤ t ≤ 1`, `(1 - t) W₀ + t W₁` is naturally admissible with the common constants of `W₀`,
`W₁`. -/
theorem IsNatAdmissible.segment (hJic : Continuous Ji) {F γ Cv C₁ : ℝ}
    {H W₀ W₁ : Jet ι (Matrix n n ℂ)} (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth)
    (h₀ : IsNatAdmissible J Ji F γ Cv C₁ H W₀) (h₁ : IsNatAdmissible J Ji F γ Cv C₁ H W₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsNatAdmissible J Ji F γ Cv C₁ H (Jet.segment W₀ W₁ t) where
  coercive κ v := by
    have e : H.c₀ κ + (Jet.segment W₀ W₁ t).c₀ κ =
        ((1 - t : ℝ) : ℂ) • (H.c₀ κ + W₀.c₀ κ) + ((t : ℝ) : ℂ) • (H.c₀ κ + W₁.c₀ κ) := by
      simp only [Jet.segment, Jet.add_c₀, Jet.smul_c₀, smul_add]
      rw [add_add_add_comm, ← add_smul]
      push_cast
      rw [sub_add_cancel, one_smul]
    have hre (a : ℝ) (M : Matrix n n ℂ) :
        RCLike.re (Star.star v ⬝ᵥ ((((a : ℝ) : ℂ) • M) *ᵥ v)) =
          a * RCLike.re (Star.star v ⬝ᵥ (M *ᵥ v)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact Complex.re_ofReal_mul a _
    rw [e, Matrix.add_mulVec, dotProduct_add, map_add, hre, hre]
    have c₀ := h₀.coercive κ v
    have c₁ := h₁.coercive κ v
    nlinarith
  bounded := by
    obtain ⟨a₀, a₁, a₂⟩ := h₀.bounded
    obtain ⟨b₀, b₁, b₂⟩ := h₁.bounded
    have hn (s : ℝ) (hs : 0 ≤ s) : ‖((s : ℝ) : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs]
    have h1t : 0 ≤ 1 - t := by linarith
    have key {N : ℕ} {C : ℝ} {Y Z : (ι → ℝ) → Matrix n n ℂ} (hY : ContDiff ℝ ∞ Y)
        (hZ : ContDiff ℝ ∞ Z) (hYb : SandwichBound Ji Ji N C Y)
        (hZb : SandwichBound Ji Ji N C Z) :
        SandwichBound Ji Ji N C fun κ ↦ ((1 - t : ℝ) : ℂ) • Y κ + ((t : ℝ) : ℂ) • Z κ := by
      have h := SandwichBound.add (hY.const_smul _) (hZ.const_smul _)
        (hYb.smul hY ((1 - t : ℝ) : ℂ)) (hZb.smul hZ ((t : ℝ) : ℂ))
      rw [hn _ h1t, hn _ ht0, ← add_mul, sub_add_cancel, one_mul] at h
      exact h
    exact ⟨key hW₀s.1 hW₁s.1 a₀ b₀, key hW₀s.2.1 hW₁s.2.1 a₁ b₁, key hW₀s.2.2 hW₁s.2.2 a₂ b₂⟩
  traceNorm_c₀ := integral_traceNorm_segment_le hJic hW₀s.1.continuous hW₁s.1.continuous ht0 ht1
    h₀.traceNorm_c₀ h₁.traceNorm_c₀
  traceNorm_c₁ := integral_traceNorm_segment_le hJic hW₀s.2.1.continuous hW₁s.2.1.continuous
    ht0 ht1 h₀.traceNorm_c₁ h₁.traceNorm_c₁
  traceNorm_c₂ := integral_traceNorm_segment_le hJic hW₀s.2.2.continuous hW₁s.2.2.continuous
    ht0 ht1 h₀.traceNorm_c₂ h₁.traceNorm_c₂

/-- **The regulator transgression** `𝒯₂ = ∫₀¹ Tr_□ (G_t ⋆ (W₁ - W₀))₂ dt`,
`G_t = (H + (1 - t) W₀ + t W₁)⁻¹_⋆`: the jet integral of the change of infrared regulator in a
logarithmic determinant. It is an integral of jets; that it is a difference of determinant
coefficients is a separate statement on realised operator families. -/
noncomputable def regulatorTransgression (θ : ι → ι → ℝ) (H W₀ W₁ : Jet ι (Matrix n n ℂ)) : ℂ :=
  ∫ t in (0 : ℝ)..1, traceCell (star θ (starInv θ (H + Jet.segment W₀ W₁ t)) (W₁ - W₀)).c₂

/-- **The integrand of the regulator transgression** in the natural norm: for `G` bounded between
`J` and `J` with constant `C_G` and `D = W₁ - W₀` with trace norms per cell at most `2 C₁ F^j`,
`|Tr_□ (G ⋆ D)₂| ≤ 6 C_G C₁ F²`, for quasi-periodic jets and antisymmetric `θ`. -/
theorem norm_traceCell_star_sub_le (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1) (hJic : Continuous Ji)
    {U V : ι → Matrix n n ℂ} (hVU : ∀ a, V a * U a = 1) {G W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (hGs : G.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hGq : G.QPeriodic U V)
    (hW₀q : W₀.QPeriodic U V) (hW₁q : W₁.QPeriodic U V) {CG C₁ : ℝ}
    (hG : G.SandwichBounded J J F CG) (hW₀ : ∀ j : Fin 3, ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * (![W₀.c₀, W₀.c₁, W₀.c₂] j) κ * Ji κ) ≤
        C₁ * F ^ (j : ℕ))
    (hW₁ : ∀ j : Fin 3, ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * (![W₁.c₀, W₁.c₁, W₁.c₂] j) κ * Ji κ) ≤
        C₁ * F ^ (j : ℕ)) :
    ‖traceCell (star θ G (W₁ - W₀)).c₂‖ ≤ 6 * CG * C₁ * F ^ 2 := by
  have hDs : (W₁ - W₀).Smooth := hW₁s.sub hW₀s
  have hDq : (W₁ - W₀).QPeriodic U V := hW₁q.sub hW₀q
  rw [traceCell_star_comm_of_qPeriodic hθ hVU hGs hDs hGq hDq,
    traceCell_star_c₂_of_qPeriodic hθ hVU hDs hGs hDq hGq]
  have hCG : 0 ≤ CG := hG.1.nonneg
  have hc₀ : Continuous fun κ ↦ W₁.c₀ κ - W₀.c₀ κ := hW₁s.1.continuous.sub hW₀s.1.continuous
  have hc₁ : Continuous fun κ ↦ W₁.c₁ κ - W₀.c₁ κ :=
    hW₁s.2.1.continuous.sub hW₀s.2.1.continuous
  have hc₂ : Continuous fun κ ↦ W₁.c₂ κ - W₀.c₂ κ :=
    hW₁s.2.2.continuous.sub hW₀s.2.2.continuous
  have hJW {Y : (ι → ℝ) → Matrix n n ℂ} (hY : Continuous Y) :
      Continuous fun κ ↦ Ji κ * Y κ * Ji κ :=
    (hJic.mul hY).mul hJic
  have hdiff {Y Z : (ι → ℝ) → Matrix n n ℂ} (hY : Continuous Y) (hZ : Continuous Z) {c : ℝ}
      (hYc : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * Y κ * Ji κ) ≤ c)
      (hZc : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * Z κ * Ji κ) ≤ c) :
      ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * (Y κ - Z κ) * Ji κ) ≤ 2 * c := by
    simp only [mul_sub, sub_mul]
    refine (integral_traceNorm_sub_le (hJW hY) (hJW hZ)).trans ?_
    linarith
  have t₀ : ‖traceCell fun κ ↦ (W₁ - W₀).c₀ κ * G.c₂ κ‖ ≤ CG * F ^ 2 * (2 * C₁) := by
    refine (norm_traceCell_mul_le hc₀ hJ hJ' hJic hG.2.2.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCG (sq_nonneg F))
    simpa using hdiff hW₁s.1.continuous hW₀s.1.continuous (hW₁ 0) (hW₀ 0)
  have t₁ : ‖traceCell fun κ ↦ (W₁ - W₀).c₁ κ * G.c₁ κ‖ ≤ CG * F * (2 * (C₁ * F)) := by
    refine (norm_traceCell_mul_le hc₁ hJ hJ' hJic hG.2.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCG hF)
    simpa using hdiff hW₁s.2.1.continuous hW₀s.2.1.continuous (hW₁ 1) (hW₀ 1)
  have t₂ : ‖traceCell fun κ ↦ (W₁ - W₀).c₂ κ * G.c₀ κ‖ ≤ CG * (2 * (C₁ * F ^ 2)) := by
    refine (norm_traceCell_mul_le hc₂ hJ hJ' hJic hG.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCG
    simpa using hdiff hW₁s.2.2.continuous hW₀s.2.2.continuous (hW₁ 2) (hW₀ 2)
  rw [traceCell_add
    (F := fun κ ↦ (W₁ - W₀).c₀ κ * G.c₂ κ + (W₁ - W₀).c₁ κ * G.c₁ κ)
    (G := fun κ ↦ (W₁ - W₀).c₂ κ * G.c₀ κ)
    ((hDs.1.continuous.mul hGs.2.2.continuous).add (hDs.2.1.continuous.mul hGs.2.1.continuous))
    (hDs.2.2.continuous.mul hGs.1.continuous),
    traceCell_add (F := fun κ ↦ (W₁ - W₀).c₀ κ * G.c₂ κ)
    (G := fun κ ↦ (W₁ - W₀).c₁ κ * G.c₁ κ) (hDs.1.continuous.mul hGs.2.2.continuous)
    (hDs.2.1.continuous.mul hGs.2.1.continuous)]
  calc ‖traceCell (fun κ ↦ (W₁ - W₀).c₀ κ * G.c₂ κ) +
        traceCell (fun κ ↦ (W₁ - W₀).c₁ κ * G.c₁ κ) +
        traceCell (fun κ ↦ (W₁ - W₀).c₂ κ * G.c₀ κ)‖
      ≤ CG * F ^ 2 * (2 * C₁) + CG * F * (2 * (C₁ * F)) + CG * (2 * (C₁ * F ^ 2)) :=
        (norm_add₃_le).trans (add_le_add (add_le_add t₀ t₁) t₂)
    _ = 6 * CG * C₁ * F ^ 2 := by ring

/-- **The regulator transgression estimate** (RS7 §7.1): for `W₀`, `W₁` naturally admissible
for `H` with common constants `(γ, C_v, C₁)`, `H` bounded with constant `C_H`, quasi-periodic
smooth jets and antisymmetric `θ` with `|θ_{ab}| ≤ F`,
`|𝒯₂| ≤ 6 C_G C₁ F²`, `C_G = invConst d γ⁻¹ (C_H + C_v)`. -/
theorem norm_regulatorTransgression_le (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ a b, |θ a b| ≤ F) (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1)
    (hJh : ∀ κ, (J κ).IsHermitian) (hJic : Continuous Ji) {U V : ι → Matrix n n ℂ}
    (hVU : ∀ a, V a * U a = 1) (hUV : ∀ a, U a * V a = 1) {H W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (hHs : H.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hHq : H.QPeriodic U V)
    (hW₀q : W₀.QPeriodic U V) (hW₁q : W₁.QPeriodic U V) {γ Cv C₁ CH : ℝ} (hγ : 0 < γ)
    (hH : H.SandwichBounded Ji Ji F CH) (hW₀ : IsNatAdmissible J Ji F γ Cv C₁ H W₀)
    (hW₁ : IsNatAdmissible J Ji F γ Cv C₁ H W₁) :
    ‖regulatorTransgression θ H W₀ W₁‖ ≤
      6 * invConst (Fintype.card ι) γ⁻¹ (CH + Cv) * C₁ * F ^ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 6 * invConst (Fintype.card ι) γ⁻¹ (CH + Cv) * C₁ * F ^ 2)
    (f := fun t ↦ traceCell (star θ (starInv θ (H + Jet.segment W₀ W₁ t)) (W₁ - W₀)).c₂)
    (fun t ht ↦ ?_)
  · simpa [regulatorTransgression] using h
  rw [Set.uIoc_of_le zero_le_one] at ht
  obtain ⟨ht0, ht1⟩ := ht
  have hWs := hW₀s.segment hW₁s t
  have hW := hW₀.segment hJic hW₀s hW₁s hW₁ ht0.le ht1
  obtain ⟨hu, hi⟩ := hW.isUnit_and_sandwichBound hJ hJ' hJh hγ
  have ha : (H + Jet.segment W₀ W₁ t).Smooth := hHs.add hWs
  have hb := Jet.SandwichBounded.starInv (θ := θ) hJ hJ' hF hθF ha hu hi
    (hH.add hHs hWs hW.bounded)
  have hGq := (hHq.add (hW₀q.segment hW₁q t)).starInv (θ := θ) hVU hUV ha hu
  refine norm_traceCell_star_sub_le hθ hF hJ hJ' hJic hVU (ha.starInv hu) hW₀s hW₁s hGq hW₀q
    hW₁q hb (fun j ↦ ?_) (fun j ↦ ?_)
  · fin_cases j
    · simpa using hW₀.traceNorm_c₀
    · simpa using hW₀.traceNorm_c₁
    · simpa using hW₀.traceNorm_c₂
  · fin_cases j
    · simpa using hW₁.traceNorm_c₀
    · simpa using hW₁.traceNorm_c₁
    · simpa using hW₁.traceNorm_c₂

/-! ### The coarse determinant transgression -/

/-- The part of degree zero `⟨B₀, 0, 0⟩` of a jet. -/
def Jet.degreeZeroPart {A : Type*} [Zero A] (B : Jet ι A) : Jet ι A :=
  ⟨B.c₀, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The part of positive degree `⟨0, B₁, B₂⟩` of a jet. -/
def Jet.positiveDegreePart {A : Type*} [Zero A] (B : Jet ι A) : Jet ι A :=
  ⟨fun _ ↦ 0, B.c₁, B.c₂⟩

/-- **The coarse determinant transgression** (RS10 (4.14)):
`∫₀¹ Tr_□ ((B⁰ + t D)⁻¹_⋆ ⋆ D)₂ dt`, `B⁰ = degreeZeroPart B`, `D = positiveDegreePart B`: the
jet integral of the change of `log det` from `B⁰` to `B`. Its identification with a difference
of determinant coefficients of realised operator families is `ID-REAL` (register §11). -/
noncomputable def coarseLogDetTransgression (θ : ι → ι → ℝ) (B : Jet ι (Matrix n n ℂ)) : ℂ :=
  ∫ t in (0 : ℝ)..1, traceCell (star θ (starInv θ (B.degreeZeroPart +
    ((t : ℝ) : ℂ) • B.positiveDegreePart)) B.positiveDegreePart).c₂

omit [DecidableEq ι] in
theorem Jet.Smooth.degreeZeroPart {B : Jet ι (Matrix n n ℂ)} (hB : B.Smooth) :
    B.degreeZeroPart.Smooth :=
  ⟨hB.1, contDiff_const, contDiff_const⟩

omit [DecidableEq ι] in
theorem Jet.Smooth.positiveDegreePart {B : Jet ι (Matrix n n ℂ)} (hB : B.Smooth) :
    B.positiveDegreePart.Smooth :=
  ⟨contDiff_const, hB.2.1, hB.2.2⟩

/-- `|tr X| ≤ ‖P‖₁ ‖X‖` when `X = X P`. -/
theorem norm_trace_le_traceNorm_mul_of_mul_eq {X P : Matrix n n ℂ} (h : X * P = X) :
    ‖Matrix.trace X‖ ≤ Matrix.traceNorm P * ‖X‖ := by
  calc ‖Matrix.trace X‖ = ‖Matrix.trace (P * X)‖ := by
        rw [Matrix.trace_mul_comm, h]
    _ ≤ Matrix.traceNorm P * ‖X‖ := Matrix.norm_trace_mul_le_traceNorm_mul P X

/-- **The coarse determinant transgression estimate** (RS10 (4.14)): if `B₀ ≥ γ₃`, `B` is bounded
(between `1` and `1`) with constant `C_B` at field strength `F ≥ 0`, and the part of positive
degree factors on the right through the projection `p`, then for antisymmetric `θ`, `|θ_{ab}| ≤ F`
and periodic smooth `B`, `|𝔏₂| ≤ 2 ‖p‖₁ C_M C_B F²`, `C_M = invConst d γ₃⁻¹ C_B`. -/
theorem norm_coarseLogDetTransgression_le (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ a b, |θ a b| ≤ F) {B : Jet ι (Matrix n n ℂ)} (hBs : B.Smooth) (hBp : B.Periodic)
    {γ₃ CB : ℝ} (hγ : 0 < γ₃)
    (hgap : ∀ κ (v : n → ℂ), γ₃ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ (B.c₀ κ *ᵥ v)))
    (hB : B.SandwichBounded 1 1 F CB) {p : Matrix n n ℂ}
    (hp₁ : ∀ κ, B.c₁ κ * p = B.c₁ κ) (hp₂ : ∀ κ, B.c₂ κ * p = B.c₂ κ) :
    ‖coarseLogDetTransgression θ B‖ ≤
      2 * Matrix.traceNorm p * invConst (Fintype.card ι) γ₃⁻¹ CB * CB * F ^ 2 := by
  have hCB : 0 ≤ CB := hB.1.nonneg
  set CM := invConst (Fintype.card ι) γ₃⁻¹ CB
  have hD := hBs.positiveDegreePart
  have hDp : B.positiveDegreePart.Periodic :=
    ⟨fun _ _ ↦ rfl, hBp.2.1, hBp.2.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * Matrix.traceNorm p * CM * CB * F ^ 2)
    (f := fun t : ℝ ↦ traceCell (star θ (starInv θ (B.degreeZeroPart +
      ((t : ℝ) : ℂ) • B.positiveDegreePart)) B.positiveDegreePart).c₂) (fun t ht ↦ ?_)
  · simpa [coarseLogDetTransgression] using h
  rw [Set.uIoc_of_le zero_le_one] at ht
  obtain ⟨ht0, ht1⟩ := ht
  set Bt := B.degreeZeroPart + ((t : ℝ) : ℂ) • B.positiveDegreePart
  have hBts : Bt.Smooth := hBs.degreeZeroPart.add (hD.smul _)
  have hBtp : Bt.Periodic := Jet.Periodic.add
    (⟨hBp.1, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ : B.degreeZeroPart.Periodic)
    ⟨fun _ _ ↦ by simp [Jet.positiveDegreePart],
      fun a κ ↦ by simp only [Jet.smul_c₁, Jet.positiveDegreePart, hBp.2.1 a κ],
      fun a κ ↦ by simp only [Jet.smul_c₂, Jet.positiveDegreePart, hBp.2.2 a κ]⟩
  have hc₀ (κ : ι → ℝ) : Bt.c₀ κ = B.c₀ κ := by
    simp [Bt, Jet.degreeZeroPart, Jet.positiveDegreePart]
  have hu (κ : ι → ℝ) : IsUnit (Bt.c₀ κ) := by
    rw [hc₀]
    exact Matrix.isUnit_of_mul_re_dotProduct_le hγ (hgap κ)
  have hinv : SandwichBound (fun _ ↦ (1 : Matrix n n ℂ)) (fun _ ↦ 1) 0 γ₃⁻¹ (invC₀ Bt) :=
    fun κ ↦ by
      have := Matrix.norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le
        (Matrix.isHermitian_one) hγ (A := B.c₀ κ) (fun v ↦ by simpa using hgap κ v)
      simpa [invC₀, hc₀] using this
  -- the bound of `B_t`
  have ht' : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact ht1
  have e₀ : Bt.c₀ = B.c₀ := funext hc₀
  have e₁ : Bt.c₁ = fun κ ↦ ((t : ℝ) : ℂ) • B.c₁ κ := by
    funext κ
    simp [Bt, Jet.degreeZeroPart, Jet.positiveDegreePart]
  have e₂ : Bt.c₂ = fun κ ↦ ((t : ℝ) : ℂ) • B.c₂ κ := by
    funext κ
    simp [Bt, Jet.degreeZeroPart, Jet.positiveDegreePart]
  have hCBF : 0 ≤ CB * F := mul_nonneg hCB hF
  have hBtb : Bt.SandwichBounded 1 1 F CB := by
    refine ⟨?_, ?_, ?_⟩
    · rw [e₀]
      exact hB.1
    · rw [e₁]
      exact (hB.2.1.smul hBs.2.1 _).mono
        ((mul_le_of_le_one_left hCBF ht'))
    · rw [e₂]
      exact (hB.2.2.smul hBs.2.2 _).mono
        ((mul_le_of_le_one_left (mul_nonneg hCB (sq_nonneg F)) ht'))
  have hN := Jet.SandwichBounded.starInv (θ := θ) (J := fun _ ↦ (1 : Matrix n n ℂ))
    (Ji := fun _ ↦ 1) (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1) hF hθF hBts hu hinv hBtb
  have hNs : (starInv θ Bt).Smooth := hBts.starInv hu
  have hNp : (starInv θ Bt).Periodic := hBtp.starInv
  rw [traceCell_star_c₂ hθ hNs hD hNp hDp]
  set N := starInv θ Bt
  have hr : 0 ≤ Matrix.traceNorm p := Matrix.traceNorm_nonneg p
  have hN₀ (κ : ι → ℝ) : ‖N.c₀ κ‖ ≤ CM := by simpa using hN.1.le κ
  have hN₁ (κ : ι → ℝ) : ‖N.c₁ κ‖ ≤ CM * F := by simpa using hN.2.1.le κ
  have hB₁ (κ : ι → ℝ) : ‖B.c₁ κ‖ ≤ CB * F := by simpa using hB.2.1.le κ
  have hB₂ (κ : ι → ℝ) : ‖B.c₂ κ‖ ≤ CB * F ^ 2 := by simpa using hB.2.2.le κ
  refine norm_traceCell_le fun κ ↦ ?_
  have e : N.c₀ κ * B.positiveDegreePart.c₂ κ + N.c₁ κ * B.positiveDegreePart.c₁ κ +
      N.c₂ κ * B.positiveDegreePart.c₀ κ = N.c₀ κ * B.c₂ κ + N.c₁ κ * B.c₁ κ := by
    simp [Jet.positiveDegreePart]
  rw [e, Matrix.trace_add]
  have t₂ : ‖Matrix.trace (N.c₀ κ * B.c₂ κ)‖ ≤ Matrix.traceNorm p * (CM * (CB * F ^ 2)) := by
    refine (norm_trace_le_traceNorm_mul_of_mul_eq (P := p) (by rw [Matrix.mul_assoc, hp₂])).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (hN₀ κ) (hB₂ κ)
        (norm_nonneg _) ((norm_nonneg _).trans (hN₀ κ)))) hr)
  have t₁ : ‖Matrix.trace (N.c₁ κ * B.c₁ κ)‖ ≤ Matrix.traceNorm p * (CM * F * (CB * F)) := by
    refine (norm_trace_le_traceNorm_mul_of_mul_eq (P := p) (by rw [Matrix.mul_assoc, hp₁])).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (hN₁ κ) (hB₁ κ)
        (norm_nonneg _) ((norm_nonneg _).trans (hN₁ κ)))) hr)
  calc ‖Matrix.trace (N.c₀ κ * B.c₂ κ) + Matrix.trace (N.c₁ κ * B.c₁ κ)‖
      ≤ Matrix.traceNorm p * (CM * (CB * F ^ 2)) + Matrix.traceNorm p * (CM * F * (CB * F)) :=
        (norm_add_le _ _).trans (add_le_add t₂ t₁)
    _ = 2 * Matrix.traceNorm p * CM * CB * F ^ 2 := by ring

end MagneticSymbol
