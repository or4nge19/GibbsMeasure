/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingStep
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Minimum
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.LinearizingChange

/-!
# The linearising change of the fluctuation integral

T. Bałaban, CMP 109 (1987), §2, from (2.10) to (2.12), pp. 267–268, at the flat background
`V^{(k)} = 1`, one averaging step on the torus `(ℤ/LN)^ι`: the integration variables are the
Hermitian fine fields (`hermitianFields`, a real finite-dimensional space), the change
`B′ = B - h D(B)` of `exists_uniform_linearizingChange` restricted to them is real
(`fieldStar (D B) = D B` for Hermitian `B`), and the integral over the image of a ball is the
integral over the ball with the Jacobian `|det (1 + C′(B′) h)|⁻¹` on the Hermitian coarse fields
(`integral_image_realChange`), the constraint `-i log M(exp (i B′))` becoming its linear part
`Q B` (`integral_image_realChange_constraint`): the δ-function `δ(Q̃(B′))` of (2.10) becomes
`δ(Q B)` of (2.12), replaced here by an arbitrary function `k` of the constraint. The radius of the
ball depends on `d`, `L` and `A` only, not on the volume.

**Objects.** `hermitianFields A Y` (the `ℝ`-subspace `Z⋆ = Z`), `toHermitianFields` (the real part
`(Z + Z⋆) / 2`, a projection onto it), and the real restrictions `realChangeD`, `realChangeC`,
`realChangeH`, `realChangeQ` of `D`, `C = -i log M(exp (i ·)) - Q`, `h` and `Q`.
-/

@[expose] public section

open Metric MeasureTheory

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-! ### Hermitian fields -/

section Hermitian

variable (A) in
/-- **The Hermitian fields** `Z⋆ = Z`, a real subspace of the fields. -/
noncomputable def hermitianFields (Y : Type*) : Submodule ℝ (Y → A) :=
  LinearMap.ker ((fieldStar : (Y → A) →L[ℝ] (Y → A)) - ContinuousLinearMap.id ℝ _).toLinearMap

theorem mem_hermitianFields {Y : Type*} {Z : Y → A} :
    Z ∈ hermitianFields A Y ↔ fieldStar Z = Z := by
  simp [hermitianFields, sub_eq_zero]

variable (A) in
/-- **The real part** `(Z + Z⋆) / 2`, a real projection onto the Hermitian fields. -/
noncomputable def toHermitianFields (Y : Type*) : (Y → A) →L[ℝ] hermitianFields A Y :=
  reFieldCLM.codRestrict _ fun k ↦ mem_hermitianFields.2 (fieldStar_reField k)

theorem coe_toHermitianFields {Y : Type*} (k : Y → A) :
    (toHermitianFields A Y k : Y → A) = reFieldCLM k :=
  rfl

theorem toHermitianFields_of_mem {Y : Type*} {k : Y → A} (hk : fieldStar k = k) :
    toHermitianFields A Y k = ⟨k, mem_hermitianFields.2 hk⟩ :=
  Subtype.ext (reFieldCLM_of_fieldStar hk)

theorem toHermitianFields_coe {Y : Type*} (B : hermitianFields A Y) :
    toHermitianFields A Y (B : Y → A) = B :=
  Subtype.ext (reFieldCLM_of_fieldStar (mem_hermitianFields.1 B.2))

end Hermitian

/-! ### The real restriction of the change -/

section Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- The real restriction of a change `D`: `B ↦ Re D(B)` on the Hermitian fine fields. -/
noncomputable def realChangeD
    (D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A)) :
    hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) →
      hermitianFields A (LatticeLink (ι → ZMod N) ι) :=
  fun B ↦ toHermitianFields A _ (D B)

variable (A L N) in
/-- The real restriction of the nonlinear part `C = -i log M(exp (i ·)) - Q` of the constraint. -/
noncomputable def realChangeC :
    hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) →
      hermitianFields A (LatticeLink (ι → ZMod N) ι) :=
  fun B ↦ toHermitianFields A _
    (coarseLogC L N (B : LatticeLink (ι → ZMod (L * N)) ι → A) - linearAverageC L N B)

variable (A L N) in
/-- The real restriction of Bałaban's right inverse `h`. -/
noncomputable def realChangeH :
    hermitianFields A (LatticeLink (ι → ZMod N) ι) →L[ℝ]
      hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) :=
  toHermitianFields A _ ∘L ((axialBondFieldCLM A L N).restrictScalars ℝ) ∘L
    (hermitianFields A _).subtypeL

variable (A L N) in
/-- The real restriction of the linearised constraint `Q`. -/
noncomputable def realChangeQ :
    hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) →L[ℝ]
      hermitianFields A (LatticeLink (ι → ZMod N) ι) :=
  toHermitianFields A _ ∘L
    ((fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0).restrictScalars ℝ) ∘L
      (hermitianFields A _).subtypeL

theorem coe_realChangeH (w : hermitianFields A (LatticeLink (ι → ZMod N) ι)) :
    (realChangeH A L N w : LatticeLink (ι → ZMod (L * N)) ι → A) = axialBondFieldC L N w := by
  have hw : fieldStar (axialBondFieldC L N (w : LatticeLink (ι → ZMod N) ι → A)) =
      axialBondFieldC L N w := by
    rw [← axialBondFieldC_fieldStar, mem_hermitianFields.1 w.2]
  simp only [realChangeH, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_restrictScalars', axialBondFieldCLM_apply]
  rw [toHermitianFields_of_mem hw]

theorem realChangeQ_realChangeH (w : hermitianFields A (LatticeLink (ι → ZMod N) ι)) :
    realChangeQ A L N (realChangeH A L N w) = w := by
  simp only [realChangeQ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_restrictScalars', coe_realChangeH, fderiv_coarseLogC_zero_apply,
    linearAverageC_axialBondFieldC, toHermitianFields_coe]

theorem realChangeQ_add_realChangeC (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) :
    realChangeQ A L N B + realChangeC A L N B =
      toHermitianFields A _ (coarseLogC L N (B : LatticeLink (ι → ZMod (L * N)) ι → A)) := by
  simp only [realChangeQ, realChangeC, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_restrictScalars', fderiv_coarseLogC_zero_apply, ← map_add]
  congr 1
  abel

variable (A) in
/-- **The linearising change of the fluctuation integral** (CMP 109, (2.10) → (2.12), at the flat
background, one averaging step): there is `b > 0`, depending on `d`, `L` and `A` only, such that on
every torus the change `D` of `exists_uniform_linearizingChange`, restricted to the Hermitian fine
fields, `Φ(B) = B - h D(B)`, satisfies for every additive Haar measure `μ` on the Hermitian fine
fields and every `g`:
* `∫_{Φ(ball b)} g dμ = ∫_{ball b} |det (1 + C′(Φ B) h)|⁻¹ g(Φ B) dμ`;
* `∫_{Φ(ball b)} k(Re (-i log M(exp (i B′)))) • f(B′) dμ =
  ∫_{ball b} |det (1 + C′(Φ B) h)|⁻¹ • (k(Q B) • f(Φ B)) dμ`,
with `C`, `h`, `Q` restricted to the Hermitian fields (`realChangeC`, `realChangeH`,
`realChangeQ`; the determinant is on the Hermitian coarse fields). -/
theorem exists_integral_image_realChange [FiniteDimensional ℂ A] (L : ℕ) [NeZero L] :
    ∃ b : ℝ, 0 < b ∧ ∀ (N : ℕ) [NeZero N],
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A),
        (∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
            linearAverageC L N (B - axialBondFieldC L N (D B))) ∧
        ∀ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
          [MeasurableSpace (hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))]
          [BorelSpace (hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))]
          (μ : Measure (hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)))
          [μ.IsAddHaarMeasure],
          (∀ g : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) → G,
            ∫ B' in (fun B ↦ B - realChangeH A L N (realChangeD L N D B)) '' ball 0 b,
                g B' ∂μ =
              ∫ B in ball 0 b, |LinearMap.det ((1 + fderiv ℝ (realChangeC A L N)
                  (B - realChangeH A L N (realChangeD L N D B)) ∘L realChangeH A L N :
                  hermitianFields A (LatticeLink (ι → ZMod N) ι) →L[ℝ] _) :
                  hermitianFields A (LatticeLink (ι → ZMod N) ι) →ₗ[ℝ] _)|⁻¹ •
                g (B - realChangeH A L N (realChangeD L N D B)) ∂μ) ∧
          ∀ (k : hermitianFields A (LatticeLink (ι → ZMod N) ι) → ℝ)
            (f : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) → G),
            ∫ B' in (fun B ↦ B - realChangeH A L N (realChangeD L N D B)) '' ball 0 b,
                k (toHermitianFields A _
                  (coarseLogC L N (B' : LatticeLink (ι → ZMod (L * N)) ι → A))) • f B' ∂μ =
              ∫ B in ball 0 b, |LinearMap.det ((1 + fderiv ℝ (realChangeC A L N)
                  (B - realChangeH A L N (realChangeD L N D B)) ∘L realChangeH A L N :
                  hermitianFields A (LatticeLink (ι → ZMod N) ι) →L[ℝ] _) :
                  hermitianFields A (LatticeLink (ι → ZMod N) ι) →ₗ[ℝ] _)|⁻¹ •
                (k (realChangeQ A L N B) •
                  f (B - realChangeH A L N (realChangeD L N D B))) ∂μ := by
  obtain ⟨b₀, K, hb₀, hK, hmain⟩ := exists_uniform_linearizingChange (ι := ι) A L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hη0 : 0 ≤ η := by positivity
  set b := min (b₀ / 4) (1 / (16 * K * η + 1)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  have hbb₀ : b ≤ b₀ / 4 := min_le_left _ _
  have hbK : 16 * K * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (16 * K * η + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK hη0) hb0.le]
  refine ⟨b, hb0, fun N _ ↦ ?_⟩
  obtain ⟨D, hDan, hD⟩ := hmain N
  have hsub : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
      B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b₀ := fun B hB ↦
    ball_subset_ball (by linarith) hB
  refine ⟨D, fun B hB ↦ (hD B (hsub B hB)).1, ?_⟩
  intro G _ _ _ _ μ _
  have hnorm (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) :
      ‖(B : LatticeLink (ι → ZMod (L * N)) ι → A)‖ = ‖B‖ := rfl
  have hball (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))
      (hB : B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) :
      (B : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 b₀ :=
    hsub _ (mem_ball_zero_iff.2 ((hnorm B).trans_lt (mem_ball_zero_iff.1 hB)))
  -- the real change is the restriction of the complex one
  have hreal (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))
      (hB : B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) :
      ((realChangeD L N D B : hermitianFields A _) : LatticeLink (ι → ZMod N) ι → A) =
        D B := by
    have hs := (hD _ (hball B hB)).2.2.2.2.2.1 (mem_hermitianFields.1 B.2)
    simp only [realChangeD]
    rw [toHermitianFields_of_mem hs]
  have hΦ (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))
      (hB : B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) :
      ((B - realChangeH A L N (realChangeD L N D B) :
          hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) :
        LatticeLink (ι → ZMod (L * N)) ι → A) =
        B - axialBondFieldC L N (D B) := by
    rw [Submodule.coe_sub, coe_realChangeH, hreal B hB]
  -- the fixed point
  have hfix : ∀ B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b,
      realChangeD L N D B =
      realChangeC A L N (B - realChangeH A L N (realChangeD L N D B)) := fun B hB ↦ by
    refine Subtype.ext ?_
    rw [hreal B hB]
    simp only [realChangeC]
    rw [hΦ B hB, ← (hD _ (hball B hB)).1,
      toHermitianFields_of_mem ((hD _ (hball B hB)).2.2.2.2.2.1 (mem_hermitianFields.1 B.2))]
  -- differentiability over `ℝ`
  have hDdiff : DifferentiableOn ℝ (realChangeD L N D)
      (ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) := fun B hB ↦ by
    have h₁ : DifferentiableAt ℝ D (B : LatticeLink (ι → ZMod (L * N)) ι → A) :=
      (hDan _ (hball B hB)).differentiableAt.restrictScalars ℝ
    exact ((toHermitianFields A _).differentiableAt.comp B (h₁.comp B
      (hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)).subtypeL.differentiableAt)
      ).differentiableWithinAt
  have hCdiff : ∀ B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b,
      DifferentiableAt ℝ (realChangeC A L N)
      (B - realChangeH A L N (realChangeD L N D B)) := fun B hB ↦ by
    have hQ : (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z -
        linearAverageC L N Z) = fun Z ↦ coarseLogC L N Z -
          fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 Z := by
      funext Z
      rw [fderiv_coarseLogC_zero_apply]
    have han := (hD _ (hball B hB)).2.2.2.2.2.2.2
    have h₁ : DifferentiableAt ℝ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        coarseLogC L N Z - linearAverageC L N Z)
        ((B - realChangeH A L N (realChangeD L N D B) :
          hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) :
          LatticeLink (ι → ZMod (L * N)) ι → A) := by
      rw [hQ, hΦ B hB]
      exact (han.differentiableAt.sub
        (fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0).differentiableAt).restrictScalars ℝ
    exact (toHermitianFields A _).differentiableAt.comp _
      (h₁.comp _ (hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)).subtypeL.differentiableAt)
  -- injectivity, from the complex change on a ball
  have hinj : Set.InjOn (fun B ↦ B - realChangeH A L N (realChangeD L N D B))
      (ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) := by
    have hbij := sub_linearizingChange_bijOn (D := D) (axialBondFieldCLM A L N) (β := 2 * b)
      (r := 2 * K * (2 * b) ^ 2) (η := η) (by positivity)
      (hDan.mono (ball_subset_ball (by linarith)))
      (fun z hz ↦ ((hD z (ball_subset_ball (by linarith) hz)).2.2.1).trans
        (by gcongr; exact (mem_ball_zero_iff.1 hz).le))
      (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N)) (by nlinarith)
    intro B₁ hB₁ B₂ hB₂ h12
    have h := congrArg (fun B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι) ↦
      (B : LatticeLink (ι → ZMod (L * N)) ι → A)) h12
    simp only [hΦ B₁ hB₁, hΦ B₂ hB₂] at h
    have hm (B : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι))
        (hB : B ∈ ball (0 : hermitianFields A (LatticeLink (ι → ZMod (L * N)) ι)) b) :
        (B : LatticeLink (ι → ZMod (L * N)) ι → A) ∈ ball 0 (2 * b / 2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, mem_ball_zero_iff, hnorm]
      exact mem_ball_zero_iff.1 hB
    exact Subtype.ext (hbij.1 (hm B₁ hB₁) (hm B₂ hB₂) (by simpa using h))
  refine ⟨fun g ↦ integral_image_linearizingChange μ (realChangeH A L N) isOpen_ball hDdiff
    hfix hCdiff hinj g, fun k f ↦ ?_⟩
  have key := integral_image_linearizingChange_constraint μ (realChangeQ A L N)
    (realChangeH A L N) realChangeQ_realChangeH isOpen_ball hDdiff hfix hCdiff hinj k f
  simp only [realChangeQ_add_realChangeC] at key
  exact key

end Real

end LatticeGauge
