/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.AxialBond
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryUniform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerUniform
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# The linearising change of variables at the flat background

T. Bałaban, CMP 109 (1987), §2 after (2.10): the substitution `B′ = B - h D(B)` that makes the
averaged constraint linear, `Q̃(B′) = Q B`, here at the flat background `V^{(k)} = 1`, where
`Q̃ = -i log M(exp (i ·))` is the constraint `coarseLogC` of one averaging step on the torus
`(ℤ/LN)^ι`, `Q = linearAverageC` its linearisation at the flat field, and `h` Bałaban's right
inverse `axialBondFieldC` (`BackgroundField/AxialBond.lean`).

**Inputs of the abstract theorem** (`exists_linearizingChange`). `Q = Q̃′(0)`
(`fderiv_coarseLogC_zero_apply`), `Q h = 1` (`linearAverageC_axialBondFieldC`), `‖h‖ ≤ L^{d-1}`;
`C = Q̃ - Q` is analytic on the ball of radius `R` of `exists_ball_coarseLogC`, `C(0) = 0`,
`C′(0) = 0`, and `‖C‖ ≤ 1 + ‖Q‖ R ≤ 3` there, the norm of `Q` being at most `2 / R` by the
Cauchy estimate (`norm_fderiv_coarseLogC_zero_le`). All of these are independent of the volume.

**Theorem** (`exists_uniform_linearizingChange`). With `K = 24 / R²` and
`b = min (R / 8) (1 / (4 K L^{d-1} + 1))`: on every torus an analytic `D` on `‖B‖ < b` with
`D(B) = C(B - h D(B))`, `Q̃(B - h D(B)) = Q B`, `‖D(B)‖ ≤ 2 K ‖B‖²`,
`‖D(B) - C(B)‖ ≤ 4 K² L^{d-1} ‖B‖³`, unique in the closed ball of radius `4 K b²`, and
`D(B)` is Hermitian for Hermitian `B`, so the substitution maps the real fields to real fields:
the constraint commutes with the adjoint on the whole ball of analyticity
(`coarseLogC_fieldStar_of_analyticOnNhd`, the real identity theorem) and `h` commutes with it
(`axialBondFieldC_fieldStar`).

**`SU(n)`** (`exists_uniform_linearizingChange_traceless`). For `A = M_n(ℂ)` and traceless `B` the
substitution stays traceless: `D(B)` is traceless, with constants depending on `d`, `L` and `n`
only (`exists_linearizingChange_of_proj` with the pointwise traceless projection; `h` and the
constraint keep the traceless fields, `axialBondFieldC_mem_tracelessFields`,
`coarseLogC_mem_tracelessFields_of_analyticOnNhd`).

**`k` steps** (`exists_uniform_linearizingChange_tower`). For the `k`-fold average on the tower
`(ℤ/N)^ι ← ⋯ ← (ℤ/L^k N)^ι`, with the composite right inverse `h_k = h ∘ ⋯ ∘ h`
(`towerBondFieldCLM`, `Q^k h_k = 1`, `‖h_k‖ ≤ L^{k (d - 1)}`): the change with constants depending
on `d`, `L`, `k` and `A` only (`exists_linearizingChange_of_fderiv`). Constants uniform in `k`
need Bałaban's scaled norms (CMP 99 (1985), 75, (1.69)–(1.74)) and are not proved here.

**Not in this file.** A general background `V ≠ 1`: its linear part `Q_V` differs from `Q`, so
`exists_linearizingChange` (which assumes `C′(0) = 0`) does not apply as stated; the change with
the right inverse `h_V = h (Q_V h)⁻¹` of `Q_V` is
`GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingBackground`.
-/

@[expose] public section

open Filter Topology Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The linearised constraint is bounded uniformly in the volume**: on every torus the
derivative of the constraint at the flat field has norm at most `2 / R`, `R` the radius of a ball
on which every component of the constraint is analytic and bounded by `1` (the Cauchy estimate
`norm_fderiv_le_of_ball_zero`, dimension-free in the supremum norm). -/
theorem norm_fderiv_coarseLogC_zero_le {L N : ℕ} [NeZero L] [NeZero N] {R : ℝ} (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
    (hCb : ∀ c, ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z c‖ ≤ 1) :
    ‖fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0‖ ≤ 2 / R := by
  have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ hC c Z hZ
  have hb : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z‖ ≤ 1 := fun Z hZ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ hCb c Z hZ
  have h := norm_fderiv_le_of_ball_zero hR han.differentiableOn hb
    (w := 0) (by rw [norm_zero]; positivity)
  simpa using h

/-- **The constraint of the adjoint field on every ball of analyticity**: if every component of
the constraint is analytic on the ball of radius `R`, then `-i log M(Z⋆) = (-i log M(Z))⋆` for
`‖Z‖ < R` (the real identity theorem on the ball, from `eventually_coarseLogC_star` near `0`). -/
theorem coarseLogC_fieldStar_of_analyticOnNhd {L N : ℕ} [NeZero L] [NeZero N] {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
    {Z : LatticeLink (ι → ZMod (L * N)) ι → A} (hZR : ‖Z‖ < R) :
    coarseLogC L N (fieldStar Z) = fieldStar (coarseLogC L N Z) := by
  have han : AnalyticOnNhd ℝ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun W hW ↦
    (analyticAt_pi_iff.2 fun c ↦ hC c W hW).restrictScalars
  have hG : AnalyticOnNhd ℝ (fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      coarseLogC L N (fieldStar W) - fieldStar (coarseLogC L N W)) (ball 0 R) := fun W hW ↦ by
    have hW' : fieldStar W ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R := by
      rw [mem_ball_zero_iff, norm_fieldStar]
      exact mem_ball_zero_iff.1 hW
    exact ((han _ hW').comp (fieldStar.analyticAt W)).sub
      (((fieldStar (A := A) (Y := LatticeLink (ι → ZMod N) ι)).analyticAt _).comp (han W hW))
  have h0 : (fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      coarseLogC L N (fieldStar W) - fieldStar (coarseLogC L N W)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [eventually_coarseLogC_star (A := A) (ι := ι) (L := L) (N := N)] with W hW
    rw [Pi.zero_apply, sub_eq_zero]
    exact hW
  have hR : 0 < R := (norm_nonneg _).trans_lt hZR
  have h := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected
    (mem_ball_self hR) h0 (mem_ball_zero_iff.2 hZR)
  exact sub_eq_zero.1 h

omit [LinearOrder ι] in
/-- Bałaban's right inverse commutes with the adjoint. -/
theorem axialBondFieldC_fieldStar {L N : ℕ} (B : LatticeLink (ι → ZMod N) ι → A) :
    axialBondFieldC L N (fieldStar B) = fieldStar (axialBondFieldC L N B) := by
  funext l
  simp only [axialBondFieldC, fieldStar_apply]
  split_ifs
  · rw [← Complex.coe_smul, ← Complex.coe_smul, star_smul, Complex.star_def,
      Complex.conj_ofReal]
  · exact (star_zero A).symm

variable (A) in
/-- **The remainder of the constraint, uniformly in the volume**: on the ball of radius `R` of
`exists_ball_coarseLogC`, `C = Q̃ - Q̃′(0)` is analytic, bounded by `3`, and of second order at
`0`. -/
theorem exists_ball_coarseLogC_sub_fderiv (L : ℕ) [NeZero L] :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N],
      (∀ c, AnalyticOnNhd ℂ
        (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R)) ∧
      AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        coarseLogC L N Z - fderiv ℂ (coarseLogC L N) 0 Z) (ball 0 R) ∧
      (∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
        ‖coarseLogC L N Z - fderiv ℂ (coarseLogC L N) 0 Z‖ ≤ 3) ∧
      fderiv ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        coarseLogC L N Z - fderiv ℂ (coarseLogC L N) 0 Z) 0 = 0 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  refine ⟨R, hR, fun N _ ↦ ?_⟩
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hQn : ‖Q‖ ≤ 2 / R :=
    norm_fderiv_coarseLogC_zero_le hR (fun c ↦ (hball N c).1) fun c ↦ (hball N c).2
  refine ⟨fun c ↦ (hball N c).1, fun Z hZ ↦ (han Z hZ).sub (Q.analyticAt Z), fun Z hZ ↦ ?_, ?_⟩
  · have h₁ : ‖coarseLogC L N Z‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
    have h₂ : ‖Q Z‖ ≤ 2 := by
      have hZ' : ‖Z‖ ≤ R := (mem_ball_zero_iff.1 hZ).le
      calc ‖Q Z‖ ≤ ‖Q‖ * ‖Z‖ := Q.le_opNorm Z
        _ ≤ 2 / R * R := mul_le_mul hQn hZ' (norm_nonneg _) (by positivity)
        _ = 2 := by field_simp
    calc ‖coarseLogC L N Z - Q Z‖ ≤ ‖coarseLogC L N Z‖ + ‖Q Z‖ := norm_sub_le _ _
      _ ≤ 3 := by linarith
  · rw [fderiv_fun_sub analyticAt_coarseLogC_zero.differentiableAt Q.differentiableAt,
      Q.fderiv, sub_self]

variable (A) in
/-- **The linearising change of variables at the flat background, uniformly in the volume**
(T. Bałaban, CMP 109 (1987), §2 after (2.10), at `V^{(k)} = 1`, one averaging step). There are
`b > 0` and `K ≥ 0`, depending on `d`, `L` and `A` only (`K = 24 / R²`, `R` the radius of
`exists_ball_coarseLogC`), such that on every torus there is `D`, analytic on the ball of radius
`b` of the fine fields, with, for `‖B‖ < b` and `h = axialBondFieldC` (Bałaban's
`(h B)(b₀(c)) = L^{d-1} B(c)`, `‖h‖ ≤ L^{d-1}`):
* `D(B) = C(B - h D(B))`, `C = -i log M(exp (i ·)) - Q` the nonlinear part of the constraint,
  `Q = linearAverageC` its linearisation at the flat field;
* the substitution linearises the constraint: `-i log M(exp (i (B - h D(B)))) = Q B`;
* `‖D(B)‖ ≤ 2 K ‖B‖²` and `‖D(B) - C(B)‖ ≤ 4 K² L^{d-1} ‖B‖³`;
* `D(B)` is the only solution of `D' = C(B - h D')` in the closed ball of radius `4 K b²`
(`exists_linearizingChange`);
* real data give real changes: `B⋆ = B ⇒ D(B)⋆ = D(B)` (by uniqueness, from the covariance of the
  constraint under the adjoint on the ball, `coarseLogC_fieldStar_of_analyticOnNhd`);
* the substituted field stays where the constraint is analytic: `‖h D(B)‖ ≤ ‖B‖`, and
  `-i log M(exp (i ·))` is analytic at `B - h D(B)`. -/
theorem exists_uniform_linearizingChange (L : ℕ) [NeZero L] :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N],
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
            linearAverageC L N (B - axialBondFieldC L N (D B)) ∧
          coarseLogC L N (B - axialBondFieldC L N (D B)) = linearAverageC L N B ∧
          ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 ∧
          ‖D B - (coarseLogC L N B - linearAverageC L N B)‖ ≤
            4 * K ^ 2 * (L : ℝ) ^ (Fintype.card ι - 1) * ‖B‖ ^ 3 ∧
          (∀ D' ∈ closedBall (0 : LatticeLink (ι → ZMod N) ι → A) (4 * K * b ^ 2),
            D' = coarseLogC L N (B - axialBondFieldC L N D') -
              linearAverageC L N (B - axialBondFieldC L N D') → D' = D B) ∧
          (fieldStar B = B → fieldStar (D B) = D B) ∧
          ‖axialBondFieldC L N (D B)‖ ≤ ‖B‖ ∧
          AnalyticAt ℂ (coarseLogC L N) (B - axialBondFieldC L N (D B)) := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC_sub_fderiv (ι := ι) A L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  refine ⟨min (R / 8) (1 / (4 * (8 * 3 / R ^ 2) * η + 1)), 8 * 3 / R ^ 2,
    lt_min (by positivity) (by positivity), by positivity, fun N _ ↦ ?_⟩
  obtain ⟨hcomp, hCan, hM, hC1⟩ := hball N
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQ (x : LatticeLink (ι → ZMod (L * N)) ι → A) : Q x = linearAverageC L N x :=
    fderiv_coarseLogC_zero_apply x
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQ, axialBondFieldCLM_apply, linearAverageC_axialBondFieldC]
  have hC0 : (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z - Q Z) 0 =
      0 := by
    simp
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange Q (axialBondFieldCLM A L N) hQh hR hCan hM
    hC0 hC1 (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N))
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hD B hB
  simp only [axialBondFieldCLM_apply, hQ] at h₁ h₂ h₄ h₅
  set K := 8 * 3 / R ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hBb : ‖B‖ < min (R / 8) (1 / (4 * K * η + 1)) := mem_ball_zero_iff.1 hB
  have hBR : ‖B‖ < R / 8 := hBb.trans_le (min_le_left _ _)
  have hBη : 4 * K * η * ‖B‖ ≤ 1 := by
    have h1 : ‖B‖ ≤ 1 / (4 * K * η + 1) := hBb.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg B, mul_nonneg hK0 hη0]
  have hhD : ‖axialBondFieldC L N (D B)‖ ≤ ‖B‖ := by
    calc ‖axialBondFieldC L N (D B)‖ ≤ η * ‖D B‖ := norm_axialBondFieldC_le _
      _ ≤ η * (2 * K * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left h₃ hη0
      _ ≤ ‖B‖ := by nlinarith [norm_nonneg B]
  have hxR : ‖B - axialBondFieldC L N (D B)‖ < R := by
    calc ‖B - axialBondFieldC L N (D B)‖ ≤ ‖B‖ + ‖axialBondFieldC L N (D B)‖ := norm_sub_le _ _
      _ < R := by linarith
  refine ⟨h₁, ?_, h₃, h₄, fun D' hD' hD'eq ↦ h₅ D' hD' hD'eq, fun hBs ↦ ?_, hhD,
    analyticAt_pi_iff.2 fun c ↦ hcomp c _ (mem_ball_zero_iff.2 hxR)⟩
  · rw [← h₂]
    abel
  -- real data: `D(B)⋆` solves the same fixed-point equation in the same ball
  have hx : B - axialBondFieldC L N (fieldStar (D B)) =
      fieldStar (B - axialBondFieldC L N (D B)) := by
    rw [map_sub, hBs, axialBondFieldC_fieldStar]
  have hlin : linearAverageC L N (fieldStar (B - axialBondFieldC L N (D B))) =
      fieldStar (linearAverageC L N (B - axialBondFieldC L N (D B))) :=
    linearAverageC_star _
  have hfix : fieldStar (D B) = coarseLogC L N (B - axialBondFieldC L N (fieldStar (D B))) -
      linearAverageC L N (B - axialBondFieldC L N (fieldStar (D B))) := by
    rw [hx, coarseLogC_fieldStar_of_analyticOnNhd hcomp hxR, hlin, ← map_sub]
    exact congrArg fieldStar h₁
  have hDs : fieldStar (D B) ∈ closedBall (0 : LatticeLink (ι → ZMod N) ι → A)
      (4 * K * min (R / 8) (1 / (4 * K * η + 1)) ^ 2) := by
    rw [mem_closedBall_zero_iff, norm_fieldStar]
    refine h₃.trans ?_
    have hb0 : 0 ≤ ‖B‖ := norm_nonneg B
    nlinarith [mul_le_mul hBb.le hBb.le hb0 (hb0.trans hBb.le)]
  exact h₅ _ hDs hfix


/-! ### `SU(n)`: traceless fields stay traceless -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [LinearOrder ι] in
/-- Bałaban's right inverse maps traceless coarse fields to traceless fine fields. -/
theorem axialBondFieldC_mem_tracelessFields {L N : ℕ}
    {B : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ} (hB : B ∈ tracelessFields n _) :
    axialBondFieldC L N B ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) := fun l ↦ by
  simp only [axialBondFieldC]
  split_ifs
  · rw [Matrix.trace_smul, hB _, smul_zero]
  · exact Matrix.trace_zero _ _

variable (n) in
/-- **The linearising change for `SU(n)`, uniformly in the volume** (CMP 109 §2 after (2.10), at
`V^{(k)} = 1`, `G = SU(n)`): `exists_uniform_linearizingChange` with the substitution keeping the
traceless fields traceless. There are `b > 0` and `K ≥ 0`, depending on `d`, `L` and `n` only,
such that on every torus there is `D`, analytic on the ball of radius `b`, with, for traceless `B`,
`‖B‖ < b`: `D(B)` traceless, `D(B) = C(B - h D(B))`,
`-i log M(exp (i (B - h D(B)))) = Q B` and `‖D(B)‖ ≤ 2 K ‖B‖²`
(`exists_linearizingChange_of_proj` with the pointwise traceless projection). -/
theorem exists_uniform_linearizingChange_traceless (L : ℕ) [NeZero L] :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N],
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
          (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) b,
          B ∈ tracelessFields n _ →
          D B ∈ tracelessFields n _ ∧
          D B = coarseLogC L N (B - axialBondFieldC L N (D B)) -
            linearAverageC L N (B - axialBondFieldC L N (D B)) ∧
          coarseLogC L N (B - axialBondFieldC L N (D B)) = linearAverageC L N B ∧
          ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC_sub_fderiv (ι := ι) (Matrix n n ℂ) L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  set p : ℝ := ‖Matrix.tracelessPartCLM n‖
  have hp : 0 ≤ p := norm_nonneg _
  refine ⟨min (R / (p + 1) / 8) (1 / (4 * (8 * (p * 3) / (R / (p + 1)) ^ 2) * η + 1)),
    8 * (p * 3) / (R / (p + 1)) ^ 2, lt_min (by positivity) (by positivity), by positivity,
    fun N _ ↦ ?_⟩
  obtain ⟨hcomp, hCan, hM, hC1⟩ := hball N
  set Q := fderiv ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0 with hQdef
  have hQ (x : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) : Q x = linearAverageC L N x :=
    fderiv_coarseLogC_zero_apply x
  have hQh (w : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
      Q (axialBondFieldCLM (Matrix n n ℂ) L N w) = w := by
    rw [hQ, axialBondFieldCLM_apply, linearAverageC_axialBondFieldC]
  have hC0 : (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      coarseLogC L N Z - Q Z) 0 = 0 := by
    simp
  have hPf : ‖tracelessPiCLM n (LatticeLink (ι → ZMod (L * N)) ι)‖ ≤ p :=
    ContinuousLinearMap.opNorm_le_bound _ hp norm_tracelessPiCLM_le
  have hPc : ‖tracelessPiCLM n (LatticeLink (ι → ZMod N) ι)‖ ≤ p :=
    ContinuousLinearMap.opNorm_le_bound _ hp norm_tracelessPiCLM_le
  have hCP : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) R,
      tracelessPiCLM n _ Z = Z →
        tracelessPiCLM n _ (coarseLogC L N Z - Q Z) = coarseLogC L N Z - Q Z := by
    intro Z hZ hPZ
    have hZt := tracelessPiCLM_eq_self_iff.1 hPZ
    refine tracelessPiCLM_eq_self_iff.2 (sub_mem ?_ ?_)
    · exact coarseLogC_mem_tracelessFields_of_analyticOnNhd hcomp hZt (mem_ball_zero_iff.1 hZ)
    · rw [hQ]
      exact linearAverageC_mem_tracelessFields hZt
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange_of_proj Q (axialBondFieldCLM _ L N) hQh
    (tracelessPiCLM n _) (tracelessPiCLM n _) tracelessPiCLM_tracelessPiCLM
    (fun w hw ↦ tracelessPiCLM_eq_self_iff.2
      (axialBondFieldC_mem_tracelessFields (tracelessPiCLM_eq_self_iff.1 hw)))
    hR hp hp hCan hM hC0 hC1 hCP
    (norm_axialBondFieldCLM_le (ι := ι) (A := Matrix n n ℂ) (L := L) (N := N)) hPf hPc
  refine ⟨D, hDan, fun B hB hBt ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hD B hB (tracelessPiCLM_eq_self_iff.2 hBt)
  simp only [axialBondFieldCLM_apply, hQ] at h₂ h₃
  refine ⟨tracelessPiCLM_eq_self_iff.1 h₁, h₂, ?_, h₄⟩
  rw [← h₃]
  abel

end SpecialUnitary

/-! ### `k` averaging steps on the tower -/

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (A L N) in
/-- **Bałaban's right inverse for `k` steps**: `h ∘ ⋯ ∘ h` down the tower
`(ℤ/N)^ι → (ℤ/LN)^ι → ⋯ → (ℤ/L^k N)^ι`, each `h` the axial-bond field of its level. -/
noncomputable def towerBondFieldCLM : (k : ℕ) →
    (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
  | 0 => ContinuousLinearMap.id ℂ _
  | k + 1 => axialBondFieldCLM A L (towerSize L N k) ∘L towerBondFieldCLM k

/-- **`Q^k h_k = 1`.** -/
theorem iterLinearAverageC_towerBondFieldCLM (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → A) :
    iterLinearAverageC A L N k (towerBondFieldCLM A L N k B) = B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterLinearAverageC A L N k (linearAverageC L (towerSize L N k)
      (axialBondFieldC L (towerSize L N k) (towerBondFieldCLM A L N k B))) = B
    rw [linearAverageC_axialBondFieldC, ih]

theorem norm_towerBondFieldCLM_le (k : ℕ) :
    ‖towerBondFieldCLM (ι := ι) A L N k‖ ≤ ((L : ℝ) ^ (Fintype.card ι - 1)) ^ k := by
  induction k with
  | zero =>
    rw [show towerBondFieldCLM (ι := ι) A L N 0 = ContinuousLinearMap.id ℂ _ from rfl, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    change ‖axialBondFieldCLM (ι := ι) A L (towerSize L N k) ∘L towerBondFieldCLM A L N k‖ ≤ _
    calc ‖axialBondFieldCLM (ι := ι) A L (towerSize L N k) ∘L towerBondFieldCLM A L N k‖
        ≤ ‖axialBondFieldCLM (ι := ι) A L (towerSize L N k)‖ *
            ‖towerBondFieldCLM (ι := ι) A L N k‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L : ℝ) ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (Fintype.card ι - 1)) ^ k :=
          mul_le_mul norm_axialBondFieldCLM_le ih (norm_nonneg _) (by positivity)
      _ = ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (k + 1) := by ring

variable (A) in
/-- **The linearising change for `k` averaging steps, uniformly in the volume** (CMP 109 §2 for
the `k`-fold average `M^k` on the tower): there are `b > 0`, `K ≥ 0`, depending on `d`, `L`, `k`
and `A` only, such that on every tower there is `D`, analytic on the ball of radius `b`, with
`-i log M^k(exp (i (B - h_k D(B)))) = Q^k B` and `‖D(B)‖ ≤ 2 K ‖B‖²`, `h_k = towerBondFieldCLM`
(`‖h_k‖ ≤ L^{k (d - 1)}`). The constants depend on `k`. -/
theorem exists_uniform_linearizingChange_tower (L : ℕ) [NeZero L] (k : ℕ) :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N],
      ∃ D : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) → (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) b,
          iterCoarseLogC A L N k (B - towerBondFieldCLM A L N k (D B)) =
            iterLinearAverageC A L N k B ∧ ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_iterCoarseLogC (ι := ι) (A := A) L k
  set η : ℝ := ((L : ℝ) ^ (Fintype.card ι - 1)) ^ k
  refine ⟨min (R / 8) (1 / (4 * (24 * 1 / R ^ 2) * η + 1)), 24 * 1 / R ^ 2,
    lt_min (by positivity) (by positivity), by positivity, fun N _ ↦ ?_⟩
  have han : AnalyticOnNhd ℂ (iterCoarseLogC (ι := ι) A L N k) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hb : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) R,
      ‖iterCoarseLogC A L N k Z‖ ≤ 1 := fun Z hZ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
  have hFh (w : LatticeLink (ι → ZMod N) ι → A) :
      fderiv ℂ (iterCoarseLogC A L N k) 0 (towerBondFieldCLM A L N k w) = w := by
    rw [fderiv_iterCoarseLogC_zero_apply, iterLinearAverageC_towerBondFieldCLM]
  have hF0 : iterCoarseLogC A L N k (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) = 0 :=
    iterCoarseLogC_zero_apply k
  have hη : ‖towerBondFieldCLM (ι := ι) A L N k‖ ≤ η := norm_towerBondFieldCLM_le k
  -- the two-step application avoids a slow unification of the norm bound
  have key := exists_linearizingChange_of_fderiv (F := iterCoarseLogC A L N k)
    (ρ := R) (M := 1) (η := η) (towerBondFieldCLM A L N k) hR han hb hF0 hFh
  obtain ⟨D, hDan, hD⟩ := key hη
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hD B hB
  exact ⟨h₁.trans (fderiv_iterCoarseLogC_zero_apply k B), h₂⟩
end Tower

end LatticeGauge
