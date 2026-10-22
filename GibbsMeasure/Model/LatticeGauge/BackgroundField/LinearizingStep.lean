/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.AxialBond
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform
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
`‖D(B) - C(B)‖ ≤ 4 K² L^{d-1} ‖B‖³`, unique in the closed ball of radius `4 K b²`.

**Not in this file.** A general background `V^{(k)} ≠ 1`:
`Q̃_V(B′) = -i log (M(exp (i B′) V) M(V)⁻¹)` needs the holomorphic double-contour average of a
general `Aˣ`-valued field and its analyticity and bound on a ball uniform in the volume and in `V`
near `1`; its linear part `Q_V` differs from `Q`, so `C_V = Q̃_V - Q` has `C_V′(0) = Q_V - Q ≠ 0`
and `exists_linearizingChange` (which assumes `C′(0) = 0`) does not apply as stated.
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
(`exists_linearizingChange`). -/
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
          ∀ D' ∈ closedBall (0 : LatticeLink (ι → ZMod N) ι → A) (4 * K * b ^ 2),
            D' = coarseLogC L N (B - axialBondFieldC L N D') -
              linearAverageC L N (B - axialBondFieldC L N D') → D' = D B := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  refine ⟨min (R / 8) (1 / (4 * (8 * 3 / R ^ 2) * η + 1)), 8 * 3 / R ^ 2,
    lt_min (by positivity) (by positivity), by positivity, fun N _ ↦ ?_⟩
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQ (x : LatticeLink (ι → ZMod (L * N)) ι → A) : Q x = linearAverageC L N x :=
    fderiv_coarseLogC_zero_apply x
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQ, axialBondFieldCLM_apply, linearAverageC_axialBondFieldC]
  have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hQn : ‖Q‖ ≤ 2 / R :=
    norm_fderiv_coarseLogC_zero_le hR (fun c ↦ (hball N c).1) fun c ↦ (hball N c).2
  have hCan : AnalyticOnNhd ℂ (fun Z ↦ coarseLogC L N Z - Q Z) (ball 0 R) := fun Z hZ ↦
    (han Z hZ).sub (Q.analyticAt Z)
  have hM : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z - Q Z‖ ≤ 3 := fun Z hZ ↦ by
    have h₁ : ‖coarseLogC L N Z‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
    have h₂ : ‖Q Z‖ ≤ 2 := by
      have hZ' : ‖Z‖ ≤ R := (mem_ball_zero_iff.1 hZ).le
      calc ‖Q Z‖ ≤ ‖Q‖ * ‖Z‖ := Q.le_opNorm Z
        _ ≤ 2 / R * R := mul_le_mul hQn hZ' (norm_nonneg _) (by positivity)
        _ = 2 := by field_simp
    calc ‖coarseLogC L N Z - Q Z‖ ≤ ‖coarseLogC L N Z‖ + ‖Q Z‖ := norm_sub_le _ _
      _ ≤ 3 := by linarith
  have hC0 : (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z - Q Z) 0 =
      0 := by
    simp
  have hC1 : fderiv ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      coarseLogC L N Z - Q Z) 0 = 0 := by
    rw [fderiv_fun_sub analyticAt_coarseLogC_zero.differentiableAt Q.differentiableAt,
      Q.fderiv, sub_self]
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange Q (axialBondFieldCLM A L N) hQh hR hCan hM
    hC0 hC1 (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N))
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hD B hB
  simp only [axialBondFieldCLM_apply, hQ] at h₁ h₂ h₄ h₅
  refine ⟨h₁, ?_, h₃, h₄, fun D' hD' hD'eq ↦ h₅ D' hD' hD'eq⟩
  rw [← h₂]
  abel

end LatticeGauge
