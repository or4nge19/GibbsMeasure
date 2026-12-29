/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# The linearising map as the limit of its successive approximations

A nonlinear constraint `Q B + C(B) = W` with a right inverse `h` of `Q` is made linear by the
substitution `B′ = B - h D(B)`, where `D(B)` is the fixed point of `X ↦ C (B - h X)`
(`GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange`; T. Bałaban, CMP 102 (1985) 277,
Sect. C, (47)–(50), `balaban1985-3/sections/C. A Construction of the Linearizing
Transformation.md`:23–41). The existence theorems there give `D` as an existential witness. This
file makes `D` a definition, by the construction printed in the source (C.md:69: "This solution
is a limit of uniformly convergent sequence of successive approximations and it is an analytic
function of `A′`"): the successive approximations start at `X₀ = 0` (the print's set
`{X : X = 0 on Λ₀, |X| < ε₃ / B₀}` contains `0`, C.md:47).

## Main definitions

* `linearizingMap C h B = lim_n Sⁿ(0)`, `S X = C (B - h X)`: Bałaban's `D(A′)` of (49)–(50).

## Main statements

* `linearizingMap_eq_of_contraction`: if `S` maps a closed ball of radius `r` into itself and is
  a `θ`-contraction there, `θ < 1`, then `linearizingMap C h B` is the fixed point of `S` in that
  ball, and the approximations converge at the rate `‖Sⁿ(0) - D(B)‖ ≤ θⁿ r`.
* `linearizingMap_spec` ((48)–(55) of the proof of CMP 102b Proposition 3, in the abstract
  setting of `exists_linearizingChange`, C.md:69–75; not the range clauses of Proposition 3 and
  not its (73)): for `C 0 = 0`, `C′(0) = 0`, `‖C‖ ≤ M` on
  the ball of radius `ρ` and `‖h‖ ≤ η`, the definition is analytic on the ball of radius
  `b = min (ρ / 8) (1 / (4 K η + 1))`, `K = 8 M / ρ²`, solves `D = C(B - h D)`, linearises the
  constraint, `‖D(B)‖ ≤ 2 K ‖B‖²`, `‖D(B) - C(B)‖ ≤ 4 K² η ‖B‖³`, and is the only solution in the
  closed ball of radius `4 K b²`. So `linearizingMap` IS the map `D` of the source on that ball,
  not only some solution: the print's `D` ("exactly one fixed point", C.md:69) is characterised by
  the fixed-point equation and the ball.
* `linearizingMap_spec_of_fderiv`: the same for a constraint `F` with `F 0 = 0` and a right
  inverse `h` of `F′(0)` (`C = F - F′(0)`, `K = 24 M / ρ²`): `F (B - h D(B)) = F′(0) B`.
* `hasFDerivAt_comp_sub_linearizingMap` (CMP 102b (90), D.md:111, the chain rule of the change
  of variables): a functional `W` pulled back by `B ↦ B - h D(B)` has derivative
  `W′(B′) (1 - h D′(B))`, with `D′(B) = C′(B′) (1 - h D′(B))` (`fderiv_linearizingChange`).
* `exists_linearizingMap_ne_zero`: witness — for `C z = z²` on `ℂ` and `h = 1` every hypothesis
  of `linearizingMap_spec` holds and `linearizingMap C h (1 / 100) ≠ 0`.
-/

@[expose] public section

open Metric Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- **The linearising map `D` of Bałaban's change of variables** (T. Bałaban, CMP 102 (1985) 277,
(49)–(50), C.md:33–41, :69; CMP 99 (1985) 75, (1.113)–(1.117)): `D(B)` is the limit of the
successive approximations `X_{n+1} = C (B - h X_n)`, `X₀ = 0`, of the fixed point of
`X ↦ C (B - h X)`. Where the approximations converge (`linearizingMap_eq_of_contraction`) this
is the fixed point; in the regime of `linearizingMap_spec` it is the source's `D`. -/
noncomputable def linearizingMap (C : E → Y) (h : Y →L[ℂ] E) (B : E) : Y :=
  limUnder atTop fun n : ℕ ↦ (fun X ↦ C (B - h X))^[n] 0

variable [CompleteSpace Y]

/-- **The successive approximations converge to the fixed point**: if `X ↦ C (B - h X)` maps the
closed ball of radius `r` into itself and is a `θ`-contraction there (`θ < 1`), and `X` is a
fixed point in that ball, then `linearizingMap C h B = X` and the approximations satisfy
`‖Sⁿ(0) - X‖ ≤ θⁿ r` (the uniform convergence of C.md:69). -/
theorem linearizingMap_eq_of_contraction {C : E → Y} {h : Y →L[ℂ] E} {B : E} {r θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : ∀ X ∈ closedBall (0 : Y) r, C (B - h X) ∈ closedBall (0 : Y) r)
    (hlip : ∀ X ∈ closedBall (0 : Y) r, ∀ X' ∈ closedBall (0 : Y) r,
      ‖C (B - h X) - C (B - h X')‖ ≤ θ * ‖X - X'‖)
    {X : Y} (hX : X ∈ closedBall (0 : Y) r) (hfix : X = C (B - h X)) :
    linearizingMap C h B = X ∧
      ∀ n : ℕ, ‖(fun X ↦ C (B - h X))^[n] 0 - X‖ ≤ θ ^ n * r := by
  obtain ⟨ξ, -, -, huniq, hit⟩ := exists_unique_fixedPoint_closedBall
    (S := fun X ↦ C (B - h X)) hr hθ0 hθ1 hmaps hlip
  have hXξ : X = ξ := huniq X hX hfix.symm
  rw [hXξ]
  refine ⟨?_, fun n ↦ (hit n).2⟩
  have ht : Tendsto (fun n : ℕ ↦ (fun X ↦ C (B - h X))^[n] 0) atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hit n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const r
  exact ht.limUnder_eq

/-- **The linearising map is Bałaban's `D`** ((48)–(55) of the proof of CMP 102b Proposition 3,
in the abstract setting, C.md:43–75; CMP 109 §2; not the range clauses of Proposition 3 and not
its (73)): if `Q h = 1`, `C` is analytic and bounded by `M` on the ball
of radius `ρ`, `C 0 = 0`, `C′(0) = 0` and `‖h‖ ≤ η`, then with `K = 8 M / ρ²` and
`b = min (ρ / 8) (1 / (4 K η + 1))`, the definition `linearizingMap C h` is analytic on the ball
of radius `b` and, for `‖B‖ < b`, solves `D = C(B - h D)` (49), linearises the constraint,
`Q (B - h D) + C (B - h D) = Q B` (48), obeys `‖D(B)‖ ≤ 2 K ‖B‖²` ((55)) and
`‖D(B) - C(B)‖ ≤ 4 K² η ‖B‖³` (`D^{(2)} = C^{(2)}`, C.md:85), and is the only solution of (49)
in the closed ball of radius `4 K b²`. -/
theorem linearizingMap_spec (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E) (hQh : ∀ w, Q (h w) = w)
    {C : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ) (hC : AnalyticOnNhd ℂ C (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ M) (hC0 : C 0 = 0) (hC1 : fderiv ℂ C 0 = 0)
    (hη : ‖h‖ ≤ η) :
    AnalyticOnNhd ℂ (linearizingMap C h)
        (ball 0 (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))),
        linearizingMap C h B = C (B - h (linearizingMap C h B)) ∧
        Q (B - h (linearizingMap C h B)) + C (B - h (linearizingMap C h B)) = Q B ∧
        ‖linearizingMap C h B‖ ≤ 2 * (8 * M / ρ ^ 2) * ‖B‖ ^ 2 ∧
        ‖linearizingMap C h B - C B‖ ≤ 4 * (8 * M / ρ ^ 2) ^ 2 * η * ‖B‖ ^ 3 ∧
        ∀ D' ∈ closedBall (0 : Y)
            (4 * (8 * M / ρ ^ 2) * min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) ^ 2),
          D' = C (B - h D') → D' = linearizingMap C h B := by
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange Q h hQh hρ hC hM hC0 hC1 hη
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  set K := 8 * M / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set b := min (ρ / 8) (1 / (4 * K * η + 1)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  have hbρ : b ≤ ρ / 8 := min_le_left _ _
  have hbη : 4 * K * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (4 * K * η + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) hb0.le]
  have h2b : 2 * b ≤ ρ / 4 := by linarith
  have hrem : ∀ x y : E, ‖x‖ ≤ 2 * b → ‖y‖ ≤ 2 * b →
      ‖C x - C y‖ ≤ K * (2 * b) * ‖x - y‖ := fun x y hx hy ↦ by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM h2b hx hy
    rwa [hC1, _root_.zero_apply, sub_zero] at this
  have hCb : ∀ z : E, ‖z‖ ≤ 2 * b → ‖C z‖ ≤ 4 * K * b ^ 2 := fun z hz ↦ by
    have h1 := hrem z 0 hz (by rw [norm_zero]; positivity)
    rw [hC0, sub_zero, sub_zero] at h1
    calc ‖C z‖ ≤ K * (2 * b) * ‖z‖ := h1
      _ ≤ K * (2 * b) * (2 * b) := by gcongr
      _ = 4 * K * b ^ 2 := by ring
  have hκη : K * (2 * b) * η < 1 := by nlinarith
  have hβ : b + η * (4 * K * b ^ 2) ≤ 2 * b := by nlinarith
  -- on the ball, the definition is the fixed point `D B` of the existence theorem
  have heq : ∀ B ∈ ball (0 : E) b, linearizingMap C h B = D B := fun B hB ↦ by
    have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
    have hsub : ∀ X ∈ closedBall (0 : Y) (4 * K * b ^ 2), ‖B - h X‖ ≤ 2 * b := fun X hX ↦ by
      have hXn := mem_closedBall_zero_iff.1 hX
      have : ‖h X‖ ≤ η * (4 * K * b ^ 2) :=
        (h.le_opNorm X).trans (mul_le_mul hη hXn (norm_nonneg _) hη0)
      calc ‖B - h X‖ ≤ ‖B‖ + ‖h X‖ := norm_sub_le _ _
        _ ≤ 2 * b := by linarith
    obtain ⟨hfix, -, hDn, -⟩ := hD B hB
    have hDr : D B ∈ closedBall (0 : Y) (4 * K * b ^ 2) := by
      rw [mem_closedBall_zero_iff]
      have hB2 : ‖B‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg B) hBb.le 2
      calc ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := hDn
        _ ≤ 2 * K * b ^ 2 := mul_le_mul_of_nonneg_left hB2 (by linarith)
        _ ≤ 4 * K * b ^ 2 := by nlinarith [sq_nonneg b]
    have hκ2 : 0 ≤ K * (2 * b) := mul_nonneg hK0 (by linarith)
    refine (linearizingMap_eq_of_contraction (C := C) (h := h) (B := B) (r := 4 * K * b ^ 2)
      (θ := K * (2 * b) * η) (by positivity) (mul_nonneg hκ2 hη0) hκη
      (fun X hX ↦ mem_closedBall_zero_iff.2 (hCb _ (hsub X hX))) (fun X hX X' hX' ↦ ?_)
      hDr hfix).1
    have h1 := hrem _ _ (hsub X hX) (hsub X' hX')
    have e : B - h X - (B - h X') = h (X' - X) := by rw [map_sub]; abel
    rw [e] at h1
    have h2 : ‖h (X' - X)‖ ≤ η * ‖X - X'‖ := by
      rw [← norm_neg, ← map_neg, neg_sub]
      exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    calc ‖C (B - h X) - C (B - h X')‖ ≤ K * (2 * b) * ‖h (X' - X)‖ := h1
      _ ≤ K * (2 * b) * (η * ‖X - X'‖) := mul_le_mul_of_nonneg_left h2 hκ2
      _ = K * (2 * b) * η * ‖X - X'‖ := by ring
  refine ⟨hDan.congr isOpen_ball fun B hB ↦ (heq B hB).symm, fun B hB ↦ ?_⟩
  rw [heq B hB]
  exact hD B hB

/-- **The linearising map of a constraint with a right inverse of its derivative** (CMP 102b
(47)–(49), (55), C.md:23–41, :69–73, with `C = F - F′(0)` the nonlinear part of the averages):
if `F` is analytic and bounded by `M` on the ball of radius `ρ`, `F 0 = 0`, `F′(0) h = 1` and
`‖h‖ ≤ η`, then with `K = 24 M / ρ²` the definition `D = linearizingMap (F - F′(0)) h` is
analytic on the ball of radius `b = min (ρ / 8) (1 / (4 K η + 1))` and, for `‖B‖ < b`,
`F (B - h D(B)) = F′(0) B` (the change linearises the constraint, (48)), `‖D(B)‖ ≤ 2 K ‖B‖²`
((55)), and `D(B)` is the only `D′` in the closed ball of radius `4 K b²` with
`F (B - h D′) = F′(0) B`. -/
theorem linearizingMap_spec_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η : ℝ}
    (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M)
    (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η) :
    AnalyticOnNhd ℂ (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h)
        (ball 0 (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))),
        F (B - h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B)) = fderiv ℂ F 0 B ∧
        ‖linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B‖ ≤
          2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2 ∧
        ∀ D' ∈ closedBall (0 : Y)
            (4 * (24 * M / ρ ^ 2) * min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) ^ 2),
          F (B - h D') = fderiv ℂ F 0 B →
            D' = linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B := by
  set P := fderiv ℂ F 0 with hPdef
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hPn : ‖P‖ ≤ 2 * M / ρ :=
    norm_fderiv_le_of_ball_zero hρ hF.differentiableOn hM (by rw [norm_zero]; positivity)
  have hCan : AnalyticOnNhd ℂ (fun z ↦ F z - P z) (ball 0 ρ) := fun z hz ↦
    (hF z hz).sub (P.analyticAt z)
  have hCM : ∀ z ∈ ball (0 : E) ρ, ‖F z - P z‖ ≤ 3 * M := fun z hz ↦ by
    have h₁ : ‖P z‖ ≤ 2 * M := by
      calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
        _ ≤ 2 * M / ρ * ρ := mul_le_mul hPn (mem_ball_zero_iff.1 hz).le (norm_nonneg _)
            (by positivity)
        _ = 2 * M := by field_simp
    calc ‖F z - P z‖ ≤ ‖F z‖ + ‖P z‖ := norm_sub_le _ _
      _ ≤ 3 * M := by linarith [hM z hz]
  have hC0 : (fun z ↦ F z - P z) 0 = 0 := by simp [hF0]
  have hC1 : fderiv ℂ (fun z ↦ F z - P z) 0 = 0 := by
    rw [fderiv_fun_sub (hF 0 (mem_ball_self hρ)).differentiableAt P.differentiableAt, P.fderiv,
      sub_self]
  obtain ⟨hDan, hD⟩ := linearizingMap_spec P h hFh hρ hCan hCM hC0 hC1 hη
  have e : 8 * (3 * M) / ρ ^ 2 = 24 * M / ρ ^ 2 := by ring
  rw [e] at hDan hD
  refine ⟨hDan, fun B hB ↦ ?_⟩
  obtain ⟨-, h₂, h₃, -, h₅⟩ := hD B hB
  refine ⟨by rw [← h₂]; abel, h₃, fun D' hD' hD'eq ↦ h₅ D' hD' ?_⟩
  show D' = F (B - h D') - P (B - h D')
  rw [hD'eq, map_sub, hFh]
  abel

omit [CompleteSpace Y] in
/-- **The chain rule of the change of variables** (CMP 102b (90), D.md:111: the functional
derivative of `W(A′ - H D(A′))` is `(1 - 𝔇*(A′) H*) (δW/δA)(A′ - H D(A′))`, here in derivative
form; true for any map in place of `linearizingMap`): if the linearising map is differentiable at
`B` and `W` at `B′ = B - h D(B)`,
then `B ↦ W (B - h D(B))` has derivative `W′(B′) ∘ (1 - h D′(B))` at `B`. With the fixed-point
identity on an open set, `D′(B) = C′(B′) (1 - h D′(B))` (`fderiv_linearizingChange`). -/
theorem hasFDerivAt_comp_sub_linearizingMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {C : E → Y} (h : Y →L[ℂ] E) {W : E → G} {B : E}
    (hD : DifferentiableAt ℂ (linearizingMap C h) B)
    (hW : DifferentiableAt ℂ W (B - h (linearizingMap C h B))) :
    HasFDerivAt (fun B ↦ W (B - h (linearizingMap C h B)))
      (fderiv ℂ W (B - h (linearizingMap C h B)) ∘L
        (1 - h ∘L fderiv ℂ (linearizingMap C h) B)) B := by
  have hgd : HasFDerivAt (fun B ↦ B - h (linearizingMap C h B))
      (1 - h ∘L fderiv ℂ (linearizingMap C h) B) B :=
    (hasFDerivAt_id B).sub (h.hasFDerivAt.comp B hD.hasFDerivAt)
  exact hW.hasFDerivAt.comp B hgd

/-- **Witness of the hypotheses of `linearizingMap_spec` at nonzero data**: for `C z = z²` on `ℂ`,
`Q = h = 1`, `ρ = M = η = 1`, every hypothesis holds (`C` analytic and bounded by `1` on the unit
ball, `C 0 = 0`, `C′(0) = 0`), and the linearising map does not vanish at `B = 1 / 100` (there
`D = (B - D)²`, and `D = 0` would give `B² = 0`). -/
theorem exists_linearizingMap_ne_zero :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2‖ ≤ 1) ∧ (0 : ℂ) ^ 2 = 0 ∧
      fderiv ℂ (fun z : ℂ ↦ z ^ 2) 0 = 0 ∧ ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 ∧
      linearizingMap (fun z : ℂ ↦ z ^ 2) (ContinuousLinearMap.id ℂ ℂ) (1 / 100) ≠ 0 := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2) (ball 0 1) := fun z _ ↦ analyticAt_id.pow 2
  have hM : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2‖ ≤ 1 := fun z hz ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le
  have h1 : fderiv ℂ (fun z : ℂ ↦ z ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℂ)).hasFDerivAt.fderiv]
    ext
    simp
  have hid : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨han, hM, by norm_num, h1, hid, fun h0 ↦ ?_⟩
  obtain ⟨-, hD⟩ := linearizingMap_spec (ContinuousLinearMap.id ℂ ℂ)
    (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ rfl) one_pos han hM (by norm_num) h1 hid
  have hB : (1 / 100 : ℂ) ∈ ball (0 : ℂ)
      (min (1 / 8) (1 / (4 * (8 * 1 / 1 ^ 2) * 1 + 1))) := by
    rw [mem_ball_zero_iff]
    norm_num
  have hfix := (hD (1 / 100) hB).1
  rw [h0] at hfix
  norm_num at hfix
