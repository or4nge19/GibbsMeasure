/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingStep
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeNear

/-!
# The linearising change of variables at a general background

T. Bałaban, CMP 109 (1987), §2 after (2.10), at a background `V = exp (i Z₀) ≠ 1` near the flat
field, for one averaging step on the torus `(ℤ/LN)^ι`, `Q̃ = coarseLogC` the constraint
`-i log M(exp (i ·))` and `Q = Q̃′(0)` its flat linearisation with right inverse
`h = axialBondFieldCLM`, `‖h‖ ≤ L^{d-1}`. Everything is reduced to
`exists_linearizingChange_of_near`: a constraint `F` analytic and bounded on a ball, `F(0) = 0`,
with `‖F′(0) - Q‖ L^{d-1} ≤ 1/2`, which holds by the Cauchy estimate for the second derivative
(`norm_fderiv_sub_fderiv_le_of_ball_zero`) once `‖Z₀‖` is small; then
`h_V = h (F′(0) h)⁻¹` is a right inverse of `Q_V = F′(0)` with `‖h_V‖ ≤ 2 L^{d-1}`.

**Bałaban's chart** (`mulChart`). The configurations near `V` are `exp (i B) V`; their generator
`mulChart Z₀ B = -i log (exp (i B) exp (i Z₀))` (link by link, `NormedSpace.localLog`) satisfies
`exp (i mulChart Z₀ B) = exp (i B) V` (`expField_mulChart`) on a ball uniform in the volume
(`exists_ball_localLog`, `norm_exp_mul_exp_sub_one_le`), and the constraint reads only the
configuration (`coarseLogC_congr`), so `Q̃_V(B) = Q̃(mulChart Z₀ B)` is the averaged constraint of
`exp (i B) V`: the holomorphic double-contour average of the `Aˣ`-valued field `exp (i B) V`,
analytic jointly in `(Z₀, B)` (`analyticAt_mulChart`), with `Q̃_V(B) = Q̃(B)` near `0` at `V = 1`
(`eventually_mulChart_zero`).

**Theorems.** `exists_uniform_linearizingChange_mulChart`: there are `r₀, b > 0` and `K ≥ 0`,
depending on `d`, `L` and `A` only, such that on every torus and for every `‖Z₀‖ ≤ r₀` there are
`h_V` and `D` analytic on `‖B‖ < b` with, for `B′ = B - h_V D(B)`,
`-i log M(exp (i B′) V) = -i log M(V) + Q_V B` and `‖D(B)‖ ≤ 2 K ‖B‖²`. At the volume-uniform
background field `Z₀ = E Y(b₀)`, `-i log M(V) = b₀`
(`exists_uniform_linearizingChange_backgroundField`). The same in the additive chart
`Z₀ + B`: `exists_uniform_linearizingChange_at`.

**Not in this file.** The `k`-step averages on the nested domains, `SU(n)`, and the kernel decay
of `D`.
-/

@[expose] public section

open Filter Topology Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The linearising change of variables at a general background, volume-uniformly**, in the
additive chart: see the module documentation. -/
theorem exists_uniform_linearizingChange_at (L : ℕ) [NeZero L] :
    ∃ r₀ b K : ℝ, 0 < r₀ ∧ 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z₀‖ ≤ r₀ →
      ∃ (h' : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A))
        (D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A)),
        (∀ w, fderiv ℂ (coarseLogC L N) Z₀ (h' w) = w) ∧
        ‖h'‖ ≤ 2 * (L : ℝ) ^ (Fintype.card ι - 1) ∧ AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          coarseLogC L N (Z₀ + (B - h' (D B))) =
            coarseLogC L N Z₀ + fderiv ℂ (coarseLogC L N) Z₀ B ∧ ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 < η := by positivity
  set K : ℝ := 24 * 2 / (R / 2) ^ 2 with hK
  refine ⟨min (R / 4) (R ^ 2 / (16 * η)), min (R / 2 / 8) (1 / (8 * K * η + 1)), K,
    lt_min (by positivity) (by positivity), lt_min (by positivity) (by positivity),
    by positivity, fun N _ Z₀ hZ₀ ↦ ?_⟩
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQdef, fderiv_coarseLogC_zero_apply, axialBondFieldCLM_apply,
      linearAverageC_axialBondFieldC]
  have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hb1 : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z‖ ≤ 1 := fun Z hZ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
  have hZ₀R : ‖Z₀‖ ≤ R / 4 := hZ₀.trans (min_le_left _ _)
  have hmem (B : LatticeLink (ι → ZMod (L * N)) ι → A) (hB : B ∈ ball 0 (R / 2)) :
      Z₀ + B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R := by
    rw [mem_ball_zero_iff] at hB ⊢
    linarith [norm_add_le Z₀ B]
  set F : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A) :=
    fun B ↦ coarseLogC L N (Z₀ + B) - coarseLogC L N Z₀ with hF
  have hFan : AnalyticOnNhd ℂ F (ball 0 (R / 2)) := fun B hB ↦
    (AnalyticAt.comp (g := coarseLogC L N) (f := fun B ↦ Z₀ + B) (han _ (hmem B hB))
      (analyticAt_const.add analyticAt_id)).sub analyticAt_const
  have hFM : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (R / 2), ‖F B‖ ≤ 2 :=
    fun B hB ↦ (norm_sub_le _ _).trans (by
      linarith [hb1 _ (hmem B hB), hb1 Z₀ (mem_ball_zero_iff.2 (by linarith))])
  have hF0 : F 0 = 0 := by simp [hF]
  have hF' : fderiv ℂ F 0 = fderiv ℂ (coarseLogC L N) Z₀ := by
    rw [hF, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hP : ‖fderiv ℂ F 0 - Q‖ * η ≤ 1 / 2 := by
    rw [hF']
    have h₁ := norm_fderiv_sub_fderiv_le_of_ball_zero hR han hb1 hZ₀R
      (by rw [norm_zero]; positivity)
    rw [sub_zero] at h₁
    have h₂ : ‖Z₀‖ ≤ R ^ 2 / (16 * η) := hZ₀.trans (min_le_right _ _)
    have h₃ : 8 * 1 / R ^ 2 * ‖Z₀‖ ≤ 1 / (2 * η) := by
      calc 8 * 1 / R ^ 2 * ‖Z₀‖ ≤ 8 * 1 / R ^ 2 * (R ^ 2 / (16 * η)) := by gcongr
        _ = 1 / (2 * η) := by field_simp; ring
    calc ‖fderiv ℂ (coarseLogC L N) Z₀ - Q‖ * η ≤ 1 / (2 * η) * η := by
          gcongr
          exact h₁.trans h₃
      _ = 1 / 2 := by field_simp
  obtain ⟨h', D, hPh', hh', hDan, hD⟩ := exists_linearizingChange_of_near Q
    (axialBondFieldCLM A L N) hQh (by positivity : 0 < R / 2) hFan hFM hF0
    (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N)) hP
  rw [hF'] at hPh' hD
  refine ⟨h', D, hPh', hh', hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hD B hB
  refine ⟨?_, h₂⟩
  exact (add_sub_cancel _ _).symm.trans (congrArg _ h₁)

/-! ### Bałaban's multiplicative chart -/

section MulChart

theorem norm_exp_mul_exp_sub_one_le (a b : A) :
    ‖NormedSpace.exp a * NormedSpace.exp b - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) - 1 := by
  refine (NormedSpace.norm_mul_sub_one_le _ _).trans ?_
  have h₁ := NormedSpace.norm_exp_sub_one_le a
  have h₂ := NormedSpace.norm_exp_sub_one_le b
  have := mul_le_mul (show 1 + ‖NormedSpace.exp a - 1‖ ≤ Real.exp ‖a‖ by linarith)
    (show 1 + ‖NormedSpace.exp b - 1‖ ≤ Real.exp ‖b‖ by linarith) (by positivity) (by positivity)
  rw [Real.exp_add]
  linarith

variable (A) in
/-- **The local logarithm on a ball about `1`**: for some `ρ > 0` it is analytic on the ball of
radius `ρ`, inverse to `exp` there, and `‖log a‖ ≤ (2 / ρ) ‖a - 1‖`. -/
theorem exists_ball_localLog : ∃ ρ > 0, AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρ) ∧
    ∀ a : A, ‖a - 1‖ < ρ → NormedSpace.exp (NormedSpace.localLog ℂ A a) = a ∧
      ‖NormedSpace.localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := by
  obtain ⟨ρ₁, hρ₁, han, hle⟩ := NormedSpace.exists_norm_localLog_le A
  obtain ⟨δ, hδ, hδexp⟩ :=
    Metric.eventually_nhds_iff_ball.1 (NormedSpace.localLog_spec ℂ A).2.2.2.2
  have hm : 0 < min (ρ₁ / 2) δ := lt_min (by positivity) hδ
  have hm₁ : min (ρ₁ / 2) δ ≤ ρ₁ / 2 := min_le_left _ _
  refine ⟨min (ρ₁ / 2) δ, hm, han.mono (ball_subset_ball (by linarith)), fun a ha ↦ ⟨?_, ?_⟩⟩
  · exact hδexp a (by rw [mem_ball, dist_eq_norm]; exact ha.trans_le (min_le_right _ _))
  · refine (hle a (ha.le.trans hm₁)).trans ?_
    gcongr
    linarith

variable {Y : Type*}

/-- **Bałaban's chart at a background** `V = exp (i Z₀)`: the generator
`-i log (exp (i B) exp (i Z₀))` of the configuration `exp (i B) V`, link by link
(`expField_mulChart`). -/
noncomputable def mulChart (Z₀ B : Y → A) : Y → A :=
  fun l ↦ -(Complex.I • NormedSpace.localLog ℂ A
    (NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l)))

theorem exp_I_smul_mulChart {Z₀ B : Y → A} {l : Y}
    (h : NormedSpace.exp (NormedSpace.localLog ℂ A
      (NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l))) =
        NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l)) :
    NormedSpace.exp (Complex.I • mulChart Z₀ B l) =
      NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l) := by
  rw [mulChart, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg, h]

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart is multiplicative**: where the logarithm inverts `exp`, `exp (i Z) = exp (i B) V`
for `Z = mulChart Z₀ B`. -/
theorem expField_mulChart {X : Type*} {Z₀ B : LatticeLink X ι → A}
    (h : ∀ l, NormedSpace.exp (NormedSpace.localLog ℂ A
      (NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l))) =
        NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l)) :
    expField (mulChart Z₀ B) = fun l ↦ expField B l * expField Z₀ l :=
  funext fun l ↦ Units.ext (by
    simp only [coe_expField, Units.val_mul]
    exact exp_I_smul_mulChart (h l))

/-- **The constraint reads the configuration only**: `-i log M(exp (i Z))` depends on `Z` through
`exp (i Z)`. -/
theorem coarseLogC_congr {L N : ℕ} {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : expField Z = expField Z') : coarseLogC L N Z = coarseLogC L N Z' := by
  funext c
  simp only [coarseLogC, blockAverageC, averageLogC, h]

theorem analyticAt_mulChart [Fintype Y] {ρ : ℝ}
    (han : AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρ)) {p : (Y → A) × (Y → A)}
    (hp : ∀ l, ‖NormedSpace.exp (Complex.I • p.2 l) * NormedSpace.exp (Complex.I • p.1 l) - 1‖
      < ρ) :
    AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦ mulChart q.1 q.2) p := by
  refine AnalyticAt.pi fun l ↦ ?_
  have h₁ : AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦ q.1 l) p :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Y ↦ A) l).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  have h₂ : AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦ q.2 l) p :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Y ↦ A) l).comp
      (ContinuousLinearMap.snd ℂ _ _)).analyticAt p
  have hm : AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦
      NormedSpace.exp (Complex.I • q.2 l) * NormedSpace.exp (Complex.I • q.1 l)) p :=
    (AnalyticAt.comp (g := NormedSpace.exp) (f := fun q : (Y → A) × (Y → A) ↦ Complex.I • q.2 l)
      (NormedSpace.exp_analytic (𝕂 := ℂ) _) h₂.fun_const_smul).mul
      (AnalyticAt.comp (g := NormedSpace.exp) (f := fun q : (Y → A) × (Y → A) ↦ Complex.I • q.1 l)
        (NormedSpace.exp_analytic (𝕂 := ℂ) _) h₁.fun_const_smul)
  exact (AnalyticAt.comp (g := NormedSpace.localLog ℂ A) (han _
    (by rw [mem_ball, dist_eq_norm]; exact hp l)) hm).fun_const_smul.fun_neg

theorem eventually_mulChart_zero [Finite Y] :
    ∀ᶠ B in 𝓝 (0 : Y → A), mulChart 0 B = B := by
  have h (l : Y) : ∀ᶠ B in 𝓝 (0 : Y → A), mulChart 0 B l = B l := by
    have ht : Tendsto (fun B : Y → A ↦ Complex.I • B l) (𝓝 0) (𝓝 0) := by
      have := ((continuous_apply l).tendsto (0 : Y → A)).const_smul Complex.I
      simp only [Pi.zero_apply, smul_zero] at this
      exact this
    filter_upwards [ht.eventually (NormedSpace.localLog_spec ℂ A).2.2.2.1] with B hB
    simp only [mulChart, Pi.zero_apply, smul_zero, NormedSpace.exp_zero, mul_one, hB, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  filter_upwards [Filter.eventually_all.2 h] with B hB
  exact funext hB

variable (A) in
/-- **The linearising change of variables at a general background in Bałaban's chart**,
uniformly in the volume: there are `r₀, b > 0` and `K ≥ 0`, depending on `d`, `L` and `A` only,
such that on every torus and for every `‖Z₀‖ ≤ r₀`, with `Q_V` the derivative at `0` of
`B ↦ -i log M(exp (i B) V)`, `V = exp (i Z₀)`, there are a right inverse `h_V` of `Q_V` with
`‖h_V‖ ≤ 2 L^{d-1}` and `D` analytic on `‖B‖ < b` such that `B′ = B - h_V D(B)` gives
`exp (i Z′) = exp (i B′) V` for `Z′ = mulChart Z₀ B′` and `-i log M(exp (i B′) V) =
-i log M(V) + Q_V B`, with `‖D(B)‖ ≤ 2 K ‖B‖²`. -/
theorem exists_uniform_linearizingChange_mulChart (L : ℕ) [NeZero L] :
    ∃ r₀ b K : ℝ, 0 < r₀ ∧ 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z₀‖ ≤ r₀ →
      ∃ (h' : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A))
        (D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A)),
        (∀ w, fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 (h' w) = w) ∧
        ‖h'‖ ≤ 2 * (L : ℝ) ^ (Fintype.card ι - 1) ∧ AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          expField (mulChart Z₀ (B - h' (D B))) =
            (fun l ↦ expField (B - h' (D B)) l * expField Z₀ l) ∧
          coarseLogC L N (mulChart Z₀ (B - h' (D B))) =
            coarseLogC L N Z₀ + fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 B ∧
          ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  obtain ⟨ρ, hρ, hlogan, hlog⟩ := exists_ball_localLog A
  set c : ℝ := min (ρ / 2) (ρ * R / 4) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcρ : c < ρ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨s, hs, hsφ⟩ := exists_pos_forall_lt_of_tendsto (φ := fun r ↦ Real.exp (2 * r) - 1)
    (by fun_prop) (by simp) hc0
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 < η := by positivity
  set K : ℝ := 24 * 2 / (s / 2) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (s / 4) (s ^ 2 / (16 * η)), min (s / 2 / 8) (1 / (8 * K * η + 1)), K,
    lt_min (by positivity) (by positivity), lt_min (by positivity) (by positivity),
    hK0, fun N _ Z₀ hZ₀ ↦ ?_⟩
  -- on the ball of radius `s` the products of exponentials are within `c` of `1`
  have hprod (p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)) (hp : ‖p‖ < s)
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖NormedSpace.exp (Complex.I • p.2 l) * NormedSpace.exp (Complex.I • p.1 l) - 1‖ < c := by
    refine (norm_exp_mul_exp_sub_one_le _ _).trans_lt ?_
    have h₁ : ‖Complex.I • p.2 l‖ ≤ ‖p‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_le_pi_norm p.2 l).trans (norm_snd_le p)
    have h₂ : ‖Complex.I • p.1 l‖ ≤ ‖p‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_le_pi_norm p.1 l).trans (norm_fst_le p)
    calc Real.exp (‖Complex.I • p.2 l‖ + ‖Complex.I • p.1 l‖) - 1
        ≤ Real.exp (2 * ‖p‖) - 1 := by gcongr; linarith
      _ < c := hsφ ‖p‖ (norm_nonneg _) hp.le
  have hmc (p : (LatticeLink (ι → ZMod (L * N)) ι → A) × (LatticeLink (ι → ZMod (L * N)) ι → A))
      (hp : ‖p‖ < s) : ‖mulChart p.1 p.2‖ < R := by
    have hl (l : LatticeLink (ι → ZMod (L * N)) ι) : ‖mulChart p.1 p.2 l‖ ≤ R / 2 := by
      have hx := hprod p hp l
      rw [mulChart, norm_neg, norm_smul, Complex.norm_I, one_mul]
      refine (hlog _ (hx.trans hcρ)).2.trans ?_
      calc 2 / ρ * ‖NormedSpace.exp (Complex.I • p.2 l) *
            NormedSpace.exp (Complex.I • p.1 l) - 1‖ ≤ 2 / ρ * (ρ * R / 4) := by
            gcongr
            exact hx.le.trans (min_le_right _ _)
        _ = R / 2 := by field_simp; ring
    exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 hl).trans_lt (by linarith)
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQdef, fderiv_coarseLogC_zero_apply, axialBondFieldCLM_apply,
      linearAverageC_axialBondFieldC]
  have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L N) (ball 0 R) := fun Z hZ ↦
    analyticAt_pi_iff.2 fun c ↦ (hball N c).1 Z hZ
  have hb1 : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
      ‖coarseLogC L N Z‖ ≤ 1 := fun Z hZ ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ (hball N c).2 Z hZ
  set G : (LatticeLink (ι → ZMod (L * N)) ι → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) →
      (LatticeLink (ι → ZMod N) ι → A) := fun p ↦ coarseLogC L N (mulChart p.1 p.2) with hG
  have hGan : AnalyticOnNhd ℂ G (ball 0 s) := fun p hp ↦
    AnalyticAt.comp (g := coarseLogC L N) (f := fun q : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ mulChart q.1 q.2)
      (han _ (mem_ball_zero_iff.2 (hmc p (mem_ball_zero_iff.1 hp))))
      (analyticAt_mulChart hlogan fun l ↦ (hprod p (mem_ball_zero_iff.1 hp) l).trans hcρ)
  have hGb : ∀ p ∈ ball (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)) s, ‖G p‖ ≤ 1 := fun p hp ↦
    hb1 _ (mem_ball_zero_iff.2 (hmc p (mem_ball_zero_iff.1 hp)))
  have hderiv (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (hZ : ‖Z‖ < s) :
      HasFDerivAt (fun B ↦ G (Z, B))
        ((fderiv ℂ G (Z, 0)).comp (ContinuousLinearMap.inr ℂ _ _)) 0 := by
    have hZ' : ((Z, 0) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)) ∈ ball 0 s := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hZ
    exact (hGan _ hZ').differentiableAt.hasFDerivAt.comp
      (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (hasFDerivAt_prodMk_right Z 0)
  have hQG : (fderiv ℂ G ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      (0 : LatticeLink (ι → ZMod (L * N)) ι → A))).comp (ContinuousLinearMap.inr ℂ _ _) = Q := by
    have h₁ := (hderiv 0 (by rw [norm_zero]; exact hs)).fderiv
    have hev : (fun B ↦ G (0, B)) =ᶠ[𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A)]
        coarseLogC L N := by
      filter_upwards [eventually_mulChart_zero (A := A)
        (Y := LatticeLink (ι → ZMod (L * N)) ι)] with B hB
      simp only [hG, hB]
    rw [← h₁, hev.fderiv_eq]
  have hZ₀s : ‖Z₀‖ ≤ s / 4 := hZ₀.trans (min_le_left _ _)
  have hmem (B : LatticeLink (ι → ZMod (L * N)) ι → A) (hB : ‖B‖ < s / 2) :
      ‖((Z₀, B) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A))‖ < s := by
    rw [Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have hFan : AnalyticOnNhd ℂ (fun B ↦ G (Z₀, B) - G (Z₀, 0)) (ball 0 (s / 2)) := fun B hB ↦
    (AnalyticAt.comp (g := G) (f := fun B ↦ (Z₀, B))
      (hGan _ (mem_ball_zero_iff.2 (hmem B (mem_ball_zero_iff.1 hB))))
      (analyticAt_const.prod analyticAt_id)).sub analyticAt_const
  have hFM : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (s / 2),
      ‖G (Z₀, B) - G (Z₀, 0)‖ ≤ 2 := fun B hB ↦
    (norm_sub_le _ _).trans (by
      linarith [hGb _ (mem_ball_zero_iff.2 (hmem B (mem_ball_zero_iff.1 hB))),
        hGb _ (mem_ball_zero_iff.2 (hmem 0 (by rw [norm_zero]; positivity)))])
  have hF0 : (fun B ↦ G (Z₀, B) - G (Z₀, 0)) 0 = 0 := sub_self _
  have hF' : fderiv ℂ (fun B ↦ G (Z₀, B) - G (Z₀, 0)) 0 =
      (fderiv ℂ G (Z₀, 0)).comp (ContinuousLinearMap.inr ℂ _ _) := by
    rw [fderiv_sub_const]
    exact (hderiv Z₀ (by linarith)).fderiv
  have hP : ‖fderiv ℂ (fun B ↦ G (Z₀, B) - G (Z₀, 0)) 0 - Q‖ * η ≤ 1 / 2 := by
    rw [hF', ← hQG, ← ContinuousLinearMap.sub_comp]
    have h₁ := norm_fderiv_sub_fderiv_le_of_ball_zero hs hGan hGb (x := (Z₀, 0))
      (y := ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        (0 : LatticeLink (ι → ZMod (L * N)) ι → A)))
      (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact hZ₀s)
      (by rw [Prod.norm_def, norm_zero, max_self]; positivity)
    rw [Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)] at h₁
    have h₂ : ‖Z₀‖ ≤ s ^ 2 / (16 * η) := hZ₀.trans (min_le_right _ _)
    have h₃ : 8 * 1 / s ^ 2 * ‖Z₀‖ ≤ 1 / (2 * η) := by
      calc 8 * 1 / s ^ 2 * ‖Z₀‖ ≤ 8 * 1 / s ^ 2 * (s ^ 2 / (16 * η)) := by gcongr
        _ = 1 / (2 * η) := by field_simp; ring
    have h₄ : ‖(fderiv ℂ G (Z₀, 0) - fderiv ℂ G ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        (0 : LatticeLink (ι → ZMod (L * N)) ι → A))).comp (ContinuousLinearMap.inr ℂ _ _)‖ ≤
        ‖fderiv ℂ G (Z₀, 0) - fderiv ℂ G ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
          (0 : LatticeLink (ι → ZMod (L * N)) ι → A))‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℂ _ _))
    calc _ ≤ 1 / (2 * η) * η := by
          gcongr
          exact h₄.trans (h₁.trans h₃)
      _ = 1 / 2 := by field_simp
  obtain ⟨h', D, hPh', hh', hDan, hD⟩ := exists_linearizingChange_of_near Q
    (axialBondFieldCLM A L N) hQh (by positivity : 0 < s / 2) hFan hFM hF0
    (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N)) hP
  have hF'' : fderiv ℂ (fun B ↦ G (Z₀, B) - G (Z₀, 0)) 0 =
      fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 := fderiv_sub_const _
  rw [hF''] at hPh' hD
  refine ⟨h', D, hPh', hh', hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hD B hB
  rw [mem_ball_zero_iff, lt_min_iff] at hB
  have hBK : 8 * K * η * ‖B‖ < 1 := by
    have := hB.2
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg B]
  have hhD : ‖h' (D B)‖ ≤ ‖B‖ / 2 := by
    calc ‖h' (D B)‖ ≤ ‖h'‖ * ‖D B‖ := h'.le_opNorm _
      _ ≤ (2 * η) * (2 * K * ‖B‖ ^ 2) := mul_le_mul hh' h₂ (norm_nonneg _) (by positivity)
      _ = (4 * K * η * ‖B‖) * ‖B‖ := by ring
      _ ≤ (1 / 2) * ‖B‖ := by gcongr; linarith
      _ = ‖B‖ / 2 := by ring
  have hB' : ‖B - h' (D B)‖ < s / 2 := by
    calc ‖B - h' (D B)‖ ≤ ‖B‖ + ‖h' (D B)‖ := norm_sub_le _ _
      _ < s / 2 := by linarith [hB.1]
  have hexp (B' : LatticeLink (ι → ZMod (L * N)) ι → A) (hB' : ‖B'‖ < s / 2) :
      expField (mulChart Z₀ B') = fun l ↦ expField B' l * expField Z₀ l :=
    expField_mulChart fun l ↦ (hlog _ ((hprod (Z₀, B') (hmem B' hB') l).trans hcρ)).1
  have hexp0 : expField (mulChart Z₀ 0) = expField Z₀ := by
    rw [hexp 0 (by rw [norm_zero]; positivity)]
    funext l
    simp [expField]
  refine ⟨hexp _ hB', ?_, h₂⟩
  rw [← coarseLogC_congr hexp0, ← h₁]
  exact (add_sub_cancel _ _).symm

end MulChart

variable [FiniteDimensional ℂ A] {o : List ι}

/-- **The linearising change at the volume-uniform background field, in Bałaban's chart**: there
are `ε, b > 0` and `K ≥ 0`, depending on `d`, `L`, `A` and `τ` only, such that on every torus,
for the background field `Ψ` of `exists_uniform_backgroundField`, data `‖b₀‖ < ε`,
`V = exp (i Z₀)`, `Z₀ = E Y(b₀)`, and `Q_V` the derivative at `0` of `B ↦ -i log M(exp (i B) V)`,
there are a right inverse `h_V` of `Q_V` with `‖h_V‖ ≤ 2 L^{d-1}` and `D` analytic on `‖B‖ < b`
such that `B′ = B - h_V D(B)` gives `-i log M(exp (i B′) V) = b₀ + Q_V B` (with
`exp (i Z′) = exp (i B′) V`, `Z′ = mulChart Z₀ B′`) and `‖D(B)‖ ≤ 2 K ‖B‖²`. -/
theorem exists_uniform_linearizingChange_backgroundField (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε b K : ℝ, 0 < ε ∧ 0 < b ∧ 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N],
      ∃ Ψ : (LatticeLink (ι → ZMod N) ι → A) →
          (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ Ψ (ball 0 ε) ∧ ∀ b₀ ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
          IsBackgroundFieldEq A L N o τ b₀ (Ψ b₀) ∧
          ∃ (h' : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ]
              (LatticeLink (ι → ZMod (L * N)) ι → A))
            (D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A)),
            (∀ w, fderiv ℂ (fun B ↦ coarseLogC L N (mulChart (axialEmbed A L N o (Ψ b₀).1) B))
              0 (h' w) = w) ∧
            ‖h'‖ ≤ 2 * (L : ℝ) ^ (Fintype.card ι - 1) ∧ AnalyticOnNhd ℂ D (ball 0 b) ∧
            ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
              expField (mulChart (axialEmbed A L N o (Ψ b₀).1) (B - h' (D B))) =
                (fun l ↦ expField (B - h' (D B)) l * expField (axialEmbed A L N o (Ψ b₀).1) l) ∧
              coarseLogC L N (mulChart (axialEmbed A L N o (Ψ b₀).1) (B - h' (D B))) =
                b₀ + fderiv ℂ (fun B ↦ coarseLogC L N
                  (mulChart (axialEmbed A L N o (Ψ b₀).1) B)) 0 B ∧
              ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2 := by
  obtain ⟨ε, _r, C, hε, -, hC, h⟩ := exists_uniform_backgroundField L ho ho' τ hτ hfaith
  obtain ⟨r₀, b, K, hr₀, hb, hK, hlin⟩ := exists_uniform_linearizingChange_mulChart (ι := ι) A L
  refine ⟨min ε (r₀ / (C + 1)), b, K, lt_min hε (by positivity), hb, hK, fun N _ ↦ ?_⟩
  obtain ⟨Ψ, hΨan, hΨ⟩ := h N
  refine ⟨Ψ, hΨan.mono (ball_subset_ball (min_le_left _ _)), fun b₀ hb₀ ↦ ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ (by positivity)] at hb₀
  have hb₀ε : b₀ ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε := mem_ball_zero_iff.2 hb₀.1
  obtain ⟨heq, hΨn, -⟩ := hΨ b₀ hb₀ε
  have hZ₀ : ‖axialEmbed A L N o (Ψ b₀).1‖ ≤ r₀ := by
    refine (norm_axialEmbed_le _).trans ((norm_fst_le _).trans (hΨn.trans ?_))
    nlinarith [norm_nonneg b₀]
  obtain ⟨h', D, hPh', hh', hDan, hD⟩ := hlin N _ hZ₀
  refine ⟨heq, h', D, hPh', hh', hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hD B hB
  exact ⟨h₁, h₂.trans (by rw [heq.1]), h₃⟩

end LatticeGauge
