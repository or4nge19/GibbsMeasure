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
(`NormedSpace.exists_ball_localLog`, `NormedSpace.norm_exp_mul_exp_sub_one_le`), and the constraint
reads only the configuration (`coarseLogC_congr`), so `Q̃_V(B) = Q̃(mulChart Z₀ B)` is the averaged
constraint of `exp (i B) V`: the holomorphic double-contour average of the `Aˣ`-valued field
`exp (i B) V`, analytic jointly in `(Z₀, B)` (`analyticAt_mulChart`), with `Q̃_V(B) = Q̃(B)` near
`0` at `V = 1` (`eventually_mulChart_zero`).

**Theorems.** `exists_uniform_linearizingChange_mulChart`: there are `r₀, b > 0` and `K ≥ 0`,
depending on `d`, `L` and `A` only, such that on every torus and for every `‖Z₀‖ ≤ r₀` there are
`h_V` and `D` analytic on `‖B‖ < b` with, for `B′ = B - h_V D(B)`,
`-i log M(exp (i B′) V) = -i log M(V) + Q_V B` and `‖D(B)‖ ≤ 2 K ‖B‖²`. At the volume-uniform
background field `Z₀ = E Y(b₀)`, `-i log M(V) = b₀`
(`exists_uniform_linearizingChange_backgroundField`). The same in the additive chart
`Z₀ + B`: `exists_uniform_linearizingChange_at`.

**One setup** (`exists_uniform_mulChart`): radii `R, s` depending on `d`, `L`, `A` only such that
for `‖Z₀‖ ≤ s / 4` the constraint in the chart is analytic and bounded on the ball of radius `s/2`,
multiplicative, equal to `-i log M(V)` at `0`, with `‖F′(0) - Q‖ ≤ 8 s⁻² ‖Z₀‖`, and, for Hermitian
`Z₀`, commuting with the adjoint (`mulChart_fieldStar`: the local logarithm commutes with `⋆` and
takes inverses to opposites near `1`).

**Real changes** (`exists_uniform_linearizingChange_mulChart_real`, CMP 99 (1985), 75, Sect. E
normalisation: the flat `h` is kept and the linear part is the flat `Q`): `-i log M(exp (i B′) V)
= -i log M(V) + Q B`, and for Hermitian `Z₀` the change commutes with the adjoint,
`D(B⋆) = D(B)⋆` (equivariance of `exists_linearizingChange_of_norm_fderiv_sub_le`).

**`SU(n)`** (`exists_uniform_linearizingChange_mulChart_traceless`): for traceless `Z₀` the change
maps traceless `B` to traceless `D(B)` (the chart keeps traceless fields traceless near `1`,
`mulChart_mem_tracelessFields`, and the solution of a contraction lies in every closed subspace
it preserves, `fixedPoint_mem_of_mapsTo`), and is real for Hermitian `Z₀`.

**Not in this file.** The `k`-step averages on the nested domains and the kernel decay of `D`.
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

omit [Fintype ι] [LinearOrder ι] in
/-- **Bałaban's chart commutes with the adjoint at a Hermitian background**: if `Z₀` is
Hermitian and the products `exp (i B) exp (i Z₀)`, `exp (i B⋆) exp (i Z₀)` lie in a ball about `1`
on which the local logarithm commutes with `⋆` and takes inverses to opposites, then
`mulChart Z₀ B⋆ = (mulChart Z₀ B)⋆`. -/
theorem mulChart_fieldStar {Y : Type*} {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → NormedSpace.localLog ℂ A (star a) =
      star (NormedSpace.localLog ℂ A a) ∧ ∀ u : Aˣ, (u : A) = a →
        NormedSpace.localLog ℂ A ((u⁻¹ : Aˣ) : A) = -NormedSpace.localLog ℂ A a)
    {Z₀ B : Y → A} (hZ₀ : fieldStar Z₀ = Z₀)
    (hB : ∀ l, ‖NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l) - 1‖ < ρ)
    (hB' : ∀ l, ‖NormedSpace.exp (Complex.I • star (B l)) *
      NormedSpace.exp (Complex.I • Z₀ l) - 1‖ < ρ) :
    mulChart Z₀ (fieldStar B) = fieldStar (mulChart Z₀ B) := by
  funext l
  have hZl : star (Z₀ l) = Z₀ l := congrFun hZ₀ l
  have hsI (z : A) : star (Complex.I • z) = -(Complex.I • star z) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]
  set u : Aˣ := expUnit (Complex.I • star (B l)) * expUnit (Complex.I • Z₀ l) with hu
  have hu' : (u : A) = NormedSpace.exp (Complex.I • star (B l)) *
      NormedSpace.exp (Complex.I • Z₀ l) := by
    rw [hu, Units.val_mul, coe_expUnit, coe_expUnit]
  have hstar : star (NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l)) =
      ((u⁻¹ : Aˣ) : A) := by
    rw [star_mul, NormedSpace.star_exp, NormedSpace.star_exp, hsI, hsI, hZl, hu, mul_inv_rev,
      Units.val_mul, coe_expUnit_inv, coe_expUnit_inv]
  simp only [mulChart, fieldStar_apply]
  rw [star_neg, star_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_neg,
    ← (hρ _ (hB l)).1, hstar, (hρ _ (hB' l)).2 u hu', smul_neg]

variable (A) in
/-- **The averaged constraint in Bałaban's chart, uniformly in the volume**: there are `R, s > 0`,
depending on `d`, `L` and `A` only, such that on every torus, for `‖Z₀‖ ≤ s / 4`, the map
`F(B) = -i log M(exp (i B) exp (i Z₀))` (`coarseLogC` of `mulChart Z₀ B`) is analytic and bounded
by `1` on the ball of radius `s / 2`, `mulChart Z₀ B` stays in the ball of radius `R` of
`exists_ball_coarseLogC`, `exp (i mulChart Z₀ B) = exp (i B) exp (i Z₀)`, `F(0) = -i log M(V)`,
`‖F′(0) - Q‖ ≤ 8 s⁻² ‖Z₀‖` (`Q` the flat linear average), and, for Hermitian `Z₀`, `F` commutes
with the adjoint. -/
theorem exists_uniform_mulChart (L : ℕ) [NeZero L] :
    ∃ R s : ℝ, 0 < R ∧ 0 < s ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z₀‖ ≤ s / 4 →
      (∀ c, AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c)
        (ball 0 R)) ∧
      AnalyticOnNhd ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) (ball 0 (s / 2)) ∧
      (∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (s / 2),
        ‖coarseLogC L N (mulChart Z₀ B)‖ ≤ 1 ∧
        expField (mulChart Z₀ B) = (fun l ↦ expField B l * expField Z₀ l) ∧
        ‖mulChart Z₀ B‖ < R) ∧
      coarseLogC L N (mulChart Z₀ 0) = coarseLogC L N Z₀ ∧
      ‖fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 -
          fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0‖ ≤ 8 / s ^ 2 * ‖Z₀‖ ∧
      (fieldStar Z₀ = Z₀ → ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (s / 2),
        coarseLogC L N (mulChart Z₀ (fieldStar B)) =
          fieldStar (coarseLogC L N (mulChart Z₀ B))) := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  obtain ⟨ρ, hρ, hlogan, hlog⟩ := NormedSpace.exists_ball_localLog A
  obtain ⟨ρs, hρs, hstarinv⟩ := Metric.eventually_nhds_iff_ball.1
    ((NormedSpace.eventually_localLog_star ℂ A).and (NormedSpace.eventually_localLog_inv ℂ A))
  set c : ℝ := min (min (ρ / 2) (ρ * R / 4)) ρs with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) hρs
  have hcρ : c < ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hcR : c ≤ ρ * R / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hcs : c ≤ ρs := min_le_right _ _
  obtain ⟨s, hs, hsφ⟩ := exists_pos_forall_lt_of_tendsto (φ := fun r ↦ Real.exp (2 * r) - 1)
    (by fun_prop) (by simp) hc0
  refine ⟨R, s, hR, hs, fun N _ Z₀ hZ₀ ↦ ?_⟩
  -- on the ball of radius `s` the products of exponentials are within `c` of `1`
  have hprod (p : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → A)) (hp : ‖p‖ < s)
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖NormedSpace.exp (Complex.I • p.2 l) * NormedSpace.exp (Complex.I • p.1 l) - 1‖ < c := by
    refine (NormedSpace.norm_exp_mul_exp_sub_one_le _ _).trans_lt ?_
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
            exact hx.le.trans hcR
        _ = R / 2 := by field_simp; ring
    exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 hl).trans_lt (by linarith)
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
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
  have hmem (B : LatticeLink (ι → ZMod (L * N)) ι → A) (hB : ‖B‖ < s / 2) :
      ‖((Z₀, B) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A))‖ < s := by
    rw [Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have hexp (B' : LatticeLink (ι → ZMod (L * N)) ι → A) (hB' : ‖B'‖ < s / 2) :
      expField (mulChart Z₀ B') = fun l ↦ expField B' l * expField Z₀ l :=
    expField_mulChart fun l ↦ (hlog _ ((hprod (Z₀, B') (hmem B' hB') l).trans hcρ)).1
  have hexp0 : expField (mulChart Z₀ 0) = expField Z₀ := by
    rw [hexp 0 (by rw [norm_zero]; positivity)]
    funext l
    simp [expField]
  refine ⟨fun c ↦ (hball N c).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    exact AnalyticAt.comp (g := G) (f := fun B ↦ (Z₀, B))
      (hGan _ (mem_ball_zero_iff.2 (hmem B (mem_ball_zero_iff.1 hB))))
      (analyticAt_const.prod analyticAt_id)
  · intro B hB
    have hmcB : ‖mulChart Z₀ B‖ < R := hmc (Z₀, B) (hmem B (mem_ball_zero_iff.1 hB))
    exact ⟨hb1 _ (mem_ball_zero_iff.2 hmcB), hexp B (mem_ball_zero_iff.1 hB), hmcB⟩
  · exact coarseLogC_congr hexp0
  · -- `‖F′(0) - Q‖ ≤ 8 s⁻² ‖Z₀‖` by the Cauchy estimate for the second derivative of `G`
    have hZ₀s : ‖Z₀‖ ≤ s / 4 := hZ₀
    have hF' : fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 =
        (fderiv ℂ G (Z₀, 0)).comp (ContinuousLinearMap.inr ℂ _ _) :=
      (hderiv Z₀ (by linarith)).fderiv
    rw [hF', ← hQG, ← ContinuousLinearMap.sub_comp]
    have h₁ := norm_fderiv_sub_fderiv_le_of_ball_zero hs hGan hGb (x := (Z₀, 0))
      (y := ((0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        (0 : LatticeLink (ι → ZMod (L * N)) ι → A)))
      (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact hZ₀s)
      (by rw [Prod.norm_def, norm_zero, max_self]; positivity)
    rw [Prod.mk_sub_mk, sub_zero, sub_zero, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)] at h₁
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℂ _ _))).trans (h₁.trans_eq ?_)
    ring
  · -- reality: the chart and the constraint commute with the adjoint
    intro hZ₀h B hB
    have hBs : ‖B‖ < s / 2 := mem_ball_zero_iff.1 hB
    have hBs' : ‖fieldStar B‖ < s / 2 := by rwa [norm_fieldStar]
    have hmul : mulChart Z₀ (fieldStar B) = fieldStar (mulChart Z₀ B) :=
      mulChart_fieldStar (ρ := ρs) (fun a ha ↦ hstarinv a (by rwa [mem_ball, dist_eq_norm]))
        hZ₀h (fun l ↦ (hprod (Z₀, B) (hmem B hBs) l).trans_le hcs)
        (fun l ↦ (hprod (Z₀, fieldStar B) (hmem _ hBs') l).trans_le hcs)
    rw [hmul, coarseLogC_fieldStar_of_analyticOnNhd (fun c ↦ (hball N c).1)
      (hmc (Z₀, B) (hmem B hBs))]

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
  obtain ⟨R, s, hR, hs, hset⟩ := exists_uniform_mulChart (ι := ι) A L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 < η := by positivity
  set K : ℝ := 24 * 2 / (s / 2) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (s / 4) (s ^ 2 / (16 * η)), min (s / 2 / 8) (1 / (8 * K * η + 1)), K,
    lt_min (by positivity) (by positivity), lt_min (by positivity) (by positivity),
    hK0, fun N _ Z₀ hZ₀ ↦ ?_⟩
  obtain ⟨-, hFan, hFb, hF0, hFQ, -⟩ := hset N Z₀ (hZ₀.trans (min_le_left _ _))
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQdef, fderiv_coarseLogC_zero_apply, axialBondFieldCLM_apply,
      linearAverageC_axialBondFieldC]
  set F := fun B ↦ coarseLogC L N (mulChart Z₀ B) - coarseLogC L N Z₀ with hF
  have hFan' : AnalyticOnNhd ℂ F (ball 0 (s / 2)) := fun B hB ↦ (hFan B hB).sub analyticAt_const
  have hFM : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) (s / 2), ‖F B‖ ≤ 2 :=
    fun B hB ↦ (norm_sub_le _ _).trans (by
      linarith [(hFb B hB).1, hF0 ▸ (hFb 0 (mem_ball_self (by positivity))).1])
  have hF0' : F 0 = 0 := by simp [hF, hF0]
  have hF' : fderiv ℂ F 0 = fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 :=
    fderiv_sub_const _
  have hP : ‖fderiv ℂ F 0 - Q‖ * η ≤ 1 / 2 := by
    rw [hF']
    have h₂ : ‖Z₀‖ ≤ s ^ 2 / (16 * η) := hZ₀.trans (min_le_right _ _)
    calc ‖fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 - Q‖ * η
        ≤ 8 / s ^ 2 * ‖Z₀‖ * η := by gcongr
      _ ≤ 8 / s ^ 2 * (s ^ 2 / (16 * η)) * η := by gcongr
      _ = 1 / 2 := by field_simp; ring
  obtain ⟨h', D, hPh', hh', hDan, hD⟩ := exists_linearizingChange_of_near Q
    (axialBondFieldCLM A L N) hQh (by positivity : 0 < s / 2) hFan' hFM hF0'
    (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N)) hP
  rw [hF'] at hPh' hD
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
  refine ⟨(hFb _ (mem_ball_zero_iff.2 hB')).2.1, ?_, h₂⟩
  have := h₁
  simp only [hF] at this
  rw [← this]
  abel

variable (A) in
/-- **The linearising change at a general background with the flat right inverse, real for real
data** (CMP 99 (1985), 75, Sect. E: the right inverse is kept and the linear part is the flat
average): there are `r₀, b > 0`, depending on `d`, `L` and `A` only, such that on every torus
and for every `‖Z₀‖ ≤ r₀` there is `D` analytic on `‖B‖ < b` with, for `h = axialBondFieldCLM`
and `Q` the flat linear average, `exp (i Z′) = exp (i B′) V` (`Z′ = mulChart Z₀ B′`,
`B′ = B - h D(B)`) and `-i log M(exp (i B′) V) = -i log M(V) + Q B`; for Hermitian `Z₀` the
change commutes with the adjoint, `D(B⋆) = D(B)⋆`, so it maps Hermitian `B` to Hermitian
changes. -/
theorem exists_uniform_linearizingChange_mulChart_real (L : ℕ) [NeZero L] :
    ∃ r₀ b : ℝ, 0 < r₀ ∧ 0 < b ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → A), ‖Z₀‖ ≤ r₀ →
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → A) → (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) b,
          expField (mulChart Z₀ (B - axialBondFieldCLM A L N (D B))) =
            (fun l ↦ expField (B - axialBondFieldCLM A L N (D B)) l * expField Z₀ l) ∧
          coarseLogC L N (mulChart Z₀ (B - axialBondFieldCLM A L N (D B))) =
            coarseLogC L N Z₀ + linearAverageC L N B ∧
          (fieldStar Z₀ = Z₀ → D (fieldStar B) = fieldStar (D B)) := by
  obtain ⟨R, s, hR, hs, hset⟩ := exists_uniform_mulChart (ι := ι) A L
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 < η := by positivity
  set ρ := s / 2 with hρ
  set K : ℝ := 8 * 2 / ρ ^ 2 with hK
  refine ⟨min (s / 4) (s ^ 2 / (32 * η)), min (ρ / 4) (1 / (4 * K * η + 1)) / 2,
    lt_min (by positivity) (by positivity), by positivity, fun N _ Z₀ hZ₀ ↦ ?_⟩
  obtain ⟨-, hFan, hFb, hF0, hFQ, hFstar⟩ := hset N Z₀ (hZ₀.trans (min_le_left _ _))
  set Q := fderiv ℂ (coarseLogC (A := A) (ι := ι) L N) 0 with hQdef
  have hQ (x : LatticeLink (ι → ZMod (L * N)) ι → A) : Q x = linearAverageC L N x :=
    fderiv_coarseLogC_zero_apply x
  have hQh (w : LatticeLink (ι → ZMod N) ι → A) : Q (axialBondFieldCLM A L N w) = w := by
    rw [hQ, axialBondFieldCLM_apply, linearAverageC_axialBondFieldC]
  set F := fun B ↦ coarseLogC L N (mulChart Z₀ B) - coarseLogC L N Z₀ with hF
  have hFan' : AnalyticOnNhd ℂ F (ball 0 ρ) := fun B hB ↦ (hFan B hB).sub analyticAt_const
  have hFM : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ρ, ‖F B‖ ≤ 2 :=
    fun B hB ↦ (norm_sub_le _ _).trans (by
      linarith [(hFb B hB).1, hF0 ▸ (hFb 0 (mem_ball_self (by positivity))).1])
  have hF0' : F 0 = 0 := by simp [hF, hF0]
  have hF' : fderiv ℂ F 0 = fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 :=
    fderiv_sub_const _
  have hδη : 4 * (8 / s ^ 2 * ‖Z₀‖) * η ≤ 1 := by
    have h₂ : ‖Z₀‖ ≤ s ^ 2 / (32 * η) := hZ₀.trans (min_le_right _ _)
    calc 4 * (8 / s ^ 2 * ‖Z₀‖) * η ≤ 4 * (8 / s ^ 2 * (s ^ 2 / (32 * η))) * η := by gcongr
      _ = 1 := by field_simp; ring
  obtain ⟨D, hDan, hD, hDσ, -⟩ := exists_linearizingChange_of_norm_fderiv_sub_le Q
    (axialBondFieldCLM A L N) hQh (by positivity : 0 < ρ) hFan' hFM hF0'
    (norm_axialBondFieldCLM_le (ι := ι) (A := A) (L := L) (N := N)) (by rw [hF']; exact hFQ)
    hδη
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, -, -, h₄, -⟩ := hD B hB
  have hB' : ‖B - axialBondFieldCLM A L N (D B)‖ < ρ :=
    (mem_ball_zero_iff.1 h₄).trans_le ((min_le_left _ _).trans (by linarith))
  refine ⟨(hFb _ (mem_ball_zero_iff.2 hB')).2.1, ?_, fun hZ₀h ↦ ?_⟩
  · simp only [hF] at h₁
    rw [hQ] at h₁
    rw [← h₁]
    abel
  · -- `F` and `Q` commute with the adjoint, and `h` does
    have hV : fieldStar (coarseLogC L N Z₀) = coarseLogC L N Z₀ := by
      have := hFstar hZ₀h 0 (mem_ball_self (by positivity))
      rw [map_zero, hF0] at this
      exact this.symm
    refine hDσ (fieldStar (A := A)).toLinearMap.toAddMonoidHom
      (fieldStar (A := A)).toLinearMap.toAddMonoidHom norm_fieldStar norm_fieldStar
      (fun y ↦ axialBondFieldC_fieldStar y) (fun z hz ↦ ?_) (fun z ↦ ?_) B hB
    · have hzρ : z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) ρ :=
        ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
      change coarseLogC L N (mulChart Z₀ (fieldStar z)) - coarseLogC L N Z₀ =
        fieldStar (coarseLogC L N (mulChart Z₀ z) - coarseLogC L N Z₀)
      rw [hFstar hZ₀h z hzρ, map_sub, hV]
    · change Q (fieldStar z) = fieldStar (Q z)
      rw [hQ, hQ]
      exact linearAverageC_star z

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

/-! ### `SU(n)` at a general background -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- **Bałaban's chart keeps traceless fields traceless**: if `Z₀` and `B` are traceless and the
products `exp (i B) exp (i Z₀)` lie in a ball about `1` on which the local logarithm of a matrix of
determinant `1` is traceless, then `mulChart Z₀ B` is traceless. -/
theorem mulChart_mem_tracelessFields {Y : Type*} {ρ : ℝ}
    (hρ : ∀ a : Matrix n n ℂ, ‖a - 1‖ < ρ → a.det = 1 →
      (NormedSpace.localLog ℂ (Matrix n n ℂ) a).trace = 0)
    {Z₀ B : Y → Matrix n n ℂ} (hZ₀ : Z₀ ∈ tracelessFields n Y) (hB : B ∈ tracelessFields n Y)
    (hBρ : ∀ l, ‖NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l) - 1‖ < ρ) :
    mulChart Z₀ B ∈ tracelessFields n Y := fun l ↦ by
  have hdet : (NormedSpace.exp (Complex.I • B l) * NormedSpace.exp (Complex.I • Z₀ l)).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_exp, Matrix.det_exp, Matrix.trace_smul, Matrix.trace_smul,
      hB l, hZ₀ l, smul_zero, NormedSpace.exp_zero, one_mul]
  rw [mulChart, Matrix.trace_neg, Matrix.trace_smul, hρ _ (hBρ l) hdet, smul_zero, neg_zero]

variable (n) in
/-- **The linearising change at a general background for `SU(n)`, real and traceless**: there are
`r₀, b > 0`, depending on `d`, `L` and `n` only, such that on every torus, for traceless `Z₀` with
`‖Z₀‖ ≤ r₀`, there is `D` analytic on `‖B‖ < b` with, for `h = axialBondFieldCLM` and `Q` the flat
linear average, `exp (i Z′) = exp (i B′) V` and `-i log M(exp (i B′) V) = -i log M(V) + Q B`
(`B′ = B - h D(B)`), `D(B)` traceless for traceless `B`, and, for Hermitian `Z₀`,
`D(B⋆) = D(B)⋆`. -/
theorem exists_uniform_linearizingChange_mulChart_traceless (L : ℕ) [NeZero L] :
    ∃ r₀ b : ℝ, 0 < r₀ ∧ 0 < b ∧ ∀ (N : ℕ) [NeZero N]
      (Z₀ : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ), ‖Z₀‖ ≤ r₀ →
      Z₀ ∈ tracelessFields n _ →
      ∃ D : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
          (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        AnalyticOnNhd ℂ D (ball 0 b) ∧
        ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) b,
          expField (mulChart Z₀ (B - axialBondFieldCLM _ L N (D B))) =
            (fun l ↦ expField (B - axialBondFieldCLM _ L N (D B)) l * expField Z₀ l) ∧
          coarseLogC L N (mulChart Z₀ (B - axialBondFieldCLM _ L N (D B))) =
            coarseLogC L N Z₀ + linearAverageC L N B ∧
          (B ∈ tracelessFields n _ → D B ∈ tracelessFields n _) ∧
          (fieldStar Z₀ = Z₀ → D (fieldStar B) = fieldStar (D B)) := by
  obtain ⟨R, s₁, hR, hs₁, hset⟩ := exists_uniform_mulChart (ι := ι) (Matrix n n ℂ) L
  obtain ⟨ρt, hρt, htr⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_trace_localLog_eq_zero (n := n))
  obtain ⟨s₂, hs₂, hs₂φ⟩ := exists_pos_forall_lt_of_tendsto (φ := fun r ↦ Real.exp r - 1)
    (by fun_prop) (by simp) hρt
  set s := min s₁ s₂ with hs
  have hs0 : 0 < s := lt_min hs₁ hs₂
  set η : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) with hη
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hη0 : 0 < η := by positivity
  set ρ := s / 2 with hρ
  set K : ℝ := 8 * 2 / ρ ^ 2 with hK
  refine ⟨min (s / 4) (s ^ 2 / (32 * η)), min (ρ / 4) (1 / (4 * K * η + 1)) / 2,
    lt_min (by positivity) (by positivity), by positivity, fun N _ Z₀ hZ₀ hZ₀t ↦ ?_⟩
  have hZ₀s₁ : ‖Z₀‖ ≤ s₁ / 4 :=
    hZ₀.trans ((min_le_left _ _).trans (by linarith [min_le_left s₁ s₂]))
  obtain ⟨hcomp, hFan, hFb, hF0, hFQ, hFstar⟩ := hset N Z₀ hZ₀s₁
  have hρs₁ : ρ ≤ s₁ / 2 := by linarith [min_le_left s₁ s₂]
  set Q := fderiv ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0 with hQdef
  have hQ (x : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) : Q x = linearAverageC L N x :=
    fderiv_coarseLogC_zero_apply x
  have hQh (w : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
      Q (axialBondFieldCLM _ L N w) = w := by
    rw [hQ, axialBondFieldCLM_apply, linearAverageC_axialBondFieldC]
  set F := fun B ↦ coarseLogC L N (mulChart Z₀ B) - coarseLogC L N Z₀ with hF
  have hFan' : AnalyticOnNhd ℂ F (ball 0 ρ) := fun B hB ↦
    (hFan B (ball_subset_ball hρs₁ hB)).sub analyticAt_const
  have hFM : ∀ B ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ρ, ‖F B‖ ≤ 2 :=
    fun B hB ↦ (norm_sub_le _ _).trans (by
      linarith [(hFb B (ball_subset_ball hρs₁ hB)).1,
        hF0 ▸ (hFb 0 (mem_ball_self (by positivity))).1])
  have hF0' : F 0 = 0 := by simp [hF, hF0]
  have hF' : fderiv ℂ F 0 = fderiv ℂ (fun B ↦ coarseLogC L N (mulChart Z₀ B)) 0 :=
    fderiv_sub_const _
  have hδ : ‖fderiv ℂ F 0 - Q‖ ≤ 8 / s ^ 2 * ‖Z₀‖ := by
    rw [hF']
    refine hFQ.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : s ≤ s₁ := min_le_left _ _
    gcongr
  have hδη : 4 * (8 / s ^ 2 * ‖Z₀‖) * η ≤ 1 := by
    have h₂ : ‖Z₀‖ ≤ s ^ 2 / (32 * η) := hZ₀.trans (min_le_right _ _)
    calc 4 * (8 / s ^ 2 * ‖Z₀‖) * η ≤ 4 * (8 / s ^ 2 * (s ^ 2 / (32 * η))) * η := by gcongr
      _ = 1 := by field_simp; ring
  obtain ⟨D, hDan, hD, hDσ, hDS⟩ := exists_linearizingChange_of_norm_fderiv_sub_le Q
    (axialBondFieldCLM _ L N) hQh (by positivity : 0 < ρ) hFan' hFM hF0'
    (norm_axialBondFieldCLM_le (ι := ι) (A := Matrix n n ℂ) (L := L) (N := N)) hδ hδη
  -- traceless: the chart and the constraint keep traceless fields traceless on the ball
  have hprod (z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (hz : ‖z‖ < ρ)
      (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖NormedSpace.exp (Complex.I • z l) * NormedSpace.exp (Complex.I • Z₀ l) - 1‖ < ρt := by
    refine (NormedSpace.norm_exp_mul_exp_sub_one_le _ _).trans_lt ?_
    have h₁ : ‖Complex.I • z l‖ ≤ ‖z‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact norm_le_pi_norm z l
    have h₂ : ‖Complex.I • Z₀ l‖ ≤ ‖Z₀‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact norm_le_pi_norm Z₀ l
    have hZs : ‖Z₀‖ ≤ s / 4 := hZ₀.trans (min_le_left _ _)
    have hss₂ : s ≤ s₂ := min_le_right _ _
    refine lt_of_le_of_lt ?_ (hs₂φ (‖z‖ + ‖Z₀‖) (by positivity) (by linarith))
    gcongr
  have hmt (z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (hz : ‖z‖ < ρ)
      (hzt : z ∈ tracelessFields n _) : mulChart Z₀ z ∈ tracelessFields n _ :=
    mulChart_mem_tracelessFields (ρ := ρt) (fun a ha ↦ htr a (by rwa [mem_ball, dist_eq_norm]))
      hZ₀t hzt (hprod z hz)
  have hct (z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (hz : ‖z‖ < ρ)
      (hzt : z ∈ tracelessFields n _) : coarseLogC L N (mulChart Z₀ z) ∈ tracelessFields n _ :=
    coarseLogC_mem_tracelessFields_of_analyticOnNhd hcomp (hmt z hz hzt)
      (hFb z (ball_subset_ball hρs₁ (mem_ball_zero_iff.2 hz))).2.2
  have hV : coarseLogC L N Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
    rw [← hF0]
    exact hct 0 (by rw [norm_zero]; positivity) (tracelessFields n _).zero_mem
  refine ⟨D, hDan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, -, -, h₄, -⟩ := hD B hB
  have hB' : ‖B - axialBondFieldCLM _ L N (D B)‖ < ρ :=
    (mem_ball_zero_iff.1 h₄).trans_le ((min_le_left _ _).trans (by linarith))
  refine ⟨(hFb _ (ball_subset_ball hρs₁ (mem_ball_zero_iff.2 hB'))).2.1, ?_, fun hBt ↦ ?_,
    fun hZ₀h ↦ ?_⟩
  · simp only [hF] at h₁
    rw [hQ] at h₁
    rw [← h₁]
    abel
  · refine hDS (tracelessFields n _) (tracelessFields n _)
      (Submodule.closed_of_finiteDimensional _) (fun y hy ↦ axialBondFieldC_mem_tracelessFields hy)
      (fun z hz hzt ↦ ?_) (fun z hzt ↦ ?_) B hB hBt
    · have hzρ : ‖z‖ < ρ :=
        (mem_ball_zero_iff.1 hz).trans_le ((min_le_left _ _).trans (by linarith))
      exact (tracelessFields n _).sub_mem (hct z hzρ hzt) hV
    · rw [hQ]
      exact linearAverageC_mem_tracelessFields hzt
  · have hVs : fieldStar (coarseLogC L N Z₀) = coarseLogC L N Z₀ := by
      have := hFstar hZ₀h 0 (mem_ball_self (by positivity))
      rw [map_zero, hF0] at this
      exact this.symm
    refine hDσ (fieldStar (A := Matrix n n ℂ)).toLinearMap.toAddMonoidHom
      (fieldStar (A := Matrix n n ℂ)).toLinearMap.toAddMonoidHom norm_fieldStar norm_fieldStar
      (fun y ↦ axialBondFieldC_fieldStar y) (fun z hz ↦ ?_) (fun z ↦ ?_) B hB
    · have hzρ : z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) (s₁ / 2) :=
        ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
      change coarseLogC L N (mulChart Z₀ (fieldStar z)) - coarseLogC L N Z₀ =
        fieldStar (coarseLogC L N (mulChart Z₀ z) - coarseLogC L N Z₀)
      rw [hFstar hZ₀h z hzρ, map_sub, hVs]
    · change Q (fieldStar z) = fieldStar (Q z)
      rw [hQ, hQ]
      exact linearAverageC_star z

end SpecialUnitary

end LatticeGauge
