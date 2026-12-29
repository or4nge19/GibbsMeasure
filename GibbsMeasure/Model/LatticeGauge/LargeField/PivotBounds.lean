/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius

/-!
# The pivot data bounds

YM3_main.tex (upstream `5d883a6`), (eq:potential-pivot-bounds) (L38947–38956): for the pivot data
`β_c(P, 𝒜) = ψ^lin_V(𝖢_V 𝒜_c)(b₀(c))` and `𝖩𝖻_c(P, 𝒜) = 𝖭_V(𝖢_V 𝒜_c)` (II-41-33/34), if
`α = sup |𝒜| < r_P°` then `|β_c| ≤ 2 C_P α ≤ 1` and `|𝖩𝖻_c| ≤ α/(4 r_P°) < 1/4`, with
`C_P = max{C_Q, 2L²/r₁}` and `r_P° = r₃/(2 C_P)` (II-41-44, L38866–38867). "The second estimate
uses (II-41-54), its vanishing at zero, and the Schwarz estimate on each complex radial line."

* `pivotJacobianCorrection_eq_comp`: `𝖭_V(B₀) = H_V ∘ π_c ∘ 𝖣_V′(B₀) ∘ ι_{b₀(c)}` where `𝖣_V` is
  differentiable; `analyticOnNhd_pivotJacobianCorrection`: `𝖭_V` is holomorphic on
  `sup |B₀| < r₃` under the hypotheses of II-41-50.
* `norm_le_div_mul_norm_of_mem_ball`: the Schwarz lemma with a linear gain, `‖g z‖ ≤ (M/R)‖z‖`.
* `norm_oneStepDerivative_le`: `‖ℓ_V‖ ≤ r₁⁻¹` (Cauchy at the centre). The elimination bound
  `sup |𝖢_V 𝒜| ≤ 2L² r₁⁻¹ sup |𝒜|` at its printed constant (L38843) and `sup |𝒜_c| ≤ sup |𝒜|` are
  `norm_pivotElimination_le`, `norm_restrictDoubleBlock_le` (PivotChartAnalytic); the
  bounds below read `C_P ≥ 2L²/r₁` through them.
* `pivotValue_pivotJacobian_bounds`: **reduction of (eq:potential-pivot-bounds)** to the
  hypotheses of II-41-50 (`f_V` holomorphic and bounded by `1` on `sup |B| < r₁`, `L m_c(V)`
  invertible, `|H_V| ≤ 2L²`), for `C_Q ≥ 1` (the source has `C_Q ≥ 8`, L38787) and
  `r₁ ≤ 8L`; `pivotValue_pivotJacobian_bounds_averageLogRadius`: the same at the source's
  `r₁ = r_*/40` (L38824), `r_*` W118's `averageLogRadius` (I-10-93), where `r₁ ≤ 8L` holds.

* `analyticAt_oneStepConstraint_apply`: `B ↦ f_V(B)(c)` is holomorphic on the domain of the
  complex branch at `c`; `pivotRightInverse_single`: `𝗁_V(δ_c d) = δ_{b₀(c)}(H_V d)`;
  `hasStrictFDerivAt_oneStepRemainder_apply`, `oneStepRemainder_single_pivotLink_of_ne`,
  `pivotCorrectionIterate_single_pivotLink`, `exists_tendsto_iterate_norm_le` (abstract: the
  iterates of a small perturbation of a map with vanishing strict derivative);
  `pivotJacobian_zero_of_mem`: **`𝖩𝖻_c(P, 0) = 0` at one coarse bond**, for `V ∈ 𝒪'_c` at that
  bond only (PivotChartAnalytic's `pivotJacobian_zero` asks it at every bond);
  `jacobianPotentialOn_zero_of_mem`: `𝕍^J(Y; P, 0) = 0` for `V ∈ 𝒪'_c`, `c ∈ Γ`.

The hypotheses of II-41-50 at the source's chart domain are discharged for `V = e^{iã}`,
`sup |ã| ≤ ς_{0,c}` (`pivotValue_pivotJacobian_bounds_expField`, PivotChartRadius), and for every
`V` with a unitary gauge `V^h = e^{iã}` on each double block
(`pivotValue_pivotJacobian_bounds_of_gaugeTransform`, PivotChartGauge).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

namespace LatticeGauge.LargeField

/-- **The Schwarz lemma with a linear gain** (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`): a
holomorphic map on the ball `‖w‖ < R` of a complex normed space, bounded by `M` there, with
`g 0 = 0`, satisfies `‖g z‖ ≤ (M / R) ‖z‖` on that ball. -/
theorem norm_le_div_mul_norm_of_mem_ball {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {g : E → G} {R M : ℝ}
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hM : ∀ w ∈ ball (0 : E) R, ‖g w‖ ≤ M)
    (hg0 : g 0 = 0) {z : E} (hz : z ∈ ball (0 : E) R) : ‖g z‖ ≤ M / R * ‖z‖ := by
  have hmaps : Set.MapsTo g (ball 0 R) (closedBall (g 0) M) := fun w hw ↦ by
    rw [mem_closedBall, hg0, dist_zero_right]
    exact hM w hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  rwa [hg0, dist_zero_right, dist_zero_right] at h

/-- **The zero-start iterates of a small perturbation of a map with vanishing strict derivative**
(the local form of II-41-43): if `R` has strict derivative `0` at `0` and `R 0 = 0`, then for
`u : G →L E`, `v : F →L E` and every `ε > 0`, for `X` near `0` the iterates of
`d ↦ R(u X - v d)` from `0` converge to some `d` with `‖d‖ ≤ ε ‖X‖`: near `0` the map is a
`1/2`-contraction of the ball of radius `2η ‖u‖ ‖X‖`, `η` a small Lipschitz constant of `R`. -/
theorem exists_tendsto_iterate_norm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {R : E → F} (hR : HasStrictFDerivAt R (0 : E →L[ℂ] F) 0) (hR0 : R 0 = 0)
    (u : G →L[ℂ] E) (v : F →L[ℂ] E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in 𝓝 (0 : G), ∃ d : F,
      Tendsto (fun m ↦ (fun d ↦ R (u X - v d))^[m] 0) atTop (𝓝 d) ∧ ‖d‖ ≤ ε * ‖X‖ := by
  obtain ⟨Cv, hCv⟩ : ∃ C, C = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ C, C = ‖u‖ := ⟨_, rfl⟩
  have hCv0 : 0 ≤ Cv := hCv ▸ norm_nonneg _
  have hCu0 : 0 ≤ Cu := hCu ▸ norm_nonneg _
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ε / (2 * (Cu + 1))) (1 / (2 * (Cv + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hηu : 2 * η * Cu ≤ ε := by
    have h1 : η ≤ ε / (2 * (Cu + 1)) := hη ▸ min_le_left _ _
    have h3 : ε / (2 * (Cu + 1)) * (2 * (Cu + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have h4 : 0 ≤ ε / (2 * (Cu + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hCu0]
  have hηv : η * Cv ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (Cv + 1)) := hη ▸ min_le_right _ _
    have h2 : 1 / (2 * (Cv + 1)) * Cv ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hCv0).trans h2
  obtain ⟨s, hs, hlip⟩ := hR.exists_lipschitzOnWith_of_nnnorm_lt (Real.toNNReal η)
    (by rw [nnnorm_zero]; exact Real.toNNReal_pos.2 hη0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hlipR : ∀ x ∈ s, ∀ y ∈ s, ‖R x - R y‖ ≤ η * ‖x - y‖ := fun x hx y hy ↦
    (lipschitzOnWith_iff_norm_sub_le.1 hlip hx hy).trans_eq
      (by rw [Real.coe_toNNReal η hη0.le])
  filter_upwards [Metric.ball_mem_nhds (0 : G) (show 0 < δ / (2 * Cu + 1) by positivity)]
    with X hX
  rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hX
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * η * Cu * ‖X‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have huX : ‖u X‖ ≤ Cu * ‖X‖ := hCu ▸ u.le_opNorm X
  have hvd : ∀ d, ‖v d‖ ≤ Cv * ‖d‖ := fun d ↦ hCv ▸ v.le_opNorm d
  have hin : ∀ d ∈ closedBall (0 : F) ρ, u X - v d ∈ s := by
    intro d hd
    rw [mem_closedBall_zero_iff] at hd
    apply hball
    rw [mem_ball_zero_iff]
    have h1 := norm_sub_le (u X) (v d)
    have h2 := hvd d
    have h3 : Cv * ‖d‖ ≤ Cv * ρ := mul_le_mul_of_nonneg_left hd hCv0
    have h4 : Cv * ρ ≤ Cu * ‖X‖ := by rw [hρ]; nlinarith [norm_nonneg X]
    nlinarith [norm_nonneg X]
  have hK : Real.toNNReal (η * Cv) < 1 := Real.toNNReal_lt_one.2 (by linarith)
  have hlipF : LipschitzOnWith (Real.toNNReal (η * Cv)) (fun d ↦ R (u X - v d))
      (closedBall 0 ρ) := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun d₁ h₁ d₂ h₂ ↦ ?_
    have h := hlipR _ (hin d₁ h₁) _ (hin d₂ h₂)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    have h' := mul_le_mul_of_nonneg_left (hvd (d₂ - d₁)) hη0.le
    rw [norm_sub_rev d₂ d₁] at h'
    rw [Real.coe_toNNReal _ (mul_nonneg hη0.le hCv0)]
    nlinarith
  have h0mem : (0 : F) ∈ closedBall 0 ρ := mem_closedBall_self hρ0
  have hF0 : ‖R (u X - v 0)‖ ≤ η * Cu * ‖X‖ := by
    have h := hlipR _ (hin 0 h0mem) _ (hball (mem_ball_self hδ))
    rw [map_zero, sub_zero, hR0, sub_zero, sub_zero] at h
    rw [map_zero, sub_zero]
    nlinarith
  have hmaps : Set.MapsTo (fun d ↦ R (u X - v d)) (closedBall 0 ρ) (closedBall 0 ρ) := by
    intro d hd
    have h := (lipschitzOnWith_iff_norm_sub_le.1 hlipF) hd h0mem
    rw [mem_closedBall_zero_iff] at hd ⊢
    rw [Real.coe_toNNReal _ (mul_nonneg hη0.le hCv0), sub_zero] at h
    have h1 := norm_le_insert' (R (u X - v d)) (R (u X - v 0))
    have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg hη0.le hCv0)
    have h3 := mul_le_mul_of_nonneg_right hηv hρ0
    have h4 : ρ = 2 * (η * Cu * ‖X‖) := by rw [hρ]; ring
    linarith
  obtain ⟨y, hy, -, -, -, hlim⟩ :=
    hlipF.exists_unique_isFixedPt_of_mapsTo hK isClosed_closedBall.isComplete hmaps h0mem
  refine ⟨y, hlim, (mem_closedBall_zero_iff.1 hy).trans ?_⟩
  rw [hρ]
  exact mul_le_mul_of_nonneg_right hηu (norm_nonneg _)

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The pivot Jacobian correction through the derivative of `𝖣_V`** (II-41-54, L38899):
where `𝖣_V` is differentiable at `B₀`, `𝖭_V(B₀) = H_V ∘ π_c ∘ 𝖣_V′(B₀) ∘ ι_{b₀(c)}`, `π_c` the
coordinate `c` and `ι_{b₀(c)}` the insertion at the pivot. -/
theorem pivotJacobianCorrection_eq_comp
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {B₀ : Form ι n (ι → ZMod (L * N))}
    (hD : DifferentiableAt ℂ (pivotCorrection L N V) B₀) (c : LatticeLink (ι → ZMod N) ι) :
    pivotJacobianCorrection L N V B₀ c = (pivotInverse L N V c).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp ((fderiv ℂ (pivotCorrection L N V) B₀).comp
          (.pi (Pi.single (pivotLink L N c) (.id ℂ (tracelessSubmodule n)))))) := by
  set b := pivotLink L N c
  have hDd : HasFDerivAt (pivotCorrection L N V) (fderiv ℂ (pivotCorrection L N V) B₀)
      (Function.update B₀ b (B₀ b)) := by
    rw [Function.update_eq_self]
    exact hD.hasFDerivAt
  have hu := hasFDerivAt_update (𝕜 := ℂ) B₀ (i := b) (B₀ b)
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c).hasFDerivAt).comp (B₀ b) (hDd.comp (B₀ b) hu)
  have h' : HasFDerivAt (fun X : tracelessSubmodule n ↦
      pivotCorrection L N V (Function.update B₀ b X) c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp ((fderiv ℂ (pivotCorrection L N V) B₀).comp
          (.pi (Pi.single b (.id ℂ (tracelessSubmodule n)))))) (B₀ b) := h
  rw [pivotJacobianCorrection, h'.fderiv]

/-- **`𝖭_V` is holomorphic on `sup |B₀| < r₃`** under the hypotheses of II-41-50 (L38897–38912:
"For a holomorphic family … the uniform fixed-point iteration proves joint holomorphy"):
`𝖣_V` is holomorphic there (`analyticOnNhd_pivotCorrection`), hence so is its derivative, and
`𝖭_V = H_V ∘ π_c ∘ 𝖣_V′ ∘ ι_{b₀(c)}` is a continuous linear image of it. -/
theorem analyticOnNhd_pivotJacobianCorrection (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) (c : LatticeLink (ι → ZMod N) ι) :
    AnalyticOnNhd ℂ (fun B ↦ pivotJacobianCorrection L N V B c) (ball 0 (s₃ / 2)) := by
  have han := analyticOnNhd_pivotCorrection hL hN V hr₁ hs₃ hρ₃ hf hM hm hH
  have hfd := han.fderiv
  set ιb : tracelessSubmodule n →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
    .pi (Pi.single (pivotLink L N c) (.id ℂ (tracelessSubmodule n))) with hιb
  set P : Form ι n (ι → ZMod N) →L[ℂ] tracelessSubmodule n :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
      tracelessSubmodule n) c with hP
  set Φ : (Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) →L[ℂ]
      (tracelessSubmodule n →L[ℂ] tracelessSubmodule n) :=
    (ContinuousLinearMap.compL ℂ (tracelessSubmodule n) (Form ι n (ι → ZMod N))
      (tracelessSubmodule n) ((pivotInverse L N V c).comp P)).comp
      (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ)
        (Form ι n (ι → ZMod N)) ιb) with hΦ
  intro B hB
  have heq : (⇑Φ ∘ fderiv ℂ (pivotCorrection L N V)) =ᶠ[𝓝 B]
      fun B ↦ pivotJacobianCorrection L N V B c :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hB) fun B' hB' ↦ by
      change Φ (fderiv ℂ (pivotCorrection L N V) B') = pivotJacobianCorrection L N V B' c
      rw [pivotJacobianCorrection_eq_comp V (han B' hB').differentiableAt c, hΦ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_assoc]
  exact ((Φ.analyticAt _).comp (hfd B hB)).congr heq

/-- **The one-step derivative bound** `‖ℓ_V‖ ≤ r₁⁻¹` (Cauchy at the centre of `sup |B| < r₁`,
where `f_V` is holomorphic and bounded by `1`; L38826–38836). -/
theorem norm_oneStepDerivative_le (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hf : DifferentiableOn ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1) :
    ‖oneStepDerivative L N V‖ ≤ 1 / r₁ := by
  have h := norm_fderiv_le_of_forall_mem_ball hf hM (mem_ball_self hr₁)
  rw [oneStepDerivative_eq_fderiv V (hf.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_self hr₁)))]
  rwa [dist_self, sub_zero] at h

/-- `𝖩𝖻_c(P, ·) = 𝖭_V(·)(c) ∘ 𝖢_V ∘ (·)_c` (II-41-34). -/
theorem pivotJacobian_eq_comp (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) :
    (fun 𝒜 ↦ pivotJacobian L N V 𝒜 c) = (fun B ↦ pivotJacobianCorrection L N V B c) ∘
      ((pivotElimination L N V).comp (restrictDoubleBlock L N c)) :=
  rfl

/-- **The pivot Jacobian bound of (eq:potential-pivot-bounds)** (L38951–38956; reduction to the
hypotheses of II-41-50): for `C_P ≥ 2L²/r₁`, `r_P° = r₃/(2C_P)` and
`α = sup |𝒜| < r_P°`, `|𝖩𝖻_c(P, 𝒜)| ≤ α/(4 r_P°)`: the Schwarz lemma for
`𝒜 ↦ 𝖭_V(𝖢_V 𝒜_c)` on `sup |𝒜| < r_P°`, which maps into `|·| ≤ 1/4` (II-41-54) and vanishes at
`0`. -/
theorem norm_pivotJacobian_le (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ CP rP : ℝ}
    (hr₁ : 0 < r₁) (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    (hCP2 : 2 * (L : ℝ) ^ 2 / r₁ ≤ CP) (hrP : rP = s₃ / 2 / (2 * CP))
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotJacobian L N V 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hCP0 : 0 < CP := (by positivity : (0 : ℝ) < 2 * (L : ℝ) ^ 2 / r₁).trans_le hCP2
  have hrP0 : 0 < rP := by rw [hrP]; positivity
  have hCPrP : CP * rP = s₃ / 2 / 2 := by rw [hrP]; field_simp
  have hE : ∀ 𝒜' : NonpivotField ι n L N, ‖𝒜'‖ < rP →
      ‖pivotElimination L N V (restrictDoubleBlock L N c 𝒜')‖ < s₃ / 2 / 2 := fun 𝒜' h ↦
    calc _ ≤ 2 * (L : ℝ) ^ 2 / r₁ * ‖restrictDoubleBlock L N c 𝒜'‖ :=
          norm_pivotElimination_le hL hN V hr₁ hf.differentiableOn hM hm hH _
      _ ≤ CP * ‖𝒜'‖ := mul_le_mul hCP2 (norm_restrictDoubleBlock_le c 𝒜') (norm_nonneg _)
          hCP0.le
      _ < CP * rP := mul_lt_mul_of_pos_left h hCP0
      _ = s₃ / 2 / 2 := hCPrP
  have h0 : pivotJacobian L N V 0 c = 0 :=
    pivotJacobian_zero_of_hasStrictFDerivAt V (by
      rw [oneStepDerivative_eq_fderiv V (hf 0 (mem_ball_self hr₁)).differentiableAt]
      exact (hf 0 (mem_ball_self hr₁)).hasStrictFDerivAt) c
  have ha := analyticOnNhd_pivotJacobianCorrection hL hN V hr₁ hs₃ hρ₃ hf hM hm hH c
  have hdiff : AnalyticOnNhd ℂ (fun 𝒜' ↦ pivotJacobian L N V 𝒜' c) (ball 0 rP) := by
    rw [pivotJacobian_eq_comp]
    intro 𝒜' h𝒜'
    have hlt : ((pivotElimination L N V).comp (restrictDoubleBlock L N c)) 𝒜' ∈
        ball 0 (s₃ / 2) := by
      rw [mem_ball_zero_iff, ContinuousLinearMap.comp_apply]
      linarith [hE 𝒜' (mem_ball_zero_iff.1 h𝒜')]
    exact (ha _ hlt).comp
      (((pivotElimination L N V).comp (restrictDoubleBlock L N c)).analyticAt 𝒜')
  have hS := norm_le_div_mul_norm_of_mem_ball hdiff.differentiableOn (M := 1 / 4)
    (fun 𝒜' h𝒜' ↦ norm_pivotJacobianCorrection_le hL hN V hr₁ hs₃ hρ₃ hf hM hm hH
      (hE 𝒜' (mem_ball_zero_iff.1 h𝒜')).le c) h0 (mem_ball_zero_iff.2 h𝒜)
  calc ‖pivotJacobian L N V 𝒜 c‖ ≤ 1 / 4 / rP * ‖𝒜‖ := hS
    _ = ‖𝒜‖ / (4 * rP) := by field_simp

/-- **The pivot value bound of (eq:potential-pivot-bounds)** (L38951; reduction to the hypotheses
of II-41-50): for `C_P ≥ 2L²/r₁` and `sup |𝒜| < r_P°`,
`|β_c(P, 𝒜)| ≤ (9/8) C_P sup |𝒜| ≤ 2 C_P sup |𝒜|`: `ψ^lin_V` moves the pivot coordinate of
`B₀ = 𝖢_V 𝒜_c` by `|𝗁_V 𝖣_V(B₀)| ≤ (1/8) sup |B₀|` (II-41-53). -/
theorem norm_pivotValue_le (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ CP rP : ℝ}
    (hr₁ : 0 < r₁) (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    (hCP2 : 2 * (L : ℝ) ^ 2 / r₁ ≤ CP) (hrP : rP = s₃ / 2 / (2 * CP))
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N V 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hCP0 : 0 < CP := (by positivity : (0 : ℝ) < 2 * (L : ℝ) ^ 2 / r₁).trans_le hCP2
  have hCPrP : CP * rP = s₃ / 2 / 2 := by rw [hrP]; field_simp
  have hB₀ : ‖pivotElimination L N V (restrictDoubleBlock L N c 𝒜)‖ ≤ CP * ‖𝒜‖ :=
    (norm_pivotElimination_le hL hN V hr₁ hf.differentiableOn hM hm hH _).trans
      (mul_le_mul hCP2 (norm_restrictDoubleBlock_le c 𝒜) (norm_nonneg _) hCP0.le)
  have hlt : ‖pivotElimination L N V (restrictDoubleBlock L N c 𝒜)‖ < s₃ / 2 := by
    have : CP * ‖𝒜‖ < CP * rP := mul_lt_mul_of_pos_left h𝒜 hCP0
    linarith
  have hb := (pivotCorrection_bounds hL hN V hr₁ hs₃ hρ₃ hf hM hm hH hlt).2.2.2.2.2
  calc ‖pivotValue L N V 𝒜 c‖ = ‖pivotChart L N V (pivotElimination L N V
        (restrictDoubleBlock L N c 𝒜)) (pivotLink L N c)‖ := rfl
    _ ≤ ‖pivotChart L N V (pivotElimination L N V (restrictDoubleBlock L N c 𝒜))‖ :=
        norm_le_pi_norm _ _
    _ ≤ ‖pivotElimination L N V (restrictDoubleBlock L N c 𝒜)‖ + ‖pivotRightInverse L N V
        (pivotCorrection L N V (pivotElimination L N V (restrictDoubleBlock L N c 𝒜)))‖ :=
        norm_sub_le _ _
    _ ≤ 2 * CP * ‖𝒜‖ := by nlinarith [norm_nonneg 𝒜]

/-- **Reduction of (eq:potential-pivot-bounds)** (L38947–38956) to the hypotheses of II-41-50
(L38826–38842: `f_V` holomorphic and bounded by `1` on `sup |B| < r₁`, `L m_c(V)` invertible and
`|H_V| ≤ 2L²`; odd `L`, coarse side `N ≥ 3`), at the radii of II-41-44
(`s₃ = r₁²/(32L²)`, `r₃ = s₃/2`, `ρ₃ = s₃/(4L²)`, `C_P = max{C_Q, 2L²/r₁}`,
`r_P° = r₃/(2C_P)`), for `C_Q ≥ 1` (the source's `C_Q ≥ 8`, L38787) and `r₁ ≤ 8L`: if
`α = sup |𝒜| < r_P°` then `|β_c(P, 𝒜)| ≤ 2 C_P α ≤ 1` and `|𝖩𝖻_c(P, 𝒜)| ≤ α/(4 r_P°) < 1/4`
(`norm_pivotValue_le`, `norm_pivotJacobian_le`). -/
theorem pivotValue_pivotJacobian_bounds (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ CQ CP rP : ℝ}
    (hr₁ : 0 < r₁) (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hCP : CP = max CQ (2 * (L : ℝ) ^ 2 / r₁)) (hrP : rP = s₃ / 2 / (2 * CP))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) (hCQ : 1 ≤ CQ)
    (hr₁L : r₁ ≤ 8 * L) {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N V 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ ∧ 2 * CP * ‖𝒜‖ ≤ 1 ∧
      ‖pivotJacobian L N V 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) ∧ ‖𝒜‖ / (4 * rP) < 1 / 4 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hCP1 : 1 ≤ CP := hCP ▸ le_max_of_le_left hCQ
  have hCP2 : 2 * (L : ℝ) ^ 2 / r₁ ≤ CP := hCP ▸ le_max_right _ _
  have hCP0 : 0 < CP := by linarith
  have hrP0 : 0 < rP := by rw [hrP]; positivity
  have hCPrP : CP * rP = s₃ / 2 / 2 := by rw [hrP]; field_simp
  refine ⟨norm_pivotValue_le hL hN V hr₁ hs₃ hρ₃ hf hM hm hH hCP2 hrP h𝒜 c, ?_,
    norm_pivotJacobian_le hL hN V hr₁ hs₃ hρ₃ hf hM hm hH hCP2 hrP h𝒜 c, ?_⟩
  · have h1 : 2 * CP * ‖𝒜‖ ≤ 2 * (CP * rP) := by nlinarith [norm_nonneg 𝒜]
    have h2 : s₃ ≤ 2 := by
      rw [hs₃, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **(eq:potential-pivot-bounds) at the source's radius `r₁ = r_*/40`** (L38824; `r_*` the
radius of I-10-93, W118's `averageLogRadius`): reduction to the hypotheses of II-41-50 at that
radius (`f_V` holomorphic and bounded by `1`, `L m_c(V)` invertible, `|H_V| ≤ 2L²`), for
`C_Q ≥ 1`; here `r₁ ≤ 1/640 ≤ 8L`. -/
theorem pivotValue_pivotJacobian_bounds_averageLogRadius (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ CQ CP rP : ℝ}
    (hr₁ : r₁ = averageLogRadius (Fintype.card ι) L / 40)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hCP : CP = max CQ (2 * (L : ℝ) ^ 2 / r₁)) (hrP : rP = s₃ / 2 / (2 * CP))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (ball 0 r₁))
    (hM : ∀ B ∈ ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) (hCQ : 1 ≤ CQ)
    {𝒜 : NonpivotField ι n L N} (h𝒜 : ‖𝒜‖ < rP) (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotValue L N V 𝒜 c‖ ≤ 2 * CP * ‖𝒜‖ ∧ 2 * CP * ‖𝒜‖ ≤ 1 ∧
      ‖pivotJacobian L N V 𝒜 c‖ ≤ ‖𝒜‖ / (4 * rP) ∧ ‖𝒜‖ / (4 * rP) < 1 / 4 := by
  have h0 := averageLogRadius_pos (Fintype.card ι) L
  have h1 := averageLogRadius_le (Fintype.card ι) L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  exact pivotValue_pivotJacobian_bounds hL hN V (by rw [hr₁]; positivity) hs₃ hρ₃ hCP hrP hf hM
    hm hH hCQ (by rw [hr₁]; linarith) h𝒜 c

/-! ### The pivot Jacobian at zero at one coarse bond -/

open NormedSpace in
/-- **The one-step chart at one coarse bond is holomorphic** on the domain of the complex branch
at that bond (L38826–38836; `analyticAt_oneStepConstraint` at one coordinate): where `e^{iB}V`
lies in `𝒪'_c` and `‖W_c(B) - 1‖ < 1`, `B ↦ f_V(B)(c)` is holomorphic at `B`. -/
theorem analyticAt_oneStepConstraint_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {B : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι}
    (hB : (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hW : ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ < 1) :
    AnalyticAt ℂ (fun B ↦ oneStepConstraint L N V B c) B := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : (fun B ↦ oneStepConstraint L N V B c) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact analyticAt_const
  set G : Form ι n (ι → ZMod (L * N)) → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun q l ↦ expUnit (Complex.I • (q l : Matrix n n ℂ)) * V l with hGdef
  have hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : Matrix n n ℂ)) B := by
    intro l
    have h1 := ((Complex.I • (tracelessSubmodule n).subtypeL).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) l)).analyticAt B
    have h2 := ((exp_analytic (𝕂 := ℂ) _).comp h1).mul
      (analyticAt_const (v := ((V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)))
    refine h2.congr (Eventually.of_forall fun q ↦ ?_)
    simp [hGdef, Units.val_mul, coe_expUnit]
  have hM := analyticAt_coe_complexBlockAverage (c := c) G hG hB
  have hR : AnalyticAt ℂ (fun q ↦ ((complexBlockAverage L N (G q) c : Matrix n n ℂ) *
      (((complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) B :=
    hM.mul analyticAt_const
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hW)).comp hR
  have hT := ((toTraceless n).analyticAt _).comp (hlog.const_smul (c := -Complex.I))
  refine hT.congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, Pi.smul_apply, oneStepConstraint, hGdef, Units.val_mul]

/-- **The right inverse of a single coarse value is a single pivot value** (odd `L`):
`𝗁_V (δ_c d) = δ_{b₀(c)} (H_V d)`. -/
theorem pivotRightInverse_single (hL : Odd L)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (d : tracelessSubmodule n) :
    pivotRightInverse L N V (Pi.single c d) =
      Pi.single (pivotLink L N c) (pivotInverse L N V c d) := by
  funext b
  by_cases hb : b ∈ pivotLinks L N
  · obtain ⟨c', rfl⟩ := mem_pivotLinks.1 hb
    rw [pivotRightInverse_apply_pivotLink hL]
    by_cases h : c' = c
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, map_zero,
        Pi.single_eq_of_ne (fun e ↦ h (pivotLink_injective hL e))]
  · rw [pivotRightInverse_apply_of_notMem V _ hb,
      Pi.single_eq_of_ne (fun e ↦ hb (mem_pivotLinks.2 ⟨c, e.symm⟩))]

/-- **The remainder at one coarse bond has strict derivative `0` at `0`** where `V ∈ 𝒪'_c`:
`B ↦ f_V(B)(c)` is holomorphic at `0` (`analyticAt_oneStepConstraint_apply`) with derivative
`π_c ∘ ℓ_V` (`hasFDerivAt_oneStepConstraint_apply`). -/
theorem hasStrictFDerivAt_oneStepRemainder_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    HasStrictFDerivAt (fun B ↦ oneStepRemainder L N V B c)
      (0 : Form ι n (ι → ZMod (L * N)) →L[ℂ] tracelessSubmodule n) 0 := by
  have hV0 : (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) * V l) = V := by
    funext l
    simp
  have hV' : (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) * V l) ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c := by
    rw [hV0]
    exact hV
  have han : AnalyticAt ℂ (fun B ↦ oneStepConstraint L N V B c) 0 := by
    refine analyticAt_oneStepConstraint_apply V hV' ?_
    rw [oneStepRatio, hV0, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    exact one_pos
  have hfc := hasFDerivAt_oneStepConstraint_apply V han.differentiableAt
  have hs : HasStrictFDerivAt (fun B ↦ oneStepConstraint L N V B c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp (oneStepDerivative L N V)) 0 := by
    rw [← hfc.fderiv]
    exact han.hasStrictFDerivAt
  have h := hs.sub ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c).comp (oneStepDerivative L N V)).hasStrictFDerivAt
  rw [sub_self] at h
  exact h

/-- **The remainder of a field supported at the pivot of `c` vanishes at the other coarse bonds**
(odd `L`, `N ≥ 3`): `b₀(c)` lies in no other double block (`pivotLink_notMem_doubleBlockLinks`),
and `f_V(·)(c′)`, `ℓ_V(·)(c′)` read only `𝖯_{c′}`. -/
theorem oneStepRemainder_single_pivotLink_of_ne (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c c' : LatticeLink (ι → ZMod N) ι}
    (hc' : c' ≠ c) (Y : tracelessSubmodule n) :
    oneStepRemainder L N V (Pi.single (pivotLink L N c) Y) c' = 0 := by
  have hnot : pivotLink L N c ∉ doubleBlockLinks L N c' :=
    pivotLink_notMem_doubleBlockLinks hL hN hc'.symm
  have hvan' : ∀ l ∈ doubleBlockLinks L N c',
      (Pi.single (pivotLink L N c) Y : Form ι n (ι → ZMod (L * N))) l = 0 := fun l hl ↦ by
    have hl' : l ≠ pivotLink L N c := fun e ↦ hnot (e ▸ hl)
    simp [hl']
  have hvan : ∀ l ∈ doubleBlockLinks L N c',
      (Pi.single (pivotLink L N c) Y : Form ι n (ι → ZMod (L * N))) l =
        (0 : Form ι n (ι → ZMod (L * N))) l := fun l hl ↦ (hvan' l hl).trans rfl
  simp only [oneStepRemainder, Pi.sub_apply]
  rw [oneStepConstraint_congr V hvan, oneStepConstraint_zero,
    oneStepDerivative_apply_eq_zero V hvan']
  simp

/-- **The iterates of the pivot correction from a field supported at the pivot of `c`** stay
supported at `c` (odd `L`, `N ≥ 3`): at `B₀ = δ_{b₀(c)} X` the
`m`-th iterate is `δ_c d_m`, `d_m` the iterates of `d ↦ R_V(δ_{b₀(c)} X - δ_{b₀(c)} H_V d)(c)`. -/
theorem pivotCorrectionIterate_single_pivotLink (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (X : tracelessSubmodule n) (m : ℕ) :
    pivotCorrectionIterate L N V (Pi.single (pivotLink L N c) X) m =
      Pi.single c ((fun d ↦ oneStepRemainder L N V
        (ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
          tracelessSubmodule n) (pivotLink L N c) X -
          ((ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
            tracelessSubmodule n) (pivotLink L N c)).comp (pivotInverse L N V c)) d) c)^[m] 0) := by
  induction m with
  | zero => simp [pivotCorrectionIterate]
  | succ m ih =>
    rw [pivotCorrectionIterate, ih, pivotRightInverse_single hL, Function.iterate_succ_apply']
    funext c'
    by_cases hc' : c' = c
    · subst hc'
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hc', ← Pi.single_sub,
        oneStepRemainder_single_pivotLink_of_ne hL hN V hc']

/-- **`𝖩𝖻_c(P, 0) = 0` at one coarse bond** (II-41-34 at `𝒜 = 0`, II-41-54 `𝖭_V(0) = 0`;
L38899–38953): if the block field `V` lies in the domain `𝒪'_c` of the complex branch at the
coarse bond `c` alone (odd `L`, `N ≥ 3`), then `𝖩𝖻_c(P, 0) = 0`: at `B₀ = δ_{b₀(c)} X` the
zero-start iterates stay supported at `c` (`pivotCorrectionIterate_single_pivotLink`), their
remainder has strict derivative `0` at `0` (`hasStrictFDerivAt_oneStepRemainder_apply`), so
`𝖣_V(δ_{b₀(c)} X)(c) = o(X)` (`exists_tendsto_iterate_norm_le`). -/
theorem pivotJacobian_zero_of_mem (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    pivotJacobian L N V 0 c = 0 := by
  rw [pivotJacobian, map_zero, map_zero]
  have hRc := hasStrictFDerivAt_oneStepRemainder_apply V c hV
  have hR0 : oneStepRemainder L N V 0 c = 0 := by rw [oneStepRemainder_zero]; rfl
  have hsmall : ∀ ε > 0, ∀ᶠ X in 𝓝 (0 : tracelessSubmodule n),
      ‖pivotCorrection L N V (Pi.single (pivotLink L N c) X) c‖ ≤ ε * ‖X‖ := by
    intro ε hε
    filter_upwards [exists_tendsto_iterate_norm_le hRc hR0
      (ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
        tracelessSubmodule n) (pivotLink L N c))
      ((ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
        tracelessSubmodule n) (pivotLink L N c)).comp (pivotInverse L N V c)) hε]
      with X ⟨d, hlim, hd⟩
    have hT : Tendsto (pivotCorrectionIterate L N V (Pi.single (pivotLink L N c) X)) atTop
        (𝓝 (Pi.single c d)) := by
      have hc := ((ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).continuous.tendsto d).comp hlim
      refine hc.congr fun m ↦ ?_
      rw [Function.comp_apply, pivotCorrectionIterate_single_pivotLink hL hN V c X m]
      rfl
    have hD : pivotCorrection L N V (Pi.single (pivotLink L N c) X) = Pi.single c d :=
      funext fun c' ↦ (tendsto_pi_nhds.1 hT c').limUnder_eq
    rw [hD, Pi.single_eq_same]
    exact hd
  have h0 : pivotCorrection L N V (Function.update 0 (pivotLink L N c) 0) c = 0 := by
    change pivotCorrection L N V (Pi.single (pivotLink L N c) 0) c = 0
    rw [Pi.single_zero, (pivotCorrection_zero V).1]
    rfl
  have hD : HasFDerivAt (fun X : tracelessSubmodule n ↦
      pivotCorrection L N V (Function.update 0 (pivotLink L N c) X) c)
      (0 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [hsmall ε hε] with X hX
    rw [zero_add, h0, sub_zero, _root_.zero_apply, sub_zero]
    exact hX
  rw [pivotJacobianCorrection, show ((0 : Form ι n (ι → ZMod (L * N))) (pivotLink L N c)) = 0
    from rfl, hD.fderiv, ContinuousLinearMap.comp_zero]

/-- **`𝕍^J(Y; P, 0) = 0`** (L39093–39096) where the block field lies in the domain `𝒪'_c` of the
complex branch at the coarse bonds `c ∈ Γ` of the potential only (odd `L`, `N ≥ 3`;
`pivotJacobian_zero_of_mem`). -/
theorem jacobianPotentialOn_zero_of_mem (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (t : ℝ)
    (Γ : Finset (LatticeLink (ι → ZMod N) ι))
    (X : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (hV : ∀ c ∈ Γ, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    jacobianPotentialOn L N V t Γ X 0 = 0 :=
  jacobianPotentialOn_zero_of_pivotJacobian_eq_zero V t Γ X fun c hc ↦
    pivotJacobian_zero_of_mem hL hN V c (hV c hc)

end LatticeGauge.LargeField
