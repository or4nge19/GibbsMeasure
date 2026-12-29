/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualPotentials
public import GibbsMeasure.Mathlib.Analysis.Analytic.TaylorRemainderRadius
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder
public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.LieExpMeanDet
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain

/-!
# Holomorphy of the one-step chart and the pivot Jacobian at zero

YM3_main.tex (upstream `5d883a6`), the one-step chart of L38826–38836, the pivot correction of
II-41-43/53/54 (L38861–38901), the pivot data II-41-33/34 (L38936–38953) and the remainders of
L39093–39096, at the complex branch `complexBlockAverage` of the plain average (W118's
`analyticAt_coe_complexBlockAverage`, MeanDomain):

* `analyticAt_oneStepConstraint`: `f_V(B) = (1/i) log [𝓜(e^{iB}V)(c) 𝓜(V)(c)⁻¹]` is holomorphic at
  every `B` at which `e^{iB}V` lies in the domain `𝒪'_c` of the complex branch and the relative
  block average `W_c(B)` lies in the disc of the logarithmic series, for every coarse bond `c`
  (L38826–38836, "holomorphic … for `sup |B| < r₁`": the source's chart domain lies in this one);
  at `B = 0` the second condition is automatic (`hasStrictFDerivAt_oneStepConstraint_zero`).
* `norm_pivotCorrection_le`, `hasFDerivAt_pivotCorrection_zero`: where `f_V` is strictly
  differentiable at `0`, the pivot correction `𝖣_V(B₀)` (the limit of the zero-start iterates of
  `D ↦ R_V(B₀ - 𝗁_V D)`) is `o(B₀)`: for every `ε > 0`, `‖𝖣_V(B₀)‖ ≤ ε ‖B₀‖` near `0`. The
  remainder `R_V = f_V - ℓ_V` has strict derivative `0` at `0`, so near `0` the iteration is a
  contraction of a ball of radius `2η‖B₀‖` (the local form of II-41-43, L38870–38879).
* `pivotJacobianCorrection_zero_of_hasStrictFDerivAt`: `𝖭_V(0) = 0` (II-41-54, L38899–38901).
* `pivotJacobian_zero`: **`𝖩𝖻_c(P, 0) = 0`** (II-41-34 at `𝒜 = 0`) at every block field `V`
  in the domain `𝒪'_c` of the complex branch for every coarse bond `c`.
* `jacobianPotentialOn_zero`, `interactionPotential_apply_eq_zero`: **`𝕍^J(Y; P, 0) = 0` and
  `𝕍^int(Y; P, 0) = 0`** (L39093–39096) at every triple whose step block field lies in every
  `𝒪'_c`; the vacuum triple is a witness (`stepBlockField_vacuum_mem_complexBlockAverageDomain`).

That the source's domain `𝒬_{k+1}(Y; a_P°, a_P°, a_P°)` puts the block field in every `𝒪'_c` (the
chart hypothesis of L38826–38829 in a fixed unitary gauge, II-41-62) needs the gauge covariance of
the complex branch (I-3-55, complex part), owed in lgt Divergences YM3-MEAN-ID.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace Filter Topology Asymptotics

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-! ### Holomorphy of the one-step chart -/

/-- **The one-step chart is holomorphic on the domain of the complex branch** (L38826–38836): at
every `B` such that, for every coarse bond `c`, the field `e^{iB}V` lies in `𝒪'_c` and the relative
block average `W_c(B) = 𝓜(e^{iB}V)(c) 𝓜(V)(c)⁻¹` satisfies `‖W_c(B) - 1‖ < 1`, the chart
`f_V = oneStepConstraint` is holomorphic at `B` (W118's `analyticAt_coe_complexBlockAverage`, the
series logarithm on its disc, the traceless projection). -/
theorem analyticAt_oneStepConstraint [NeZero L] [NeZero N]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {B : Form ι n (ι → ZMod (L * N))}
    (hB : ∀ c, (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hW : ∀ c, ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ < 1) :
    AnalyticAt ℂ (oneStepConstraint L N V) B := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h : oneStepConstraint L N V = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact analyticAt_const
  refine analyticAt_pi_iff.2 fun c ↦ ?_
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
  have hM := analyticAt_coe_complexBlockAverage (c := c) G hG (hB c)
  have hR : AnalyticAt ℂ (fun q ↦ ((complexBlockAverage L N (G q) c : Matrix n n ℂ) *
      (((complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) B :=
    hM.mul analyticAt_const
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hW c)).comp hR
  have hT := ((toTraceless n).analyticAt _).comp (hlog.const_smul (c := -Complex.I))
  refine hT.congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, Pi.smul_apply, oneStepConstraint, hGdef, Units.val_mul]

/-- **At `B = 0` the chart is strictly differentiable** with derivative `ℓ_V`, at every field in
the domain `𝒪'_c` of the complex branch for every coarse bond `c` (`W_c(0) = 1`). -/
theorem hasStrictFDerivAt_oneStepConstraint_zero [NeZero L] [NeZero N]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ c, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0 := by
  have hV0 : (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) * V l) = V := by
    funext l
    simp
  have hA : AnalyticAt ℂ (oneStepConstraint L N V) 0 := by
    refine analyticAt_oneStepConstraint V (fun c ↦ ?_) (fun c ↦ ?_)
    · rw [hV0]
      exact hV c
    · rw [oneStepRatio, hV0, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      exact one_pos
  rw [oneStepDerivative_eq_fderiv V hA.differentiableAt]
  exact hA.hasStrictFDerivAt

/-! ### The pivot correction is `o(B₀)` at `0` -/

section Germ

variable [NeZero L] [NeZero N]

/-- **The remainder `R_V = f_V - ℓ_V` has strict derivative `0` at `0`** where the chart has strict
derivative `ℓ_V` there. -/
theorem hasStrictFDerivAt_oneStepRemainder
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0) :
    HasStrictFDerivAt (oneStepRemainder L N V)
      (0 : Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) 0 := by
  have h := hV.sub (oneStepDerivative L N V).hasStrictFDerivAt
  rw [sub_self] at h
  exact h

omit [NeZero L] [NeZero N] in
/-- `R_V(0) = 0`. -/
@[simp]
theorem oneStepRemainder_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    oneStepRemainder L N V 0 = 0 := by
  simp [oneStepRemainder]

/-- **The pivot correction is `o(B₀)` at `0`** (the local form of II-41-43 and of the first bound of
II-41-53, L38870–38893): where the chart has strict derivative `ℓ_V` at `0`, for every `ε > 0` and
every `B₀` near `0`, `‖𝖣_V(B₀)‖ ≤ ε ‖B₀‖`. Near `0` the remainder is `η`-Lipschitz for
`η = min (ε/2) (1/(2(‖𝗁_V‖ + 1)))`, so `D ↦ R_V(B₀ - 𝗁_V D)` is a `1/2`-contraction of the closed
ball of radius `2η‖B₀‖` into itself, and `𝖣_V(B₀)` is its fixed point
(`pivotCorrection_eq_oneStepRemainder`). -/
theorem norm_pivotCorrection_le (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ B₀ in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ‖pivotCorrection L N V B₀‖ ≤ ε * ‖B₀‖ := by
  obtain ⟨C, hCdef⟩ : ∃ C, C = ‖pivotRightInverse L N V‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; exact (pivotRightInverse L N V).opNorm_nonneg
  have hhC (D : Form ι n (ι → ZMod N)) : ‖pivotRightInverse L N V D‖ ≤ C * ‖D‖ := by
    rw [hCdef]; exact (pivotRightInverse L N V).le_opNorm D
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 2) (1 / (2 * (C + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by positivity)
  have hηε : 2 * η ≤ ε := by
    have := min_le_left (ε / 2) (1 / (2 * (C + 1)))
    rw [← hηdef] at this
    linarith
  have hηC : η * C ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (C + 1)) := by rw [hηdef]; exact min_le_right _ _
    have h2 : 1 / (2 * (C + 1)) * C ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hC0).trans h2
  obtain ⟨s, hs, hlip⟩ :=
    (hasStrictFDerivAt_oneStepRemainder V hV).exists_lipschitzOnWith_of_nnnorm_lt
      (Real.toNNReal η) (by rw [nnnorm_zero]; exact Real.toNNReal_pos.2 hη0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hlipR : ∀ x ∈ s, ∀ y ∈ s,
      ‖oneStepRemainder L N V x - oneStepRemainder L N V y‖ ≤ η * ‖x - y‖ := fun x hx y hy ↦
    (lipschitzOnWith_iff_norm_sub_le.1 hlip hx hy).trans_eq
      (by rw [Real.coe_toNNReal η hη0.le])
  filter_upwards [Metric.ball_mem_nhds (0 : Form ι n (ι → ZMod (L * N))) (half_pos hδ)]
    with B₀ hB₀
  rw [mem_ball_zero_iff] at hB₀
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 2 * η * ‖B₀‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hin : ∀ D ∈ Metric.closedBall (0 : Form ι n (ι → ZMod N)) ρ,
      B₀ - pivotRightInverse L N V D ∈ s := by
    intro D hD
    rw [mem_closedBall_zero_iff] at hD
    apply hball
    rw [mem_ball_zero_iff]
    have h1 := norm_sub_le B₀ (pivotRightInverse L N V D)
    have h2 := hhC D
    have h3 := mul_le_mul_of_nonneg_left hD hC0
    have h4 : C * ρ ≤ ‖B₀‖ := by
      rw [hρdef]
      nlinarith [norm_nonneg B₀]
    linarith
  have hK : Real.toNNReal (η * C) < 1 := Real.toNNReal_lt_one.2 (by linarith)
  have hlipF : LipschitzOnWith (Real.toNNReal (η * C))
      (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ) := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun D₁ h₁ D₂ h₂ ↦ ?_
    have h := hlipR _ (hin D₁ h₁) _ (hin D₂ h₂)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    have h' := mul_le_mul_of_nonneg_left (hhC (D₂ - D₁)) hη0.le
    rw [norm_sub_rev D₂ D₁] at h'
    rw [Real.coe_toNNReal _ (mul_nonneg hη0.le hC0)]
    nlinarith
  have h0mem : (0 : Form ι n (ι → ZMod N)) ∈ Metric.closedBall 0 ρ :=
    Metric.mem_closedBall_self hρ0
  have hF0 : ‖oneStepRemainder L N V (B₀ - pivotRightInverse L N V 0)‖ ≤ η * ‖B₀‖ := by
    have h := hlipR _ (hin 0 h0mem) _ (hball (Metric.mem_ball_self hδ))
    simpa using h
  have hmaps : Set.MapsTo (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := by
    intro D hD
    have h := (lipschitzOnWith_iff_norm_sub_le.1 hlipF) hD h0mem
    rw [mem_closedBall_zero_iff] at hD ⊢
    rw [Real.coe_toNNReal _ (mul_nonneg hη0.le hC0), sub_zero] at h
    have h1 := norm_le_insert' (oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (oneStepRemainder L N V (B₀ - pivotRightInverse L N V 0))
    have h2 := mul_le_mul_of_nonneg_left hD (mul_nonneg hη0.le hC0)
    have h3 := mul_le_mul_of_nonneg_right hηC hρ0
    have h4 : ρ = 2 * (η * ‖B₀‖) := by rw [hρdef]; ring
    linarith
  have hmem := (pivotCorrection_eq_oneStepRemainder V B₀ hρ0 hK hmaps hlipF).2.1
  rw [mem_closedBall_zero_iff] at hmem
  rw [hρdef] at hmem
  exact hmem.trans (mul_le_mul_of_nonneg_right hηε (norm_nonneg _))

/-- **The pivot correction has derivative `0` at `0`** where the chart has strict derivative `ℓ_V`
at `0` (`norm_pivotCorrection_le`, `𝖣_V(0) = 0`). -/
theorem hasFDerivAt_pivotCorrection_zero
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0) :
    HasFDerivAt (pivotCorrection L N V)
      (0 : Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 := (pivotCorrection_zero V).1
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [norm_pivotCorrection_le V hV hε] with B₀ hB₀
  simpa [h0] using hB₀

/-- **`𝖭_V(0) = 0`** (II-41-54, L38899–38901) where the chart has strict derivative `ℓ_V` at `0`:
the pivot derivative of `𝖣_V(·)(c)` vanishes at `0`. -/
theorem pivotJacobianCorrection_zero_of_hasStrictFDerivAt
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotJacobianCorrection L N V 0 c = 0 := by
  set ιb := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
    tracelessSubmodule n) (pivotLink L N c) with hιb
  have hs : HasFDerivAt (fun X : tracelessSubmodule n ↦
      Function.update (0 : Form ι n (ι → ZMod (L * N))) (pivotLink L N c) X) ιb 0 :=
    ιb.hasFDerivAt
  have hD : HasFDerivAt (pivotCorrection L N V)
      (0 : Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N))
      (Function.update (0 : Form ι n (ι → ZMod (L * N))) (pivotLink L N c) 0) := by
    rw [show Function.update (0 : Form ι n (ι → ZMod (L * N))) (pivotLink L N c) 0 = 0 from
      Pi.single_zero _]
    exact hasFDerivAt_pivotCorrection_zero V hV
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c).hasFDerivAt).comp (0 : tracelessSubmodule n) (hD.comp 0 hs)
  rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h
  have h' : HasFDerivAt (fun X : tracelessSubmodule n ↦
      pivotCorrection L N V (Function.update 0 (pivotLink L N c) X) c) 0 0 := h
  rw [pivotJacobianCorrection, show ((0 : Form ι n (ι → ZMod (L * N))) (pivotLink L N c)) = 0
    from rfl, h'.fderiv, ContinuousLinearMap.comp_zero]

/-- **`𝖩𝖻_c(P, 0) = 0`** (II-41-34 at `𝒜 = 0` with `𝖭_V(0) = 0`, II-41-54) where the chart has
strict derivative `ℓ_V` at `0`. -/
theorem pivotJacobian_zero_of_hasStrictFDerivAt
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : HasStrictFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotJacobian L N V 0 c = 0 := by
  rw [pivotJacobian, map_zero, map_zero]
  exact pivotJacobianCorrection_zero_of_hasStrictFDerivAt V hV c

/-- **`𝖩𝖻_c(P, 0) = 0`** (II-41-34, II-41-54) at every block field in the domain `𝒪'_{c'}` of the
complex branch for every coarse bond `c'`. -/
theorem pivotJacobian_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ c, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotJacobian L N V 0 c = 0 :=
  pivotJacobian_zero_of_hasStrictFDerivAt V (hasStrictFDerivAt_oneStepConstraint_zero V hV) c

/-- **`𝕍^J(Y; P, 0) = 0`** (L39093–39096) at every block field in the domain `𝒪'_c` of the complex
branch for every coarse bond `c`. -/
theorem jacobianPotentialOn_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ c, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) (t : ℝ)
    (Γ : Finset (LatticeLink (ι → ZMod N) ι))
    (X : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N}) :
    jacobianPotentialOn L N V t Γ X 0 = 0 :=
  jacobianPotentialOn_zero_of_pivotJacobian_eq_zero V t Γ X fun c _ ↦ pivotJacobian_zero V hV c

end Germ

/-! ### The interaction potential vanishes at `B = 0` -/

section Potentials

variable {κ : Type*} [Fintype κ]

/-- **Witness**: the step block field of the vacuum triple `(1, 0, 0)` is `1`, which lies in
every `𝒪'_c`. -/
theorem stepBlockField_vacuum_mem_complexBlockAverageDomain (L N K k : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    stepBlockField n L N K k ((1, 0, 0) : Triple ι n (BareSite ι L N K)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L (towerSize L N (K - (k + 1))) c := by
  have h : stepBlockField n L N K k ((1, 0, 0) : Triple ι n (BareSite ι L N K)) = 1 := by
    rw [stepBlockField, levelBlockField_vacuum]
    rfl
  rw [h]
  exact one_mem_complexBlockAverageDomain c

/-- **`𝕍^int(Y; P, 0) = 0`** (II-41-42, L39093–39096) at the actual shift, for every triple whose
step block field lies in the domain `𝒪'_c` of the complex branch for every coarse bond `c`
(`𝕍^A(Y; P, 0) = 0`, `𝕍^G(Y; P, 0) = 0` and `𝕍^J(Y; P, 0) = 0`). -/
theorem interactionPotential_apply_eq_zero (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N] (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (hP : ∀ c, stepBlockField n D.L N K k P ∈
      complexBlockAverageDomain (Matrix n n ℂ) D.L (towerSize D.L N (K - (k + 1))) c) :
    interactionPotential D N K k χ 𝔐d rX rA t τ b Y P 0 = 0 :=
  interactionPotential_apply_zero_of_pivotJacobian_eq_zero D N K k χ 𝔐d rX rA t τ b Y P
    fun c _ ↦ pivotJacobian_zero _ hP c

end Potentials

/-! ### The contraction II-41-43 at the printed radii -/

section Contraction

variable [NeZero L] [NeZero N]

/-- **`‖𝗁_V D‖ ≤ K ‖D‖`** when every pivot inverse has `‖H_V(c)‖ ≤ K` (odd `L`): `𝗁_V D` is
`H_V(c) D(c)` at the pivot of `c` and `0` off the pivots. -/
theorem norm_pivotRightInverse_apply_le (hL : Odd L)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {K : ℝ}
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ K) (D : Form ι n (ι → ZMod N)) :
    ‖pivotRightInverse L N V D‖ ≤ K * ‖D‖ := by
  rcases isEmpty_or_nonempty (LatticeLink (ι → ZMod N) ι) with he | ⟨⟨c₀⟩⟩
  · have hD : D = 0 := Subsingleton.elim _ _
    rw [hD, map_zero, norm_zero, norm_zero, mul_zero]
  have hK : 0 ≤ K := (pivotInverse L N V c₀).opNorm_nonneg.trans (hH c₀)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg D))).2 fun b ↦ ?_
  by_cases hb : b ∈ pivotLinks L N
  · obtain ⟨c, rfl⟩ := mem_pivotLinks.1 hb
    rw [pivotRightInverse_apply_pivotLink hL]
    exact ((pivotInverse L N V c).le_opNorm _).trans
      (mul_le_mul (hH c) (norm_le_pi_norm D c) (norm_nonneg _) hK)
  · rw [pivotRightInverse_apply_of_notMem V D hb, norm_zero]
    exact mul_nonneg hK (norm_nonneg D)

/-- **The quadratic remainder bound of II-41-50** (L38843, Cauchy): if `f_V` is holomorphic on
`sup |B| < r₁` and bounded by `1` there (L38826–38836), then `|R_V(B)| ≤ 2 r₁⁻² (sup |B|)²` on the
closed half ball `sup |B| ≤ r₁/2`. -/
theorem norm_oneStepRemainder_le (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    {B : Form ι n (ι → ZMod (L * N))} (hB : ‖B‖ ≤ r₁ / 2) :
    ‖oneStepRemainder L N V B‖ ≤ 2 / r₁ ^ 2 * ‖B‖ ^ 2 := by
  have h := norm_sub_sum_iteratedFDeriv_le_of_half_ball hf hM hr₁ hB 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, oneStepConstraint_zero] at h
  have he : (2 : ℝ) * 1 * (‖B‖ / r₁) ^ 2 = 2 / r₁ ^ 2 * ‖B‖ ^ 2 := by
    field_simp
  rw [he, ← oneStepDerivative_eq_fderiv V (hf 0 (Metric.mem_ball_self hr₁)).differentiableAt] at h
  rw [oneStepRemainder]
  exact h

/-- **The Lipschitz bound of II-41-50** (L38844–38845, Cauchy): under the hypotheses of
`norm_oneStepRemainder_le`, `|R_V(B₁) - R_V(B₂)| ≤ 8 s r₁⁻² sup |B₁ - B₂|` for
`sup |B_i| ≤ s ≤ r₁/4`. -/
theorem norm_oneStepRemainder_sub_le (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1) {s : ℝ} (hs : s ≤ r₁ / 4)
    {B₁ B₂ : Form ι n (ι → ZMod (L * N))} (h₁ : ‖B₁‖ ≤ s) (h₂ : ‖B₂‖ ≤ s) :
    ‖oneStepRemainder L N V B₁ - oneStepRemainder L N V B₂‖ ≤ 8 * s / r₁ ^ 2 * ‖B₁ - B₂‖ := by
  have h := norm_sub_sub_fderiv_zero_le hr₁ hf hM hs h₁ h₂
  have he : oneStepRemainder L N V B₁ - oneStepRemainder L N V B₂ =
      oneStepConstraint L N V B₁ - oneStepConstraint L N V B₂ -
        fderiv ℂ (oneStepConstraint L N V) 0 (B₁ - B₂) := by
    simp only [oneStepRemainder,
      oneStepDerivative_eq_fderiv V (hf 0 (Metric.mem_ball_self hr₁)).differentiableAt, map_sub]
    abel
  rw [he]
  refine h.trans (le_of_eq ?_)
  ring

/-- The extension by zero of a nonpivot field does not increase the sup norm. -/
theorem norm_extendNonpivot_le (B : NonpivotField ι n L N) :
    ‖extendNonpivot ι n L N B‖ ≤ ‖B‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b ↦ ?_
  by_cases h : b ∈ pivotLinks L N
  · simp [extendNonpivot, h]
  · simpa [extendNonpivot, h] using norm_le_pi_norm B ⟨b, h⟩

/-- The restriction to a double block does not increase the sup norm. -/
theorem norm_restrictDoubleBlock_le (c : LatticeLink (ι → ZMod N) ι) (B : NonpivotField ι n L N) :
    ‖restrictDoubleBlock L N c B‖ ≤ ‖B‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b ↦ ?_
  by_cases h : b.1 ∈ doubleBlockLinks L N c
  · simpa [restrictDoubleBlock, h] using norm_le_pi_norm B b
  · simp [restrictDoubleBlock, h]

/-- **The chart radius of II-41-50 is at most `2L²`** (L38836–38842): on a nontrivial coarse form
space, `ℓ_V 𝗁_V = 1`, the Cauchy estimate at the centre of the ball
`sup |B| < r₁` on which `f_V` is holomorphic and bounded by `1`, `‖ℓ_V‖ ≤ r₁⁻¹`
(`norm_fderiv_le_of_forall_mem_ball` at `0`), and `‖𝗁_V‖ ≤ 2L²` give
`‖D‖ ≤ r₁⁻¹ · 2L² ‖D‖`. -/
theorem le_two_mul_sq_of_pivotInverse_bound (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hf : DifferentiableOn ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    [Nontrivial (Form ι n (ι → ZMod N))] : r₁ ≤ 2 * (L : ℝ) ^ 2 := by
  obtain ⟨D, hD⟩ := exists_ne (0 : Form ι n (ι → ZMod N))
  have hD0 : 0 < ‖D‖ := norm_pos_iff.2 hD
  have hV : DifferentiableAt ℂ (oneStepConstraint L N V) 0 :=
    hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  have hℓ : ‖oneStepDerivative L N V‖ ≤ 1 / r₁ := by
    have h := norm_fderiv_le_of_forall_mem_ball hf hM (Metric.mem_ball_self hr₁)
    rw [oneStepDerivative_eq_fderiv V hV]
    rwa [dist_self, sub_zero] at h
  have e : oneStepDerivative L N V (pivotRightInverse L N V D) = D :=
    funext fun c ↦ oneStepDerivative_pivotRightInverse_apply hL hN V (hm c) D
  have h2 : ‖D‖ ≤ 1 / r₁ * (2 * (L : ℝ) ^ 2 * ‖D‖) :=
    calc ‖D‖ = ‖oneStepDerivative L N V (pivotRightInverse L N V D)‖ := by rw [e]
      _ ≤ ‖oneStepDerivative L N V‖ * ‖pivotRightInverse L N V D‖ :=
          (oneStepDerivative L N V).le_opNorm _
      _ ≤ 1 / r₁ * (2 * (L : ℝ) ^ 2 * ‖D‖) :=
          mul_le_mul hℓ (norm_pivotRightInverse_apply_le hL V hH D) (norm_nonneg _)
            (by positivity)
  have h1 : ‖D‖ * r₁ ≤ ‖D‖ * (2 * (L : ℝ) ^ 2) :=
    calc ‖D‖ * r₁ ≤ 1 / r₁ * (2 * (L : ℝ) ^ 2 * ‖D‖) * r₁ :=
          mul_le_mul_of_nonneg_right h2 hr₁.le
      _ = ‖D‖ * (2 * (L : ℝ) ^ 2) := by field_simp
  exact le_of_mul_le_mul_left h1 hD0

/-- **The elimination bound of II-41-50 at its printed constant** (L38841–38843,
`sup |𝖢_V 𝒜| ≤ 2L² r₁⁻¹ sup |𝒜|`): if `f_V` is holomorphic and bounded by `1` on
`sup |B| < r₁`, `L m_c(V)` is invertible with `|H_V| ≤ 2L²` (odd `L`, coarse side `N ≥ 3`), then
`sup |𝖢_V B| ≤ 2L² r₁⁻¹ sup |B|`. The pivot coordinates `-H_V (ℓ_V B⁰)(c)` are bounded through
the Cauchy estimate at the centre `‖ℓ_V‖ ≤ r₁⁻¹`; the nonpivot coordinates, which `𝖢_V` keeps,
through `r₁ ≤ 2L²` (`le_two_mul_sq_of_pivotInverse_bound`). -/
theorem norm_pivotElimination_le (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hf : DifferentiableOn ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) (B : NonpivotField ι n L N) :
    ‖pivotElimination L N V B‖ ≤ 2 * (L : ℝ) ^ 2 / r₁ * ‖B‖ := by
  have hℓ : ‖oneStepDerivative L N V‖ ≤ 1 / r₁ := by
    have h := norm_fderiv_le_of_forall_mem_ball hf hM (Metric.mem_ball_self hr₁)
    rw [oneStepDerivative_eq_fderiv V
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)))]
    rwa [dist_self, sub_zero] at h
  have hC : 0 ≤ 2 * (L : ℝ) ^ 2 / r₁ := by positivity
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg B))).2 fun b ↦ ?_
  by_cases hb : b ∈ pivotLinks L N
  · obtain ⟨c, rfl⟩ := mem_pivotLinks.1 hb
    rw [pivotElimination_apply_pivotLink hL, norm_neg]
    calc ‖pivotInverse L N V c (oneStepDerivative L N V (extendNonpivot ι n L N B) c)‖
        ≤ ‖pivotInverse L N V c‖ *
            ‖oneStepDerivative L N V (extendNonpivot ι n L N B) c‖ :=
          (pivotInverse L N V c).le_opNorm _
      _ ≤ 2 * (L : ℝ) ^ 2 * (1 / r₁ * ‖B‖) := by
          refine mul_le_mul (hH c) ((norm_le_pi_norm _ c).trans
            (((oneStepDerivative L N V).le_opNorm _).trans ?_)) (norm_nonneg _) (by positivity)
          exact mul_le_mul hℓ (norm_extendNonpivot_le B) (norm_nonneg _) (by positivity)
      _ = 2 * (L : ℝ) ^ 2 / r₁ * ‖B‖ := by ring
  · rw [pivotElimination_apply_nonpivot V B ⟨b, hb⟩]
    by_cases hB : B ⟨b, hb⟩ = 0
    · rw [hB, norm_zero]
      exact mul_nonneg hC (norm_nonneg B)
    · have : Nontrivial (Form ι n (ι → ZMod N)) :=
        ⟨⟨Pi.single ⟨0, b.dir⟩ (B ⟨b, hb⟩), 0, fun h ↦ hB (by
          simpa using congrFun h ⟨0, b.dir⟩)⟩⟩
      have hr := le_two_mul_sq_of_pivotInverse_bound hL hN V hr₁ hf hM hm hH
      have h1 : 1 ≤ 2 * (L : ℝ) ^ 2 / r₁ := by rw [le_div_iff₀ hr₁, one_mul]; exact hr
      calc ‖B ⟨b, hb⟩‖ ≤ 1 * ‖B‖ := by rw [one_mul]; exact norm_le_pi_norm B _
        _ ≤ 2 * (L : ℝ) ^ 2 / r₁ * ‖B‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg B)

/-- **The contraction II-41-43** (L38870–38879) at the printed radii of II-41-44,
`s₃ = r₁²/(32L²)` and `ρ₃ = s₃/(4L²)`: for `sup |B₀| < r₃ = s₃/2` the map
`D ↦ R_V(B₀ - 𝗁_V D)` maps the closed ball `|D| ≤ ρ₃` into its quarter and is `1/2`-Lipschitz
there. Reduction of II-41-43 to the hypotheses of II-41-50: `f_V` holomorphic and bounded by `1` on
`sup |B| < r₁` (L38826–38836), `L m_c(V)` invertible with `|H_V| ≤ 2L²` (L38841; owed with the
coefficient bounds of the fluctuation form, lgt Divergences YM3-STEP-PROGRAMME), odd `L` and a
coarse torus of side `N ≥ 3`. -/
theorem pivotCorrection_contraction (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    {B₀ : Form ι n (ι → ZMod (L * N))} (hB₀ : ‖B₀‖ < s₃ / 2) :
    (∀ D ∈ Metric.closedBall (0 : Form ι n (ι → ZMod N)) ρ₃,
      ‖oneStepRemainder L N V (B₀ - pivotRightInverse L N V D)‖ ≤ ρ₃ / 4) ∧
    ∀ D₁ ∈ Metric.closedBall (0 : Form ι n (ι → ZMod N)) ρ₃,
      ∀ D₂ ∈ Metric.closedBall (0 : Form ι n (ι → ZMod N)) ρ₃,
        ‖oneStepRemainder L N V (B₀ - pivotRightInverse L N V D₁) -
          oneStepRemainder L N V (B₀ - pivotRightInverse L N V D₂)‖ ≤ 1 / 2 * ‖D₁ - D₂‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hρ₃0 : 0 < ρ₃ := by rw [hρ₃]; positivity
  rcases subsingleton_or_nontrivial (Form ι n (ι → ZMod N)) with hsub | hnt
  · refine ⟨fun D _ ↦ ?_, fun D₁ _ D₂ _ ↦ ?_⟩
    · rw [Subsingleton.elim (oneStepRemainder L N V _) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim (oneStepRemainder L N V _ - _) 0, norm_zero]
      positivity
  have hr : r₁ ≤ 4 * (L : ℝ) ^ 2 :=
    (le_two_mul_sq_of_pivotInverse_bound hL hN V hr₁ hf.differentiableOn hM hm hH).trans
      (by linarith [sq_nonneg (L : ℝ)])
  have hs₃r : s₃ ≤ r₁ / 8 := by
    rw [hs₃, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρs : 2 * (L : ℝ) ^ 2 * ρ₃ = s₃ / 2 := by
    rw [hρ₃]; field_simp; ring
  have hin : ∀ D ∈ Metric.closedBall (0 : Form ι n (ι → ZMod N)) ρ₃,
      ‖B₀ - pivotRightInverse L N V D‖ ≤ s₃ := by
    intro D hD
    rw [mem_closedBall_zero_iff] at hD
    have h1 := norm_sub_le B₀ (pivotRightInverse L N V D)
    have h2 := norm_pivotRightInverse_apply_le hL V hH D
    have h3 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2)
    linarith
  refine ⟨fun D hD ↦ ?_, fun D₁ h₁ D₂ h₂ ↦ ?_⟩
  · have hx := hin D hD
    have h := norm_oneStepRemainder_le V hr₁ hf hM (hx.trans (by linarith))
    have hsq : ‖B₀ - pivotRightInverse L N V D‖ ^ 2 ≤ s₃ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    have he : 2 / r₁ ^ 2 * s₃ ^ 2 = ρ₃ / 4 := by
      rw [hρ₃, hs₃]; field_simp; ring
    calc _ ≤ 2 / r₁ ^ 2 * ‖B₀ - pivotRightInverse L N V D‖ ^ 2 := h
      _ ≤ 2 / r₁ ^ 2 * s₃ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ρ₃ / 4 := he
  · have h := norm_oneStepRemainder_sub_le V hr₁ hf hM (s := s₃) (by linarith) (hin D₁ h₁)
      (hin D₂ h₂)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    have h' := norm_pivotRightInverse_apply_le hL V hH (D₂ - D₁)
    rw [norm_sub_rev D₂ D₁] at h'
    have he : 8 * s₃ / r₁ ^ 2 * (2 * (L : ℝ) ^ 2) = 1 / 2 := by
      rw [hs₃]; field_simp; ring
    calc _ ≤ 8 * s₃ / r₁ ^ 2 * ‖pivotRightInverse L N V (D₂ - D₁)‖ := h
      _ ≤ 8 * s₃ / r₁ ^ 2 * (2 * (L : ℝ) ^ 2 * ‖D₁ - D₂‖) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 1 / 2 * ‖D₁ - D₂‖ := by rw [← he]; ring

/-- **II-41-53** (L38886–38895) under the hypotheses of `pivotCorrection_contraction`: the
zero-start iterates converge to `𝖣_V(B₀)`, the fixed point `𝖣 = R_V(B₀ - 𝗁_V 𝖣)`;
`f_V(ψ^lin_V(B₀)) = ℓ_V B₀`; `|𝖣_V(B₀)| ≤ 4 r₁⁻² (sup |B₀|)²` and
`sup |𝗁_V 𝖣_V(B₀)| ≤ (1/8) sup |B₀|`. -/
theorem pivotCorrection_bounds (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    {B₀ : Form ι n (ι → ZMod (L * N))} (hB₀ : ‖B₀‖ < s₃ / 2) :
    Tendsto (pivotCorrectionIterate L N V B₀) atTop (𝓝 (pivotCorrection L N V B₀)) ∧
    pivotCorrection L N V B₀ ∈ Metric.closedBall 0 ρ₃ ∧
    pivotCorrection L N V B₀ =
      oneStepRemainder L N V (B₀ - pivotRightInverse L N V (pivotCorrection L N V B₀)) ∧
    oneStepConstraint L N V (pivotChart L N V B₀) = oneStepDerivative L N V B₀ ∧
    ‖pivotCorrection L N V B₀‖ ≤ 4 / r₁ ^ 2 * ‖B₀‖ ^ 2 ∧
    ‖pivotRightInverse L N V (pivotCorrection L N V B₀)‖ ≤ 1 / 8 * ‖B₀‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hρ₃0 : 0 < ρ₃ := by rw [hρ₃]; positivity
  obtain ⟨hq, hlip⟩ := pivotCorrection_contraction hL hN V hr₁ hs₃ hρ₃ hf hM hm hH hB₀
  have hmaps : Set.MapsTo (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ₃) (Metric.closedBall 0 ρ₃) := fun D hD ↦
    mem_closedBall_zero_iff.2 ((hq D hD).trans (by linarith))
  have hK : Real.toNNReal (1 / 2) < 1 := Real.toNNReal_lt_one.2 (by norm_num)
  have hlipF : LipschitzOnWith (Real.toNNReal (1 / 2))
      (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ₃) := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun D₁ h₁ D₂ h₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by norm_num)]
    exact hlip D₁ h₁ D₂ h₂
  obtain ⟨hlim, hmem, hfix⟩ :=
    pivotCorrection_eq_oneStepRemainder V B₀ hρ₃0.le hK hmaps hlipF
  refine ⟨hlim, hmem, hfix,
    oneStepConstraint_pivotChart hL hN V hm B₀ hρ₃0.le hK hmaps hlipF, ?_⟩
  rcases subsingleton_or_nontrivial (Form ι n (ι → ZMod N)) with hsub | hnt
  · rw [Subsingleton.elim (pivotCorrection L N V B₀) 0, map_zero, norm_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
  have hr : r₁ ≤ 4 * (L : ℝ) ^ 2 :=
    (le_two_mul_sq_of_pivotInverse_bound hL hN V hr₁ hf.differentiableOn hM hm hH).trans
      (by linarith [sq_nonneg (L : ℝ)])
  have hs₃r : s₃ ≤ r₁ / 8 := by
    rw [hs₃, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h0mem : (0 : Form ι n (ι → ZMod N)) ∈ Metric.closedBall 0 ρ₃ :=
    Metric.mem_closedBall_self hρ₃0.le
  have hRB := norm_oneStepRemainder_le V hr₁ hf hM (B := B₀) (by linarith)
  have hD : ‖pivotCorrection L N V B₀‖ ≤ 4 / r₁ ^ 2 * ‖B₀‖ ^ 2 := by
    have h1 := hlip _ hmem 0 h0mem
    rw [← hfix, map_zero, sub_zero, sub_zero] at h1
    have h2 := norm_le_insert' (pivotCorrection L N V B₀) (oneStepRemainder L N V B₀)
    have h3 : ‖pivotCorrection L N V B₀‖ ≤ 2 * ‖oneStepRemainder L N V B₀‖ := by
      linarith
    calc _ ≤ 2 * ‖oneStepRemainder L N V B₀‖ := h3
      _ ≤ 2 * (2 / r₁ ^ 2 * ‖B₀‖ ^ 2) := by linarith
      _ = 4 / r₁ ^ 2 * ‖B₀‖ ^ 2 := by ring
  refine ⟨hD, ?_⟩
  have hh := norm_pivotRightInverse_apply_le hL V hH (pivotCorrection L N V B₀)
  have hB₀' : 8 * (L : ℝ) ^ 2 * ‖B₀‖ / r₁ ^ 2 ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ‖B₀‖ * (64 * (L : ℝ) ^ 2) ≤ r₁ ^ 2 := by
      have h5 : ‖B₀‖ ≤ r₁ ^ 2 / (32 * (L : ℝ) ^ 2) / 2 := by rw [← hs₃]; linarith
      rw [div_div, le_div_iff₀ (by positivity)] at h5
      linarith
    nlinarith
  calc _ ≤ 2 * (L : ℝ) ^ 2 * ‖pivotCorrection L N V B₀‖ := hh
    _ ≤ 2 * (L : ℝ) ^ 2 * (4 / r₁ ^ 2 * ‖B₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ‖B₀‖ * (8 * (L : ℝ) ^ 2 * ‖B₀‖ / r₁ ^ 2) := by ring
    _ ≤ ‖B₀‖ * (1 / 8) := mul_le_mul_of_nonneg_left hB₀' (norm_nonneg _)
    _ = 1 / 8 * ‖B₀‖ := by ring

/-- **The pivot correction is holomorphic on `sup |B₀| < r₃`** (II-41-53, L38886–38888: "Its
iterates from zero converge uniformly to a holomorphic map `𝖣_V(B₀)`"), under the hypotheses of
`pivotCorrection_contraction`: it is the fixed point of an analytic family of `1/2`-contractions of
the closed ball `|D| ≤ ρ₃` (`exists_analyticOnNhd_fixedPoint`). -/
theorem analyticOnNhd_pivotCorrection (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2) :
    AnalyticOnNhd ℂ (pivotCorrection L N V) (Metric.ball 0 (s₃ / 2)) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hρ₃0 : 0 < ρ₃ := by rw [hρ₃]; positivity
  rcases subsingleton_or_nontrivial (Form ι n (ι → ZMod N)) with hsub | hnt
  · have h : pivotCorrection L N V = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact analyticOnNhd_const
  have hr : r₁ ≤ 4 * (L : ℝ) ^ 2 :=
    (le_two_mul_sq_of_pivotInverse_bound hL hN V hr₁ hf.differentiableOn hM hm hH).trans
      (by linarith [sq_nonneg (L : ℝ)])
  have hs₃r : s₃ ≤ r₁ / 8 := by
    rw [hs₃, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set T : Form ι n (ι → ZMod N) × Form ι n (ι → ZMod (L * N)) → Form ι n (ι → ZMod N) :=
    fun p ↦ oneStepRemainder L N V (p.2 - pivotRightInverse L N V p.1) with hTdef
  have hT : AnalyticOnNhd ℂ T (Metric.closedBall 0 ρ₃ ×ˢ Metric.ball 0 (s₃ / 2)) := by
    rintro ⟨D, B₀⟩ ⟨hD, hB⟩
    rw [mem_closedBall_zero_iff] at hD
    rw [mem_ball_zero_iff] at hB
    set g := ContinuousLinearMap.snd ℂ (Form ι n (ι → ZMod N)) (Form ι n (ι → ZMod (L * N))) -
      (pivotRightInverse L N V).comp
        (ContinuousLinearMap.fst ℂ (Form ι n (ι → ZMod N)) (Form ι n (ι → ZMod (L * N))))
      with hgdef
    have hgx : ‖g (D, B₀)‖ < r₁ := by
      have h1 := norm_sub_le B₀ (pivotRightInverse L N V D)
      have h2 := norm_pivotRightInverse_apply_le hL V hH D
      have h3 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2)
      have h4 : 2 * (L : ℝ) ^ 2 * ρ₃ = s₃ / 2 := by rw [hρ₃]; field_simp; ring
      change ‖B₀ - pivotRightInverse L N V D‖ < r₁
      linarith
    have hR : AnalyticAt ℂ (oneStepRemainder L N V) (g (D, B₀)) :=
      (hf _ (mem_ball_zero_iff.2 hgx)).sub ((oneStepDerivative L N V).analyticAt _)
    exact hR.comp (g.analyticAt _)
  obtain ⟨ξs, hspec, hξan, -⟩ := exists_analyticOnNhd_fixedPoint (T := T)
    (P := Metric.ball (0 : Form ι n (ι → ZMod (L * N))) (s₃ / 2)) Metric.isOpen_ball hρ₃0.le
    (θ := 1 / 2) (by norm_num) (by norm_num) hT
    (fun B₀ hB₀ D hD ↦ mem_closedBall_zero_iff.2 (((pivotCorrection_contraction hL hN V hr₁ hs₃
      hρ₃ hf hM hm hH (mem_ball_zero_iff.1 hB₀)).1 D hD).trans (by linarith)))
    (fun B₀ hB₀ D hD D' hD' ↦ (pivotCorrection_contraction hL hN V hr₁ hs₃ hρ₃ hf hM hm hH
      (mem_ball_zero_iff.1 hB₀)).2 D hD D' hD')
  have heq : ∀ B₀ ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) (s₃ / 2),
      pivotCorrection L N V B₀ = ξs B₀ := by
    intro B₀ hB₀
    obtain ⟨-, hmem, hfix, -⟩ := pivotCorrection_bounds hL hN V hr₁ hs₃ hρ₃ hf hM hm hH
      (mem_ball_zero_iff.1 hB₀)
    exact (hspec B₀ hB₀).2.2 _ hmem hfix.symm
  intro B₀ hB₀
  refine (hξan B₀ hB₀).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hB₀] with B hB
  exact (heq B hB).symm

/-- **II-41-54** (L38897–38901) under the hypotheses of `pivotCorrection_contraction`:
`|𝖭_V(B₀)| ≤ 1/4` for `sup |B₀| ≤ r₃/2`. On the ball `sup |B₀| < r₃` the pivot correction is
holomorphic and bounded by `4 r₁⁻² r₃²` (II-41-53), so by Cauchy its derivative on the half ball is
at most `8 r₃/r₁²`, which after multiplication by `|H_V| ≤ 2L²` is `1/4`. -/
theorem norm_pivotJacobianCorrection_le (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {r₁ s₃ ρ₃ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (L : ℝ) ^ 2)) (hρ₃ : ρ₃ = s₃ / (4 * (L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint L N V) (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁, ‖oneStepConstraint L N V B‖ ≤ 1)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c))
    (hH : ∀ c, ‖pivotInverse L N V c‖ ≤ 2 * (L : ℝ) ^ 2)
    {B₀ : Form ι n (ι → ZMod (L * N))} (hB₀ : ‖B₀‖ ≤ s₃ / 2 / 2)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotJacobianCorrection L N V B₀ c‖ ≤ 1 / 4 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  rcases subsingleton_or_nontrivial (Form ι n (ι → ZMod N)) with hsub | hnt
  · have : Subsingleton (tracelessSubmodule n) := ⟨fun x y ↦ by
      have h := congrFun (Subsingleton.elim (Pi.single c x : Form ι n (ι → ZMod N))
        (Pi.single c y)) c
      simpa using h⟩
    rw [Subsingleton.elim (pivotJacobianCorrection L N V B₀ c) 0,
      ContinuousLinearMap.opNorm_zero]
    norm_num
  set r₃ := s₃ / 2 with hr₃
  have hr₃0 : 0 < r₃ := by positivity
  have han := analyticOnNhd_pivotCorrection hL hN V hr₁ hs₃ hρ₃ hf hM hm hH
  have hbd : ∀ B ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) r₃,
      ‖pivotCorrection L N V B‖ ≤ 4 / r₁ ^ 2 * r₃ ^ 2 := by
    intro B hB
    have hB' := mem_ball_zero_iff.1 hB
    have h := (pivotCorrection_bounds hL hN V hr₁ hs₃ hρ₃ hf hM hm hH hB').2.2.2.2.1
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hB'.le 2) (by positivity))
  have hd := norm_fderiv_le_of_ball_zero hr₃0 han.differentiableOn hbd hB₀
  set b := pivotLink L N c
  have hB₀b : B₀ ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) r₃ :=
    mem_ball_zero_iff.2 (by linarith)
  have hDd : HasFDerivAt (pivotCorrection L N V) (fderiv ℂ (pivotCorrection L N V) B₀)
      (Function.update B₀ b (B₀ b)) := by
    rw [Function.update_eq_self]
    exact (han B₀ hB₀b).differentiableAt.hasFDerivAt
  have hu := hasFDerivAt_update (𝕜 := ℂ) B₀ (i := b) (B₀ b)
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c).hasFDerivAt).comp (B₀ b) (hDd.comp (B₀ b) hu)
  have h' : HasFDerivAt (fun X : tracelessSubmodule n ↦
      pivotCorrection L N V (Function.update B₀ b X) c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp ((fderiv ℂ (pivotCorrection L N V) B₀).comp
          (.pi (Pi.single b (.id ℂ (tracelessSubmodule n)))))) (B₀ b) := h
  have hG : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp ((fderiv ℂ (pivotCorrection L N V) B₀).comp
          (.pi (Pi.single b (.id ℂ (tracelessSubmodule n)))))‖ ≤
        2 * (4 / r₁ ^ 2 * r₃ ^ 2) / r₃ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
    have hX : ‖(ContinuousLinearMap.pi (Pi.single b (.id ℂ (tracelessSubmodule n))) :
        tracelessSubmodule n →L[ℂ] Form ι n (ι → ZMod (L * N))) X‖ = ‖X‖ := by
      have : (ContinuousLinearMap.pi (Pi.single b (.id ℂ (tracelessSubmodule n))) :
          tracelessSubmodule n →L[ℂ] Form ι n (ι → ZMod (L * N))) X = Pi.single b X := by
        funext b'
        by_cases hb : b' = b
        · subst hb; simp
        · simp [hb]
      rw [this, Pi.norm_single]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    calc _ ≤ ‖fderiv ℂ (pivotCorrection L N V) B₀ ((ContinuousLinearMap.pi
          (Pi.single b (.id ℂ (tracelessSubmodule n))) :
            tracelessSubmodule n →L[ℂ] Form ι n (ι → ZMod (L * N))) X)‖ := norm_le_pi_norm _ c
      _ ≤ ‖fderiv ℂ (pivotCorrection L N V) B₀‖ * ‖X‖ := by
          rw [← hX]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * (4 / r₁ ^ 2 * r₃ ^ 2) / r₃ * ‖X‖ :=
          mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  rw [pivotJacobianCorrection, h'.fderiv]
  have he : 2 * (L : ℝ) ^ 2 * (2 * (4 / r₁ ^ 2 * r₃ ^ 2) / r₃) = 1 / 4 := by
    rw [hr₃, hs₃]; field_simp; ring
  calc _ ≤ ‖pivotInverse L N V c‖ * _ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * (L : ℝ) ^ 2 * (2 * (4 / r₁ ^ 2 * r₃ ^ 2) / r₃) :=
        mul_le_mul (hH c) hG (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
    _ = 1 / 4 := he

end Contraction

end LatticeGauge.LargeField

/-! ### The complex branch maps special fields to special matrices -/

namespace LatticeGauge

section Special

variable {X ι n : Type*} [Fintype n] [DecidableEq n]

/-- **Transports of a special field are special**: if every link has determinant one, so has the
transport along every word (`map_pathHolonomy` at the determinant). -/
theorem det_coe_pathHolonomy_eq_one [AddCommGroup X] (e : ι → X)
    {U : LatticeLink X ι → (Matrix n n ℂ)ˣ} (hU : ∀ l, (U l : Matrix n n ℂ).det = 1) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e U x w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  let φ : (Matrix n n ℂ)ˣ →* ℂˣ := Units.map (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ)
  have hφ : φ ∘ U = 1 := funext fun l ↦ Units.ext (by simp [φ, hU l])
  have h := map_pathHolonomy (e := e) U φ x w
  rw [hφ, pathHolonomy_one] at h
  have h' := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h
  simpa [φ] using h'

/-- The inverse of a special unit is special. -/
theorem det_coe_inv_eq_one {u : (Matrix n n ℂ)ˣ} (hu : (u : Matrix n n ℂ).det = 1) :
    ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have h := congrArg Matrix.det u.mul_inv
  rw [Matrix.det_mul, hu, one_mul, Matrix.det_one] at h
  exact h

open scoped Matrix.Norms.L2Operator

/-- **The averaged contour variable of a special field is special** (the `Gᶜ` clause of YM3
I-3-28 for the contour families of I-3-48; at most three colours): at relative diameter at most
`1/40`, `det U(y, x) = 1` (`Matrix.det_lieExpMean_top_eq_one`). -/
theorem det_complexContourMean_eq_one [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (e : ι → X)
    {U : LatticeLink X ι → (Matrix n n ℂ)ˣ} (hU : ∀ l, (U l : Matrix n n ℂ).det = 1) (y : X)
    (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hn : Fintype.card n < 4) : (complexContourMean e U y m).det = 1 := by
  let j₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  exact Matrix.det_lieExpMean_top_eq_one (fun Γ : contourFamily m ↦ pathHolonomy e U y Γ) j₀
    (fun Γ ↦ by simpa only [Units.val_mul] using hd Γ Γ.2 _ j₀.2)
    (fun Γ ↦ det_coe_pathHolonomy_eq_one e hU y Γ) hn

/-- **The loop `W_x` of a special field is special** (at most three colours), when both contour
families have relative diameter at most `1/40`. -/
theorem det_complexBlockLoop_eq_one [Fintype ι] [DecidableEq ι] [AddCommGroup X] (e : ι → X)
    (L : ℕ)
    {U : LatticeLink X ι → (Matrix n n ℂ)ˣ} (hU : ∀ l, (U l : Matrix n n ℂ).det = 1) (y : X)
    (μ : ι) (m : ι → ℤ)
    (hd : ∀ z ∈ ({y, y + L • e μ} : Set X), ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U z Γ * (pathHolonomy e U z Γ')⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hn : Fintype.card n < 4) : (complexBlockLoop e L U y μ m).det = 1 := by
  have h1 := det_complexContourMean_eq_one e hU y m (hd y (by simp)) hn
  have h2 := det_complexContourMean_eq_one e hU (y + L • e μ) m (hd _ (by simp)) hn
  have h3 : (Ring.inverse (complexContourMean e U (y + L • e μ) m)).det = 1 := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.det_nonsing_inv, h2, Ring.inverse_one]
  simp only [complexBlockLoop, Matrix.det_mul, h1, h3,
    det_coe_pathHolonomy_eq_one e hU,
    det_coe_inv_eq_one (det_coe_pathHolonomy_eq_one e hU _ _), mul_one]

/-- **The complex branch maps special fields to special matrices** (YM3 L1226–1230: `Gᶜ`-valued
fields on `𝒪'_c` have `Gᶜ`-valued averages; at most three colours): every loop has
`tr log W_x = 0`, so `det 𝓜(U)(c) = exp (L⁻ᵈ ∑ tr log W_x) det U[c] = 1`. -/
theorem det_coe_complexBlockAverage_eq_one [Fintype ι] [LinearOrder ι] {L N : ℕ}
    {U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, (U l : Matrix n n ℂ).det = 1) {c : LatticeLink (ι → ZMod N) ι}
    (hc : U ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) (hn : Fintype.card n < 4) :
    ((complexBlockAverage L N U c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have htr (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      (seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir
        m)).trace = 0 := by
    refine Matrix.trace_seriesLog_eq_zero_of_det_eq_one (hc m hm).2.2 ?_ hn
    refine det_complexBlockLoop_eq_one _ L hU _ c.dir m (fun z hz ↦ ?_) hn
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact fun Γ hΓ Γ' hΓ' ↦ ((hc m hm).1 Γ hΓ Γ' hΓ').le
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fun Γ hΓ Γ' hΓ' ↦ ((hc m hm).2.1 Γ hΓ Γ' hΓ').le
  simp only [complexBlockAverage, Units.val_mul, coe_expUnit, Matrix.det_mul,
    Matrix.det_exp_l2Op, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_zero htr, smul_zero,
    Complex.exp_zero, one_mul, det_coe_pathHolonomy_eq_one _ hU]

end Special

end LatticeGauge

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- **The relative block average of special data is special**: `det W_c(B) = 1` (R4-5) when `V` is
`SL(n, ℂ)`-valued, `B` is traceless, both `e^{iB} V` and `V` lie in `𝒪'_c`, and `#n ≤ 3`. -/
theorem det_oneStepRatio_eq_one (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ l, (V l : Matrix n n ℂ).det = 1) (B : Form ι n (ι → ZMod (L * N)))
    {c : LatticeLink (ι → ZMod N) ι}
    (hB : (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hVc : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) (hn : Fintype.card n < 4) :
    (oneStepRatio L N V B c : Matrix n n ℂ).det = 1 := by
  have hBV (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ((expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ).det = 1 := by
    have htr : (B l : Matrix n n ℂ).trace = 0 := (B l).2
    simp only [Units.val_mul, coe_expUnit, Matrix.det_mul, Matrix.det_exp_l2Op,
      Matrix.trace_smul, htr, smul_zero, Complex.exp_zero, one_mul, hV l]
  rw [oneStepRatio, Units.val_mul, Matrix.det_mul, det_coe_complexBlockAverage_eq_one hBV hB hn,
    det_coe_inv_eq_one (det_coe_complexBlockAverage_eq_one hV hVc hn), one_mul]

/-- **The printed one-step chart** `f_V(B)(c) = (1/i) log W_c(B)` (L31347–31349, L38829–38831): the
traceless projection in `oneStepConstraint` is the identity for `SL(n, ℂ)`-valued `V`, traceless
`B`, both fields in `𝒪'_c`, `‖W_c(B) - 1‖ < 1` and `#n ≤ 3` (`det_oneStepRatio_eq_one`). -/
theorem coe_oneStepConstraint_eq_seriesLog
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ l, (V l : Matrix n n ℂ).det = 1) (B : Form ι n (ι → ZMod (L * N)))
    {c : LatticeLink (ι → ZMod N) ι}
    (hB : (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hVc : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hW : ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ < 1) (hn : Fintype.card n < 4) :
    (oneStepConstraint L N V B c : Matrix n n ℂ) =
      (-Complex.I) • seriesLog ℂ (oneStepRatio L N V B c : Matrix n n ℂ) :=
  coe_oneStepConstraint_of_det_eq_one V B c hW (det_oneStepRatio_eq_one V hV B hB hVc hn) hn

/-- **`W_c(B)` near the identity** (R4-5, in the fixed unitary gauge of L38826–38829): if the links
of `V` and of `e^{iB} V`, and their inverses, are within `δ` of `1` with W118's one-step conditions
(`norm_coe_complexBlockAverage_sub_one_le`), then `‖W_c(B) - 1‖ ≤ (e^{t/(1-t)} (1 + δ)^L)² - 1`;
in particular `‖W_c(B) - 1‖ < 1` once `(e^{t/(1-t)} (1 + δ)^L)² < 2`. -/
theorem norm_oneStepRatio_sub_one_le [Nonempty n]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B : Form ι n (ι → ZMod (L * N)))
    {δ t : ℝ}
    (hV : ∀ l, ‖(V l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(V l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hBV : ∀ l, ‖((expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hq : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) ≤ 41 / 40)
    (ht : (1 + 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) /
      (1 - 4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) *
        (1 + δ) ^ (2 * (Fintype.card ι * L + L)) - 1 ≤ t) (ht1 : t < 1)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ ≤
      (Real.exp (t / (1 - t)) * (1 + δ) ^ L) ^ 2 - 1 := by
  have h1 := (norm_coe_complexBlockAverage_sub_one_le hBV hq ht ht1 c).1
  have h2 := (norm_coe_complexBlockAverage_sub_one_le hV hq ht ht1 c).2
  rw [oneStepRatio, Units.val_mul]
  refine (norm_mul_sub_one_le_mul_one_add h1 h2).trans (le_of_eq ?_)
  ring

end LatticeGauge.LargeField
