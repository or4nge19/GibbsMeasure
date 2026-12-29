/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTranspose

/-!
# The variation of the transposed nonlinear averages on the constant frame

YM3/YM3_main.tex @5d883a6, proof of Proposition I-87-84, L26886–26908: "For the difference of two
such transposes, use the whole ball `𝒰_c`. The holomorphic kernel `K_A - K_0` is bounded there by
`C_Q ξ³ ξ_c^{-2} c_av`. If `sup|A_i| ≤ c₄/2` … the disc `A_s + zδ` … lies in `𝒰_c`. Cauchy's
estimate followed by integration in `s` gives `|K_{A₁} - K_{A₂}| ≤ 2 C_Q ξ³ ξ_c^{-2} ξ_c
sup_{𝖯_c}|δ|`. The same transpose sum proves the required difference bound with `C₃ = 72 C_Q L⁴`."

* `hasFDerivAt_rowConstraint_apply_flat_of_lt`: at a gauged flat row the row map has, at every
  `A₀` with `‖Â₀‖ < c_av`, the derivative `Ad(u(x_c))⁻¹ ∘ K_{Â₀} ∘ Â`;
* `norm_flatKernel_sub_le`: `|K_{Y₁}(c, b) - K_{Y₂}(c, b)| ≤ η^d (8/c_av) ‖Y₁ - Y₂‖` on
  `‖Y_i‖ ≤ r < c_av/4` (the Schwarz estimate on the ball of radius `c_av/2` around `Y₂`, with
  `|K_Y| ≤ 2η^d` from (iv));
* `norm_fderiv_rowConstraint_sub_single_le`: the response of the row derivative difference to one
  bond;
* `constantFrame_meanRemainder_transpose_sub_le`: on the constant frame,
  `sup|(𝖢'_{A₁}ᵀ - 𝖢'_{A₂}ᵀ) X|^♯ ≤ (32 d n³ / c_av) sup|A₁ - A₂| ‖X‖` for `sup|A_i| ≤ r < c_av/4`;
* `shiftResponseMaps_meanRemainder_transpose_sub_le`: the premise `hCT` of
  `actualShiftDefined_of_unweighted` at the shift maps, `C₃ = 72 C_Q L⁴`.

Reductions of I-87-84 to the gauge datum eq:regular-piece-potential, as in `FlatAveragingRows`.
-/

@[expose] public section

open NormedSpace Finset Metric

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The transpose of a difference is the difference of the transposes.** -/
theorem pairingTranspose_sub {α β : Type*} [Fintype α] [Fintype β] {wα : α → ℝ}
    (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (T₁ T₂ : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n) :
    pairingTranspose wα wβ (T₁ - T₂) = pairingTranspose wα wβ T₁ - pairingTranspose wα wβ T₂ :=
  (eq_pairingTranspose hα wβ _ _ fun f g ↦ by
    simp only [LinearMap.sub_apply, map_sub, weightedPairing_pairingTranspose hα]).symm

section Flat

variable [Nonempty n] (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

/-- **The flat kernels vary linearly** (YM3 L26893–26905, the Cauchy estimate on the ball around
`Y₂`; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖A'‖_∞ < c_av` and `‖Y_i‖_∞ ≤ r < c_av/4`,
`|K_{Y₁}(c, b) - K_{Y₂}(c, b)| ≤ η^d (8/c_av) ‖Y₁ - Y₂‖_∞`, `K_Y` the native derivative of
`X ↦ 𝒬_k(e^{iηA'}; ηX)` at `Y`. -/
theorem norm_flatKernel_sub_le (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L) (m k : ℕ) {A' Y₁ Y₂ : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L) {r : ℝ}
    (hr : r < flatAveragingRadius (Fintype.card ι) L / 4) (h₁ : ‖Y₁‖ ≤ r) (h₂ : ‖Y₂‖ ≤ r)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
          straightenedIterate L N m k
            (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • X)) Y₁).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
          straightenedIterate L N m k
            (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • X)) Y₂).restrictScalars ℝ) c b‖ ≤
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * (8 / flatAveragingRadius (Fintype.card ι) L) *
        ‖Y₁ - Y₂‖ := by
  set cav := flatAveragingRadius (Fintype.card ι) L with hcav
  have hc0 : 0 < cav := (norm_nonneg A').trans_lt hA'
  have hr0 : 0 ≤ r := (norm_nonneg Y₁).trans h₁
  have hη : 0 ≤ (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι := by positivity
  have hball : ∀ x ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) (cav / 2),
      ‖Y₂ + x‖ < cav := fun x hx ↦ by
    have := mem_ball_zero_iff.1 hx
    calc ‖Y₂ + x‖ ≤ ‖Y₂‖ + ‖x‖ := norm_add_le _ _
      _ < cav := by linarith
  have hT : ∀ v : tracelessSubmodule n, AnalyticOnNhd ℂ (fun x ↦
      ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
          straightenedIterate L N m k
            (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • X)) (Y₂ + x) (Pi.single b v)) c : Matrix n n ℂ))
      (ball 0 (cav / 2)) := fun v x hx ↦ by
    have hg := analyticOnNhd_fderiv_flatStraightenedIterate_apply L hn hL N m k hA' c
      (Pi.single b v) (Y₂ + x) (mem_ball_zero_iff.2 (hball x hx))
    exact hg.comp (analyticAt_const.add analyticAt_id)
  have hM : ∀ x ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) (cav / 2),
      ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
          straightenedIterate L N m k
            (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • X)) (Y₂ + x)).restrictScalars ℝ) c b‖ ≤
        (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * 2 := fun x hx ↦
    (flatComplexAveraging_differentiatedKernel L hn hd hL N m k hA' (hball x hx) c b).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hη)
  have hx : Y₁ - Y₂ ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) (cav / 2) := by
    rw [mem_ball_zero_iff]
    calc ‖Y₁ - Y₂‖ ≤ ‖Y₁‖ + ‖Y₂‖ := norm_sub_le _ _
      _ < cav / 2 := by linarith
  have h := norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd (fun x ↦
    fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      straightenedIterate L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • X)) (Y₂ + x)) c b hT hM hx
  simp only [add_sub_cancel, add_zero] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end Flat

section Rows

variable {L N K : ℕ} [NeZero L] [NeZero N] (Ω : ℕ → Finset (BareSite ι L N K)) [Nonempty n]

/-- **The row map at a gauged flat row is differentiable on the local ball with the flat
derivative** (YM3 I-87-84, L26821–26827): for `‖Â₀‖ < c_av` the derivative at `A₀` is
`Ad(u(x_c))⁻¹ ∘ K_{Â₀} ∘ Â`, `K_Y` the native derivative of `X ↦ 𝒬_k(e^{iηA'}; ηX)`. -/
theorem hasFDerivAt_rowConstraint_apply_flat_of_lt (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    {A₀ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n}
    (hA₀ : ‖rowFlatInput Ω c u A₀‖ < flatAveragingRadius (Fintype.card ι) L) :
    HasFDerivAt (fun A ↦ rowConstraint L N K Ω U A c)
      ((LinearMap.toContinuousLinearMap (tracelessConj n
          ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ))).comp
        ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N c.1)) ι ↦ tracelessSubmodule n)
            c.2.1).comp
          ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ↦
            straightenedIterate L N c.1 (K - c.1)
              (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))
              (((L : ℝ) ^ (K - c.1))⁻¹ • X)) (rowFlatInput Ω c u A₀)).comp
            (LinearMap.toContinuousLinearMap (rowFlatInput Ω c u))))) A₀ := by
  set R := LinearMap.toContinuousLinearMap (rowFlatInput Ω c u)
  have hdef := (flatComplexAveraging_iterates L hn hL N c.1 (K - c.1) (K - c.1) le_rfl hA'
    hA₀).1
  have hF : DifferentiableAt ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ↦
      straightenedIterate L N c.1 (K - c.1)
        (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ (K - c.1))⁻¹ • X)) (R A₀) :=
    (differentiableAt_straightenedIterate (c.1 : ℕ) (K - c.1) _ _ hdef).comp (R A₀)
      ((differentiableAt_id (𝕜 := ℂ) (x := R A₀)).const_smul ((L : ℝ) ^ (K - c.1))⁻¹)
  have h1 := hF.hasFDerivAt.comp A₀ R.hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N c.1)) ι ↦ tracelessSubmodule n)
    c.2.1).hasFDerivAt.comp A₀ h1
  have h3 := (LinearMap.toContinuousLinearMap (tracelessConj n
    ((star (u (levelEmbedN L N (c.1 + (K - c.1)) c.1 c.2.1.site)) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ))).hasFDerivAt.comp A₀ h2
  refine h3.congr_of_eventuallyEq ?_
  have hev := (R.continuous.norm.continuousAt (x := A₀)).eventually_lt continuousAt_const hA₀
  filter_upwards [hev] with A hA
  exact rowConstraint_apply_eq_flat Ω hn hL U c u hA' hloc A hA

/-- **The response of the row-derivative difference to one bond** (YM3 L26886–26905 on a row;
`#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖Â_i‖ ≤ r < c_av/4`,
`‖(𝒬_c'(A₁) - 𝒬_c'(A₂)) δ_b v‖ ≤ η^d (8/c_av) ‖Â₁ - Â₂‖ ξ_c ‖v‖`, and it vanishes unless the block
of `b₋` at the level of `c` is an end point of `c`. -/
theorem norm_fderiv_rowConstraint_sub_single_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    {r : ℝ} (hr : r < flatAveragingRadius (Fintype.card ι) L / 4)
    {A₁ A₂ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n}
    (h₁ : ‖rowFlatInput Ω c u A₁‖ ≤ r) (h₂ : ‖rowFlatInput Ω c u A₂‖ ≤ r)
    (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (v : tracelessSubmodule n) :
    ‖fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) A₁ (Pi.single b v) -
        fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) A₂ (Pi.single b v)‖ ≤
      (if towerIndex L N K c.1 b.1.site = c.2.1.site ∨
          towerIndex L N K c.1 b.1.site = c.2.1.site + Pi.single c.2.1.dir 1 then
        (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
          (8 / flatAveragingRadius (Fintype.card ι) L) *
            ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ * levelSpacing L c.1
        else 0) * ‖v‖ := by
  classical
  have hξ := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (c.1 : ℕ)).le
  have hη : 0 ≤ (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι := by positivity
  have hc0 : 0 < flatAveragingRadius (Fintype.card ι) L := (norm_nonneg A').trans_lt hA'
  have hKc : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  have hlt : ∀ A, ‖rowFlatInput Ω c u A‖ ≤ r →
      ‖rowFlatInput Ω c u A‖ < flatAveragingRadius (Fintype.card ι) L := fun A h ↦ by
    have := (norm_nonneg (rowFlatInput Ω c u A)).trans h
    linarith
  rw [(hasFDerivAt_rowConstraint_apply_flat_of_lt Ω hn hL U c u hA' hloc (hlt A₁ h₁)).fderiv,
    (hasFDerivAt_rowConstraint_apply_flat_of_lt Ω hn hL U c u hA' hloc (hlt A₂ h₂)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.proj_apply]
  rw [← map_sub (tracelessConj n _), norm_tracelessConj_unitary]
  set F := fun X : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ↦
    straightenedIterate L N c.1 (K - c.1)
      (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))
      (((L : ℝ) ^ (K - c.1))⁻¹ • X) with hFdef
  set s := univ.filter fun z : LatticeLink (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ι ↦
    castLink _ (towerSize L N K) z = b.1 with hs
  have hq0 : ∀ z ∉ s, rowFlatInput Ω c u (Pi.single b v) z = 0 := by
    intro z hz
    have hne : castLink _ (towerSize L N K) z ≠ b.1 := fun h ↦ hz (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [rowFlatInput_apply]
    simp only [innerExtend, LinearMap.pi_apply]
    split_ifs with h
    · have hb : (⟨castLink _ (towerSize L N K) z, h⟩ : ↥(innerBonds (Pi.single · 1) (Ω 0))) ≠ b :=
        fun e ↦ hne (congrArg Subtype.val e)
      simp [Pi.single_eq_of_ne hb]
    · simp
  have hq : ∀ z ∈ s, ‖rowFlatInput Ω c u (Pi.single b v) z‖ ≤ levelSpacing L c.1 * ‖v‖ := by
    intro z _
    rw [rowFlatInput_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ,
      norm_tracelessConj_unitary]
    refine mul_le_mul_of_nonneg_left ((norm_innerExtend_apply_le Ω _ _).trans ?_) hξ
    rw [Pi.norm_single]
  have hs1 : s.card ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' ↦ ?_
    have e1 := castLink_castLink (ι := ι) (towerSize_eq_add_sub L N K hKc).symm z
    have e2 := castLink_castLink (ι := ι) (towerSize_eq_add_sub L N K hKc).symm z'
    rw [(mem_filter.1 hz).2] at e1
    rw [(mem_filter.1 hz').2] at e2
    exact e1.symm.trans e2
  have h1 := norm_apply_le_sum_support_measuredKernelOfCLM_mul
    ((fderiv ℂ F (rowFlatInput Ω c u A₁) - fderiv ℂ F (rowFlatInput Ω c u A₂)).restrictScalars ℝ)
    (rowFlatInput Ω c u (Pi.single b v)) c.2.1 s hq0 hq
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · rfl
  have hsupp : ∀ (Y : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))) z,
      z ∉ determiningLinks L N c.1 (K - c.1) c.2.1 →
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((fderiv ℂ F Y).restrictScalars ℝ) c.2.1 z =
        0 := fun Y z hz ↦
    measuredKernelOfCLM_fderiv_eq_zero_of_congr F Y
      (fun X' hX' ↦ straightenedIterate_congr (c.1 : ℕ) (K - c.1) _ fun l hl ↦ by
        simp only [Pi.smul_apply, hX' l hl]) hz
  split_ifs with hP
  · have hS : ∑ z ∈ s, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
          ((fderiv ℂ F (rowFlatInput Ω c u A₁) -
            fderiv ℂ F (rowFlatInput Ω c u A₂)).restrictScalars ℝ) c.2.1 z‖ ≤
        (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
          (8 / flatAveragingRadius (Fintype.card ι) L) *
            ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ := by
      calc ∑ z ∈ s, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
            ((fderiv ℂ F (rowFlatInput Ω c u A₁) -
              fderiv ℂ F (rowFlatInput Ω c u A₂)).restrictScalars ℝ) c.2.1 z‖
          ≤ ∑ _z ∈ s, (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
              (8 / flatAveragingRadius (Fintype.card ι) L) *
                ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ :=
            Finset.sum_le_sum fun z _ ↦ by
              rw [ContinuousLinearMap.restrictScalars_sub, measuredKernelOfCLM_sub,
                Matrix.sub_apply]
              exact norm_flatKernel_sub_le L hn hd hL (c.1 : ℕ) (K - c.1) hA' hr h₁ h₂ c.2.1 z
        _ ≤ (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
              (8 / flatAveragingRadius (Fintype.card ι) L) *
                ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have : (s.card : ℝ) ≤ 1 := by exact_mod_cast hs1
            have : 0 ≤ (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
                (8 / flatAveragingRadius (Fintype.card ι) L) *
                  ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖ := by positivity
            nlinarith
    calc _ ≤ ((((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι *
          (8 / flatAveragingRadius (Fintype.card ι) L) *
            ‖rowFlatInput Ω c u A₁ - rowFlatInput Ω c u A₂‖) * (levelSpacing L c.1 * ‖v‖) :=
          mul_le_mul_of_nonneg_right hS (mul_nonneg hξ (norm_nonneg v))
      _ = _ := by ring
  · rw [zero_mul]
    refine le_of_eq (mul_eq_zero_of_left (Finset.sum_eq_zero fun z hz ↦ ?_) _)
    have hz' : z ∉ determiningLinks L N c.1 (K - c.1) c.2.1 := by
      intro hz'
      refine hP ?_
      have hzb := (mem_filter.1 hz).2
      have h1' := (mem_determiningLinks.1 hz').1
      have he : towerIndex L N (c.1 + (K - c.1)) c.1 z.site =
          towerIndex L N K c.1 b.1.site := by
        rw [towerIndex_castSite_eq hKc, ← hzb]
        rfl
      rwa [he] at h1'
    rw [norm_eq_zero, ContinuousLinearMap.restrictScalars_sub, measuredKernelOfCLM_sub,
      Matrix.sub_apply, hsupp _ z hz', hsupp _ z hz', sub_zero]

variable (𝔐 t w : ℕ) [NeZero (cubeCount (towerSize L N K) w L K)]

omit [Nonempty n] in
open Classical in
/-- **The derivative of the nonlinear average of the localized maps on a row**: where every row map
of `𝒬` over `Y²(𝖸)` is differentiable, `𝖢'(A) δ (c) = χ(c) (𝒬_c'(A) δ - 𝒬_c'(0) δ)` (the rows off
`Y²(𝖸)` carry `χ = 0` and never enter). -/
theorem fderiv_localResponseMaps_meanRemainder_apply
    (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K))) (P : Pair ι n (BareSite ι L N K))
    {A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n}
    (hA : ∀ c, IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c →
      DifferentiableAt ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) A)
    (δ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) :
    fderiv ℂ (localResponseMaps 𝔐 Ω t w Yp P).meanRemainder A δ c =
      (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then (1 : ℂ) else 0) •
        (fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) A δ -
          fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 δ) := by
  have hc : ∀ c, HasFDerivAt (fun A ↦ (localResponseMaps 𝔐 Ω t w Yp P).meanRemainder A c)
      (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then
        fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) A -
          fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 else 0) A := by
    intro c
    have e : (fun A ↦ (localResponseMaps 𝔐 Ω t w Yp P).meanRemainder A c) = fun A ↦
        (if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then (1 : ℂ) else 0) •
          (rowConstraint L N K Ω P.1 A c -
            fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 A) := rfl
    rw [e]
    by_cases hχ : IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c
    · simp only [hχ, ↓reduceIte, one_smul]
      exact (hA c hχ).hasFDerivAt.sub
        (fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0).hasFDerivAt
    · simp only [hχ, ↓reduceIte]
      have hf : (fun A ↦ (0 : ℂ) • (rowConstraint L N K Ω P.1 A c -
          fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 A)) =
          fun _ ↦ (0 : tracelessSubmodule n) := funext fun _ ↦ zero_smul ℂ _
      rw [hf]
      exact hasFDerivAt_const (0 : tracelessSubmodule n) A
  have hF : HasFDerivAt (localResponseMaps 𝔐 Ω t w Yp P).meanRemainder
      (ContinuousLinearMap.pi fun c ↦
        if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then
          fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) A -
            fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 else 0) A :=
    hasFDerivAt_pi.2 hc
  rw [hF.fderiv, ContinuousLinearMap.pi_apply]
  by_cases hχ : IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c
  · simp only [hχ, ↓reduceIte, one_smul]
    rfl
  · simp only [hχ, ↓reduceIte, zero_smul]
    rfl

end Rows

section Frame

variable {L N k : ℕ} [NeZero L] [NeZero N] (𝔐 t w : ℕ)
  [NeZero (cubeCount (towerSize L N k) w L k)]
  (Yp : Set (ι → ZMod (cubeCount (towerSize L N k) w L k))) (P : Pair ι n (BareSite ι L N k))
  [Nonempty n]

/-- **The variation of the transposed nonlinear average on the constant frame** (reduction of
YM3 I-87-84 (ii), the second line of eq:response-average-transpose, L26886–26908, to the gauge
datum eq:regular-piece-potential at every row over `Y²(𝖸)`; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for
`sup|A_i| ≤ r < c_av/4`, `sup|(𝖢'_{A₁}ᵀ - 𝖢'_{A₂}ᵀ) X|^♯ ≤ (32 d n³ / c_av) sup|A₁ - A₂| ‖X‖`. -/
theorem constantFrame_meanRemainder_transpose_sub_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (hgauge : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      IsRowOver (constantFrame ι L N k) (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c →
      ∃ u : (ι → ZMod (towerSize L N (c.1 + (k - c.1)))) → unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) L ∧
        ∀ l ∈ determiningLinks L N c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ P.1 (castLink _ (towerSize L N k) l)) l =
          expField (fun l ↦ ((((L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    {r : ℝ} (hr : r < flatAveragingRadius (Fintype.card ι) L / 4)
    (A₁ A₂ : ↥(innerBonds (Pi.single · 1) (constantFrame ι L N k 0)) → tracelessSubmodule n)
    (h₁ : (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A₁ ≤ r)
    (h₂ : (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm A₂ ≤ r)
    (X : RowIndex (reducedRows L N k (constantFrame ι L N k)) → tracelessSubmodule n) :
    (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).sharpNorm
        (pairingTranspose (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondWeight
            (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight
            (fderiv ℂ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder
              A₁).toLinearMap X -
          pairingTranspose (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondWeight
            (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight
            (fderiv ℂ (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).meanRemainder
              A₂).toLinearMap X) ≤
      32 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 / flatAveragingRadius (Fintype.card ι) L *
        (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).supNorm (A₁ - A₂) * ‖X‖ := by
  classical
  choose u A' hA' hloc using hgauge
  set M := localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P with hM
  set cav := flatAveragingRadius (Fintype.card ι) L with hcav
  have hξ : ∀ y, 0 ≤ M.topSpacing y := fun y ↦ (localResponseMaps_topSpacing_pos 𝔐 _ t w Yp P y).le
  have hS0 := ResponseMaps.supNorm_nonneg M hξ
  have hsup := norm_le_supNorm_constantFrame (n := n) 𝔐 t w Yp P
  have hξ1 : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      levelSpacing L c.1 = 1 := fun c ↦ by
    rw [reducedRows_constantFrame_level c, levelSpacing_zero]
  have hRle : ∀ c h A, ‖rowFlatInput (constantFrame ι L N k) c (u c h) A‖ ≤ ‖A‖ :=
    fun c h A ↦ by
      have h := norm_rowFlatInput_le (constantFrame ι L N k) c (u c h) A
      rwa [hξ1, one_mul] at h
  have hc0 : 0 < cav := by linarith [hS0 A₁]
  have hlt : ∀ c h A, M.supNorm A ≤ r →
      ‖rowFlatInput (constantFrame ι L N k) c (u c h) A‖ < cav := fun c h' A h ↦ by
    have := (hRle c h' A).trans ((hsup A).trans h)
    have := hS0 A
    linarith
  have hdA : ∀ A, M.supNorm A ≤ r → ∀ c, IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c →
      DifferentiableAt ℂ (fun A ↦ rowConstraint L N k (constantFrame ι L N k) P.1 A c) A :=
    fun A h c hχ ↦ differentiableAt_rowConstraint_apply_flat
      (constantFrame ι L N k) hn hL P.1 c (u c hχ) (hA' c hχ) (hloc c hχ) (hlt c hχ A h)
  set ξd := levelSpacing L k ^ Fintype.card ι with hξd
  have hξd0 : 0 < ξd := pow_pos (levelSpacing_pos (NeZero.pos L) k) _
  have hrow : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      (((L : ℝ) ^ (k - c.1))⁻¹) ^ Fintype.card ι = ξd := fun c ↦ by
    rw [reducedRows_constantFrame_level c, Nat.sub_zero]
    rfl
  set S := M.supNorm (A₁ - A₂) with hSdef
  have hK0 : 0 ≤ 32 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 / cav * S * ‖X‖ := by
    have := hS0 (A₁ - A₂)
    positivity
  have hα : ∀ b, M.bondWeight b ≠ 0 := fun b ↦
    (pow_pos (levelSpacing_pos (NeZero.pos L) k) (Fintype.card ι)).ne'
  rw [← LinearMap.sub_apply, ← pairingTranspose_sub hα]
  refine ResponseMaps.supNorm_le_of_forall _ hK0 fun b ↦ ?_
  have htop : M.topSpacing (M.bondTop b) = 1 := by
    change levelSpacing L (bondPosition (constantFrame ι L N k) b).1 = 1
    rw [bondPosition_constantFrame_level, levelSpacing_zero]
  change M.topSpacing (M.bondTop b) ^ 3 * _ ≤ _
  rw [htop, one_pow, one_mul]
  set Pb := fun c : RowIndex (reducedRows L N k (constantFrame ι L N k)) ↦
    towerIndex L N k c.1 b.1.site = c.2.1.site ∨
      towerIndex L N k c.1 b.1.site = c.2.1.site + Pi.single c.2.1.dir 1 with hPb
  have hκ : ∀ v c, ‖((fderiv ℂ M.meanRemainder A₁).toLinearMap -
      (fderiv ℂ M.meanRemainder A₂).toLinearMap) (Pi.single b v) c‖ ≤
      (if Pb c then ξd * (8 / cav) * S else 0) * ‖v‖ := by
    intro v c
    rw [LinearMap.sub_apply, Pi.sub_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe,
      fderiv_localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P
        (hdA A₁ h₁),
      fderiv_localResponseMaps_meanRemainder_apply (constantFrame ι L N k) 𝔐 t w Yp P
        (hdA A₂ h₂)]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · have h := norm_fderiv_rowConstraint_sub_single_le (constantFrame ι L N k) hn hd hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ) hr ((hRle c hχ A₁).trans ((hsup A₁).trans h₁))
        ((hRle c hχ A₂).trans ((hsup A₂).trans h₂)) b v
      rw [hrow c, hξ1 c, mul_one,
        ← map_sub (rowFlatInput (constantFrame ι L N k) c (u c hχ))] at h
      have hb := h.trans (mul_le_mul_of_nonneg_right (show
          (if Pb c then ξd * (8 / cav) *
            ‖rowFlatInput (constantFrame ι L N k) c (u c hχ) (A₁ - A₂)‖ else 0) ≤
          (if Pb c then ξd * (8 / cav) * S else 0) by
        split_ifs
        · have hΔ : ‖rowFlatInput (constantFrame ι L N k) c (u c hχ) (A₁ - A₂)‖ ≤ S :=
            (hRle c hχ _).trans (hsup _)
          have : 0 ≤ ξd * (8 / cav) := by positivity
          exact mul_le_mul_of_nonneg_left hΔ this
        · exact le_rfl) (norm_nonneg v))
      simp only [hχ, ↓reduceIte, one_smul]
      rw [sub_sub_sub_cancel_right]
      exact hb
    · simp only [hχ, ↓reduceIte, zero_smul, sub_zero, norm_zero]
      exact mul_nonneg (by have := hS0 (A₁ - A₂); split_ifs <;> positivity) (norm_nonneg v)
  have hT := norm_pairingTranspose_apply_le hα M.rowWeight
    ((fderiv ℂ M.meanRemainder A₁).toLinearMap - (fderiv ℂ M.meanRemainder A₂).toLinearMap) X b
    (κ := fun c ↦ if Pb c then ξd * (8 / cav) * S else 0)
    (fun c ↦ by have := hS0 (A₁ - A₂); split_ifs <;> positivity) hκ
  refine hT.trans ?_
  have hw : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      |M.rowWeight c| = 1 := fun c ↦ by
    change |(levelSpacing L c.1)⁻¹| = 1
    rw [hξ1 c, inv_one, abs_one]
  have hsum : ∑ c, |M.rowWeight c| * (if Pb c then ξd * (8 / cav) * S else 0) * ‖X c‖ ≤
      ξd * (8 / cav) * S * (2 * Fintype.card ι) * ‖X‖ := by
    have hS := hS0 (A₁ - A₂)
    calc _ ≤ ∑ c, (if Pb c then ξd * (8 / cav) * S * ‖X‖ else 0) :=
          Finset.sum_le_sum fun c _ ↦ by
            rw [hw, one_mul]
            split_ifs
            · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X c) (by positivity)
            · rw [zero_mul]
      _ = ξd * (8 / cav) * S * ‖X‖ * (univ.filter Pb).card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ξd * (8 / cav) * S * ‖X‖ * (2 * Fintype.card ι) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast card_rows_constantFrame_le b.1.site
      _ = ξd * (8 / cav) * S * (2 * Fintype.card ι) * ‖X‖ := by ring
  have hbw : |M.bondWeight b| = ξd := abs_of_pos hξd0
  rw [hbw]
  calc 2 * (Fintype.card n : ℝ) ^ 3 / ξd *
        ∑ c, |M.rowWeight c| * (if Pb c then ξd * (8 / cav) * S else 0) * ‖X c‖
      ≤ 2 * (Fintype.card n : ℝ) ^ 3 / ξd * (ξd * (8 / cav) * S * (2 * Fintype.card ι) * ‖X‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 32 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 / cav * S * ‖X‖ := by
        field_simp
        ring

end Frame

section Shift

variable [Nonempty n] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
  [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]

/-- **The premise `hCT` of `actualShiftDefined_of_unweighted` at the shift maps** (reduction of
YM3 I-87-84 (ii), the second line of eq:response-average-transpose with `C₃ = 72 C_Q L⁴`,
L26886–26908, at the constant frame of the shift, to the gauge datum eq:regular-piece-potential
at every row over `Y²(𝖸)`; `#n ≤ 3`, `1 ≤ d = #ι ≤ 3`, `L ≥ 2`; at the construction's
constructed `c_av`, `C_var`: `flatAveragingRadius`, `flatDerivativeConstant`). -/
theorem shiftResponseMaps_meanRemainder_transpose_sub_le [Nonempty ι] (hn : Fintype.card n < 4)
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
    ∀ A₁ A₂, (shiftResponseMaps D N K k Y P).supNorm A₁ ≤ D.responseConstraintRadius / 2 →
      (shiftResponseMaps D N K k Y P).supNorm A₂ ≤ D.responseConstraintRadius / 2 → ∀ X,
      (shiftResponseMaps D N K k Y P).sharpNorm
          (pairingTranspose (shiftResponseMaps D N K k Y P).bondWeight
              (shiftResponseMaps D N K k Y P).rowWeight
              (fderiv ℂ (shiftResponseMaps D N K k Y P).meanRemainder A₁).toLinearMap X -
            pairingTranspose (shiftResponseMaps D N K k Y P).bondWeight
              (shiftResponseMaps D N K k Y P).rowWeight
              (fderiv ℂ (shiftResponseMaps D N K k Y P).meanRemainder A₂).toLinearMap X) ≤
        D.responseTransposeBound * (shiftResponseMaps D N K k Y P).supNorm (A₁ - A₂) * ‖X‖ := by
  intro A₁ A₂ h₁ h₂ X
  have hcpos : 0 < flatAveragingRadius (Fintype.card ι) D.L :=
    flatAveragingRadius_pos Fintype.card_pos D.L
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
  have hc4 : D.responseConstraintRadius / 2 < flatAveragingRadius (Fintype.card ι) D.L / 4 := by
    have h1 : D.responseConstraintRadius ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L) :=
      min_le_right _ _
    have h2 : flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L) ≤
        flatAveragingRadius (Fintype.card ι) D.L / 4 := by
      have hL2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
      exact div_le_div_of_nonneg_left hcpos.le (by norm_num) (by linarith)
    linarith
  have h := constantFrame_meanRemainder_transpose_sub_le (L := D.L)
    (N := towerSize D.L N (K - k)) (k := k) D.𝔐 k D.M (stepCubes D N K k Y)
    (shiftPair D N K k Y P) hn hd hL hgauge hc4 A₁ A₂ h₁ h₂ X
  refine h.trans ?_
  have hξ : ∀ y, 0 ≤ (shiftResponseMaps D N K k Y P).topSpacing y :=
    fun y ↦ (localResponseMaps_topSpacing_pos D.𝔐 _ k D.M _ _ y).le
  have hS0 := ResponseMaps.supNorm_nonneg (shiftResponseMaps D N K k Y P) hξ (A₁ - A₂)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) (norm_nonneg X)
  have hQ : 4 / flatAveragingRadius (Fintype.card ι) D.L ≤ D.responseKernelBound := by
    have h4 : 4 / flatAveragingRadius (Fintype.card ι) D.L ≤
        flatDerivativeConstant (Fintype.card ι) D.L := le_max_right _ _
    exact h4.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hd3 : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
  have hn3 : (Fintype.card n : ℝ) ^ 3 ≤ 27 := by
    have : (Fintype.card n : ℝ) ≤ 3 := by exact_mod_cast (by omega : Fintype.card n ≤ 3)
    have h0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    nlinarith [pow_le_pow_left₀ h0 this 3]
  have hn0 : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ 3 := by positivity
  have hL4 : (16 : ℝ) ≤ (D.L : ℝ) ^ 4 := by
    have h2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
    norm_num at this
    exact this
  have hQ1 := D.one_le_responseKernelBound
  unfold ConstructionData.responseTransposeBound
  have hdn : (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 3 ≤ 81 := by
    have := mul_le_mul hd3 hn3 hn0 (by norm_num)
    linarith
  have hdn0 : 0 ≤ (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 3 := by positivity
  calc 32 * (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 3 /
        flatAveragingRadius (Fintype.card ι) D.L
      = 8 * ((Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 3) *
          (4 / flatAveragingRadius (Fintype.card ι) D.L) := by ring
    _ ≤ 8 * 81 * D.responseKernelBound := by
        have h4 : 0 ≤ 4 / flatAveragingRadius (Fintype.card ι) D.L := by positivity
        have := mul_le_mul hdn hQ h4 (by norm_num)
        nlinarith
    _ ≤ 72 * D.responseKernelBound * (D.L : ℝ) ^ 4 := by nlinarith

end Shift

end LatticeGauge.LargeField
