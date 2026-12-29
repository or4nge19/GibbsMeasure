/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingAnalytic

/-!
# The linear kernels of the flat complex averages

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (iii) (L18818–18831), the first two lines
of eq:flat-complex-linear-kernels, with the proof "Linear kernels and transports"
(L19131–19160): the kernel of `Q_k(𝐔) = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)` (`η • straightenedLinearization`,
`FlatAveragingAnalytic`) against counting measure, with operator-norm entries on `𝔤ᶜ`
(`Matrix.measuredKernelOfCLM` with unit weights), obeys
`∑_b |Q_k(𝐔)(c, b)| ≤ min {2, 1 + C_av a'}` and `|Q_k(𝐔)(c, b)| ≤ η³ min {2, 1 + C_av a'}`.

* `Matrix.measuredKernelOfCLM_one_comp`, `Matrix.weightedRowNorm_one_comp_le`,
  `Matrix.weightedColNorm_one_comp_le`: the kernel of a composite is the product of the kernels,
  and the row and column norms are submultiplicative ("by summing
  `|(ST)(i, j)| ≤ ∑_l |S(i, l)| |T(l, j)|`", L19137–19139);
* `weightedRowNorm_straighteningKernel_le`, `weightedColNorm_straighteningKernel_le`:
  `‖𝐐(e^{ib})‖_row ≤ L + K_st ‖b‖_∞`, `‖𝐐(e^{ib})‖_col ≤ L^{1-d} + K_st ‖b‖_∞` (L19141–19145);
* `gaugeTransform_expField_step`: one level of the background induction of
  `FlatAveragingBases`, with the logarithm `B` of the base, `‖B‖_∞ ≤ (16 κ_st + 8) u₀ θ`;
* `straightenedLinearization_gaugeTransform_le`: the multiplication of the one-step row and
  column bounds along the tower ("multiplication yields eq:flat-kernel-product-bound");
* `flatAveragingKernelConstant`: `C_av = max {4 K_st D L, 4/c_av, 8 κ_st D L⁻¹}`, the least value
  satisfying the three printed requirements (L19149, L19152, L19156–19160)
  (defined in `StraighteningConstants`);
* `flatComplexAveraging_linearKernels`: the first two lines of eq:flat-complex-linear-kernels.

The source is at `d = 3` (`η³`, `L^{-2}`); here `d = #ι ≤ 3` with `η^d` and `L^{1-d}`.
-/

@[expose] public section

open NormedSpace Finset

namespace Matrix

variable {I J K V : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fintype I] [Fintype K] in
/-- **With unit weights the kernel of a composite is the product of the kernels.** -/
theorem measuredKernelOfCLM_one_comp (S : (J → V) →L[ℝ] (I → V)) (T : (K → V) →L[ℝ] (J → V)) :
    measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.comp T) =
      measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) S * measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T := by
  rw [measuredKernelOfCLM_comp (μJ := fun _ ↦ (1 : ℝ)) fun _ ↦ one_ne_zero]
  exact measuredMul_one _ _

/-- **The row norm of the unit-weight kernel is submultiplicative** under composition. -/
theorem weightedRowNorm_one_comp_le (S : (J → V) →L[ℝ] (I → V)) (T : (K → V) →L[ℝ] (J → V)) :
    weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.comp T)) ≤
      weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) S) *
        weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) := by
  rw [measuredKernelOfCLM_one_comp]
  exact weightedRowNorm_mul_le (fun _ _ _ ↦ by simp) _ _

/-- **The column norm of the unit-weight kernel is submultiplicative** under composition. -/
theorem weightedColNorm_one_comp_le (S : (J → V) →L[ℝ] (I → V)) (T : (K → V) →L[ℝ] (J → V)) :
    weightedColNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.comp T)) ≤
      weightedColNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) S) *
        weightedColNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) := by
  rw [measuredKernelOfCLM_one_comp]
  exact weightedColNorm_mul_le (fun _ _ _ ↦ by simp) _ _

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] in
/-- An entry of the unit-weight kernel of the identity: `‖K(id)(x, z)‖ ≤ δ_{xz}`. -/
theorem norm_measuredKernelOfCLM_one_id_apply_le (x z : J) :
    ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (ContinuousLinearMap.id ℝ (J → V)) x z‖ ≤
      if x = z then 1 else 0 := by
  have h := norm_measuredKernelOfCLM_apply_le (fun _ ↦ (1 : ℝ))
    (T := ContinuousLinearMap.id ℝ (J → V)) (x := x) (z := z) (C := if x = z then 1 else 0)
    (by split_ifs <;> norm_num) fun v ↦ by
      rw [ContinuousLinearMap.id_apply, Pi.single_apply]
      split_ifs <;> simp
  simpa using h

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- **The unit-weight kernel of the identity has row norm at most `1`.** -/
theorem weightedRowNorm_one_id_le :
    (weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      (ContinuousLinearMap.id ℝ (J → V))) : ℝ) ≤ 1 := by
  have hfin : ∀ x, ∑ z, (1 : J → J → NNReal) x z *
      ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (ContinuousLinearMap.id ℝ (J → V)) x z‖₊ ≤ 1 :=
    fun x ↦ by
      refine NNReal.coe_le_coe.1 ?_
      push_cast
      simp only [Pi.one_apply, NNReal.coe_one, one_mul]
      refine (sum_le_sum fun z _ ↦ norm_measuredKernelOfCLM_one_id_apply_le (V := V) x z).trans ?_
      simp
  exact_mod_cast weightedRowNorm_le_iff.2 hfin

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- **The unit-weight kernel of the identity has column norm at most `1`.** -/
theorem weightedColNorm_one_id_le :
    (weightedColNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      (ContinuousLinearMap.id ℝ (J → V))) : ℝ) ≤ 1 := by
  have hfin : ∀ z, ∑ x, (1 : J → J → NNReal) x z *
      ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (ContinuousLinearMap.id ℝ (J → V)) x z‖₊ ≤ 1 :=
    fun z ↦ by
      refine NNReal.coe_le_coe.1 ?_
      push_cast
      simp only [Pi.one_apply, NNReal.coe_one, one_mul]
      refine (sum_le_sum fun x _ ↦ norm_measuredKernelOfCLM_one_id_apply_le (V := V) x z).trans ?_
      simp
  exact_mod_cast weightedColNorm_le_iff.2 hfin

omit [DecidableEq J] [DecidableEq K] [Fintype K] [NormedSpace ℝ V] in
/-- **An entry is bounded by the column norm** (unit weights). -/
theorem norm_apply_le_weightedColNorm_one (A : Matrix I J V) (x : I) (z : J) :
    ‖A x z‖ ≤ (weightedColNorm 1 A : ℝ) := by
  have h := NNReal.coe_le_coe.2 (sum_le_weightedColNorm (w := 1) (A := A) z)
  push_cast at h
  simp only [Pi.one_apply, NNReal.coe_one, one_mul] at h
  exact (single_le_sum (f := fun x ↦ ‖A x z‖) (fun _ _ ↦ norm_nonneg _) (mem_univ x)).trans h

omit [DecidableEq J] [DecidableEq K] [Fintype K] [NormedSpace ℝ V] in
/-- **A row sum is bounded by the row norm** (unit weights). -/
theorem sum_norm_le_weightedRowNorm_one (A : Matrix I J V) (x : I) :
    ∑ z, ‖A x z‖ ≤ (weightedRowNorm 1 A : ℝ) := by
  have h := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := 1) (A := A) x)
  push_cast at h
  simpa only [Pi.one_apply, NNReal.coe_one, one_mul] using h

end Matrix

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L]

/-- **`‖𝐐(e^{ib})‖_row ≤ L + K_st ‖b‖_∞`** (YM3 L19141–19145, from `‖𝐒‖_row ≤ L` and
eq:straightening-one-step-bounds), for `‖b‖_∞ < r_st`. -/
theorem weightedRowNorm_straighteningKernel_le {N : ℕ} [NeZero N]
    {b : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) :
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0).restrictScalars
        ℝ)) : ℝ) ≤ L + straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
  have hT : (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)))
      0).restrictScalars ℝ =
        (fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ +
        (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
          fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ := by
    ext x
    simp
  rw [hT, measuredKernelOfCLM_one_add]
  refine (NNReal.coe_le_coe.2 Matrix.weightedRowNorm_add_le).trans ?_
  push_cast
  exact add_le_add (weightedRowNorm_straighteningKernel_one_le L)
    (weightedRowNorm_straighteningKernel_sub_le L hb)

/-- **`‖𝐐(e^{ib})‖_col ≤ L^{1-d} + K_st ‖b‖_∞`** (YM3 L19141–19145, the printed `L^{-2}` at
`d = 3`), for `‖b‖_∞ < r_st`. -/
theorem weightedColNorm_straighteningKernel_le {N : ℕ} [NeZero N]
    {b : Form ι n (ι → ZMod (L * N))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0).restrictScalars
        ℝ)) : ℝ) ≤
      L * ((L : ℝ) ^ Fintype.card ι)⁻¹ + straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
  have hT : (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)))
      0).restrictScalars ℝ =
        (fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ +
        (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
          fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ := by
    ext x
    simp
  rw [hT, measuredKernelOfCLM_one_add]
  refine (NNReal.coe_le_coe.2 Matrix.weightedColNorm_add_le).trans ?_
  push_cast
  exact add_le_add (weightedColNorm_straighteningKernel_one_le L)
    (weightedColNorm_straighteningKernel_sub_le L hb)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- **One multiplication step** of eq:flat-kernel-product-bound: `ρ + K b ≤ ρ e^{Kβ/ρ}` for
`b ≤ β`, so `P ≤ ρ^k e^y` and `Q ≤ ρ + K b` give `P Q ≤ ρ^{k+1} e^{y + Kβ/ρ}`. -/
theorem mul_le_pow_succ_mul_exp {ρ K b β P Q y : ℝ} (k : ℕ) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hb : b ≤ β) (hP : P ≤ ρ ^ k * Real.exp y) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ ρ + K * b) : P * Q ≤ ρ ^ (k + 1) * Real.exp (y + K * β / ρ) := by
  have h1 : ρ + K * b ≤ ρ * Real.exp (K * β / ρ) := by
    have he := Real.add_one_le_exp (K * β / ρ)
    have hKb : K * b ≤ K * β := mul_le_mul_of_nonneg_left hb hK
    have heq : ρ * (K * β / ρ + 1) = K * β + ρ := by field_simp
    calc ρ + K * b ≤ ρ * (K * β / ρ + 1) := by rw [heq]; linarith
      _ ≤ ρ * Real.exp (K * β / ρ) := mul_le_mul_of_nonneg_left he hρ.le
  calc P * Q ≤ (ρ ^ k * Real.exp y) * (ρ * Real.exp (K * β / ρ)) :=
        mul_le_mul hP (hQ.trans h1) hQ0 (by positivity)
    _ = ρ ^ (k + 1) * Real.exp (y + K * β / ρ) := by rw [pow_succ, Real.exp_add]; ring

/-- **One background step with the logarithm of the base** (YM3 L19076–19110, one level of the
induction of `complexLevelAverage_gaugeTransform_expField`, and L19082–19090 for the logarithm;
`#n ≤ 3`): for `‖a‖_∞ ≤ θ u`, `u ≤ 2 u₀`, `θ ≤ 1`, a special gauge `v` within `e^s - 1` of `1`,
`s ≤ 2 κ_st u₀ θ` and `(16 κ_st + 8) u₀ < r_st`: `(e^{ia})^v ∈ 𝒪'_c` at every link,
`𝓜((e^{ia})^v) = (e^{ia₁})^{v₁}` with `a₁ = 𝒬¹(1, a)`, `‖a₁‖_∞ ≤ L ‖a‖_∞ + H_st ‖a‖²_∞`,
`v₁(y) = v(y_c) 𝗏(1, a)(y)` special and within `e^{s + κ_st ‖a‖_∞} - 1` of `1`, and
`(e^{ia})^v = e^{iB}` with `‖B‖_∞ ≤ (16 κ_st + 8) u₀ θ`. -/
theorem gaugeTransform_expField_step (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {u₀ θ u s : ℝ} (hu₀ : 0 ≤ u₀)
    (hβ : (16 * straighteningKappa (Fintype.card ι) L + 8) * u₀ <
      straighteningRadius (Fintype.card ι) L)
    {a : Form ι n (ι → ZMod (L * N'))} {v : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : ‖a‖ ≤ θ * u) (hu : u ≤ 2 * u₀) (hs : 0 ≤ s)
    (hsθ : s ≤ 2 * straighteningKappa (Fintype.card ι) L * u₀ * θ)
    (hv : ∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hdet : ∀ y, (v y : Matrix n n ℂ).det = 1) :
    (∀ c, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ)) ∈
          complexBlockAverageDomain (Matrix n n ℂ) L N' c) ∧
    complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a l : Matrix n n ℂ))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L N' y) * straighteningVertex L N' 1 a y)
        (expField fun l ↦ (straighteningStep L N' 1 a l : Matrix n n ℂ)) ∧
    ‖straighteningStep (n := n) L N' 1 a‖ ≤
      L * ‖a‖ + straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 ∧
    (∀ y, ‖((v (torusBlockCenter L N' y) * straighteningVertex L N' 1 a y : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp (s + straighteningKappa (Fintype.card ι) L * ‖a‖) - 1 ∧
      ‖(↑(v (torusBlockCenter L N' y) * straighteningVertex L N' 1 a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (s + straighteningKappa (Fintype.card ι) L * ‖a‖) - 1) ∧
    (∀ y, ((v (torusBlockCenter L N' y) * straighteningVertex L N' 1 a y : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ).det = 1) ∧
    ∃ B : Form ι n (ι → ZMod (L * N')),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ)) = expField (fun l ↦ (B l : Matrix n n ℂ)) ∧
      ‖B‖ ≤ (16 * straighteningKappa (Fintype.card ι) L + 8) * u₀ * θ := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hr16 : straighteningRadius (Fintype.card ι) L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  have hθu : θ * u ≤ θ * (2 * u₀) := mul_le_mul_of_nonneg_left hu hθ
  have hnorm : ‖a‖ ≤ 2 * u₀ * θ := by linarith only [ha, hθu]
  have h2u : 2 * u₀ * θ ≤ 2 * u₀ := mul_le_of_le_one_right (by positivity) hθ1
  have hκu : 2 * straighteningKappa (Fintype.card ι) L * u₀ * θ ≤
      2 * straighteningKappa (Fintype.card ι) L * u₀ :=
    mul_le_of_le_one_right (by positivity) hθ1
  have hκu₀ : 0 ≤ straighteningKappa (Fintype.card ι) L * u₀ := mul_nonneg hκ hu₀
  have hlt : ‖a‖ < straighteningRadius (Fintype.card ι) L := by
    linarith only [hnorm, h2u, hβ, hκu₀, hu₀]
  have hs2 : 2 * s ≤ straighteningRadius (Fintype.card ι) L := by
    linarith only [hsθ, hκu, hβ, hκu₀, hu₀]
  have hone (c : LatticeLink (ι → ZMod N') ι) :=
    complexBlockAverage_gaugeTransform_expField L hn (N' := N') (a := a) (v := v) hlt hs hs2 hv c
  have hvb (y : ι → ZMod N') := straighteningVertex_one_bounds L hn (N' := N') (a := a) hlt y
  refine ⟨fun c ↦ (hone c).1, funext fun c ↦ (hone c).2, norm_straighteningStep_one_le L hlt,
    fun y ↦ ?_, fun y ↦ ?_, ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hvb y
    have he : Real.exp (s + straighteningKappa (Fintype.card ι) L * ‖a‖) =
        Real.exp s * Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) := Real.exp_add _ _
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, he]
    exact ⟨(norm_mul_sub_one_le_mul_one_add (hv _).1 h1).trans (le_of_eq (by ring)),
      (norm_mul_sub_one_le_mul_one_add h2 (hv _).2).trans (le_of_eq (by ring))⟩
  · rw [Units.val_mul, Matrix.det_mul, (hvb y).2, mul_one]
    exact hdet _
  · have hE : 2 * s + ‖a‖ ≤ (4 * straighteningKappa (Fintype.card ι) L + 2) * u₀ * θ := by
      linarith only [hsθ, hnorm]
    have hE0 : 0 ≤ 2 * s + ‖a‖ := by positivity
    have h4 : (4 * straighteningKappa (Fintype.card ι) L + 2) * u₀ * θ ≤
        (4 * straighteningKappa (Fintype.card ι) L + 2) * u₀ :=
      mul_le_of_le_one_right (by positivity) hθ1
    have hE4 : 2 * s + ‖a‖ ≤ 1 / 4 := by linarith only [hE, h4, hβ, hr16]
    obtain ⟨B, -, hXB, hBn⟩ := exists_form_expField_eq_of_det_eq_one hn hE0 hE4
      (fun l ↦ (norm_coe_gaugeTransform_expField_sub_one_le hv hdet l).1)
      (fun l ↦ (norm_coe_gaugeTransform_expField_sub_one_le hv hdet l).2)
    exact ⟨B, hXB, hBn.trans (by linarith only [hE])⟩

omit [Nonempty n] in
/-- The kernel of the linearized iterates at `k = 0` (the identity) has row and column norms at
most `1`. -/
theorem weightedRowNorm_straightenedLinearization_zero_le (N : ℕ) [NeZero N] (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + 0))) ι → (Matrix n n ℂ)ˣ) :
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m 0 U).restrictScalars ℝ)) : ℝ) ≤ 1 ∧
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m 0 U).restrictScalars ℝ)) : ℝ) ≤ 1 :=
  ⟨Matrix.weightedRowNorm_one_id_le, Matrix.weightedColNorm_one_id_le⟩

omit [Nonempty n] in
/-- **The kernel of the linearized iterates is the product of the one-step kernels**: the row and
column norms at `k + 1` are at most the products of those of `𝐐(W_{k-1}) ⋯ 𝐐(W_1)` (at `𝓜 U`)
and of `𝐐(U)`. -/
theorem weightedRowNorm_straightenedLinearization_succ_le (N : ℕ) [NeZero N] (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ) :
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m (k + 1) U).restrictScalars ℝ)) : ℝ) ≤
      Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k
          (complexBlockAverage L (towerSize L N (m + k)) U)).restrictScalars ℝ)) *
      Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0).restrictScalars ℝ)) ∧
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m (k + 1) U).restrictScalars ℝ)) : ℝ) ≤
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k
          (complexBlockAverage L (towerSize L N (m + k)) U)).restrictScalars ℝ)) *
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0).restrictScalars ℝ)) := by
  have h1 := NNReal.coe_le_coe.2 (Matrix.weightedRowNorm_one_comp_le
    ((straightenedLinearization L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U)).restrictScalars ℝ)
    ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0).restrictScalars ℝ))
  have h2 := NNReal.coe_le_coe.2 (Matrix.weightedColNorm_one_comp_le
    ((straightenedLinearization L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U)).restrictScalars ℝ)
    ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0).restrictScalars ℝ))
  rw [NNReal.coe_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **The linearized iterates along the tower** (YM3 L19131–19148, "Since `η L^k = 1` and
`η L^{-2k} = η³`, multiplication yields eq:flat-kernel-product-bound", in the form "`k` remaining
steps from scale `θ`"; `#n ≤ 3`, `L ≥ 2`): at the base `(e^{ia})^v` of the background induction
(the data of `complexLevelAverage_gaugeTransform_expField`, with `s ≤ 2 κ_st u₀ θ` and
`(16 κ_st + 8) u₀ < r_st`), the kernel of `𝐐(W_{k-1}) ⋯ 𝐐(W_0)` has row norm at most
`L^k exp (G θ ∑_{j<k} L^j)` and column norm at most `ρ^k exp (G_c θ ∑_{j<k} L^j)`, where
`ρ = L^{1-d}`, `G = K_st (16 κ_st + 8) u₀ / L` and `G_c = K_st (16 κ_st + 8) u₀ / ρ`
(`β_n ≤ (16 κ_st + 8) u₀ θ_n`). -/
theorem straightenedLinearization_gaugeTransform_le (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (m : ℕ) {r H K κ ρ u₀ G Gc : ℝ}
    (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L)
    (hρ : ρ = (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) (hu₀ : 0 ≤ u₀)
    (hβ : (16 * κ + 8) * u₀ < r) (hG : G = K * ((16 * κ + 8) * u₀) / L)
    (hGc : Gc = K * ((16 * κ + 8) * u₀) / ρ) :
    ∀ (k : ℕ) (θ u c s : ℝ) (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u → ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ s → s ≤ 2 * κ * u₀ * θ →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1) →
    (∀ y, (v y : Matrix n n ℂ).det = 1) →
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v
          (expField fun l ↦ (a l : Matrix n n ℂ)))).restrictScalars ℝ)) : ℝ) ≤
      (L : ℝ) ^ k * Real.exp (G * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ∧
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v
          (expField fun l ↦ (a l : Matrix n n ℂ)))).restrictScalars ℝ)) : ℝ) ≤
      ρ ^ k * Real.exp (Gc * θ * ∑ j ∈ range k, (L : ℝ) ^ j)
  | 0, _, _, _, _, _, v, _, _, _, _, _, _, _, _, _, _ => by
    simp only [pow_zero, range_zero, sum_empty, mul_zero, Real.exp_zero, one_mul]
    exact weightedRowNorm_straightenedLinearization_zero_le L N m _
  | k + 1, θ, u, c, s, a, v, hθ, hθk, hu0, ha, hu, hc, hs, hsθ, hv, hdet => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hH : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
    have hK : 0 ≤ K := by rw [hKd]; unfold straighteningKernelConstant; positivity
    have hκ : 0 ≤ κ := by
      rw [hκd]; unfold straighteningKappa
      exact inv_nonneg.2 (straighteningRadius_pos (Fintype.card ι) L).le
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hexpc : Real.exp c ≤ 2 := by
      have hterm : 0 ≤ 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu2 : u ≤ 2 * u₀ := hu.trans (by
      have := mul_le_mul_of_nonneg_left hexpc hu₀
      linarith only [this])
    have hst := gaugeTransform_expField_step L hn
      (N' := towerSize L N (m + k)) hu₀ (by rw [← hκd, ← hrd]; exact hβ) hθ hθ1 ha hu2 hs
      (by rw [← hκd]; exact hsθ) hv hdet
    have hM := hst.2.1
    have ha₁ := hst.2.2.1
    have hv₁ := hst.2.2.2.1
    have hdet₁ := hst.2.2.2.2.1
    refine hst.2.2.2.2.2.elim fun B hBB ↦ ?_
    have hXB := hBB.1
    have hB := hBB.2
    rw [← hHd] at ha₁
    rw [← hκd] at hv₁ hB
    -- the next state
    have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
      have : H / L * θ * u ≤ H / L * θ * (2 * u₀) := mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc H / L * θ * u ≤ H / L * θ * (2 * u₀) := this
        _ = 2 * H * u₀ / L * θ := by ring
    have ha₁' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a‖ ≤
        (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by
      refine ha₁.trans ?_
      have h1 : L * ‖a‖ + H * ‖a‖ ^ 2 ≤ L * (θ * u) + H * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
          (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (H / L * θ * u)).trans (Real.exp_le_exp.2 hx)
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L : ℝ) * (θ * u) + H * (θ * u) ^ 2 = (L * θ * u) * (H / L * θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (H / L * θ * u + 1)
          ≤ (L * θ * u) * Real.exp (2 * H * u₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by ring
    have hc' : c + 2 * H * u₀ / L * θ + 2 * H * u₀ / L * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hθu : θ * u ≤ θ * (2 * u₀) := mul_le_mul_of_nonneg_left hu2 hθ
    have hκa : κ * ‖a‖ ≤ κ * (2 * u₀ * θ) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha, hθu]) hκ
    have hs₁ : s + κ * ‖a‖ ≤ 2 * κ * u₀ * (L * θ) := by
      have h1 : 2 * κ * u₀ * θ * 2 ≤ 2 * κ * u₀ * θ * L :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith only [hsθ, hκa, h1]
    obtain ⟨hrow, hcol⟩ := straightenedLinearization_gaugeTransform_le hn hL N m hrd hHd hKd hκd
      hρ hu₀ hβ hG hGc k (L * θ) (u * Real.exp (2 * H * u₀ / L * θ))
      (c + 2 * H * u₀ / L * θ) (s + κ * ‖a‖) (straighteningStep L (towerSize L N (m + k)) 1 a)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 a y) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) ha₁'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc) (by positivity) hs₁ hv₁ hdet₁
    -- the one-step kernel at the base `e^{iB}`
    have hBr : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
      have : (16 * κ + 8) * u₀ * θ ≤ (16 * κ + 8) * u₀ :=
        mul_le_of_le_one_right (by positivity) hθ1
      rw [← hrd]; linarith only [hB, this, hβ]
    have hQrow := weightedRowNorm_straighteningKernel_le L (N := towerSize L N (m + k)) hBr
    have hQcol := weightedColNorm_straighteningKernel_le L (N := towerSize L N (m + k)) hBr
    rw [← hKd] at hQrow hQcol
    rw [← hρ] at hQcol
    have hrowS : (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a l : Matrix n n ℂ))))).restrictScalars ℝ)) : ℝ) ≤
        (L : ℝ) ^ k * Real.exp (G * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j) := by
      rw [hM]
      exact hrow
    have hcolS : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a l : Matrix n n ℂ))))).restrictScalars ℝ)) : ℝ) ≤
        ρ ^ k * Real.exp (Gc * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j) := by
      rw [hM]
      exact hcol
    have hrowT : (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a l : Matrix n n ℂ)))) 0).restrictScalars ℝ)) : ℝ) ≤
        L + K * ‖B‖ := by
      rw [hXB]
      exact hQrow
    have hcolT : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a l : Matrix n n ℂ)))) 0).restrictScalars ℝ)) : ℝ) ≤
        ρ + K * ‖B‖ := by
      rw [hXB]
      exact hQcol
    have hrowP := mul_le_pow_succ_mul_exp k (by positivity : (0 : ℝ) < L) hK hB hrowS
      (by positivity) hrowT
    have hcolP := mul_le_pow_succ_mul_exp k hρ0 hK hB hcolS (by positivity) hcolT
    have hGe : G * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j + K * ((16 * κ + 8) * u₀ * θ) / L =
        G * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit, hG]; field_simp; ring
    have hGce : Gc * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j + K * ((16 * κ + 8) * u₀ * θ) / ρ =
        Gc * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit, hGc]; field_simp; ring
    rw [hGe] at hrowP
    rw [hGce] at hcolP
    have hsucc := weightedRowNorm_straightenedLinearization_succ_le L N m k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ)))
    exact ⟨hsucc.1.trans hrowP, hsucc.2.trans hcolP⟩

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- `e^s ≤ min {2, 1 + X}` for `0 ≤ s ≤ log 2 / 2` and `2 s ≤ X` (`e^s ≤ 1 + 2s` for
`0 ≤ s ≤ log 2`, L19150–19151). -/
theorem exp_le_min_two_one_add {s X : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ Real.log 2 / 2)
    (hC : 2 * s ≤ X) : Real.exp s ≤ min 2 (1 + X) := by
  have hlog := Real.log_two_lt_d9
  have hlog0 := Real.log_pos one_lt_two
  refine le_min ?_ ?_
  · have := Real.exp_le_exp.2 (show s ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  · have h := Real.exp_bound_div_one_sub_of_interval hs0 (by linarith : s < 1)
    have h1 : 1 / (1 - s) ≤ 1 + 2 * s := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- **The exponents of eq:flat-kernel-product-bound** (L19141–19151), as real arithmetic: for the
background sum `η ∑_{j<k} L^j ≤ 2/L` and `M ≤ L²` (`M = L⁻¹` for rows, `M = L^{d-1}`, `d ≤ 3`, for
columns), `x · 8 K_st D L ≤ log 2` and `4 K_st D L ≤ C`, the exponent
`s = K_st (16 κ_st + 8) x M η ∑_{j<k} L^j` has `0 ≤ s ≤ log 2 / 4` and `2 s ≤ C x`. -/
theorem flatKernel_exponent_le {Lr K κ D x M η S C : ℝ} (hL : 2 ≤ Lr) (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hD : D = 4 * (8 * κ + 2)) (hx : 0 ≤ x) (hM0 : 0 ≤ M) (hM : M ≤ Lr ^ 2)
    (hη : 0 ≤ η) (hS : 0 ≤ S) (hηS : η * S ≤ 2 / Lr) (hfact : x * (8 * K * D * Lr) ≤ Real.log 2)
    (hC : 4 * K * D * Lr ≤ C) :
    0 ≤ K * ((16 * κ + 8) * x) * M * η * S ∧
      K * ((16 * κ + 8) * x) * M * η * S ≤ Real.log 2 / 4 ∧
      2 * (K * ((16 * κ + 8) * x) * M * η * S) ≤ C * x := by
  have hL0 : 0 < Lr := by linarith
  have hA : 0 ≤ K * ((16 * κ + 8) * x) := by positivity
  have h1 : K * ((16 * κ + 8) * x) * M * η * S = K * ((16 * κ + 8) * x) * M * (η * S) := by ring
  have h2 : K * ((16 * κ + 8) * x) * M * (η * S) ≤ K * ((16 * κ + 8) * x) * M * (2 / Lr) :=
    mul_le_mul_of_nonneg_left hηS (by positivity)
  have h3 : M * (2 / Lr) ≤ 2 * Lr := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; nlinarith
  have h4 : K * ((16 * κ + 8) * x) * M * (2 / Lr) ≤ K * ((16 * κ + 8) * x) * (2 * Lr) := by
    have := mul_le_mul_of_nonneg_left h3 hA
    linarith only [this, show K * ((16 * κ + 8) * x) * M * (2 / Lr) =
      K * ((16 * κ + 8) * x) * (M * (2 / Lr)) by ring]
  have h5 : K * ((16 * κ + 8) * x) ≤ K * D * x := by
    rw [hD]
    have : (16 * κ + 8) * x ≤ 4 * (8 * κ + 2) * x := by nlinarith
    calc K * ((16 * κ + 8) * x) ≤ K * (4 * (8 * κ + 2) * x) := mul_le_mul_of_nonneg_left this hK
      _ = K * (4 * (8 * κ + 2)) * x := by ring
  have h6 : K * ((16 * κ + 8) * x) * (2 * Lr) ≤ 2 * (K * D * x * Lr) := by nlinarith
  refine ⟨by positivity, ?_, ?_⟩
  · have : 2 * (K * D * x * Lr) ≤ Real.log 2 / 4 := by nlinarith
    linarith
  · have : 4 * (K * D * x * Lr) ≤ C * x := by nlinarith
    linarith

omit [Nonempty n] in
/-- The kernel of `η T` is `η` times that of `T` entrywise (`η ≥ 0`). -/
theorem norm_measuredKernelOfCLM_smul_apply_le {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {η : ℝ}
    (hη : 0 ≤ η) (S : Form ι n (ι → ZMod N₁) →L[ℂ] Form ι n (ι → ZMod N₂))
    (x : LatticeLink (ι → ZMod N₂) ι) (z : LatticeLink (ι → ZMod N₁) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((η • S).restrictScalars ℝ) x z‖ ≤
      η * ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.restrictScalars ℝ) x z‖ := by
  refine (Matrix.norm_measuredKernelOfCLM_apply_le (fun _ ↦ (1 : ℝ))
    (C := η * ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.restrictScalars ℝ) x z‖)
    (by positivity) fun v ↦ ?_).trans (by simp)
  have h1 : ((η • S).restrictScalars ℝ) (Pi.single z v) x = η • (S (Pi.single z v) x) := rfl
  have h2 : S (Pi.single z v) x =
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.restrictScalars ℝ) x z v := by
    rw [Matrix.measuredKernelOfCLM_apply, inv_one, one_smul]
    rfl
  rw [h1, norm_smul, Real.norm_of_nonneg hη, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (S.restrictScalars ℝ) x z).le_opNorm v) hη

/-- **prop:flat-complex-averaging (iii), the first two lines of eq:flat-complex-linear-kernels**
(YM3 L18818–18826, proof L19131–19151; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for a bare field `A'`
on the level-`(m + k)` torus with `a' = ‖A'‖_∞ < c_av` (`flatAveragingRadius`), `η = L^{-k}` and
`𝐔 = e^{iηA'}`, the kernel of `Q_k(𝐔) = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)` (counting measure, operator-norm
entries) has `∑_b |Q_k(𝐔)(c, b)| ≤ min {2, 1 + C_av a'}` and
`|Q_k(𝐔)(c, b)| ≤ η^d min {2, 1 + C_av a'}` (the printed `η³` at `d = 3`), with
`C_av = flatAveragingKernelConstant`. -/
theorem flatComplexAveraging_linearKernels (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m k : ℕ)
    {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L) :
    (∀ c, ∑ b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b‖ ≤
      min 2 (1 + flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖)) ∧
    ∀ c b, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b‖ ≤
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι *
        min 2 (1 + flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hη0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ := by positivity
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant; positivity
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  have hu₀ := norm_nonneg A'
  obtain ⟨f1, f3, f4, -⟩ := flatAveragingRadius_facts (L := L) hA'
  have hβ : (16 * straighteningKappa (Fintype.card ι) L + 8) * ‖A'‖ <
      straighteningRadius (Fintype.card ι) L := by
    have hD : 16 * straighteningKappa (Fintype.card ι) L + 8 ≤
        16 * flatBaseConstant (Fintype.card ι) L := by
      unfold flatBaseConstant; linarith
    have := mul_le_mul_of_nonneg_right hD hu₀
    linarith only [this, f1]
  have hS0 : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
  have hηS : ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ 2 / L := by
    calc ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j
        ≤ ((L : ℝ) ^ k)⁻¹ * (2 / L * (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL k) hη0
      _ = 2 / L := by field_simp
  have hc : 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
      ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 := by
    have h2 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
        (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤
        2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L * (2 / L) :=
      mul_le_mul_of_nonneg_left hηS (by positivity)
    have h3 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L * (2 / L) =
        4 * (straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖) / (L * L) := by
      field_simp; ring
    have h4 : 4 * (straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖) / (L * L) ≤
        Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.log_pos one_lt_two]
    linarith only [h2, h3, h4, show 2 * straighteningRemainderConstant (Fintype.card ι) L *
      ‖A'‖ / L * ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j =
      2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A'‖ / L *
        (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) by ring]
  have hsm : ‖((L : ℝ) ^ k)⁻¹ • A'‖ ≤ ((L : ℝ) ^ k)⁻¹ * ‖A'‖ := by
    rw [norm_smul, Real.norm_of_nonneg hη0]
  have hθk : ((L : ℝ) ^ k)⁻¹ * L ^ k ≤ 1 := by rw [inv_mul_cancel₀ hLk.ne']
  have hbd := straightenedLinearization_gaugeTransform_le L hn hL N m rfl rfl rfl rfl rfl hu₀ hβ
    rfl rfl k ((L : ℝ) ^ k)⁻¹ ‖A'‖ 0 0 (((L : ℝ) ^ k)⁻¹ • A') 1 hη0 hθk hu₀ hsm
    (by rw [Real.exp_zero, mul_one]) hc le_rfl (by positivity) (fun y ↦ by simp) (fun y ↦ by simp)
  rw [gaugeTransform_one] at hbd
  obtain ⟨hrow, hcol⟩ := hbd
  -- the exponents
  have hfact : ‖A'‖ * (8 * straighteningKernelConstant (Fintype.card ι) L *
      flatBaseConstant (Fintype.card ι) L * L) ≤ Real.log 2 := f4
  have hCav : 4 * straighteningKernelConstant (Fintype.card ι) L *
      flatBaseConstant (Fintype.card ι) L * L ≤ flatAveragingKernelConstant (Fintype.card ι) L :=
    (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨e0, e1, e2⟩ := flatKernel_exponent_le (M := (L : ℝ)⁻¹) hL2 hK hκ rfl hu₀ (by positivity)
    ((inv_le_one_of_one_le₀ hL1).trans (by nlinarith)) hη0 hS0 hηS hfact hCav
  have hρd : ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹ ≤ (L : ℝ) ^ 2 := by
    rw [mul_inv, inv_inv, inv_mul_le_iff₀ hL0]
    calc (L : ℝ) ^ Fintype.card ι ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 hd
      _ = L * L ^ 2 := by ring
  obtain ⟨g0, g1, g2⟩ := flatKernel_exponent_le
    (M := ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹) hL2 hK hκ rfl hu₀ (by positivity) hρd hη0
    hS0 hηS hfact hCav
  have hlog0 := Real.log_pos one_lt_two
  have hrowE := exp_le_min_two_one_add e0 (by linarith only [e1, hlog0]) e2
  have hcolE := exp_le_min_two_one_add g0 (by linarith only [g1, hlog0]) g2
  refine ⟨fun c ↦ ?_, fun c b ↦ ?_⟩
  · refine (sum_le_sum fun b _ ↦ norm_measuredKernelOfCLM_smul_apply_le hη0 _ c b).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Matrix.sum_norm_le_weightedRowNorm_one _ c) hη0).trans ?_
    refine (mul_le_mul_of_nonneg_left hrow hη0).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
    refine le_trans (le_of_eq ?_) hrowE
    congr 1
  · refine (norm_measuredKernelOfCLM_smul_apply_le hη0 _ c b).trans ?_
    refine (mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_weightedColNorm_one _ c b) hη0).trans ?_
    refine (mul_le_mul_of_nonneg_left hcol hη0).trans ?_
    have hηρ : ((L : ℝ) ^ k)⁻¹ * ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k =
        (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι := by
      have hpow : ((L : ℝ) ^ Fintype.card ι) ^ k = ((L : ℝ) ^ k) ^ Fintype.card ι := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [mul_pow, inv_pow, inv_pow, hpow, ← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
    rw [← mul_assoc, hηρ]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hcolE) (by positivity)
    congr 1

end LatticeGauge.LargeField
