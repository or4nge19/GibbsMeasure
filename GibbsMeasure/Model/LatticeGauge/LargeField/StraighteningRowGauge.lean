/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningZero
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingKernels
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTraceCard
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Bounds

/-!
# The row derivative of a straightened iterate: domain, gauge and kernel bound

For the evaluated iterate `a ↦ 𝒬_k(U; a)(c)` of T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.19), at
the averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12):

* `exists_form_eq_expField_of_norm_sub_one_le`: a special unitary field near `1` is `e^{i X}` with
  `X = -i log U` traceless, in every rank;
* `eventually_straightenedIterateDefined_of_sequence`: along backgrounds within the one-step radius
  of `1`, the iterates are defined at every link for all forms near `0`;
* `fderiv_straightenedIterate_apply_gaugeTransform`: where the iterate is defined near `0`, its
  derivative at `0` is gauge covariant, `D_{U^h} (Ad(h) v) = Ad(h(x_c)) D_U v`;
* `weightedColNorm_straightenedLinearization_le_prod`,
  `norm_straightenedLinearization_single_apply_le_prod`: the column norm of the kernel of
  `𝐐(W_{k-1}) ⋯ 𝐐(W_0)` at backgrounds `W_j = e^{i X_j}` is at most
  `∏_j (L^{1-d} + K_st ‖X_j‖)`, and so is every block of the kernel.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- **A special unitary field near `1` is the exponential of a traceless form, in every rank**: if
every link of `V` is within `η` of `1`, `η ≤ 1/2` and `#n η ≤ 1`, then `V = e^{i X}` with
`X = -i log V` traceless and every `‖X(l)‖ ≤ 2 η`. -/
theorem exists_form_eq_expField_of_norm_sub_one_le {Y : Type*}
    {V : LatticeLink Y ι → Matrix.specialUnitaryGroup n ℂ} {η : ℝ} (hη : η ≤ 1 / 2)
    (hn : (Fintype.card n : ℝ) * η ≤ 1)
    (hV : ∀ l, ‖((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ η) :
    ∃ Z : LatticeLink Y ι → tracelessSubmodule n,
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := n)) ∘ V) =
        expField (fun l ↦ (Z l : Matrix n n ℂ)) ∧
      ∀ l, ‖(Z l : Matrix n n ℂ)‖ ≤ 2 * η := by
  have hlt : ∀ l, ‖((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 1 :=
    fun l ↦ (hV l).trans_lt (by linarith)
  have htr : ∀ l, (-Complex.I • NormedSpace.seriesLog ℂ
      ((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) ∈ tracelessSubmodule n := by
    intro l
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.1 (V l).2).2
    have h0 := Matrix.trace_seriesLog_eq_zero_of_det_eq_one_of_card_mul_le ((hV l).trans hη)
      ((mul_le_mul_of_nonneg_left (hV l) (Nat.cast_nonneg _)).trans hn) hdet
    rw [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_smul,
      h0, smul_zero]
  refine ⟨fun l ↦ ⟨_, htr l⟩, funext fun l ↦ Units.ext ?_, fun l ↦ ?_⟩
  · simp only [Function.comp_apply, Unitary.val_toUnits_apply,
      Matrix.specialUnitaryGroup.coe_toUnitary, coe_expField, smul_smul, mul_neg,
      Complex.I_mul_I, neg_neg, one_smul]
    exact (NormedSpace.exp_seriesLog (hlt l)).symm
  · change ‖-Complex.I • NormedSpace.seriesLog ℂ
      ((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤ 2 * η
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    have h1 := NormedSpace.norm_seriesLog_le (𝕂 := ℂ) (hlt l)
    have hx0 := norm_nonneg (((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)
    have hx := hV l
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- **The straightened iterates are defined near the zero form** along backgrounds near `1`: if
every field within `r > 0` of `1` (with its inverse) has the one-step straightened average defined
at every link for every form within `r`, and the backgrounds `W j = 𝓜 (W (j + 1))` of the levels
`m < j ≤ K` are within `r` of `1`, then for every `k` with `m + k ≤ K` the iterate from the level
`m + k` is defined at every link for all forms near `0`. -/
theorem eventually_straightenedIterateDefined_of_sequence {r : ℝ} (hr : 0 < r)
    (hstep : ∀ (N' : ℕ) (W' : LatticeLink (ι → ZMod (L * N')) ι → (Matrix n n ℂ)ˣ)
      (a : Form ι n (ι → ZMod (L * N'))),
      (∀ l, ‖(W' l : Matrix n n ℂ) - 1‖ ≤ r ∧ ‖(↑(W' l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ r) →
      (∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ r) → ∀ c, straighteningStepDefined L N' W' a c)
    {K m : ℕ} (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (hWr : ∀ j, m < j → j ≤ K → ∀ l,
      ‖(W j l : Matrix n n ℂ) - 1‖ ≤ r ∧ ‖(↑(W j l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ r) :
    ∀ k, m + k ≤ K → ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))),
      ∀ c, straightenedIterateDefined L N m k (W (m + k)) a c := by
  intro k
  induction k with
  | zero => exact fun _ ↦ Eventually.of_forall fun _ _ ↦ trivial
  | succ k ih =>
    intro hk
    have hWk := hWr (m + k + 1) (by omega) (by omega)
    have hcont : ContinuousAt (fun a : Form ι n (ι → ZMod (towerSize L N (m + k + 1))) ↦
        straighteningStep L (towerSize L N (m + k)) (W (m + k + 1)) a) 0 := by
      refine continuousAt_pi.2 fun c ↦ ?_
      exact (analyticAt_straighteningStep L (N := towerSize L N (m + k))
        (fun _ ↦ W (m + k + 1)) id (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_apply l 0)
        (hstep (towerSize L N (m + k)) _ 0 hWk (fun l ↦ by simp [hr.le]) c)).continuousAt
    have hT : Tendsto (fun a : Form ι n (ι → ZMod (towerSize L N (m + k + 1))) ↦
        straighteningStep L (towerSize L N (m + k)) (W (m + k + 1)) a) (𝓝 0) (𝓝 0) := by
      have h := hcont.tendsto
      convert h using 2
      exact (funext fun c ↦ straighteningStep_zero L _ c).symm
    have hball : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k + 1)))), ‖a‖ ≤ r :=
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 hr) fun a ha ↦ by
        simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    filter_upwards [hball, hT.eventually (ih (by omega))] with a ha ha2 c
    change (∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k)) (W (m + k + 1)) a l) ∧
      straightenedIterateDefined L N m k
        (complexBlockAverage L (towerSize L N (m + k)) (W (m + k + 1)))
        (straighteningStep L (towerSize L N (m + k)) (W (m + k + 1)) a) c
    rw [← hW (m + k) (by omega)]
    exact ⟨fun l _ ↦ hstep (towerSize L N (m + k)) _ a hWk
      (fun l' ↦ (norm_le_pi_norm a l').trans ha) l, ha2 c⟩

/-- **The row derivative is gauge covariant**: if the iterate of `U` on `c` is defined for all
forms near `0`, then for a unitary gauge `h` of the sites of level `m + k`,
`D_{U^h} (Ad(h) v) = Ad(h(x_c)) D_U v`, `D_U` the derivative at `0` of `a ↦ 𝒬_k(U; a)(c)` and
`x_c` the iterated block centre of `c₋`. -/
theorem fderiv_straightenedIterate_apply_gaugeTransform (m k : ℕ)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hdef : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))),
      straightenedIterateDefined L N m k U a c)
    (v : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) a c) 0
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (v l)) =
      tracelessConj n (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ)
        (fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) 0 v) := by
  let A : Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
      Form ι n (ι → ZMod (towerSize L N (m + k))) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun l ↦
      (tracelessConj n (h l.site : Matrix n n ℂ)).comp (LinearMap.proj l))
  let T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
    LinearMap.toContinuousLinearMap
      (tracelessConj n (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ))
  have hA : ∀ a, A a = fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l) := fun _ ↦ rfl
  have hA0 : A 0 = 0 := map_zero A
  have hd0 : straightenedIterateDefined L N m k U 0 c := hdef.self_of_nhds
  have hdh0 : straightenedIterateDefined L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) (A 0) c :=
    (straightenedIterate_gaugeTransform m k h hd0).1
  rw [hA0] at hdh0
  have anG : AnalyticAt ℂ (fun a ↦ straightenedIterate L N m k U a c) 0 :=
    analyticAt_straightenedIterate_apply m k (fun _ ↦ U) id (fun _ ↦ analyticAt_const)
      (fun l ↦ (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦ tracelessSubmodule n)
          l).analyticAt 0) hd0
  have anF : AnalyticAt ℂ (fun a ↦ straightenedIterate L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) a c) 0 :=
    analyticAt_straightenedIterate_apply m k (fun _ ↦ gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) id (fun _ ↦ analyticAt_const)
      (fun l ↦ (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦ tracelessSubmodule n)
          l).analyticAt 0) hdh0
  have hF : HasFDerivAt (fun a ↦ straightenedIterate L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) a c)
      (fderiv ℂ (fun a ↦ straightenedIterate L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) a c) 0) (A 0) := by
    rw [hA0]
    exact anF.differentiableAt.hasFDerivAt
  have h1 := hF.comp 0 A.hasFDerivAt
  have h2 := T.hasFDerivAt.comp 0 anG.differentiableAt.hasFDerivAt
  have heq : (fun a ↦ straightenedIterate L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) a c) ∘ A =ᶠ[𝓝 0]
      T ∘ fun a ↦ straightenedIterate L N m k U a c := by
    filter_upwards [hdef] with a ha
    exact (straightenedIterate_gaugeTransform m k h ha).2
  have key := (h1.fderiv.symm.trans (heq.fderiv_eq.trans h2.fderiv))
  exact congrArg (fun F ↦ F v) key

/-- **The column norm of the linearized iterates is at most the product of the one-step column
norms** at backgrounds `W j = e^{i X_j}`, `‖X_j‖ ≤ β_j < r_st` on the levels `m < j ≤ K`
(`W j = 𝓜 (W (j + 1))`): for `m + k ≤ K`, the kernel of `𝐐(W_{k-1}) ⋯ 𝐐(W_0)` from the level
`m + k` has column norm at most `∏_{m < j ≤ m + k} (L^{1-d} + K_st β_j)`. -/
theorem weightedColNorm_straightenedLinearization_le_prod {K m : ℕ}
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (X : (j : ℕ) → Form ι n (ι → ZMod (towerSize L N j))) {β : ℕ → ℝ}
    (hX : ∀ j, m < j → j ≤ K → W j = expField fun l ↦ (X j l : Matrix n n ℂ))
    (hβ : ∀ j, m < j → j ≤ K → ‖X j‖ ≤ β j ∧ β j < straighteningRadius (Fintype.card ι) L) :
    ∀ k, m + k ≤ K →
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k (W (m + k))).restrictScalars ℝ)) : ℝ) ≤
      ∏ j ∈ Ioc m (m + k), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j) := by
  have hK0 : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant
    positivity
  intro k
  induction k with
  | zero =>
    intro _
    simpa using (weightedRowNorm_straightenedLinearization_zero_le L N m (W (m + 0))).2
  | succ k ih =>
    intro hk
    have hstep := (weightedRowNorm_straightenedLinearization_succ_le L N m k
      (W (m + k + 1))).2
    rw [← hW (m + k) (by omega)] at hstep
    have hb := hβ (m + k + 1) (by omega) (by omega)
    have hQ : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) (W (m + k + 1))) 0).restrictScalars
          ℝ)) : ℝ) ≤ (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
            straighteningKernelConstant (Fintype.card ι) L * β (m + k + 1) := by
      rw [hX (m + k + 1) (by omega) (by omega)]
      exact (weightedColNorm_straighteningKernel_le L (N := towerSize L N (m + k))
        (hb.1.trans_lt hb.2)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.1 hK0))
    have hP0 : 0 ≤ ∏ j ∈ Ioc m (m + k), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j) :=
      prod_nonneg fun j hj ↦ add_nonneg (by positivity) (mul_nonneg hK0
        ((norm_nonneg _).trans (hβ j (mem_Ioc.1 hj).1 (by have := (mem_Ioc.1 hj).2; omega)).1))
    change (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m (k + 1) (W (m + k + 1))).restrictScalars ℝ)) : ℝ) ≤
      ∏ j ∈ Ioc m (m + k + 1), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j)
    rw [prod_Ioc_succ_top (by omega : m ≤ m + k)]
    exact hstep.trans (mul_le_mul (ih (by omega)) hQ (NNReal.coe_nonneg _) hP0)

/-- **Every block of the linearized iterates is at most the product of the one-step column
norms**: under the hypotheses of `weightedColNorm_straightenedLinearization_le_prod`,
`‖(𝐐(W_{k-1}) ⋯ 𝐐(W_0) δ_e v)(c)‖ ≤ ∏_{m < j ≤ m + k} (L^{1-d} + K_st β_j) ‖v‖`. -/
theorem norm_straightenedLinearization_single_apply_le_prod {K m : ℕ}
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (X : (j : ℕ) → Form ι n (ι → ZMod (towerSize L N j))) {β : ℕ → ℝ}
    (hX : ∀ j, m < j → j ≤ K → W j = expField fun l ↦ (X j l : Matrix n n ℂ))
    (hβ : ∀ j, m < j → j ≤ K → ‖X j‖ ≤ β j ∧ β j < straighteningRadius (Fintype.card ι) L)
    {k : ℕ} (hk : m + k ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (e : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) (v : tracelessSubmodule n) :
    ‖straightenedLinearization L N m k (W (m + k)) (Pi.single e v) c‖ ≤
      (∏ j ∈ Ioc m (m + k), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j)) * ‖v‖ := by
  have hcol := weightedColNorm_straightenedLinearization_le_prod W hW X hX hβ k hk
  have hK := Matrix.norm_apply_le_weightedColNorm_one (Matrix.measuredKernelOfCLM
    (fun _ ↦ (1 : ℝ)) ((straightenedLinearization L N m k (W (m + k))).restrictScalars ℝ)) c e
  have happ := (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((straightenedLinearization L N m k (W (m + k))).restrictScalars ℝ) c e).le_opNorm v
  have e1 : Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k (W (m + k))).restrictScalars ℝ) c e v =
        straightenedLinearization L N m k (W (m + k)) (Pi.single e v) c := by
    rw [Matrix.measuredKernelOfCLM_apply]
    simp
  rw [e1] at happ
  exact happ.trans (mul_le_mul_of_nonneg_right (hK.trans hcol) (norm_nonneg v))

/-- `∏_{t ∈ s} (ρ + κ_t) ≤ ρ^{#s} exp (ρ⁻¹ ∑_{t ∈ s} κ_t)` for `ρ > 0`, `κ ≥ 0`. -/
theorem prod_add_le_pow_mul_exp {s : Finset ℕ} {ρ : ℝ} (hρ : 0 < ρ) {κ : ℕ → ℝ}
    (hκ : ∀ t ∈ s, 0 ≤ κ t) :
    ∏ t ∈ s, (ρ + κ t) ≤ ρ ^ s.card * Real.exp (ρ⁻¹ * ∑ t ∈ s, κ t) := by
  have h1 : ∀ t ∈ s, ρ + κ t ≤ ρ * Real.exp (ρ⁻¹ * κ t) := fun t ht ↦ by
    have he := Real.add_one_le_exp (ρ⁻¹ * κ t)
    have e : ρ * (ρ⁻¹ * κ t + 1) = κ t + ρ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left he hρ.le]
  calc ∏ t ∈ s, (ρ + κ t) ≤ ∏ t ∈ s, (ρ * Real.exp (ρ⁻¹ * κ t)) :=
        prod_le_prod₀ (fun t ht ↦ add_nonneg hρ.le (hκ t ht)) h1
    _ = ρ ^ s.card * Real.exp (ρ⁻¹ * ∑ t ∈ s, κ t) := by
        rw [prod_mul_distrib, prod_const, mul_sum, Real.exp_sum]

/-- **A block of the row derivative along a tower near `1`**: if the backgrounds
`W j = 𝓜 (W (j + 1))` of the levels `m < j ≤ m + k` are `e^{i X_j}` with `‖X_j‖ ≤ β_j < r_st` and
the iterate from `W (m + k)` is defined at `0` on every link, then
`‖D(δ_e v)(c)‖ ≤ ρ^k exp (ρ⁻¹ K_st ∑_j β_j) ‖v‖`, `ρ = L^{1-d}`, `D` the derivative at `0` of
`a ↦ 𝒬_k(W (m + k); a)(c)`. -/
theorem norm_fderiv_straightenedIterate_single_le_of_tower {m k : ℕ}
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ j < m + k, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (X : (j : ℕ) → Form ι n (ι → ZMod (towerSize L N j))) {β : ℕ → ℝ}
    (hX : ∀ j, m < j → j ≤ m + k → W j = expField fun l ↦ (X j l : Matrix n n ℂ))
    (hβ : ∀ j, m < j → j ≤ m + k →
      ‖X j‖ ≤ β j ∧ β j < straighteningRadius (Fintype.card ι) L)
    (hdef : ∀ c, straightenedIterateDefined L N m k (W (m + k)) 0 c)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (e : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) (v : tracelessSubmodule n) :
    ‖fderiv ℂ (fun a ↦ straightenedIterate L N m k (W (m + k)) a c) 0 (Pi.single e v)‖ ≤
      ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k *
        Real.exp (((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹ *
          ∑ j ∈ Ioc m (m + k), straighteningKernelConstant (Fintype.card ι) L * β j) * ‖v‖ := by
  have hK0 : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant
    positivity
  have hρ : 0 < (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  rw [fderiv_straightenedIterate_apply_eq_straightenedLinearization m k (W (m + k)) hdef c]
  refine (norm_straightenedLinearization_single_apply_le_prod (K := m + k) W hW X hX hβ le_rfl
    c e v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have h := prod_add_le_pow_mul_exp hρ (s := Ioc m (m + k))
    (κ := fun j ↦ straighteningKernelConstant (Fintype.card ι) L * β j)
    (fun j hj ↦ mul_nonneg hK0 ((norm_nonneg _).trans
      (hβ j (mem_Ioc.1 hj).1 (mem_Ioc.1 hj).2).1))
  rwa [Nat.card_Ioc, Nat.add_sub_cancel_left] at h

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_form_eq_expField_of_norm_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_form_eq_expField_of_norm_sub_one_le

/-- info:
'LatticeGauge.LargeField.eventually_straightenedIterateDefined_of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.eventually_straightenedIterateDefined_of_sequence

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeTransform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeTransform

/-- info:
'LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_le_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_le_prod

/-- info:
'LatticeGauge.LargeField.norm_straightenedLinearization_single_apply_le_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_straightenedLinearization_single_apply_le_prod

/-- info:
'LatticeGauge.LargeField.prod_add_le_pow_mul_exp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.prod_add_le_pow_mul_exp

/-- info:
'LatticeGauge.LargeField.norm_fderiv_straightenedIterate_single_le_of_tower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_fderiv_straightenedIterate_single_le_of_tower
