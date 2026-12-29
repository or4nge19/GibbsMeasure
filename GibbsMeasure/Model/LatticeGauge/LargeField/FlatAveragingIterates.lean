/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingBases
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningComposition
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningZero

/-!
# The straightened iterates at the complex bases

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (ii) (L18813–18817) and its proof, "The
second perturbation" (L19181–19200): the straightened iterates `a_{n+1} = 𝒬¹(W_n, a_n)`,
`a_0 = η A`, at the actual complex bases `W_n = 𝓜^n (e^{iηA'})`:

* `Matrix.norm_apply_le_weightedRowNorm_measuredKernelOfCLM`: `‖(T q)(x)‖ ≤ ‖T‖_row ‖q‖_∞` for
  the existing operator-valued kernel `measuredKernelOfCLM` with unit weights;
* `norm_straighteningStep_le_of_lt`: the one-step bound at `W = e^{ib}`,
  `‖𝒬¹(e^{ib}, a)‖_∞ ≤ (L + K_st ‖b‖_∞) ‖a‖_∞ + H_st ‖a‖²_∞` (`‖𝐐(e^{ib})‖_row ≤ L + K_st ‖b‖_∞`
  and the quadratic remainder, L19185–19188);
* `norm_coe_gaugeTransform_expField_sub_one_le`: the links of `(e^{ia'})^v` are special and
  within `e^{2s + ‖a'‖} - 1` of `1` when `v` is special and within `e^s - 1` of `1`;
* `straightenedIterate_gaugeTransform_le`: the joint induction of the background and the second
  perturbation, `t_{n+1} ≤ t_n (1 + K_st L⁻¹ β_n + H L⁻¹ θ_n t_n)`, "`k` remaining steps from
  scale `θ`" (`β_n ≤ (16 κ_st + 8) v₀ θ_n`, below the source's `D θ_n ‖A'‖`);
* `flatAveragingRadius_facts`, `flatAveraging_budgets`: the radius arithmetic of
  eq:flat-averaging-radius;
* `flatComplexAveraging_iterates`: prop:flat-complex-averaging (ii) at `c_av`: the iterates are
  defined and `‖a_j‖_∞ ≤ 2 L^j η ‖A‖_∞`.

Elsewhere: the joint holomorphy of the iterates in `(A', A)` and `d_A 𝒬_k(𝐔; 0) = Q_k(𝐔)`
(`FlatAveragingAnalytic`), (iii) and (iv) (`FlatAveragingKernels`, `FlatAveragingDifferentiated`,
`FlatAveragingDifferences`). NOT proved (owed, lgt Divergences YM3-STEP-PROGRAMME
[FLAT-AVERAGING]): the third line of eq:flat-complex-linear-kernels, the support of the kernel in
`Y^{(0)}` and eq:flat-complex-scalar-transport.
-/

@[expose] public section

open NormedSpace Finset

namespace Matrix

variable {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq J] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

omit [Fintype I] in
/-- **The row norm bounds the action of a kernel**: for a continuous linear map `T` of `V`-valued
fields and its operator-valued kernel with unit weights, `‖(T q)(x)‖ ≤ ‖K(T)‖_row ‖q‖_∞`. -/
theorem norm_apply_le_weightedRowNorm_measuredKernelOfCLM [Fintype I]
    (T : (J → V) →L[ℝ] (I → V)) (q : J → V) (x : I) :
    ‖T q x‖ ≤ (weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) : ℝ) * ‖q‖ := by
  rw [← measuredApply_measuredKernelOfCLM (fun _ ↦ one_ne_zero) T q,
    measuredApply_apply_eq_sum_apply]
  have hrow := sum_le_weightedRowNorm (w := 1)
    (A := measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) x
  have hrow' : ∑ z, ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z‖ ≤
      (weightedRowNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) : ℝ) := by
    have := NNReal.coe_le_coe.2 hrow
    simpa using this
  calc ‖∑ z, (1 : ℝ) • measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z (q z)‖
      ≤ ∑ z, ‖(1 : ℝ) • measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z (q z)‖ := norm_sum_le _ _
    _ ≤ ∑ z, ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z‖ * ‖q‖ := by
        refine sum_le_sum fun z _ ↦ ?_
        rw [one_smul]
        exact ((measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z).le_opNorm (q z)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm q z) (norm_nonneg _))
    _ = (∑ z, ‖measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z‖) * ‖q‖ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow' (norm_nonneg q)

end Matrix

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- The three-term estimate of the one-step bound: `‖Q‖ ≤ ‖Q - R‖ + ‖R - S‖ + ‖S‖`. -/
theorem norm_le_of_three {E : Type*} [SeminormedAddCommGroup E] {Q R S : E} {x y z : ℝ}
    (h1 : ‖Q - R‖ ≤ x) (h2 : ‖R - S‖ ≤ y) (h3 : ‖S‖ ≤ z) : ‖Q‖ ≤ z + y + x := by
  have h := norm_add₃_le (a := Q - R) (b := R - S) (c := S)
  rw [show Q - R + (R - S) + S = Q by abel] at h
  linarith

/-- **The one-step bound at a complex base** (YM3 L19185–19188, from
eq:straightening-one-step-bounds and `‖𝐒‖_row ≤ L`): for `‖b‖_∞, ‖a‖_∞ < r_st`,
`‖𝒬¹(e^{ib}, a)‖_∞ ≤ (L + K_st ‖b‖_∞) ‖a‖_∞ + H_st ‖a‖²_∞`. -/
theorem norm_straighteningStep_le_of_lt {N : ℕ} [NeZero N] {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    ‖straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a‖ ≤
      (L + straighteningKernelConstant (Fintype.card ι) L * ‖b‖) * ‖a‖ +
        straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have h0 : 0 ≤ (L + straighteningKernelConstant (Fintype.card ι) L * ‖b‖) * ‖a‖ +
      straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
    unfold straighteningRemainderConstant straighteningKernelConstant
    positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_
  have hrem := norm_straighteningRemainder_le L hb ha c
  have hS : ‖(fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0) a c‖ ≤ L * ‖a‖ :=
    (Matrix.norm_apply_le_weightedRowNorm_measuredKernelOfCLM
      ((fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ) a c).trans
      (mul_le_mul_of_nonneg_right (weightedRowNorm_straighteningKernel_one_le L) (norm_nonneg a))
  have hQ : ‖((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
      fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0 :
        Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) a) c‖ ≤
        straighteningKernelConstant (Fintype.card ι) L * ‖b‖ * ‖a‖ :=
    (Matrix.norm_apply_le_weightedRowNorm_measuredKernelOfCLM
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0 :
          Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)).restrictScalars ℝ) a c).trans
      (mul_le_mul_of_nonneg_right (weightedRowNorm_straighteningKernel_sub_le L hb)
        (norm_nonneg a))
  rw [_root_.sub_apply, Pi.sub_apply] at hQ
  refine (norm_le_of_three hrem hQ hS).trans (le_of_eq ?_)
  ring

omit [Nonempty n] [NeZero L] in
/-- **The links of a gauge-transformed exponential field** (YM3 L19082–19088): if `v` is special
and `v(y)^{±1}` are within `e^s - 1` of `1`, the links of `(e^{ia'})^v` are special and within
`e^{2s + ‖a'‖} - 1` of `1`. -/
theorem norm_coe_gaugeTransform_expField_sub_one_le {N' : ℕ} [NeZero N']
    {a : Form ι n (ι → ZMod N')} {v : (ι → ZMod N') → (Matrix n n ℂ)ˣ} {s : ℝ}
    (hv : ∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hdet : ∀ y, (v y : Matrix n n ℂ).det = 1) (l : LatticeLink (ι → ZMod N') ι) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
      (expField fun l ↦ (a l : Matrix n n ℂ))) l : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * s + ‖a‖) - 1 ∧
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ))) l : Matrix n n ℂ).det = 1 := by
  rw [gaugeTransform_apply]
  have he := (norm_coe_expField_sub_one_le (Z := fun l ↦ (a l : Matrix n n ℂ)) (ρ := ‖a‖)
    (fun l ↦ norm_le_pi_norm a l) l).1
  simp only [Units.val_mul]
  refine ⟨(norm_mul_sub_one_le_mul_one_add (norm_mul_sub_one_le_mul_one_add (hv _).1 he)
    (hv _).2).trans (le_of_eq ?_), ?_⟩
  · rw [show 2 * s + ‖a‖ = s + ‖a‖ + s by ring, Real.exp_add, Real.exp_add]
    ring
  · rw [Matrix.det_mul, Matrix.det_mul, hdet, det_coe_inv_eq_one (hdet _),
      det_coe_expField_eq_one (fun l ↦ (a l).2), mul_one, mul_one]

/-- **The second perturbation along the tower** (YM3 L19181–19196, `t_{n+1} ≤ t_n (1 + K_st L⁻¹ β_n
+ H L⁻¹ θ_n t_n)`, in the form "`k` remaining steps from scale `θ`"; `#n ≤ 3`, `L ≥ 2`): at the base
`(e^{ia'})^v` of the background induction (`complexLevelAverage_gaugeTransform_expField`, with
`s ≤ 2 κ_st v₀ θ`), whose logarithm has `β ≤ (16 κ_st + 8) v₀ θ`, the straightened iterates of a
form `a` with `‖a‖_∞ ≤ θ u`, `u ≤ u₀ e^c` and
`c + (2 H_st u₀ L⁻¹ + K_st (16 κ_st + 8) v₀ L⁻¹) θ ∑_{j<k} L^j ≤ log 2` are taken on their domain
at every step and bounded by `θ L^k u₀ exp (c + (…) θ ∑_{j<k} L^j)`. -/
theorem straightenedIterate_gaugeTransform_le (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m : ℕ) {r H K κ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) {v₀ u₀ : ℝ} (hv₀ : 2 * v₀ < r)
    (hβ : (16 * κ + 8) * v₀ < r)
    (hu₀ : 2 * u₀ < r) {G : ℝ} (hGd : G = 2 * H * u₀ / L + K * ((16 * κ + 8) * v₀) / L) :
    ∀ (k : ℕ) (θ u' c' s u c : ℝ) (a' a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u' → ‖a'‖ ≤ θ * u' → u' ≤ v₀ * Real.exp c' →
    c' + 2 * H * v₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ s → s ≤ 2 * κ * v₀ * θ →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1) →
    (∀ y, (v y : Matrix n n ℂ).det = 1) →
    2 * (s + κ * (2 * v₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    0 ≤ u → ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + G * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    (∀ c'', straightenedIterateDefined L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a c'') ∧
    ‖straightenedIterate L N m k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a‖ ≤
      θ * L ^ k * (u₀ * Real.exp (c + G * θ * ∑ j ∈ range k, (L : ℝ) ^ j))
  | 0, θ, u', c', s, u, c, a', a, v, hθ, _, _, _, _, _, _, _, _, _, _, hu0, ha, hu, _ => by
    refine ⟨fun _ ↦ trivial, ?_⟩
    simp only [pow_zero, mul_one, range_zero, sum_empty, mul_zero, add_zero]
    exact ha.trans (mul_le_mul_of_nonneg_left hu hθ)
  | k + 1, θ, u', c', s, u, c, a', a, v, hθ, hθk, hu'0, ha', hu', hc', hs, hsθ, hv, hdet, hbud,
      hu0, ha, hu, hc => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hr0 : 0 < r := hrd ▸ straighteningRadius_pos (Fintype.card ι) L
    have hr16 : r ≤ 1 / 16 :=
      hrd ▸ (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
    have hH : 0 ≤ H := by
      rw [hHd]; unfold straighteningRemainderConstant; positivity
    have hK : 0 ≤ K := by
      rw [hKd]; unfold straighteningKernelConstant; positivity
    have hκ : 0 ≤ κ := by
      rw [hκd]; unfold straighteningKappa
      exact inv_nonneg.2 (straighteningRadius_pos (Fintype.card ι) L).le
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsumk : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hv₀0 : 0 ≤ v₀ := by
      by_contra h
      have : v₀ * Real.exp c' < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos c')
      linarith
    have hu₀0 : 0 ≤ u₀ := by
      by_contra h
      have : u₀ * Real.exp c < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos c)
      linarith
    have hG0 : 0 ≤ G := by rw [hGd]; positivity
    have hexpc' : Real.exp c' ≤ 2 := by
      have hterm : 0 ≤ 2 * H * v₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c' ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hexpc : Real.exp c ≤ 2 := by
      have hterm : 0 ≤ G * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu'2 : u' ≤ 2 * v₀ := hu'.trans (by
      have := mul_le_mul_of_nonneg_left hexpc' hv₀0
      linarith only [this])
    have hu2 : u ≤ 2 * u₀ := hu.trans (by
      have := mul_le_mul_of_nonneg_left hexpc hu₀0
      linarith only [this])
    have hna' : ‖a'‖ ≤ θ * (2 * v₀) := ha'.trans (mul_le_mul_of_nonneg_left hu'2 hθ)
    have hna : ‖a‖ ≤ θ * (2 * u₀) := ha.trans (mul_le_mul_of_nonneg_left hu2 hθ)
    have hlt' : ‖a'‖ < r :=
      lt_of_le_of_lt ((hna'.trans (mul_le_of_le_one_left (by positivity) hθ1))) (by linarith)
    have hlt : ‖a‖ < r :=
      lt_of_le_of_lt ((hna.trans (mul_le_of_le_one_left (by positivity) hθ1))) (by linarith)
    have hS0 : 0 ≤ κ * (2 * v₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
    have hs2 : 2 * s ≤ r := by linarith
    -- the base and its logarithm
    have hE : 2 * s + ‖a'‖ ≤ (4 * κ + 2) * v₀ * θ := by
      have h1 : (4 * κ + 2) * v₀ * θ = 2 * (2 * κ * v₀ * θ) + θ * (2 * v₀) := by ring
      linarith only [hsθ, hna', h1]
    have hE0 : 0 ≤ 2 * s + ‖a'‖ := by positivity
    have h4θ : (4 * κ + 2) * v₀ * θ ≤ (4 * κ + 2) * v₀ :=
      mul_le_of_le_one_right (by positivity) hθ1
    have h16 : (16 * κ + 8) * v₀ = 4 * ((4 * κ + 2) * v₀) := by ring
    have hE4 : 2 * s + ‖a'‖ ≤ 1 / 4 := by linarith only [hE, h4θ, h16, hβ, hr16]
    obtain ⟨B, -, hXB, hBn⟩ := exists_form_expField_eq_of_det_eq_one hn hE0 hE4
      (fun l ↦ (norm_coe_gaugeTransform_expField_sub_one_le hv hdet l).1)
      (fun l ↦ (norm_coe_gaugeTransform_expField_sub_one_le hv hdet l).2)
    have hβB : ‖B‖ ≤ (16 * κ + 8) * v₀ * θ := by
      have h1 : (16 * κ + 8) * v₀ * θ = 4 * ((4 * κ + 2) * v₀ * θ) := by ring
      linarith only [hBn, hE, h1]
    have hBr : ‖B‖ < r := by
      have h2 : (16 * κ + 8) * v₀ * θ ≤ (16 * κ + 8) * v₀ :=
        mul_le_of_le_one_right (by positivity) hθ1
      linarith only [hβB, h2, hβ]
    -- the one step at the base
    have hBr' : ‖B‖ < straighteningRadius (Fintype.card ι) L := hrd ▸ hBr
    have hlt₁ : ‖a‖ < straighteningRadius (Fintype.card ι) L := hrd ▸ hlt
    have hdef0 := (oneStepStraightening_bounds L (N := towerSize L N (m + k)) hBr' hlt₁).1
    have hstep0 := norm_straighteningStep_le_of_lt L (N := towerSize L N (m + k)) hBr' hlt₁
    rw [← hKd, ← hHd] at hstep0
    have hdef1 (c'' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        straighteningStepDefined L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a c'' :=
      (congrArg (fun U ↦ straighteningStepDefined L (towerSize L N (m + k)) U a c'') hXB).mpr
        (hdef0 c'')
    have hstep1 : ‖straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a‖ ≤
        (L + K * ‖B‖) * ‖a‖ + H * ‖a‖ ^ 2 :=
      (congrArg (fun U ↦ ‖straighteningStep L (towerSize L N (m + k)) U a‖) hXB).trans_le hstep0
    have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
      have : H / L * θ * u ≤ H / L * θ * (2 * u₀) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc H / L * θ * u ≤ H / L * θ * (2 * u₀) := this
        _ = 2 * H * u₀ / L * θ := by ring
    have hxK : K * ‖B‖ / L ≤ K * ((16 * κ + 8) * v₀) / L * θ := by
      have := mul_le_mul_of_nonneg_left hβB hK
      calc K * ‖B‖ / L ≤ K * ((16 * κ + 8) * v₀ * θ) / L :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = K * ((16 * κ + 8) * v₀) / L * θ := by ring
    have hstep' : ‖straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a‖ ≤
        (L * θ) * (u * Real.exp (G * θ)) := by
      refine hstep1.trans ?_
      have h1 : (L + K * ‖B‖) * ‖a‖ + H * ‖a‖ ^ 2 ≤
          (L + K * ‖B‖) * (θ * u) + H * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        have h3 : 0 ≤ L + K * ‖B‖ := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left ha h3) (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (K * ‖B‖ / L + H / L * θ * u)).trans
        (Real.exp_le_exp.2 (show K * ‖B‖ / L + H / L * θ * u ≤ G * θ by
          have : G * θ = K * ((16 * κ + 8) * v₀) / L * θ + 2 * H * u₀ / L * θ := by
            rw [hGd]; ring
          rw [this]; linarith))
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L + K * ‖B‖) * (θ * u) + H * (θ * u) ^ 2 =
          (L * θ * u) * (K * ‖B‖ / L + H / L * θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (K * ‖B‖ / L + H / L * θ * u + 1)
          ≤ (L * θ * u) * Real.exp (G * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (G * θ)) := by ring
    -- the background step (as in `complexLevelAverage_gaugeTransform_expField`)
    have hone (c'' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :=
      complexBlockAverage_gaugeTransform_expField L hn (N' := towerSize L N (m + k)) (a := a')
        (v := v) (hrd ▸ hlt') hs (hrd ▸ hs2) hv c''
    have hM : complexBlockAverage L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a' y)
        (expField fun l ↦ (straighteningStep L (towerSize L N (m + k)) 1 a' l :
          Matrix n n ℂ)) :=
      funext fun c'' ↦ (hone c'').2
    obtain ⟨-, hbg1⟩ := straighteningStep_one_step L (N := N) (m + k) a' (hrd ▸ hlt')
    rw [← hHd] at hbg1
    have hx' : H / L * θ * u' ≤ 2 * H * v₀ / L * θ := by
      have : H / L * θ * u' ≤ H / L * θ * (2 * v₀) :=
        mul_le_mul_of_nonneg_left hu'2 (by positivity)
      calc H / L * θ * u' ≤ H / L * θ * (2 * v₀) := this
        _ = 2 * H * v₀ / L * θ := by ring
    have hbg' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a'‖ ≤
        (L * θ) * (u' * Real.exp (2 * H * v₀ / L * θ)) := by
      refine hbg1.trans ?_
      have h1 : L * ‖a'‖ + H * ‖a'‖ ^ 2 ≤ L * (θ * u') + H * (θ * u') ^ 2 := by
        have h2 : ‖a'‖ ^ 2 ≤ (θ * u') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha' 2
        exact add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity))
          (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (H / L * θ * u')).trans (Real.exp_le_exp.2 hx')
      have hLθu : 0 ≤ L * θ * u' := by positivity
      have heq : (L : ℝ) * (θ * u') + H * (θ * u') ^ 2 = (L * θ * u') * (H / L * θ * u' + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u') * (H / L * θ * u' + 1)
          ≤ (L * θ * u') * Real.exp (2 * H * v₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u' * Real.exp (2 * H * v₀ / L * θ)) := by ring
    have hκa : κ * ‖a'‖ ≤ κ * (2 * v₀) * θ := by
      calc κ * ‖a'‖ ≤ κ * (θ * (2 * v₀)) := mul_le_mul_of_nonneg_left hna' hκ
        _ = κ * (2 * v₀) * θ := by ring
    have hv' (y : ι → ZMod (towerSize L N (m + k))) :
        ‖((v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a' y : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) - 1‖ ≤ Real.exp (s + κ * (2 * v₀) * θ) - 1 ∧
        ‖(↑(v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
            Real.exp (s + κ * (2 * v₀) * θ) - 1 := by
      obtain ⟨⟨h1, h2⟩, -⟩ := straighteningVertex_one_bounds L hn
        (N' := towerSize L N (m + k)) (a := a') (hrd ▸ hlt') y
      rw [← hκd] at h1 h2
      have he : Real.exp s * Real.exp (κ * ‖a'‖) ≤ Real.exp (s + κ * (2 * v₀) * θ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      refine ⟨(norm_mul_sub_one_le_mul_one_add (hv _).1 h1).trans ?_,
        (norm_mul_sub_one_le_mul_one_add h2 (hv _).2).trans ?_⟩
      · calc (1 + (Real.exp s - 1)) * (1 + (Real.exp (κ * ‖a'‖) - 1)) - 1
            = Real.exp s * Real.exp (κ * ‖a'‖) - 1 := by ring
          _ ≤ _ := by linarith
      · calc (1 + (Real.exp (κ * ‖a'‖) - 1)) * (1 + (Real.exp s - 1)) - 1
            = Real.exp s * Real.exp (κ * ‖a'‖) - 1 := by ring
          _ ≤ _ := by linarith
    have hdet' (y : ι → ZMod (towerSize L N (m + k))) :
        ((v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a' y : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul,
        (straighteningVertex_one_bounds L hn (N' := towerSize L N (m + k)) (a := a')
          (hrd ▸ hlt') y).2,
        mul_one]
      exact hdet _
    have hc'' : c' + 2 * H * v₀ / L * θ + 2 * H * v₀ / L * (L * θ) *
        ∑ j ∈ range k, (L : ℝ) ^ j = c' + 2 * H * v₀ / L * θ * ∑ j ∈ range (k + 1),
          (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hs' : s + κ * (2 * v₀) * θ + κ * (2 * v₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        s + κ * (2 * v₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hcG : c + G * θ + G * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + G * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hsθ' : s + κ * (2 * v₀) * θ ≤ 2 * κ * v₀ * (L * θ) := by
      have h1 : 2 * κ * v₀ * θ * 2 ≤ 2 * κ * v₀ * θ * L :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      have h2 : 2 * κ * v₀ * (L * θ) = 2 * κ * v₀ * θ * L := by ring
      have h3 : κ * (2 * v₀) * θ = 2 * κ * v₀ * θ := by ring
      linarith only [hsθ, h1, h2, h3]
    obtain ⟨hdef, hbd⟩ := straightenedIterate_gaugeTransform_le hn hL N m hrd hHd hKd hκd hv₀ hβ
      hu₀ hGd k (L * θ)
      (u' * Real.exp (2 * H * v₀ / L * θ)) (c' + 2 * H * v₀ / L * θ)
      (s + κ * (2 * v₀) * θ) (u * Real.exp (G * θ)) (c + G * θ)
      (straighteningStep L (towerSize L N (m + k)) 1 a')
      (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 a' y) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) hbg'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu' (Real.exp_pos _).le)
      (by rw [hc'']; exact hc') (by positivity) hsθ' hv' hdet' (by rw [hs']; exact hbud)
      (by positivity) hstep'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hcG]; exact hc)
    rw [hcG] at hbd
    refine ⟨fun c'' ↦ ⟨fun l _ ↦ hdef1 l, (congrArg (fun U ↦ straightenedIterateDefined L N m k U
      (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a) c'')
          hM).mpr (hdef c'')⟩, ?_⟩
    change ‖straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k))
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a' l : Matrix n n ℂ))))
      (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a)‖ ≤ _
    rw [congrArg (fun U ↦ straightenedIterate L N m k U
      (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a)) hM]
    refine hbd.trans (le_of_eq ?_)
    rw [pow_succ']
    ring

/-- A normalized complex step at an exponential background retains its sharp linear
constant. The radius condition is exactly the one needed by its scaled input. -/
theorem analyticOnNhd_smul_straighteningStep_of_expField {N : ℕ} [NeZero N]
    (B : Form ι n (ι → ZMod (L * N)))
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L)
    {t r : ℝ} (ht : 0 < t)
    (htr : t * r ≤ straighteningRadius (Fintype.card ι) L) :
    let f := fun a : Form ι n (ι → ZMod (L * N)) ↦
      ((L : ℝ) * t)⁻¹ • straighteningStep L N
        (expField fun l ↦ (B l : Matrix n n ℂ)) (t • a)
    AnalyticOnNhd ℂ f (Metric.ball 0 r) ∧
      ∀ a ∈ Metric.ball 0 r, ‖f a‖ ≤
        (1 + (straighteningKernelConstant (Fintype.card ι) L * ‖B‖ +
          straighteningRemainderConstant (Fintype.card ι) L * t * r) / L) * ‖a‖ := by
  intro f
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hH : 0 ≤ straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant
    positivity
  have hnorm {a : Form ι n (ι → ZMod (L * N))} (ha : a ∈ Metric.ball 0 r) :
      ‖t • a‖ < straighteningRadius (Fintype.card ι) L := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ha) ht).trans_le htr
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · apply AnalyticAt.fun_const_smul
    refine analyticAt_pi_iff.2 fun l ↦ ?_
    have hp : (B, t • a) ∈ Metric.ball 0 (straighteningRadius (Fintype.card ι) L) := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt hB (hnorm ha)
    have han : AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) ↦ t • q) a := by
      change AnalyticAt ℂ (fun q ↦ (t : ℂ) • q) a
      exact analyticAt_id.fun_const_smul
    have hpair : AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) ↦ (B, t • q)) a :=
      analyticAt_const.prod han
    exact ((analyticOnNhd_oneStepStraightening L).2.2 l _ hp).comp
      (f := fun q : Form ι n (ι → ZMod (L * N)) ↦ (B, t • q)) hpair
  · have hb := norm_straighteningStep_le_of_lt L hB (hnorm ha)
    have hna : ‖t • a‖ = t * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [hna] at hb
    change ‖((L : ℝ) * t)⁻¹ • _‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    calc ((L : ℝ) * t)⁻¹ *
          ((L + straighteningKernelConstant (Fintype.card ι) L * ‖B‖) * (t * ‖a‖) +
            straighteningRemainderConstant (Fintype.card ι) L * (t * ‖a‖) ^ 2) =
        (1 + (straighteningKernelConstant (Fintype.card ι) L * ‖B‖ +
          straighteningRemainderConstant (Fintype.card ι) L * t * ‖a‖) / L) * ‖a‖ := by
            field_simp [hL.ne', ht.ne']
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (div_le_div_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ha).le
            (mul_nonneg hH ht.le))) hL.le)) (norm_nonneg a)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- **The radius facts behind (ii)**: below `c_av` (`flatAveragingRadius`), with `D = 4 (8κ + 2)`,
`x · 16 D < r_st`, `x · 8 H_st ≤ L² log 2`, `x · 8 K_st D L ≤ log 2` and `x · 96 H_st L ≤ log 2`. -/
theorem flatAveragingRadius_facts {d : ℕ} [NeZero L] {x : ℝ} (hx : x < flatAveragingRadius d L) :
    x * (16 * flatBaseConstant d L) < straighteningRadius d L ∧
    x * (8 * straighteningRemainderConstant d L) ≤ (L : ℝ) ^ 2 * Real.log 2 ∧
    x * (8 * straighteningKernelConstant d L * flatBaseConstant d L * L) ≤ Real.log 2 ∧
    x * (96 * straighteningRemainderConstant d L * L) ≤ Real.log 2 := by
  have hr := straighteningRadius_pos d L
  have hH : 0 < straighteningRemainderConstant d L := by
    unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ straighteningKernelConstant d L := by
    unfold straighteningKernelConstant; positivity
  have hD := flatBaseConstant_pos d L
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hlog := Real.log_pos one_lt_two
  have h1 := hx.trans_le (min_le_left _ _)
  have h2 := h1.trans_le (min_le_left _ _)
  have h3 := h1.trans_le (min_le_right _ _)
  have h4 := hx.trans_le (min_le_right _ _)
  have hs1 : flatSharpRadius d L ≤ straighteningRadius d L / (16 * flatBaseConstant d L) :=
    min_le_right _ _
  have hs2 : flatSharpRadius d L ≤
      (L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant d L) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hsharp0 : 0 ≤ flatSharpRadius d L := by
    unfold flatSharpRadius flatBackgroundRadius
    exact le_min (le_min (by positivity) (div_nonneg (by positivity) (by linarith)))
      (div_nonneg hr.le (by linarith))
  have hx1 : x < straighteningRadius d L / (16 * flatBaseConstant d L) := by
    have : flatSharpRadius d L / 4 ≤ flatSharpRadius d L := by linarith
    linarith
  have hx2 : x ≤ (L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant d L) := by
    have : flatSharpRadius d L / 4 ≤ flatSharpRadius d L := by linarith
    linarith
  refine ⟨(lt_div_iff₀ (by linarith)).1 hx1, (le_div_iff₀ (by linarith)).1 hx2, ?_, ?_⟩
  · rcases hK.eq_or_lt with hK0 | hK0
    · rw [← hK0]; simp [hlog.le]
    · exact (le_div_iff₀ (by positivity)).1 h3.le
  · exact (le_div_iff₀ (by positivity)).1 h4.le

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- **The budgets of (ii)** (YM3 L19055–19060, eq:flat-averaging-radius, L19190–19196), as real
arithmetic: with `θ S ≤ 2/L` (`S = ∑_{j<k} L^j`, eq:flat-iteration-geometric-sum), the radius
facts give the background budgets and the perturbation budget of
`straightenedIterate_gaugeTransform_le`. -/
theorem flatAveraging_budgets {Lr r H K κ x' x θ S G : ℝ} (hL : 2 ≤ Lr) (hr : 0 < r)
    (hH : 0 < H) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hx' : 0 ≤ x') (hx : 0 ≤ x) (hθS : θ * S ≤ 2 / Lr)
    (h1 : x' * (16 * (4 * (8 * κ + 2))) < r) (h1x : x * (16 * (4 * (8 * κ + 2))) < r)
    (h3 : x' * (8 * H) ≤ Lr ^ 2 * Real.log 2)
    (h4 : x' * (8 * K * (4 * (8 * κ + 2)) * Lr) ≤ Real.log 2)
    (h5 : x * (96 * H * Lr) ≤ Real.log 2)
    (hG : G = 2 * H * x / Lr + K * ((16 * κ + 8) * x') / Lr) :
    2 * x' < r ∧ (16 * κ + 8) * x' < r ∧ 2 * x < r ∧
    0 + 2 * H * x' / Lr * θ * S ≤ Real.log 2 ∧
    2 * (0 + κ * (2 * x') * θ * S) ≤ r ∧ 0 + G * θ * S ≤ Real.log 2 := by
  have hL0 : 0 < Lr := by linarith
  have hlog := Real.log_pos one_lt_two
  have hLL : 4 ≤ Lr * Lr := by nlinarith
  have h2L : 2 / Lr ≤ 1 := by rw [div_le_one hL0]; exact hL
  have hθS1 : θ * S ≤ 1 := hθS.trans h2L
  have hD : 8 ≤ 16 * (4 * (8 * κ + 2)) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · have hA : 2 * H * x' / Lr * θ * S = 2 * H * x' / Lr * (θ * S) := by ring
    have hB : 2 * H * x' / Lr * (θ * S) ≤ 2 * H * x' / Lr * (2 / Lr) :=
      mul_le_mul_of_nonneg_left hθS (by positivity)
    have hC : 2 * H * x' / Lr * (2 / Lr) = 4 * (H * x') / (Lr * Lr) := by field_simp; ring
    have hE : 4 * (H * x') / (Lr * Lr) ≤ Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hA : κ * (2 * x') * θ * S = κ * (2 * x') * (θ * S) := by ring
    have hB : κ * (2 * x') * (θ * S) ≤ κ * (2 * x') :=
      mul_le_of_le_one_right (by positivity) hθS1
    nlinarith
  · have hG0 : 0 ≤ G := by rw [hG]; positivity
    have hA : G * θ * S = G * (θ * S) := by ring
    have hB : G * (θ * S) ≤ G * (2 / Lr) := mul_le_mul_of_nonneg_left hθS hG0
    have hC : G * (2 / Lr) = (4 * (H * x) + 2 * (K * ((16 * κ + 8) * x'))) / (Lr * Lr) := by
      rw [hG]; field_simp; ring
    have hk : K * ((16 * κ + 8) * x') ≤ x' * (8 * K * (4 * (8 * κ + 2)) * Lr) / 8 := by
      have h6 : 16 * κ + 8 ≤ 4 * (8 * κ + 2) * Lr := by nlinarith
      have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hK hx')
      nlinarith
    have hE : (4 * (H * x) + 2 * (K * ((16 * κ + 8) * x'))) / (Lr * Lr) ≤ Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h7 : H * x ≤ x * (96 * H * Lr) / 96 := by
        have h8 : H * x * 1 ≤ H * x * Lr :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hH.le hx)
        linarith
      nlinarith
    linarith

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- The two source radius budgets make the normalized composition exponent strictly
smaller than `log 2`. No sign condition on the two summands is needed. -/
theorem flatAveraging_composition_budget {l a b : ℝ} (hl : 2 ≤ l)
    (ha : 8 * l * a ≤ Real.log 2) (hb : 96 * l * b ≤ Real.log 2) :
    (a + 2 * b) / l < Real.log 2 := by
  have hl₀ : 0 < l := by linarith
  rw [div_lt_iff₀ hl₀]
  by_contra h
  have hh : Real.log 2 * l ≤ a + 2 * b := not_lt.1 h
  have hsum : 48 * l * (a + 2 * b) ≤ 7 * Real.log 2 := by linarith
  have hm := (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 48 * l by positivity)).trans hsum
  have hs : 4 ≤ l ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hs (Real.log_pos one_lt_two).le
  nlinarith [Real.log_pos one_lt_two]

/-- Flat exponential backgrounds have an explicit analytic composition radius and bound.
The exponent is the sum of the actual geometric one-step defects, at every base level. -/
theorem analyticOnNhd_smul_straightenedIterate_of_expField
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N]
    (m j k : ℕ) (hjk : j ≤ k) {A' : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hA' : ‖A'‖ < flatSharpRadius (Fintype.card ι) L) {r : ℝ} (hr : 0 < r)
    (htr : r ≤ straighteningRadius (Fintype.card ι) L) :
    let η := ((L : ℝ) ^ k)⁻¹
    let c := (straighteningKernelConstant (Fintype.card ι) L *
      flatBaseConstant (Fintype.card ι) L * ‖A'‖ +
      straighteningRemainderConstant (Fintype.card ι) L * r) / L
    let C := Real.exp (c * (L - 1 : ℝ)⁻¹)
    let f := fun a ↦ straightenedIterate L N m j
      (expField fun l ↦ ((η • A') l : Matrix n n ℂ)) (η • a)
    AnalyticOnNhd ℂ (fun a ↦ (η * L ^ j)⁻¹ • f a) (Metric.ball 0 (r / C)) ∧
      ∀ a ∈ Metric.ball 0 (r / C), ‖f a‖ ≤ η * L ^ j * C * ‖a‖ := by
  intro η c C f
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hθj : η * L ^ j ≤ 1 := by
    dsimp only [η]
    rw [inv_mul_le_iff₀ (pow_pos hL0 k), mul_one]
    exact pow_le_pow_right₀ hL1 hjk
  let θ := fun s : ℕ ↦ η * (L : ℝ) ^ (j - s)
  let ε := fun s : ℕ ↦ ((L : ℝ)⁻¹) ^ (s + 1)
  let D := flatBaseConstant (Fintype.card ι) L
  let H := straighteningRemainderConstant (Fintype.card ι) L
  let K := straighteningKernelConstant (Fintype.card ι) L
  let U := expField (fun l ↦ ((η • A') l : Matrix n n ℂ))
  have hD : 0 < D := flatBaseConstant_pos _ L
  have hH : 0 ≤ H := by dsimp only [H, straighteningRemainderConstant]; positivity
  have hK : 0 ≤ K := by dsimp only [K, straighteningKernelConstant]; positivity
  have hθ (s : ℕ) : 0 < θ s := by dsimp only [θ, η]; positivity
  have hε₀ (s : ℕ) : 0 ≤ ε s := by dsimp only [ε]; positivity
  have hgeom : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ hL0).2 (by exact_mod_cast hL)
  have hε : Summable ε :=
    (summable_geometric_of_lt_one (inv_nonneg.2 hL0.le) hgeom).comp_injective
      (fun a b h ↦ Nat.add_right_cancel h)
  have hsum : ∑' s, ε s = (L - 1 : ℝ)⁻¹ := by
    dsimp only [ε]
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.2 hL0.le) hgeom]
    field_simp
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hθpow (s : ℕ) (hs : s ≤ j) : θ s ≤ ((L : ℝ) ^ s)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (pow_pos hL0 s)).2
    calc θ s * L ^ s = η * L ^ j := by
          dsimp only [θ]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
      _ ≤ 1 := hθj
  have hθle (s : ℕ) (hs : s ≤ j) : θ s ≤ 1 :=
    (hθpow s hs).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hrec (s : ℕ) (hs : s < j) : θ s = L * θ (s + 1) := by
    dsimp only [θ]
    rw [show j - s = j - (s + 1) + 1 by omega, pow_succ]
    ring
  have HB (s : ℕ) (hs : s ≤ j) :
      ∃ B : Form ι n (ι → ZMod (towerSize L N (m + s))),
        complexLevelAverage L N (m + s) (j - s)
          (cast (by rw [show m + s + (j - s) = m + j by omega]) U) =
            expField (fun l ↦ (B l : Matrix n n ℂ)) ∧ ‖B‖ ≤ D * θ s * ‖A'‖ := by
    obtain ⟨_, B, _, hB, hBn⟩ := flatComplexAveraging_bases_finest L hn hL N
      (m + j) (m + s) k (by omega) (by omega) hA'
    have he : m + j - (m + s) = j - s := by omega
    have heq : (fun l ↦ finestComplexAverage L N (m + j) (m + s) U l) =
        complexLevelAverage L N (m + s) (j - s)
          (cast (by rw [show m + s + (j - s) = m + j by omega]) U) := by
      funext l
      unfold finestComplexAverage
      rw [dite_eq_left (by omega)]
      exact congrFun (complexLevelAverage_congr_height he
        ((cast_heq _ _).trans (cast_heq _ _).symm)) l
    refine ⟨B, heq.symm.trans hB, ?_⟩
    rw [he] at hBn
    exact hBn.trans_eq (by dsimp only [D, θ, η]; ring)
  have Hcomp := analyticOnNhd_smul_straightenedIterate (K := j) (r := r) (c := c) m U θ
    (fun s _ ↦ hθ s) hr hc hε₀ hε (by
      intro s hs U' g
      obtain ⟨B, hB, hBn⟩ := HB (s + 1) (by omega)
      change complexLevelAverage L N (m + s + 1) (j - (s + 1)) U' = _ at hB
      have hBr : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hθle (s + 1) (by omega)) hD.le) (norm_nonneg A')
        have hbd : ‖B‖ ≤ D * ‖A'‖ := by nlinarith only [hBn, hh]
        have hsmall := hA'.trans_le (min_le_right _ _)
        change ‖A'‖ < straighteningRadius (Fintype.card ι) L / (16 * D) at hsmall
        rw [lt_div_iff₀ (by positivity)] at hsmall
        nlinarith only [hsmall, hbd, mul_nonneg hD.le (norm_nonneg A')]
      have hscale : θ (s + 1) * r ≤ straighteningRadius (Fintype.card ι) L :=
        (mul_le_of_le_one_left hr.le (hθle _ (by omega))).trans htr
      have Hstep := analyticOnNhd_smul_straighteningStep_of_expField L B hBr
        (hθ (s + 1)) hscale
      dsimp only [g]
      rw [hB, hrec s hs]
      refine ⟨Hstep.1, fun b hb ↦ (Hstep.2 b hb).trans ?_⟩
      have hdefect : K * ‖B‖ + H * θ (s + 1) * r ≤
          (K * D * ‖A'‖ + H * r) * θ (s + 1) := by
        have hh := mul_le_mul_of_nonneg_left hBn hK
        dsimp only [K, H] at hh ⊢
        nlinarith only [hh]
      have hθe : θ (s + 1) ≤ ε s := by
        simpa only [ε, inv_pow] using hθpow (s + 1) (by omega)
      have hd₀ : (K * ‖B‖ + H * θ (s + 1) * r) / L ≤ c * θ (s + 1) :=
        (div_le_div_of_nonneg_right hdefect hL0.le).trans_eq
          (by dsimp only [c, K, H, D]; ring)
      have hd := hd₀.trans (mul_le_mul_of_nonneg_left hθe hc)
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) (norm_nonneg b))
  have H₀ := Hcomp 0 (by omega)
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, cast_eq,
    θ, hsum] using H₀

/-- The source flat radius gives the factor-two estimate through the common analytic
composition theorem, at every base level and depth. -/
theorem norm_straightenedIterate_le_of_flatAveragingRadius
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N]
    (m j k : ℕ) (hjk : j ≤ k) {A' A : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hA : ‖A‖ < flatAveragingRadius (Fintype.card ι) L) :
    ‖straightenedIterate L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
      (((L : ℝ) ^ k)⁻¹ • A)‖ ≤ 2 * L ^ j * ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  obtain ⟨_, _, f4, _⟩ := flatAveragingRadius_facts (L := L) hA'
  obtain ⟨g1, _, _, g5⟩ := flatAveragingRadius_facts (L := L) hA
  have hD₈ : 8 ≤ flatBaseConstant (Fintype.card ι) L := by
    unfold flatBaseConstant
    nlinarith only [hκ]
  have hu₀ : 2 * ‖A‖ < straighteningRadius (Fintype.card ι) L := by
    have hh := mul_le_mul_of_nonneg_left
      (show 2 ≤ 16 * flatBaseConstant (Fintype.card ι) L by linarith) (norm_nonneg A)
    exact (by nlinarith only [hh] : 2 * ‖A‖ ≤
      ‖A‖ * (16 * flatBaseConstant (Fintype.card ι) L)).trans_lt g1
  by_cases hA0 : A = 0
  · rw [hA0, smul_zero, straightenedIterate_zero, norm_zero]
    positivity
  have hnA : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hsharp : ‖A'‖ < flatSharpRadius (Fintype.card ι) L := by
    have hb : ‖A'‖ < flatSharpRadius (Fintype.card ι) L / 4 :=
      hA'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [hb, norm_nonneg A']
  let c := (straighteningKernelConstant (Fintype.card ι) L *
    flatBaseConstant (Fintype.card ι) L * ‖A'‖ +
    straighteningRemainderConstant (Fintype.card ι) L * (2 * ‖A‖)) / L
  have hc : 0 ≤ c := by
    dsimp only [c, straighteningKernelConstant, straighteningRemainderConstant]
    positivity
  have hcsmall : c < Real.log 2 := by
    convert flatAveraging_composition_budget
      (a := straighteningKernelConstant (Fintype.card ι) L *
        flatBaseConstant (Fintype.card ι) L * ‖A'‖)
      (b := straighteningRemainderConstant (Fintype.card ι) L * ‖A‖)
      hL2 (by nlinarith only [f4]) (by nlinarith only [g5]) using 1
    dsimp only [c]
    ring
  have hsumle : (L - 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hC : Real.exp (c * (L - 1 : ℝ)⁻¹) < 2 := by
    exact (Real.exp_lt_exp.2
      ((mul_le_of_le_one_right hc hsumle).trans_lt hcsmall)).trans_eq (Real.exp_log two_pos)
  have hball : A ∈ Metric.ball 0 (2 * ‖A‖ / Real.exp (c * (L - 1 : ℝ)⁻¹)) := by
    rw [mem_ball_zero_iff, lt_div_iff₀ (Real.exp_pos _)]
    nlinarith only [mul_lt_mul_of_pos_left hC hnA]
  have hbd := (analyticOnNhd_smul_straightenedIterate_of_expField L hn hL N m j k hjk
    hsharp (by positivity : 0 < 2 * ‖A‖) hu₀.le).2 A hball
  refine hbd.trans ?_
  have hh := mul_le_mul_of_nonneg_left hC.le (show 0 ≤
    ((L : ℝ) ^ k)⁻¹ * L ^ j * ‖A‖ by positivity)
  nlinarith only [hh]

/-- **prop:flat-complex-averaging (ii)** (YM3 L18813–18816, proof L19181–19196; `#n ≤ 3`,
`L ≥ 2`): for bare fields `A', A` on the level-`(m + j)` torus with `‖A'‖_∞, ‖A‖_∞ < c_av`
(`flatAveragingRadius`, eq:flat-averaging-radius) and `η = L^{-k}`, `j ≤ k`, the straightened
iterates eq:flat-straightened-recursion at the actual bases `W_n = 𝓜^n (e^{iηA'})`, from
`a_0 = η A`, are taken on their domain at every step and `‖a_j‖_∞ ≤ 2 L^j η ‖A‖_∞`. -/
theorem flatComplexAveraging_iterates (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N]
    (m j k : ℕ) (hjk : j ≤ k) {A' A : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hA : ‖A‖ < flatAveragingRadius (Fintype.card ι) L) :
    (∀ c, straightenedIterateDefined L N m j
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) (((L : ℝ) ^ k)⁻¹ • A) c) ∧
    ‖straightenedIterate L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
      (((L : ℝ) ^ k)⁻¹ • A)‖ ≤ 2 * L ^ j * ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hθj : ((L : ℝ) ^ k)⁻¹ * L ^ j ≤ 1 := by
    rw [inv_mul_le_iff₀ hLk, mul_one]
    exact pow_le_pow_right₀ hL1 hjk
  have hθS : ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i ≤ 2 / L := by
    calc ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i
        ≤ ((L : ℝ) ^ k)⁻¹ * (2 / L * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL j) (by positivity)
      _ = 2 / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) := by ring
      _ ≤ 2 / L := mul_le_of_le_one_right (by positivity) hθj
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant; positivity
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  obtain ⟨f1, f3, f4, -⟩ := flatAveragingRadius_facts (L := L) hA'
  obtain ⟨g1, -, -, g5⟩ := flatAveragingRadius_facts (L := L) hA
  unfold flatBaseConstant at f1 f4 g1
  obtain ⟨hv₀, hβ, hu₀, hc', hbud, hcG⟩ := flatAveraging_budgets (Lr := (L : ℝ))
    (by exact_mod_cast hL) hr0 hH hK hκ (norm_nonneg A') (norm_nonneg A) hθS f1 g1 f3 f4 g5 rfl
  have hsm (X : Form ι n (ι → ZMod (towerSize L N (m + j)))) :
      ‖((L : ℝ) ^ k)⁻¹ • X‖ ≤ ((L : ℝ) ^ k)⁻¹ * ‖X‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hdef, -⟩ := straightenedIterate_gaugeTransform_le L hn hL N m rfl rfl rfl rfl hv₀ hβ
    hu₀ rfl j ((L : ℝ) ^ k)⁻¹ ‖A'‖ 0 0 ‖A‖ 0 (((L : ℝ) ^ k)⁻¹ • A') (((L : ℝ) ^ k)⁻¹ • A) 1
    (by positivity) hθj (norm_nonneg _) (hsm A') (by rw [Real.exp_zero, mul_one]) hc' le_rfl
    (by positivity) (fun y ↦ by simp) (fun y ↦ by simp) hbud (norm_nonneg _) (hsm A)
    (by rw [Real.exp_zero, mul_one]) hcG
  rw [gaugeTransform_one] at hdef
  exact ⟨hdef, norm_straightenedIterate_le_of_flatAveragingRadius L hn hL N m j k hjk hA' hA⟩

end LatticeGauge.LargeField
