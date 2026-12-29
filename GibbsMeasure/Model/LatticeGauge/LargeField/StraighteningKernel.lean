/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit

/-!
# The kernels of the one-step straightening

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening (L18913–18970), at the radius
`r_st = straighteningRadius d L` of `LargeField/StraighteningRadius`, with
`𝐐(W) = d_a 𝒬¹(W, 0)` (L18756, `fderiv ℂ (straighteningStep L N W) 0`), `𝐒 = 𝐐(1)` (L18913) and
`C¹(W, a) = 𝒬¹(W, a) - 𝐐(W) a` (L18757). Kernels are the operator-valued kernels of the existing
`Matrix.measuredKernelOfCLM` at unit weights (the entry norm the operator norm on `𝔤ᶜ`,
L18758–18760), row and column norms the existing `Matrix.weightedRowNorm 1` and
`Matrix.weightedColNorm 1`.

* `straighteningStep_congr`: `𝒬¹(W, a)(c)` reads `a` only on the links read by the block average
  on `c` (`blockAverageReadLinks`, both end points in `𝖣_c`, the source's `P_c^+`);
* `fderiv_straighteningStep_apply_single_eq_zero`: the kernels of `d_a 𝒬¹(W, a)` vanish unless
  `e ∈ P_c^+` (L18960–18961);
* `norm_fderiv_straighteningStep_sub_apply_single_le`:
  `|𝐐(e^{ib})(c, e) - 𝐒(c, e)| ≤ 2 r_st⁻² ‖b‖_∞` for `‖b‖_∞ < r_st` (L19012–19022 give
  `4 r_st⁻²` on `‖b‖_∞ < r_st/16`);
* `weightedRowNorm_straighteningKernel_sub_le`, `weightedColNorm_straighteningKernel_sub_le`:
  eq:straightening-one-step-bounds, first line, `‖𝐐(e^{ib}) - 𝐒‖_{row, col} ≤ K_st ‖b‖_∞`
  (L18922–18926, with `#P_c^+ ≤ 2d L^d` and at most `2d` coarse links per fine link, L19005–19010);
* `norm_straighteningRemainder_le`: `|C¹(e^{ib}, a)(c)| ≤ H_st ‖a‖²_∞` for `‖a‖_∞ < r_st`;
* `norm_fderiv_straighteningRemainder_le`, `norm_fderiv_straighteningRemainder_comp_single_le`:
  `|∂_{a(e)} C¹(e^{ib}, a)(c)| ≤ H_st ‖a‖_∞`, through the full derivative, for `‖a‖_∞ < 3 r_st/4`
  (the source asks `‖b‖_∞ < r_st/16`, `‖a‖_∞ ≤ r_st/2`, L18921–18929).

The formula `(𝐒 a)(c) = L^{-3} ∑_{x ∈ B(c₋)} a([x, x'])` with `‖𝐒‖_row ≤ L`, `‖𝐒‖_col ≤ L^{-2}`
(L18913–18917) is proved in `LargeField/StraighteningDerivative`. NOT proved here (owed, lgt
Divergences YM3-STEP-PROGRAMME [FLAT-AVERAGING]): eq:straightening-derivative-column and the local
(`P_c^+`) form of the suprema.
-/

@[expose] public section

open NormedSpace Finset Metric

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator NNReal

/-- **An entry of the unit-weight kernel of a complex-linear map of fields** is bounded by its
response to one input: `‖T (δ_z v)(x)‖ ≤ C ‖v‖` for all `v` gives `‖K(T)(x, z)‖ ≤ C`. -/
theorem norm_measuredKernelOfCLM_one_restrictScalars_le {I J V : Type*} [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : (J → V) →L[ℂ] (I → V))
    {x : I} {z : J} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖T (Pi.single z v) x‖ ≤ C * ‖v‖) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (T.restrictScalars ℝ) x z‖ ≤ C := by
  simpa using Matrix.norm_measuredKernelOfCLM_apply_le (fun _ ↦ (1 : ℝ))
    (T := T.restrictScalars ℝ) (x := x) (z := z) hC h

/-- **An entry of the unit-weight kernel vanishes** when the response to every input at that
entry vanishes. -/
theorem measuredKernelOfCLM_one_restrictScalars_eq_zero {I J V : Type*} [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (T : (J → V) →L[ℂ] (I → V))
    {x : I} {z : J} (h : ∀ v, T (Pi.single z v) x = 0) :
    Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (T.restrictScalars ℝ) x z = 0 := by
  ext1 v
  rw [Matrix.measuredKernelOfCLM_apply]
  simpa using h v

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

/-! ### Locality and support -/

section Support

omit [Nonempty n] in
/-- **`𝒬¹(W, a)(c)` reads `a` only on `P_c^+`** (YM3 L18727–18732, L18960–18961): forms agreeing
on the links read by the block average on `c` (`blockAverageReadLinks`, both end points in `𝖣_c`)
give the same one-step straightened average on `c`. -/
theorem straighteningStep_congr (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {a a' : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, a l = a' l) :
    straighteningStep L N W a c = straighteningStep L N W a' c := by
  have hU : ∀ l ∈ blockAverageReadLinks L N c,
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l =
        (expField (fun l ↦ (a' l : Matrix n n ℂ)) * W) l := fun l hl ↦ by
    simp only [Pi.mul_apply, expField, h l hl]
  have hv (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      straighteningVertex L N W a y = straighteningVertex L N W a' y := by
    have hs : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a y m =
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a' y m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hc := complexContourMean_congr (e := (Pi.single · 1))
        (U := expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        (U' := expField (fun l ↦ (a' l : Matrix n n ℂ)) * W) (y := torusBlockCenter L N y)
        (m := m) fun Γ hΓ l hl ↦ hU l (by
          rcases hy with rfl | rfl
          · exact mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl
          · rw [torusBlockCenter_add_single] at hl
            exact mem_blockAverageReadLinks_of_mem_contourFamily_add hm hΓ hl)
      simp only [straighteningAngle, hc]
    simp only [straighteningVertex, hs]
  unfold straighteningStep
  rw [hv _ (Or.inl rfl), hv _ (Or.inr rfl), complexBlockAverage_congr_of_readLinks hU]

omit [Nonempty n] in
/-- **The kernels of `d_a 𝒬¹(W, a)` are supported on `P_c^+`** (YM3 L18960–18961: "All these
kernels vanish unless `e ∈ P_c^+`"): for a fine link `e` not read by the block average on `c`,
`d_a 𝒬¹(W, a)(δ_e v)(c) = 0`. -/
theorem fderiv_straighteningStep_apply_single_eq_zero
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    {c : LatticeLink (ι → ZMod N) ι} {e : LatticeLink (ι → ZMod (L * N)) ι}
    (he : e ∉ blockAverageReadLinks L N c) (v : tracelessSubmodule n) :
    fderiv ℂ (straighteningStep L N W) a (Pi.single e v) c = 0 := by
  by_cases hf : DifferentiableAt ℂ (straighteningStep L N W) a
  · have hc : HasFDerivAt (fun x ↦ straighteningStep L N W x c)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
          tracelessSubmodule n) c).comp (fderiv ℂ (straighteningStep L N W) a)) a :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
          tracelessSubmodule n) c).hasFDerivAt.comp a hf.hasFDerivAt
    set w : Form ι n (ι → ZMod (L * N)) := Pi.single e v with hw
    have hline : HasDerivAt (fun t : ℂ ↦ a + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add a
    have h := hc.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hconst : ((fun x ↦ straighteningStep L N W x c) ∘ fun t : ℂ ↦ a + t • w) =
        fun _ ↦ straighteningStep L N W a c := by
      funext t
      refine straighteningStep_congr L W fun l hl ↦ ?_
      have hle : l ≠ e := fun hle ↦ he (hle ▸ hl)
      simp [hw, hle]
    rw [hconst] at h
    exact h.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

end Support

/-! ### Counting -/

section Count

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- A coarse site is an end point of at most `2d` coarse links. -/
theorem card_filter_eq_site_or_eq_site_add_le (z : ι → ZMod N) :
    #{c : LatticeLink (ι → ZMod N) ι | z = c.site ∨ z = c.site + Pi.single c.dir 1} ≤
      2 * Fintype.card ι := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
      z = c.site ∨ z = c.site + Pi.single c.dir 1)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ (c.dir, decide (c.site = z)))
    (t := (univ : Finset (ι × Bool))) (fun _ _ ↦ mem_univ _) ?_
  · simpa [Fintype.card_prod, Fintype.card_bool, mul_comm] using h
  · rintro ⟨s, μ⟩ hc ⟨s', μ'⟩ hc' hcc'
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc hc'
    simp only [Prod.mk.injEq, decide_eq_decide] at hcc'
    obtain ⟨rfl, hs⟩ := hcc'
    by_cases h1 : s = z
    · rw [h1, hs.1 h1]
    · have h1' : s' ≠ z := fun h ↦ h1 (hs.2 h)
      have e1 : z = s + Pi.single μ 1 := hc.resolve_left (Ne.symm h1)
      have e2 : z = s' + Pi.single μ 1 := hc'.resolve_left (Ne.symm h1')
      rw [add_right_cancel (e1.symm.trans e2)]

omit [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- A block of the torus `(ℤ/LN)^ι` has `L^d` sites. -/
theorem card_filter_torusBlockIndex_eq_pow [DecidableEq ι] (z : ι → ZMod N) :
    #{x : ι → ZMod (L * N) | torusBlockIndex L N x = z} = L ^ Fintype.card ι := by
  rw [card_filter, sum_eq_sum_sum_torusBlockSite]
  simp only [torusBlockIndex_torusBlockSite, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

omit [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- The fine links starting in two blocks number at most `2d L^d`. -/
theorem card_filter_torusBlockIndex_site_le [DecidableEq ι] (y y' : ι → ZMod N) :
    #{l : LatticeLink (ι → ZMod (L * N)) ι |
      torusBlockIndex L N l.site = y ∨ torusBlockIndex L N l.site = y'} ≤
      2 * L ^ Fintype.card ι * Fintype.card ι := by
  classical
  have hsub : (univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
      torusBlockIndex L N l.site = y ∨ torusBlockIndex L N l.site = y') ⊆
      ((univ.filter fun x ↦ torusBlockIndex L N x = y ∨ torusBlockIndex L N x = y') ×ˢ
        (univ : Finset ι)).map LatticeLink.equivProd.symm.toEmbedding := by
    intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    simp only [mem_map, mem_product, mem_filter, mem_univ, true_and, and_true,
      Equiv.coe_toEmbedding, Prod.exists]
    exact ⟨l.site, l.dir, hl, rfl⟩
  refine (card_le_card hsub).trans ?_
  rw [card_map, card_product, card_univ]
  refine Nat.mul_le_mul_right _ ?_
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  rw [card_filter_torusBlockIndex_eq_pow L y, card_filter_torusBlockIndex_eq_pow L y']
  omega

end Count

/-! ### The kernel bound `K_st` -/

section Kernel

/-- **The entries of `𝐐(e^{ib}) - 𝐒` are `O(‖b‖_∞)`** (YM3 L19012–19022): for `‖b‖_∞ < r_st`,
`|𝐐(e^{ib})(c, e) - 𝐒(c, e)| ≤ 2 r_st⁻² ‖b‖_∞`, `𝐐(W) = d_a 𝒬¹(W, 0)`, `𝐒 = 𝐐(1)`. The map
`b ↦ 𝐐(e^{ib})(c, e)` is holomorphic on `‖b‖_∞ < r_st` (the partial derivative of the jointly
holomorphic `𝒬¹`) and bounded by `r_st⁻¹` (Schwarz in `a`); Schwarz in `b` gives the bound. -/
theorem norm_fderiv_straighteningStep_sub_apply_single_le {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι)
    (e : LatticeLink (ι → ZMod (L * N)) ι) (v : tracelessSubmodule n) :
    ‖((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (n := n) L N 1) 0 :
          Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) (Pi.single e v) c)‖ ≤
      2 * (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ * ‖v‖ := by
  set r := straighteningRadius (Fintype.card ι) L with hr
  have hr0 : 0 < r := straighteningRadius_pos _ L
  set Ψ : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N)) → Form ι n (ι → ZMod N) :=
    fun p ↦ straighteningStep L N (expField fun l ↦ (p.1 l : Matrix n n ℂ)) p.2 with hΨdef
  have hΨ : AnalyticOnNhd ℂ Ψ (ball 0 r) := fun p hp ↦
    analyticAt_pi_iff.2 fun c' ↦ (analyticOnNhd_oneStepStraightening L).2.2 c' p hp
  have hΨ' : AnalyticOnNhd ℂ (fderiv ℂ Ψ) (ball 0 r) := hΨ.fderiv
  have hmem {b' : Form ι n (ι → ZMod (L * N))} (hb' : ‖b'‖ < r) :
      (b', (0 : Form ι n (ι → ZMod (L * N)))) ∈
        ball (0 : Form ι n (ι → ZMod (L * N)) × Form ι n (ι → ZMod (L * N))) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact hb'
  have hpart {b' : Form ι n (ι → ZMod (L * N))} (hb' : ‖b'‖ < r) :
      HasFDerivAt (straighteningStep L N (expField fun l ↦ (b' l : Matrix n n ℂ)))
        ((fderiv ℂ Ψ (b', 0)).comp (ContinuousLinearMap.inr ℂ (Form ι n (ι → ZMod (L * N)))
          (Form ι n (ι → ZMod (L * N))))) 0 :=
    (hΨ _ (hmem hb')).differentiableAt.hasFDerivAt.comp (0 : Form ι n (ι → ZMod (L * N)))
      (hasFDerivAt_prodMk_right b' 0)
  set g : Form ι n (ι → ZMod (L * N)) → (tracelessSubmodule n →L[ℂ] tracelessSubmodule n) :=
    fun b' ↦ ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
        (fderiv ℂ Ψ (b', 0))).comp
      ((ContinuousLinearMap.inr ℂ (Form ι n (ι → ZMod (L * N)))
        (Form ι n (ι → ZMod (L * N)))).comp (ContinuousLinearMap.single ℂ
          (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) e)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 r) := by
    intro b' hb'
    have h1 : DifferentiableAt ℂ (fun b'' : Form ι n (ι → ZMod (L * N)) ↦ fderiv ℂ Ψ (b'', 0))
        b' := DifferentiableAt.comp (g := fderiv ℂ Ψ)
          (f := fun b'' : Form ι n (ι → ZMod (L * N)) ↦ (b'', (0 : Form ι n (ι → ZMod (L * N)))))
          b' (hΨ' _ (hmem (mem_ball_zero_iff.1 hb'))).differentiableAt
          (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (((differentiableAt_const _).clm_comp h1).clm_comp
      (differentiableAt_const _)).differentiableWithinAt
  have hgb {b' : Form ι n (ι → ZMod (L * N))} (hb' : ‖b'‖ < r) : ‖g b'‖ ≤ r⁻¹ := by
    have hc' := (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).hasFDerivAt.comp
        (0 : Form ι n (ι → ZMod (L * N))) (hpart hb')
    have hlip := hc'.le_of_lip' (inv_nonneg.2 hr0.le) (by
      filter_upwards [ball_mem_nhds (0 : Form ι n (ι → ZMod (L * N))) hr0] with a ha
      have h0 := (oneStepStraightening_zero L hb').2.2
      have hbd := ((oneStepStraightening_bounds L hb' (mem_ball_zero_iff.1 ha)).2.2.2 c).trans
        (min_le_right _ _)
      simp only [Function.comp_apply, h0, ContinuousLinearMap.proj_apply, Pi.zero_apply,
        sub_zero]
      exact hbd)
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hr0.le) fun w ↦ ?_
    have h := ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
        ((fderiv ℂ Ψ (b', 0)).comp (ContinuousLinearMap.inr ℂ (Form ι n (ι → ZMod (L * N)))
          (Form ι n (ι → ZMod (L * N)))))).le_opNorm (Pi.single e w)
    rw [Pi.norm_single] at h
    exact h.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg w))
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := g) (c := 0) (R₂ := 2 * r⁻¹)
    hgd (fun b' hb' ↦ by
      rw [mem_closedBall]
      have h1 := hgb (mem_ball_zero_iff.1 hb')
      have h2 := hgb (b' := 0) (by rw [norm_zero]; exact hr0)
      exact (dist_le_norm_add_norm (g b') (g 0)).trans (by linarith)) (mem_ball_zero_iff.2 hb)
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at hsch
  have hb0 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N) 1
  have hD0 := (hpart (b' := 0) (by rw [norm_zero]; exact hr0)).fderiv
  rw [hb0] at hD0
  rw [(hpart hb).fderiv, hD0]
  calc ‖(g b - g 0) v‖ ≤ ‖g b - g 0‖ * ‖v‖ := (g b - g 0).le_opNorm v
    _ ≤ 2 * r⁻¹ / r * ‖b‖ * ‖v‖ := mul_le_mul_of_nonneg_right hsch (norm_nonneg v)
    _ = 2 * r⁻¹ ^ 2 * ‖b‖ * ‖v‖ := by rw [div_eq_mul_inv]; ring

/-- The kernel entries of `𝐐(e^{ib}) - 𝐒` vanish off `P_c^+` and are at most `2 r_st⁻² ‖b‖_∞`. -/
theorem straighteningKernel_sub_apply {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι)
    (e : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ) c e‖ ≤
      2 * (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ ∧
    (e ∉ blockAverageReadLinks L N c → Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ) c e = 0) := by
  refine ⟨norm_measuredKernelOfCLM_one_restrictScalars_le _ (by
      have := straighteningRadius_pos (Fintype.card ι) L
      positivity) fun w ↦ norm_fderiv_straighteningStep_sub_apply_single_le L hb c e w,
    fun he ↦ measuredKernelOfCLM_one_restrictScalars_eq_zero _ fun w ↦ ?_⟩
  simp only [_root_.sub_apply, Pi.sub_apply,
    fderiv_straighteningStep_apply_single_eq_zero L _ _ he, sub_zero]

/-- **eq:straightening-one-step-bounds, first line, rows** (YM3 L18922–18926): for
`‖b‖_∞ < r_st`, `‖𝐐(e^{ib}) - 𝐒‖_row ≤ K_st ‖b‖_∞` (the source asks `‖b‖_∞ < r_st/16`); each
row has at most `2d L^d` nonzero entries (`#P_c^+`, L19005–19006), each at most `2 r_st⁻² ‖b‖_∞`. -/
theorem weightedRowNorm_straighteningKernel_sub_le {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) :
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ)) : ℝ) ≤
      straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
  set K := Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
      fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ) with hK
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hB : 0 ≤ 2 * (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ := by positivity
  have h0 : 0 ≤ straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
    unfold straighteningKernelConstant
    positivity
  have hrow (c : LatticeLink (ι → ZMod N) ι) : ∑ e, ‖K c e‖ ≤
      straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
    rw [← Finset.sum_filter_of_ne (p := fun e : LatticeLink (ι → ZMod (L * N)) ι ↦
      torusBlockIndex L N e.site = c.site ∨
        torusBlockIndex L N e.site = c.site + Pi.single c.dir 1) ?_]
    · refine (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦
        (straighteningKernel_sub_apply L hb c e).1).trans ?_
      rw [nsmul_eq_mul]
      have hcard : (#{e : LatticeLink (ι → ZMod (L * N)) ι | torusBlockIndex L N e.site = c.site ∨
          torusBlockIndex L N e.site = c.site + Pi.single c.dir 1} : ℝ) ≤
          2 * (L : ℝ) ^ Fintype.card ι * Fintype.card ι := by
        exact_mod_cast card_filter_torusBlockIndex_site_le L c.site _
      refine (mul_le_mul_of_nonneg_right hcard hB).trans ?_
      unfold straighteningKernelConstant
      have : 0 ≤ (L : ℝ) ^ Fintype.card ι * Fintype.card ι *
          (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ := by positivity
      nlinarith
    · intro e _ hne
      by_contra hP
      refine hne ?_
      have hz := (straighteningKernel_sub_apply L hb c e).2 fun hl ↦
        hP (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      rw [← hK] at hz
      rw [hz, norm_zero]
  have hfin : ∀ c, ∑ e, (1 : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod (L * N)) ι → ℝ≥0)
      c e * ‖K c e‖₊ ≤ ⟨_, h0⟩ := fun c ↦ by
    refine NNReal.coe_le_coe.1 ((le_of_eq ?_).trans (hrow c))
    push_cast
    simp
  exact NNReal.coe_le_coe.2 (Matrix.weightedRowNorm_le_iff.2 hfin)

/-- **eq:straightening-one-step-bounds, first line, columns** (YM3 L18922–18926): for
`‖b‖_∞ < r_st`, `‖𝐐(e^{ib}) - 𝐒‖_col ≤ K_st ‖b‖_∞`; a fine link lies in at most `2d` sets `P_c^+`
(L19007–19010; here: its initial site is an end-point block of at most `2d` coarse links). -/
theorem weightedColNorm_straighteningKernel_sub_le {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
        fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ)) : ℝ) ≤
      straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
  set K := Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 -
      fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ) with hK
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hB : 0 ≤ 2 * (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ := by positivity
  have h0 : 0 ≤ straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
    unfold straighteningKernelConstant
    positivity
  have hcol (e : LatticeLink (ι → ZMod (L * N)) ι) : ∑ c, ‖K c e‖ ≤
      straighteningKernelConstant (Fintype.card ι) L * ‖b‖ := by
    rw [← Finset.sum_filter_of_ne (p := fun c : LatticeLink (ι → ZMod N) ι ↦
      torusBlockIndex L N e.site = c.site ∨
        torusBlockIndex L N e.site = c.site + Pi.single c.dir 1) ?_]
    · refine (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦
        (straighteningKernel_sub_apply L hb c e).1).trans ?_
      rw [nsmul_eq_mul]
      have hcard : (#{c : LatticeLink (ι → ZMod N) ι | torusBlockIndex L N e.site = c.site ∨
          torusBlockIndex L N e.site = c.site + Pi.single c.dir 1} : ℝ) ≤
          2 * (Fintype.card ι : ℝ) := by
        exact_mod_cast card_filter_eq_site_or_eq_site_add_le (torusBlockIndex L N e.site)
      refine (mul_le_mul_of_nonneg_right hcard hB).trans ?_
      unfold straighteningKernelConstant
      have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      have : 0 ≤ (Fintype.card ι : ℝ) * (straighteningRadius (Fintype.card ι) L)⁻¹ ^ 2 * ‖b‖ := by
        positivity
      nlinarith
    · intro c _ hne
      by_contra hP
      refine hne ?_
      have hz := (straighteningKernel_sub_apply L hb c e).2 fun hl ↦
        hP (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      rw [← hK] at hz
      rw [hz, norm_zero]
  have hfin : ∀ e, ∑ c, (1 : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod (L * N)) ι → ℝ≥0)
      c e * ‖K c e‖₊ ≤ ⟨_, h0⟩ := fun e ↦ by
    refine NNReal.coe_le_coe.1 ((le_of_eq ?_).trans (hcol e))
    push_cast
    simp
  exact NNReal.coe_le_coe.2 (Matrix.weightedColNorm_le_iff.2 hfin)

end Kernel

/-! ### The remainder bounds `H_st` -/

section Remainder

/-- On `‖b‖_∞ < r_st`, the one-step straightened average of `W = e^{ib}` is holomorphic in `a` on
the ball `‖a‖_∞ < r_st`, its value at every coarse link bounded by `‖toTraceless‖ / 200`, and the
whole-field derivative at `0` read at `c` is the derivative of the value at `c`. -/
theorem straighteningStep_ball_facts {b : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    (∀ a ∈ ball (0 : Form ι n (ι → ZMod (L * N))) (straighteningRadius (Fintype.card ι) L),
      AnalyticAt ℂ (fun a' ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a' c)
        a ∧
      ‖straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c‖ ≤
        ‖toTraceless n‖ / 200) ∧
    ∀ a' : Form ι n (ι → ZMod (L * N)),
      fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c =
        fderiv ℂ (fun a ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c) 0
          a' := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hq := exp_pow_le_of_le_averageLogRadius hrr hrr
  have hfacts (c' : LatticeLink (ι → ZMod N) ι) :=
    fun a (ha : a ∈ ball (0 : Form ι n (ι → ZMod (L * N)))
      (straighteningRadius (Fintype.card ι) L)) ↦
    analyticAt_and_norm_straighteningStep_le_of_mem_ball L hWb hq c' ha
  refine ⟨hfacts c, fun a' ↦ ?_⟩
  have hd : AnalyticAt ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 :=
    analyticAt_pi_iff.2 fun c' ↦ (hfacts c' 0 (mem_ball_self hr0)).1
  have hc : HasFDerivAt (fun a ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c)
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
          (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0)) 0 :=
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).hasFDerivAt.comp
        (0 : Form ι n (ι → ZMod (L * N))) hd.differentiableAt.hasFDerivAt
  rw [hc.fderiv]
  rfl

/-- **eq:straightening-one-step-bounds, second line** (YM3 L18927): for `‖b‖_∞, ‖a‖_∞ < r_st`,
`|C¹(e^{ib}, a)(c)| ≤ H_st ‖a‖²_∞`, `C¹(W, a) = 𝒬¹(W, a) - 𝐐(W) a` (the source asks
`‖b‖_∞ < r_st/16`, `‖a‖_∞ ≤ r_st/2`). -/
theorem norm_straighteningRemainder_le {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι) :
    ‖straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a c‖ ≤
      straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hq := exp_pow_le_of_le_averageLogRadius hrr hrr
  rw [(straighteningStep_ball_facts L hb c).2 a]
  refine (norm_straighteningStep_sub_fderiv_le L hWb hq c ha).trans ?_
  have hT := norm_toTraceless_le (n := n)
  unfold straighteningRemainderConstant
  rw [inv_pow, ← div_eq_mul_inv]
  have h2 : 0 < straighteningRadius (Fintype.card ι) L ^ 2 := by positivity
  have hT' : ‖toTraceless n‖ / 100 ≤ 11 := by linarith
  have := div_le_div_of_nonneg_right hT' h2.le
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **eq:straightening-one-step-bounds, third line, through the full derivative** (YM3 L18928):
for `‖b‖_∞ < r_st` and `‖a‖_∞ < 3 r_st/4`, `‖d_a C¹(e^{ib}, a)(c)‖ ≤ H_st ‖a‖_∞`. The derivative of
`𝒬¹(W, ·)(c)` is at most `4M/r_st` on `‖a‖_∞ < 3 r_st/4` (`M = ‖toTraceless‖ / 200`, the Cauchy
estimate `norm_fderiv_le_of_forall_mem_ball`), so `a ↦ d_a C¹(W, a)(c)` is bounded by `8M/r_st`
there and vanishes at `0`; Schwarz on `B(0, 3 r_st/4)` gives
`32M/(3 r_st²) ‖a‖_∞ ≤ H_st ‖a‖_∞`. -/
theorem norm_fderiv_straighteningRemainder_le {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < 3 * straighteningRadius (Fintype.card ι) L / 4) (c : LatticeLink (ι → ZMod N) ι) :
    ‖fderiv ℂ (fun a' ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c) a‖ ≤
      straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
  set r := straighteningRadius (Fintype.card ι) L with hr
  have hr0 : 0 < r := straighteningRadius_pos (Fintype.card ι) L
  obtain ⟨hfacts, hcomp⟩ := straighteningStep_ball_facts L hb c
  set f : Form ι n (ι → ZMod (L * N)) → tracelessSubmodule n :=
    fun a' ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a' c with hf
  set M := ‖toTraceless n‖ / 200 with hM
  have hT := norm_toTraceless_le (n := n)
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 / 100 := by linarith
  have hfan : AnalyticOnNhd ℂ f (ball 0 r) := fun a' ha' ↦ (hfacts a' ha').1
  have hfan' : AnalyticOnNhd ℂ (fderiv ℂ f) (ball 0 r) := hfan.fderiv
  -- the Cauchy bound of `f'` on `‖a‖ < 3r/4`
  have hder {a' : Form ι n (ι → ZMod (L * N))} (ha' : ‖a'‖ < 3 * r / 4) :
      ‖fderiv ℂ f a'‖ ≤ 4 * M / r := by
    have h := _root_.norm_fderiv_le_of_forall_mem_ball (f := f) (z₀ := 0) (R := r) (M := M)
      (fun y hy ↦ (hfan y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hfacts y hy).2) (w := a') (mem_ball_zero_iff.2 (by linarith))
    rw [dist_zero_right] at h
    refine h.trans ?_
    rw [show 4 * M / r = M / (r / 4) by field_simp]
    exact div_le_div_of_nonneg_left hM0 (by positivity) (by linarith)
  -- the remainder's derivative is `f'(a) - f'(0)`
  have hrem : HasFDerivAt (fun a' ↦ straighteningStep L N
      (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c)
      (fderiv ℂ f a - fderiv ℂ f 0) a := by
    have h := ((hfan a (mem_ball_zero_iff.2 (by linarith))).differentiableAt.hasFDerivAt).sub
      (fderiv ℂ f 0).hasFDerivAt
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [hcomp a']
    rfl
  rw [hrem.fderiv]
  -- Schwarz for `f'` on `B(0, 3r/4)`
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fderiv ℂ f) (c := 0)
    (R₁ := 3 * r / 4) (R₂ := 8 * M / r)
    (fun y hy ↦ (hfan' y (by
      rw [mem_ball_zero_iff] at hy ⊢
      linarith)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [mem_closedBall]
      have h1 := hder (mem_ball_zero_iff.1 hy)
      have h2 := hder (a' := 0) (by rw [norm_zero]; positivity)
      exact (dist_le_norm_add_norm (fderiv ℂ f y) (fderiv ℂ f 0)).trans (by
        rw [show 8 * M / r = 4 * M / r + 4 * M / r by ring]
        exact add_le_add h1 h2)) (mem_ball_zero_iff.2 ha)
  rw [dist_zero_right] at hsch
  calc ‖fderiv ℂ f a - fderiv ℂ f 0‖ = dist (fderiv ℂ f a) (fderiv ℂ f 0) :=
        (dist_eq_norm (fderiv ℂ f a) (fderiv ℂ f 0)).symm
    _ ≤ 8 * M / r / (3 * r / 4) * ‖a‖ := hsch
    _ ≤ straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
      unfold straighteningRemainderConstant
      rw [← hr, show 8 * M / r / (3 * r / 4) = 32 * M / 3 * r⁻¹ ^ 2 by field_simp; ring]
      have : 0 ≤ r⁻¹ ^ 2 := by positivity
      nlinarith

/-- **eq:straightening-one-step-bounds, third line** (YM3 L18928): for `‖b‖_∞ < r_st`,
`‖a‖_∞ < 3 r_st/4` and every fine link `e`, `|∂_{a(e)} C¹(e^{ib}, a)(c)| ≤ H_st ‖a‖_∞` (the source
asks `‖b‖_∞ < r_st/16`, `‖a‖_∞ ≤ r_st/2`). -/
theorem norm_fderiv_straighteningRemainder_comp_single_le {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < 3 * straighteningRadius (Fintype.card ι) L / 4) (c : LatticeLink (ι → ZMod N) ι)
    (e : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖(fderiv ℂ (fun a' ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c) a).comp
        (ContinuousLinearMap.single ℂ
          (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) e)‖ ≤
      straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
  have h := norm_fderiv_straighteningRemainder_le L hb ha c
  have h0 : 0 ≤ straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
    unfold straighteningRemainderConstant
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v ↦ ?_
  have h1 := (fderiv ℂ (fun a' ↦ straighteningStep L N
    (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
      fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c)
        a).le_opNorm (Pi.single e v)
  rw [Pi.norm_single] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))

end Remainder

end LatticeGauge.LargeField
