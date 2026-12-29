/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningIterateCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningTransport
public import GibbsMeasure.Mathlib.Analysis.Calculus.LineDeriv.Constant
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningGaugeDerivative
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotBounds

/-!
# The straightened iterate on one link: holomorphy, read set and gauge directions

The `k`-fold straightened average on a link `c` reads only the determining links `𝖣_k(c)`
(`straightenedIterate_congr_field`; T. Bałaban, CMP 98 (1985), 17, p. 24 after (43), p. 31 after
(91)). Here for its derivative in the form.

* `analyticAt_straightenedIterate_apply`, `analyticAt_straightenedIterate_apply_zero`: the iterate
  on `c` is holomorphic wherever it is defined on `c`, with no condition at the other links;
* `fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks`,
  `straightenedLinearization_apply_eq_zero_of_determiningLinks`: the derivative on `c` and the
  product of the one-step linearizations on `c` vanish on the forms vanishing on `𝖣_k(c)`, at
  every field (`fderiv_straightenedIterate_apply_congr`: the congruence form); on the full domain
  the two agree (`fderiv_straightenedIterate_apply_eq_straightenedLinearization`);
* `castLink_mem_determiningLinks_iff`: `𝖣_{K-i}(c)` read on the links of level `K`;
* `fderiv_straighteningStep_apply_eq_sub`, `fderiv_straighteningStep_apply_gaugeDirection`: the
  one-step bridge and the one-step form of T. Bałaban, CMP 99 (1985), 389, (3.115), on the domain
  at `c` alone; `fderiv_straightenedIterate_apply_succ`: the chain rule on `c`;
* `fderiv_straightenedIterate_apply_gaugeDirection`: (3.115) at every depth on the domain of the
  plain iterate at `c` alone (`straightenedLinearization_gaugeDirection` asks it at every link);
  `fderiv_straightenedIterate_apply_gaugeDirection_eq_zero`: its kernel form.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straightened iterate on `c` is holomorphic where it is defined on `c`**: along
holomorphic families of fields and forms, at a point where `straightenedIterateDefined` holds on
`c` (the local form of `analyticAt_coe_straightenedIterate`, which asks it at every link). -/
theorem analyticAt_straightenedIterate_apply [Nonempty n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (m : ℕ) : ∀ (k : ℕ)
    (U : E → LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (towerSize L N (m + k)))) {p : E}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    (∀ l, AnalyticAt ℂ (fun q ↦ (U q l : Matrix n n ℂ)) p) →
    (∀ l, AnalyticAt ℂ (fun q ↦ a q l) p) →
    straightenedIterateDefined L N m k (U p) (a p) c →
    AnalyticAt ℂ (fun q ↦ straightenedIterate L N m k (U q) (a q) c) p
  | 0, _, _, _, c, _, ha, _ => ha c
  | k + 1, U, a, p, c, hU, ha, hdef => by
    classical
    have hac : ∀ l, AnalyticAt ℂ (fun q ↦ (a q l : Matrix n n ℂ)) p := fun l ↦
      ((tracelessSubmodule n).subtypeL.analyticAt _).comp (ha l)
    obtain ⟨V, hV₁, hV₂⟩ : ∃ V : E → LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
        (Matrix n n ℂ)ˣ,
        (∀ q, ∀ l ∈ determiningLinks L N m k c,
          V q l = complexBlockAverage L (towerSize L N (m + k)) (U q) l) ∧
        ∀ q, ∀ l ∉ determiningLinks L N m k c,
          V q l = complexBlockAverage L (towerSize L N (m + k)) (U p) l :=
      ⟨fun q l ↦ if l ∈ determiningLinks L N m k c then
          complexBlockAverage L (towerSize L N (m + k)) (U q) l
        else complexBlockAverage L (towerSize L N (m + k)) (U p) l,
        fun _ _ hl ↦ ite_eq_left hl, fun _ _ hl ↦ ite_eq_right hl⟩
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b : E → Form ι n (ι → ZMod (towerSize L N (m + k))),
        (∀ q, ∀ l ∈ determiningLinks L N m k c,
          b q l = straighteningStep L (towerSize L N (m + k)) (U q) (a q) l) ∧
        ∀ q, ∀ l ∉ determiningLinks L N m k c,
          b q l = straighteningStep L (towerSize L N (m + k)) (U p) (a p) l :=
      ⟨fun q l ↦ if l ∈ determiningLinks L N m k c then
          straighteningStep L (towerSize L N (m + k)) (U q) (a q) l
        else straighteningStep L (towerSize L N (m + k)) (U p) (a p) l,
        fun _ _ hl ↦ ite_eq_left hl, fun _ _ hl ↦ ite_eq_right hl⟩
    have hV : ∀ l, AnalyticAt ℂ (fun q ↦ (V q l : Matrix n n ℂ)) p := fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · exact (analyticAt_coe_complexBlockAverage (N := towerSize L N (m + k)) U hU
          (hdef.1 l hl).1).congr
            (Filter.Eventually.of_forall fun q ↦ congrArg Units.val (hV₁ q l hl).symm)
      · exact analyticAt_const.congr
          (Filter.Eventually.of_forall fun q ↦ congrArg Units.val (hV₂ q l hl).symm)
    have hb : ∀ l, AnalyticAt ℂ (fun q ↦ b q l) p := fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · exact (analyticAt_straighteningStep L (N := towerSize L N (m + k)) U a hU hac
          (hdef.1 l hl)).congr (Filter.Eventually.of_forall fun q ↦ (hb₁ q l hl).symm)
      · exact analyticAt_const.congr (Filter.Eventually.of_forall fun q ↦ (hb₂ q l hl).symm)
    have hVp : V p = complexBlockAverage L (towerSize L N (m + k)) (U p) := funext fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · exact hV₁ p l hl
      · exact hV₂ p l hl
    have hbp : b p = straighteningStep L (towerSize L N (m + k)) (U p) (a p) := funext fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · exact hb₁ p l hl
      · exact hb₂ p l hl
    have ih := analyticAt_straightenedIterate_apply m k V b hV hb
      (by rw [hVp, hbp]; exact hdef.2)
    refine ih.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change straightenedIterate L N m k (V q) (b q) c =
      straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k)) (U q))
        (straighteningStep L (towerSize L N (m + k)) (U q) (a q)) c
    exact (straightenedIterate_congr_field m k (fun l hl ↦ hV₁ q l hl)
      fun l hl ↦ hb₁ q l hl).1

/-- **The row derivative is a holomorphic derivative on the domain at `c`**: on the domain
`complexLevelAverageDefined` of the plain iterate on `c`, `a ↦ 𝒬_k(U; a)(c)` is holomorphic at
`0`. -/
theorem analyticAt_straightenedIterate_apply_zero [Nonempty n] (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hdef : complexLevelAverageDefined (Matrix n n ℂ) L N m k U c) :
    AnalyticAt ℂ (fun a ↦ straightenedIterate L N m k U a c) 0 :=
  analyticAt_straightenedIterate_apply m k (fun _ ↦ U) id (fun _ ↦ analyticAt_const)
    (fun l ↦ (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦ tracelessSubmodule n)
        l).analyticAt 0)
    ((straightenedIterateDefined_zero_iff m k U c).2 hdef)

/-- **The derivative of an evaluated straightened iterate reads only `𝖣_k(c)`**: at every field
and base form, the derivative of `a ↦ 𝒬_k(U; a)(c)` vanishes on the forms vanishing on `𝖣_k(c)`. -/
theorem fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (a₀ v : Form ι n (ι → ZMod (towerSize L N (m + k))))
    (hv : ∀ l ∈ determiningLinks L N m k c, v l = 0) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) a₀ v = 0 :=
  fderiv_apply_eq_zero_of_forall_add_smul_eq fun t ↦
    straightenedIterate_congr m k U (a := a₀ + t • v) (a' := a₀) (c := c) fun l hl ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hv l hl, smul_zero, add_zero]
/-- **The derivative on `c` depends only on the form on `𝖣_k(c)`**: directions agreeing on the
determining links of `c` have the same derivative of `a ↦ 𝒬_k(U; a)(c)`, at every field. -/
theorem fderiv_straightenedIterate_apply_congr (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (a₀ : Form ι n (ι → ZMod (towerSize L N (m + k))))
    {v w : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (h : ∀ l ∈ determiningLinks L N m k c, v l = w l) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) a₀ v =
      fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) a₀ w := by
  rw [← sub_eq_zero, ← map_sub]
  exact fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks m k U c a₀ (v - w)
    fun l hl ↦ by rw [Pi.sub_apply, h l hl, sub_self]

/-- **The product of the one-step linearizations reads only `𝖣_k(c)`** (the locality of CMP 98,
p. 31 after (91), for the linear maps): at every field, `(𝐐(W_{k-1}) ⋯ 𝐐(W_0) v)(c) = 0` for every
form `v` vanishing on `𝖣_k(c)`. -/
theorem straightenedLinearization_apply_eq_zero_of_determiningLinks (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (v : Form ι n (ι → ZMod (towerSize L N (m + k)))),
    (∀ l ∈ determiningLinks L N m k c, v l = 0) →
    straightenedLinearization L N m k U v c = 0
  | 0, _, c, _, hv => hv c (mem_determiningLinks.2
      ⟨Or.inl (towerIndex_self (k := m) c.site), Or.inr (towerIndex_self (k := m) _)⟩)
  | k + 1, U, c, v, hv => by
    have hstep : ∀ l' ∈ determiningLinks L N m k c,
        fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 v l' = 0 := by
      intro l' hl'
      by_cases hd : DifferentiableAt ℂ (straighteningStep L (towerSize L N (m + k)) U) 0
      · have h := fderiv_apply_eq_zero_of_forall_add_smul_eq (𝕜 := ℂ)
          (f := fun a ↦ straighteningStep L (towerSize L N (m + k)) U a l') (x := 0) (v := v)
          fun t ↦ (straighteningStep_congr_field L (N := towerSize L N (m + k)) (W := U) (W' := U)
            (a := (0 + t • v : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))))
            (a' := (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))))
            (c := l') (fun _ _ ↦ rfl) fun l hl ↦ by
            change (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) l + t • v l =
              (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) l
            simp only [hv l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl),
              smul_zero, add_zero]).1
        rw [_root_.fderiv_apply hd l'] at h
        exact h
      · rw [fderiv_zero_of_not_differentiableAt hd]
        rfl
    change straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
      (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 v) c = 0
    exact straightenedLinearization_apply_eq_zero_of_determiningLinks m k _ c _ hstep

/-- **On the full domain the row derivative is the evaluated product**: where the iterates of `0`
are defined at every link, the derivative at `0` of `a ↦ 𝒬_k(U; a)(c)` is `v ↦ (𝐐(W_{k-1}) ⋯ 𝐐(W_0)
v)(c)`. -/
theorem fderiv_straightenedIterate_apply_eq_straightenedLinearization [Nonempty n] (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (hdef : ∀ c, straightenedIterateDefined L N m k U 0 c)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (v : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) 0 v =
      straightenedLinearization L N m k U v c := by
  have hc : HasFDerivAt (fun a ↦ straightenedIterate L N m k U a c)
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n) c).comp
          (straightenedLinearization L N m k U)) 0 :=
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
        c).hasFDerivAt.comp 0 (hasFDerivAt_straightenedIterate m k U hdef)
  rw [hc.fderiv]
  rfl

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **`𝖣_{K-i}(c)` read on the links of level `K`**: the cast of a link of level `K` to the height
`i + (K - i)` lies in `𝖣_{K-i}(c)` iff both its end points lie in the blocks of the end points of
`c`. -/
theorem castLink_mem_determiningLinks_iff {K i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    castLink (towerSize L N K) (towerSize L N (i + (K - i))) l ∈
        determiningLinks L N i (K - i) c ↔
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) := by
  generalize hX : K - i = X
  obtain rfl : K = i + X := by omega
  rw [castLink_self]
  exact mem_determiningLinks

section GaugeDirection

open NormedSpace Filter Topology

/-- **The one-step bridge (L3) on one link**: on the domain of the complex branch at `c` alone,
the derivative of `a ↦ 𝒬¹(W, a)(c)` is the root derivative minus the endpoint covariant difference
of the contour potential (`fderiv_straighteningStep_eq_sub` asks the domain at every link). -/
theorem fderiv_straighteningStep_apply_eq_sub
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (hW : W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (a : Form ι n (ι → ZMod (L * N))) :
    let Λ := fun y ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q a
    fderiv ℂ (fun a ↦ straighteningStep L N W a c) 0 a = oneStepDerivative L N W a c -
      toTraceless n (Λ c.site - (complexBlockAverage L N W c : Matrix n n ℂ) *
        Λ (c.site + Pi.single c.dir 1) *
          (↑(complexBlockAverage L N W c)⁻¹ : Matrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  let Λ := fun y ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q a
  let V := fun t : ℂ ↦ expField (fun l ↦ ((t • a) l : Matrix n n ℂ)) * W
  let C := complexBlockAverage L N W c
  have hline : HasDerivAt (fun t : ℂ ↦ t • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  have hv0 (y : ι → ZMod N) : straighteningVertex L N W ((0 : ℂ) • a) y = 1 := by
    rw [zero_smul]
    exact straighteningVertex_zero_of_isUnit L W y fun q _ ↦
      isUnit_complexContourMean_of_units _ _ _ _
  have hcen (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
        ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
          (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40 := by
    rcases hy with rfl | rfl
    · exact fun q hq ↦ (hW q hq).1
    · rw [torusBlockCenter_add_single]
      exact fun q hq ↦ (hW q hq).2.1
  have hv (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) : HasDerivAt
      (fun t : ℂ ↦ (straighteningVertex L N W (t • a) y : Matrix n n ℂ))
      (Complex.I • Λ y) 0 := by
    have hd := hasFDerivAt_coe_straighteningVertex W y (hcen y hy)
    simpa only [Λ, smul_apply, _root_.sum_apply,
      Function.comp_def] using
      hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hvi : HasDerivAt
      (fun t : ℂ ↦ (↑(straighteningVertex L N W (t • a) c.site)⁻¹ : Matrix n n ℂ))
      (-(Complex.I • Λ c.site)) 0 := by
    simpa only [Ring.inverse_unit] using
      hasDerivAt_ringInverse_of_eq_one (hv c.site (Or.inl rfl))
        (by rw [hv0, Units.val_one])
  have hV0 : V 0 = W := by simp only [V, zero_smul, expField_zero_form_mul]
  have hM : DifferentiableAt ℂ (fun t : ℂ ↦ (complexBlockAverage L N (V t) c :
      Matrix n n ℂ)) 0 := by
    refine (analyticAt_coe_complexBlockAverage V (fun l ↦ ?_) ?_).differentiableAt
    · exact (analyticAt_coe_expField_of
        (fun t : ℂ ↦ fun l ↦ ((t • a) l : Matrix n n ℂ))
        (fun l ↦ (analyticAt_id.smul analyticAt_const)) l).mul analyticAt_const
    · rw [hV0]
      exact hW
  let M' := deriv (fun t : ℂ ↦ (complexBlockAverage L N (V t) c : Matrix n n ℂ)) 0
  have hMz : (complexBlockAverage L N (V 0) c : Matrix n n ℂ) = C := by rw [hV0]
  have hP := (((hvi.fun_mul hM.hasDerivAt).fun_mul
    (hv (c.site + Pi.single c.dir 1) (Or.inr rfl))).mul_const (↑C⁻¹ : Matrix n n ℂ))
  simp only [hv0, inv_one, Units.val_one, hMz, one_mul, mul_one] at hP
  have hP0 : (↑(straighteningVertex L N W ((0 : ℂ) • a) c.site)⁻¹ : Matrix n n ℂ) *
      (complexBlockAverage L N (V 0) c : Matrix n n ℂ) *
      (straighteningVertex L N W ((0 : ℂ) • a) (c.site + Pi.single c.dir 1) : Matrix n n ℂ) *
      (↑C⁻¹ : Matrix n n ℂ) = 1 := by
    simp only [hv0, inv_one, Units.val_one, hMz, one_mul, mul_one]
    exact Units.mul_inv C
  have hS := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0
    ((hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hP hP0.symm).const_smul (-Complex.I))
  have hR := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0
    ((hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0
      (hM.hasDerivAt.mul_const (↑C⁻¹ : Matrix n n ℂ))
      (by rw [hMz]; exact (Units.mul_inv C).symm)).const_smul (-Complex.I))
  have hroot : oneStepDerivative L N W a c =
      toTraceless n ((-Complex.I) • (M' * (↑C⁻¹ : Matrix n n ℂ))) := by
    have hr : HasDerivAt (fun t : ℂ ↦ oneStepConstraint L N W (t • a) c)
        (toTraceless n ((-Complex.I) • (M' * (↑C⁻¹ : Matrix n n ℂ)))) 0 := by
      exact (hR.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
    have ha := (analyticAt_oneStepConstraint_apply W (B := 0) (c := c)
      (by simpa only [Pi.zero_apply, Submodule.coe_zero, smul_zero, expUnit_zero, one_mul]
        using hW)
      (by simp [oneStepRatio, expUnit_zero])).differentiableAt
    exact (ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique hr
  have hd : DifferentiableAt ℂ (fun a ↦ straighteningStep L N W a c) 0 :=
    (analyticAt_straighteningStep L
      (fun _ : Form ι n (ι → ZMod (L * N)) ↦ W) id (fun _ ↦ analyticAt_const)
      (fun l ↦ analyticAt_coe_apply l 0) ((straighteningStepDefined_zero_iff W c).2
        hW)).differentiableAt
  have hs : HasDerivAt (fun t : ℂ ↦ straighteningStep L N W (t • a) c)
      (toTraceless n ((-Complex.I) •
        ((-(Complex.I • Λ c.site) * C + M' +
          (C : Matrix n n ℂ) * (Complex.I • Λ (c.site + Pi.single c.dir 1))) *
            (↑C⁻¹ : Matrix n n ℂ)))) 0 := by
    simpa only [straighteningStep, Function.comp_def, Pi.smul_apply, ContinuousLinearMap.id_apply,
      Units.val_mul, V, C, M'] using hS
  have hs' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  dsimp only
  rw [show fderiv ℂ (fun a ↦ straighteningStep L N W a c) 0 a = _ from hs'.unique hs, hroot]
  change toTraceless n _ = toTraceless n _ - toTraceless n (Λ c.site -
    (C : Matrix n n ℂ) * Λ (c.site + Pi.single c.dir 1) * (↑C⁻¹ : Matrix n n ℂ))
  rw [← map_sub]
  congr 1
  simp only [smul_add, smul_neg, smul_smul, smul_mul_assoc, mul_smul_comm,
    neg_mul, Complex.I_mul_I, neg_neg, neg_smul, one_smul, add_mul]
  rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  abel

/-- **The one-step form of CMP 99b (3.115) on one link**: on the domain of the complex branch at
`c` alone, `a ↦ 𝒬¹(W, a)(c)` sends the gauge direction of `λ` to the endpoint difference of the
averaged-contour scalar mean (`fderiv_straighteningStep_gaugeDirection` asks the domain at every
link). -/
theorem fderiv_straighteningStep_apply_gaugeDirection
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (hW : W ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (lam : (ι → ZMod (L * N)) → tracelessSubmodule n) :
    fderiv ℂ (fun a ↦ straighteningStep L N W a c) 0
        (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) =
      scalarMeanStep L N W lam c.site -
        tracelessConj n (complexBlockAverage L N W c : Matrix n n ℂ)
          (scalarMeanStep L N W lam (c.site + Pi.single c.dir 1)) := by
  have hΛ (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q ∈ (blockOffsets L : Finset (ι → ℤ)), contourDerivative L N W y q
          (fun b ↦ lam b.site - tracelessConj n (W b : Matrix n n ℂ)
            (lam (b.site + Pi.single b.dir 1))) =
        (lam (torusBlockCenter L N y) : Matrix n n ℂ) -
          (scalarMeanStep L N W lam y : Matrix n n ℂ) := by
    refine average_contourDerivative_gaugeDirection W lam y ?_
    rcases hy with rfl | rfl
    · exact fun q hq ↦ (hW q hq).1
    · rw [torusBlockCenter_add_single]
      exact fun q hq ↦ (hW q hq).2.1
  apply Subtype.ext
  rw [fderiv_straighteningStep_apply_eq_sub W hW, oneStepDerivative_gaugeDirection W lam c hW]
  dsimp only
  rw [hΛ c.site (Or.inl rfl), hΛ (c.site + Pi.single c.dir 1) (Or.inr rfl)]
  simp only [map_sub, toTraceless_coe, toTraceless_units_conj, ← torusBlockCenter_add_single]
  abel_nf

/-- **The chain rule of the straightened iterate on one link**: where the iterate of `0` is defined
on `c`, the derivative of `a ↦ 𝒬_{k+1}(U; a)(c)` is the derivative of the last `k` steps on `c` at
the one-step derivatives on the links (`fderiv_straightenedIterate_succ` asks definedness at every
link). -/
theorem fderiv_straightenedIterate_apply_succ [Nonempty n] (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hdef : straightenedIterateDefined L N m (k + 1) U 0 c)
    (v : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m (k + 1) U a c) 0 v =
      fderiv ℂ (fun b ↦ straightenedIterate L N m k
          (complexBlockAverage L (towerSize L N (m + k)) U) b c) 0
        (fun l ↦ fderiv ℂ (fun a ↦ straighteningStep L (towerSize L N (m + k)) U a l) 0 v) := by
  classical
  obtain ⟨S, hS₁, hS₂⟩ : ∃ S : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) →
      Form ι n (ι → ZMod (towerSize L N (m + k))),
      (∀ a, ∀ l ∈ determiningLinks L N m k c,
        S a l = straighteningStep L (towerSize L N (m + k)) U a l) ∧
      ∀ a, ∀ l ∉ determiningLinks L N m k c, S a l = 0 :=
    ⟨fun a l ↦ if l ∈ determiningLinks L N m k c then
        straighteningStep L (towerSize L N (m + k)) U a l else 0,
      fun _ _ hl ↦ ite_eq_left hl, fun _ _ hl ↦ ite_eq_right hl⟩
  have hSl : ∀ l, DifferentiableAt ℂ (fun a ↦ S a l) 0 := fun l ↦ by
    by_cases hl : l ∈ determiningLinks L N m k c
    · exact ((analyticAt_straighteningStep L (N := towerSize L N (m + k))
        (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
        (fun _ ↦ analyticAt_const) (fun l' ↦ analyticAt_coe_apply l' 0) (hdef.1 l hl)).congr
          (Filter.Eventually.of_forall fun a ↦ (hS₁ a l hl).symm)).differentiableAt
    · exact (differentiableAt_const (0 : tracelessSubmodule n)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a ↦ hS₂ a l hl)
  have hSd : DifferentiableAt ℂ S 0 := differentiableAt_pi.2 hSl
  have h0 : straighteningStep L (towerSize L N (m + k)) U
      (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) = 0 :=
    funext fun l ↦ straighteningStep_zero L U l
  have hS0 : S 0 = 0 := funext fun l ↦ by
    by_cases hl : l ∈ determiningLinks L N m k c
    · rw [hS₁ 0 l hl, h0]
    · exact hS₂ 0 l hl
  have hg : DifferentiableAt ℂ (fun b ↦ straightenedIterate L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U) b c) (S 0) := by
    refine (analyticAt_straightenedIterate_apply m k
      (fun _ : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        complexBlockAverage L (towerSize L N (m + k)) U) id (fun _ ↦ analyticAt_const)
      (fun l ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N (m + k))) ι ↦ tracelessSubmodule n) l).analyticAt _)
      ?_).differentiableAt
    change straightenedIterateDefined L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U) (S 0) c
    rw [hS0, ← h0]
    exact hdef.2
  have hf : (fun a ↦ straightenedIterate L N m (k + 1) U a c) =
      (fun b ↦ straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k)) U) b c) ∘ S := funext fun a ↦
    straightenedIterate_congr m k _ fun l hl ↦ (hS₁ a l hl).symm
  rw [hf, fderiv_comp 0 hg hSd, ContinuousLinearMap.comp_apply, hS0]
  refine fderiv_straightenedIterate_apply_congr m k _ c 0 fun l hl ↦ ?_
  have e : fderiv ℂ (fun a ↦ S a l) 0 v = fderiv ℂ S 0 v l :=
    congrArg (fun T ↦ T v) (_root_.fderiv_apply hSd l)
  rw [← e, show (fun a ↦ S a l) = fun a ↦ straighteningStep L (towerSize L N (m + k)) U a l from
    funext fun a ↦ hS₁ a l hl]
  rfl

/-- **CMP 99b (3.115) on one link**: on the domain of the plain iterate on `c` alone, the
derivative of `a ↦ 𝒬_k(U; a)(c)` sends the gauge direction of `λ` to the endpoint difference of the
ordered averaged-contour scalar product (`straightenedLinearization_gaugeDirection` asks the domain
at every link). -/
theorem fderiv_straightenedIterate_apply_gaugeDirection [Nonempty n] (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    complexLevelAverageDefined (Matrix n n ℂ) L N m k U c →
    ∀ lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n,
      fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) 0
          (fun b ↦ lam b.site - tracelessConj n (U b : Matrix n n ℂ)
            (lam (b.site + Pi.single b.dir 1))) =
        orderedScalarProduct L N m k U lam c.site -
          tracelessConj n (complexLevelAverage L N m k U c : Matrix n n ℂ)
            (orderedScalarProduct L N m k U lam (c.site + Pi.single c.dir 1))
  | 0, U, c, _, lam => by
    have h : fderiv ℂ (fun a : Form ι n (ι → ZMod (towerSize L N (m + 0))) ↦ a c) 0 =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
          (ι → ZMod (towerSize L N (m + 0))) ι ↦ tracelessSubmodule n) c :=
      (hasFDerivAt_apply c 0).fderiv
    change fderiv ℂ (fun a : Form ι n (ι → ZMod (towerSize L N (m + 0))) ↦ a c) 0 _ = _
    rw [h]
    rfl
  | k + 1, U, c, hU, lam => by
    have hU' := (complexLevelAverageDefined_succ m k U c).1 hU
    refine (fderiv_straightenedIterate_apply_succ m k U
      ((straightenedIterateDefined_zero_iff m (k + 1) U c).2 hU) _).trans
        ((fderiv_straightenedIterate_apply_congr m k _ c 0 fun l hl ↦
          fderiv_straighteningStep_apply_gaugeDirection U (hU'.1 l hl) lam).trans ?_)
    exact fderiv_straightenedIterate_apply_gaugeDirection m k _ hU'.2 _

/-- **The kernel form of (3.115) on one link**: on the domain of the plain iterate on `c`, if the
ordered scalar product of `λ` vanishes at the two end points of `c`, the derivative on `c` kills the
gauge direction of `λ`. -/
theorem fderiv_straightenedIterate_apply_gaugeDirection_eq_zero [Nonempty n] (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hU : complexLevelAverageDefined (Matrix n n ℂ) L N m k U c)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n)
    (h₁ : orderedScalarProduct L N m k U lam c.site = 0)
    (h₂ : orderedScalarProduct L N m k U lam (c.site + Pi.single c.dir 1) = 0) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k U a c) 0
        (fun b ↦ lam b.site - tracelessConj n (U b : Matrix n n ℂ)
          (lam (b.site + Pi.single b.dir 1))) = 0 := by
  rw [fderiv_straightenedIterate_apply_gaugeDirection m k U hU lam, h₁, h₂, map_zero, sub_zero]

end GaugeDirection

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.analyticAt_straightenedIterate_apply' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.analyticAt_straightenedIterate_apply

/-- info:
'LatticeGauge.LargeField.analyticAt_straightenedIterate_apply_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.analyticAt_straightenedIterate_apply_zero

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_congr' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_congr

/-- info:
'LatticeGauge.LargeField.straightenedLinearization_apply_eq_zero_of_determiningLinks' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straightenedLinearization_apply_eq_zero_of_determiningLinks

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_eq_straightenedLinearization' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.fderiv_straightenedIterate_apply_eq_straightenedLinearization

/-- info:
'LatticeGauge.LargeField.castLink_mem_determiningLinks_iff' depends on axioms: [propext,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.castLink_mem_determiningLinks_iff

/-- info:
'LatticeGauge.LargeField.fderiv_straighteningStep_apply_eq_sub' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straighteningStep_apply_eq_sub

/-- info:
'LatticeGauge.LargeField.fderiv_straighteningStep_apply_gaugeDirection' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straighteningStep_apply_gaugeDirection

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_succ' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_succ

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeDirection' depends
on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeDirection

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeDirection_eq_zero' depends
on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_gaugeDirection_eq_zero
