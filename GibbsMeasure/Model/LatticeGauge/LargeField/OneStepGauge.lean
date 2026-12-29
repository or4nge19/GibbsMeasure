/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ColourConjugation
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The one-step operators of a step at a gauge-transformed block field

`YM3/YM3_main.tex` @5d883a6, Proposition II-147-20 (L43800–43803, L43871–43873: "each operation
preserves … gauge invariance") at the one-step operators of the fluctuation form (§I-73,
L31340–31405). For a unitary gauge `h` of the fine sites, `V^h(l) = h(l₋) V(l) h(l₊)⁻¹`, the fine
forms transform by `Ψ_h B(l) = Ad(h(l₋)) B(l)` (`colourConj`) and the coarse forms by
`Ad(h(c₋))`, `c₋` the centre of the block of `c` (YM3 I-3-55). On the germ of the chart domain
(`e^{iB} V ∈ 𝒪′_c` for `B` near `0` at every coarse link; witness: `V = e^{iã}`, `sup |ã| < r_*`,
`oneStepChart_domain`):

* `oneStepDerivative_gaugeTransform`: `ℓ_{V^h}(Ψ_h B) = Ad ℓ_V(B)` (L38835), at one coarse link
  on the germ at that link (`oneStepDerivative_gaugeTransform_apply`);
* `pivotCoefficient_gaugeTransform`, `pivotInverse_gaugeTransform`: `m_c(V^h) = Ad(h(c₋)) m_c(V)
  Ad(h(b₀(c)₋))⁻¹` (on the germ at `c`) and `H_{V^h}(c) = Ad(h(b₀(c)₋)) H_V(c) Ad(h(c₋))⁻¹`
  (L38837–38838);
* `pivotRightInverse_gaugeTransform`, `pivotElimination_gaugeTransform`: `𝗁_V` and `𝖢_V` are
  covariant (L31350–31357);
* `oneStepSecondDerivative_gaugeTransform`, `pivotSecondCorrection_gaugeTransform`: `C_V^{(2)}`
  and `𝖣_V^{(2)}` are covariant (L31347–31348, L31372–31374);
* `contourGaugeForm_gaugeTransform`: the gauge Hessian `G_V^{(2)}` is invariant (L31359–31371);
* `fluctuationFormOn_gaugeTransform`: the fluctuation form `T_Y` is invariant when its fluctuation
  part is conjugated (L31394–31400).
-/

@[expose] public section

open Finset Filter Topology NormedSpace

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Equiv

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

variable (n) in
/-- **The colour conjugation as a continuous linear equivalence** of the field space (finite
dimension), with inverse `Ad(g⋆)`. -/
noncomputable def colourConjEquiv (g : α → unitary (Matrix n n ℂ)) :
    (α → tracelessSubmodule n) ≃L[ℂ] (α → tracelessSubmodule n) :=
  (LinearEquiv.ofLinearMap (colourConj n g) (colourConj n (star g)) (colourConj_mul_star g)
    (colourConj_star_mul g)).toContinuousLinearEquiv

@[simp]
theorem colourConjEquiv_apply (g : α → unitary (Matrix n n ℂ)) (f : α → tracelessSubmodule n) :
    colourConjEquiv n g f = colourConj n g f :=
  rfl

end Equiv

section Units

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The adjoint action of a unitary as a unit** of the continuous endomorphisms of
`𝔰𝔩(n, ℂ)`, with inverse `Ad(u⋆)`. -/
noncomputable def tracelessConjUnits (u : unitary (Matrix n n ℂ)) :
    (tracelessSubmodule n →L[ℂ] tracelessSubmodule n)ˣ where
  val := LinearMap.toContinuousLinearMap (tracelessConj n (u : Matrix n n ℂ))
  inv := LinearMap.toContinuousLinearMap (tracelessConj n (star (u : Matrix n n ℂ)))
  val_inv := ContinuousLinearMap.ext fun X ↦ tracelessConj_tracelessConj_star u X
  inv_val := ContinuousLinearMap.ext fun X ↦ tracelessConj_star_tracelessConj u X

theorem coe_tracelessConjUnits_apply (u : unitary (Matrix n n ℂ)) (X : tracelessSubmodule n) :
    (tracelessConjUnits n u : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) X =
      tracelessConj n (u : Matrix n n ℂ) X :=
  rfl

theorem coe_tracelessConjUnits_inv_apply (u : unitary (Matrix n n ℂ))
    (X : tracelessSubmodule n) :
    (↑(tracelessConjUnits n u)⁻¹ : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) X =
      tracelessConj n (star (u : Matrix n n ℂ)) X :=
  rfl

end Units

section Chart

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The one-step chart at the gauge-transformed field near `0`** (YM3-C's
`oneStepConstraint_gaugeTransform` on the germ of the chart domain): if `e^{iB} V ∈ 𝒪′_c` at every
coarse link for `B` near `0`, then near `0`, `f_{V^h}(Ψ_h B) = Ad f_V(B)`. -/
theorem eventually_oneStepConstraint_gaugeTransform
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      oneStepConstraint L N (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V)
          (colourConj n (fun l ↦ h l.site) B) =
        colourConj n (fun c ↦ h (torusBlockCenter L N c.site)) (oneStepConstraint L N V B) := by
  have h0 := hV.self_of_nhds
  rw [expField_zero_form_mul] at h0
  filter_upwards [hV] with B hB
  funext c
  exact oneStepConstraint_gaugeTransform h (h0 c) (hB c)

/-- **The one-step derivative is covariant at one coarse link** (L38835, `ℓ_V = f_V′(0)`): on the
germ of the chart domain at `c` (`e^{iB} V ∈ 𝒪′_c` for `B` near `0`),
`ℓ_{V^h}(Ψ_h B)(c) = Ad(h(c₋)) ℓ_V(B)(c)`. -/
theorem oneStepDerivative_gaugeTransform_apply
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepDerivative L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun l ↦ h l.site) B) c =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (oneStepDerivative L N V B c) := by
  set T : tracelessSubmodule n ≃L[ℂ] tracelessSubmodule n := ContinuousLinearEquiv.unitsEquiv ℂ _
    (tracelessConjUnits n (h (torusBlockCenter L N c.site)))
  have h0 := hV.self_of_nhds
  rw [expField_zero_form_mul] at h0
  have key : fderiv ℂ ((fun B' ↦ oneStepConstraint L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) B' c) ∘
          colourConjEquiv n (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site)) 0 =
      fderiv ℂ (T ∘ fun B ↦ oneStepConstraint L N V B c) 0 := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hV] with B hB
    exact oneStepConstraint_gaugeTransform h h0 hB
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv, map_zero] at key
  exact congrArg (fun F : Form ι n (ι → ZMod (L * N)) →L[ℂ] tracelessSubmodule n ↦ F B) key

/-- **The one-step derivative is covariant** (L38835, `ℓ_V = f_V′(0)`): on the germ of the chart
domain, `ℓ_{V^h}(Ψ_h B) = Ad(h(c₋)) ℓ_V(B)(c)` at every coarse link. -/
theorem oneStepDerivative_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepDerivative L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun l ↦ h l.site) B) =
      colourConj n (fun c ↦ h (torusBlockCenter L N c.site)) (oneStepDerivative L N V B) :=
  funext fun c ↦ oneStepDerivative_gaugeTransform_apply h (hV.mono fun _ hB ↦ hB c) B

/-- **The pivot coefficient is covariant** (L38837): on the germ of the chart domain at `c`,
`m_c(V^h) = Ad(h(c₋)) m_c(V) Ad(h(b₀(c)₋))⁻¹`. -/
theorem pivotCoefficient_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (c : LatticeLink (ι → ZMod N) ι)
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (X : tracelessSubmodule n) :
    pivotCoefficient L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) c X =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ)
        (pivotCoefficient L N V c
          (tracelessConj n (star (h (pivotLink L N c).site : Matrix n n ℂ)) X)) := by
  have hs : (Pi.single (pivotLink L N c) X : Form ι n (ι → ZMod (L * N))) =
      colourConj n (fun l ↦ h l.site) (Pi.single (pivotLink L N c)
        (tracelessConj n (star (h (pivotLink L N c).site : Matrix n n ℂ)) X)) := by
    funext l
    by_cases hl : l = pivotLink L N c
    · subst hl
      simp [tracelessConj_tracelessConj_star]
    · simp [Pi.single_eq_of_ne hl]
  simp only [pivotCoefficient, oneStepLinearAverage, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply]
  rw [hs, oneStepDerivative_gaugeTransform_apply h hV, map_smul]

/-- **The pivot inverse is covariant** (L38838): on the germ of the chart domain,
`H_{V^h}(c) = Ad(h(b₀(c)₋)) H_V(c) Ad(h(c₋))⁻¹` (`Ring.inverse_units_mul_mul`). -/
theorem pivotInverse_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotInverse L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) c =
      (tracelessConjUnits n (h (pivotLink L N c).site) :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n) * pivotInverse L N V c *
        ↑(tracelessConjUnits n (h (torusBlockCenter L N c.site)))⁻¹ := by
  have hm : (L : ℂ) • pivotCoefficient L N (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) c =
      (tracelessConjUnits n (h (torusBlockCenter L N c.site)) :
          tracelessSubmodule n →L[ℂ] tracelessSubmodule n) * ((L : ℂ) • pivotCoefficient L N V c) *
        ↑((tracelessConjUnits n (h (pivotLink L N c).site))⁻¹) := by
    refine ContinuousLinearMap.ext fun X ↦ ?_
    rw [_root_.smul_apply, pivotCoefficient_gaugeTransform h c (hV.mono fun _ hB ↦ hB c)]
    simp only [mul_apply_eq_comp, _root_.smul_apply, coe_tracelessConjUnits_apply,
      coe_tracelessConjUnits_inv_apply, map_smul]
  rw [pivotInverse, hm, Ring.inverse_units_mul_mul, inv_inv]
  rfl

/-- **The right inverse `𝗁_V` is covariant** (L31355–31357): on the germ of the chart domain,
`𝗁_{V^h}(Ad D) = Ψ_h 𝗁_V(D)` (the pivot `b₀(c)` carries `H_V(c) D(c)`). -/
theorem pivotRightInverse_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (D : Form ι n (ι → ZMod N)) :
    pivotRightInverse L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun c ↦ h (torusBlockCenter L N c.site)) D) =
      colourConj n (fun l ↦ h l.site) (pivotRightInverse L N V D) := by
  funext l
  simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, colourConj_apply, map_sum, pivotInverse_gaugeTransform h hV]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Pi.apply_single (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
    tracelessConj n (h l.site : Matrix n n ℂ)) (fun _ ↦ map_zero _)]
  congr 1
  simp only [mul_apply_eq_comp, coe_tracelessConjUnits_apply, coe_tracelessConjUnits_inv_apply,
    tracelessConj_star_tracelessConj]

/-- **The elimination map `𝖢_V` is covariant** (L31350–31354): on the germ of the chart domain,
`𝖢_{V^h}(Ψ_h B̌) = Ψ_h 𝖢_V(B̌)`, `Ψ_h` acting on the nonpivot fields at the initial sites. -/
theorem pivotElimination_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (B : NonpivotField ι n L N) :
    pivotElimination L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun b ↦ h b.1.site) B) =
      colourConj n (fun l ↦ h l.site) (pivotElimination L N V B) := by
  have hext : extendNonpivot ι n L N (colourConj n (fun b ↦ h b.1.site) B) =
      colourConj n (fun l ↦ h l.site) (extendNonpivot ι n L N B) := by
    funext l
    by_cases hl : l ∈ pivotLinks L N <;> simp [extendNonpivot, hl]
  simp only [pivotElimination, _root_.sub_apply, ContinuousLinearMap.comp_apply, hext,
    oneStepDerivative_gaugeTransform h hV, pivotRightInverse_gaugeTransform h hV, map_sub]

/-- **The second derivative of the chart is covariant** (L31347–31348): on the germ of the chart
domain, `C_{V^h}^{(2)}(Ψ_h B₁, Ψ_h B₂) = Ad C_V^{(2)}(B₁, B₂)`. -/
theorem oneStepSecondDerivative_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    oneStepSecondDerivative L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V)
        (colourConj n (fun l ↦ h l.site) B₁) (colourConj n (fun l ↦ h l.site) B₂) =
      colourConj n (fun c ↦ h (torusBlockCenter L N c.site))
        (oneStepSecondDerivative L N V B₁ B₂) := by
  funext c
  set T : tracelessSubmodule n ≃L[ℂ] tracelessSubmodule n := ContinuousLinearEquiv.unitsEquiv ℂ _
    (tracelessConjUnits n (h (torusBlockCenter L N c.site)))
  have h0 := hV.self_of_nhds
  rw [expField_zero_form_mul] at h0
  have e := fderiv_fderiv_comp_equiv_of_eventuallyEq
    (colourConjEquiv n (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site)) T
    (F := fun B ↦ oneStepConstraint L N (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) B c)
    (G := fun B ↦ oneStepConstraint L N V B c) (x := 0)
    (by
      filter_upwards [hV] with B hB
      exact oneStepConstraint_gaugeTransform h (h0 c) (hB c)) B₁ B₂
  simp only [colourConjEquiv_apply, map_zero] at e
  rw [oneStepSecondDerivative_apply_apply, colourConj_apply, oneStepSecondDerivative_apply_apply,
    map_smul, e]
  rfl

/-- **The second-order pivot correction is covariant** (L31372–31374): on the germ of the chart
domain, `𝖣_{V^h}^{(2)}(Ψ_h B₁, Ψ_h B₂) = Ψ_h 𝖣_V^{(2)}(B₁, B₂)`. -/
theorem pivotSecondCorrection_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    pivotSecondCorrection L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V)
        (colourConj n (fun l ↦ h l.site) B₁) (colourConj n (fun l ↦ h l.site) B₂) =
      colourConj n (fun l ↦ h l.site) (pivotSecondCorrection L N V B₁ B₂) := by
  rw [pivotSecondCorrection_apply, pivotSecondCorrection_apply,
    oneStepSecondDerivative_gaugeTransform h hV, pivotRightInverse_gaugeTransform h hV]

end Chart

/-! ### The gauge Hessian and the fluctuation form -/

section Hessian

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The colour pairing is invariant under conjugation by a unit** (matrix level):
`½ tr (u X u⁻¹ u Y u⁻¹) = ½ tr (X Y)`. -/
theorem colourPairing_units_conj (u : (Matrix n n ℂ)ˣ) (X Y : Matrix n n ℂ) :
    colourPairing n ((u : Matrix n n ℂ) * X * (↑u⁻¹ : Matrix n n ℂ))
      ((u : Matrix n n ℂ) * Y * (↑u⁻¹ : Matrix n n ℂ)) =
      colourPairing n X Y := by
  rw [colourPairing_apply, colourPairing_apply]
  congr 1
  have e : (u : Matrix n n ℂ) * X * (↑u⁻¹ : Matrix n n ℂ) *
      ((u : Matrix n n ℂ) * Y * (↑u⁻¹ : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * (X * Y) * (↑u⁻¹ : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [e, Matrix.trace_units_conj]

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- The contour-diameter hypothesis of the mean at the centre of the block of `y`, from the
domain `𝒪′_c` at any link `c` with `c₋` in that block (`complexBlockAverageDomain`, first
clause). -/
theorem contour_diameter_le_of_mem_complexBlockAverageDomain
    {U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (hU : U ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) Γ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40 :=
  fun Γ hΓ Γ' hΓ' ↦ ((hU m hm).1 Γ hΓ Γ' hΓ').le

omit [NeZero L] [NeZero N] in
/-- **The relative contour variable is covariant** (L39054, L38833; I-3-55 for the mean): for a
unitary gauge `h`, where the contour families of `e^{i𝒜} V` and of `V` at `(y₀, m)` have diameter
`≤ 1/40` (`y₀` the centre of the block of `y`),
`(e^{iΨ_h 𝒜} V^h)(y, x) (V^h(y, x))⁻¹ = h(y₀) [(e^{i𝒜} V)(y, x) V(y, x)⁻¹] h(y₀)⁻¹`. -/
theorem contourRatio_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (𝒜 : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (𝒜 l : Matrix n n ℂ)) * V)
        (torusBlockCenter L N y) Γ * (pathHolonomy (Pi.single · 1)
          (expField (fun l ↦ (𝒜 l : Matrix n n ℂ)) * V) (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hd' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) V (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) :
    contourRatio L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun l ↦ h l.site) 𝒜) y m =
      (Unitary.toUnits (h (torusBlockCenter L N y)) : Matrix n n ℂ) *
        contourRatio L N V 𝒜 y m *
          (↑(Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ : Matrix n n ℂ) := by
  have hf : (fun l ↦ expUnit (Complex.I • ((colourConj n (fun l ↦ h l.site) 𝒜) l :
      Matrix n n ℂ)) * gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V l) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (expField (fun l ↦ (𝒜 l : Matrix n n ℂ)) * V) := by
    simp only [colourConj_apply]
    exact expField_tracelessConj_mul_gaugeTransform L h V 𝒜
  rw [contourRatio, contourRatio, hf, complexContourMean_gaugeTransform_unitary _ _ _ _ _ hd,
    complexContourMean_gaugeTransform_unitary _ _ _ _ _ hd', Ring.inverse_units_mul_mul]
  simp only [Function.comp_apply, inv_inv, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rfl

omit [NeZero L] [NeZero N] in
/-- **The contour logarithm is covariant**: under the hypotheses of `contourRatio_gaugeTransform`,
`x_{V^h}(Ψ_h 𝒜)(y, x) = h(y₀) x_V(𝒜)(y, x) h(y₀)⁻¹` (`seriesLog_units_conj`). -/
theorem contourLog_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (𝒜 : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (𝒜 l : Matrix n n ℂ)) * V)
        (torusBlockCenter L N y) Γ * (pathHolonomy (Pi.single · 1)
          (expField (fun l ↦ (𝒜 l : Matrix n n ℂ)) * V) (torusBlockCenter L N y) Γ')⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (hd' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) V (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40) :
    contourLog L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) (colourConj n (fun l ↦ h l.site) 𝒜) y m =
      (Unitary.toUnits (h (torusBlockCenter L N y)) : Matrix n n ℂ) *
        contourLog L N V 𝒜 y m *
          (↑(Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ : Matrix n n ℂ) := by
  rw [contourLog, contourLog, contourRatio_gaugeTransform h V 𝒜 y m hd hd', seriesLog_units_conj,
    mul_smul_comm, smul_mul_assoc]

/-- **The contour derivative is covariant** (L31359–31363): on the germ of the chart domain,
`b_{V^h}(Ψ_h B)(y, x) = h(y₀) b_V(B)(y, x) h(y₀)⁻¹`, `y₀` the centre of the block of `y`. -/
theorem contourDerivative_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (y : ι → ZMod N) (μ : ι) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    (B : Form ι n (ι → ZMod (L * N))) :
    contourDerivative L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) y m (colourConj n (fun l ↦ h l.site) B) =
      (Unitary.toUnits (h (torusBlockCenter L N y)) : Matrix n n ℂ) *
        contourDerivative L N V y m B *
          (↑(Unitary.toUnits (h (torusBlockCenter L N y)))⁻¹ : Matrix n n ℂ) := by
  set u := Unitary.toUnits (h (torusBlockCenter L N y)) with hu
  have h0 := hV.self_of_nhds
  rw [expField_zero_form_mul] at h0
  have hd' := contour_diameter_le_of_mem_complexBlockAverageDomain (c := ⟨y, μ⟩) (h0 ⟨y, μ⟩) hm
  -- conjugation by `u` on the colour matrices, with its inverse
  let P : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ContinuousLinearMap.mulLeftRight ℂ _ (u : Matrix n n ℂ) (↑u⁻¹ : Matrix n n ℂ)
  let Q : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ContinuousLinearMap.mulLeftRight ℂ _ (↑u⁻¹ : Matrix n n ℂ) (u : Matrix n n ℂ)
  have hQP : Function.LeftInverse Q P := fun X ↦ by
    simp only [P, Q, ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc,
      Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]
  set Ψ := colourConjEquiv n (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ h l.site) with hΨ
  have hev : (fun 𝒜 ↦ contourLog L N (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) 𝒜 y m) ∘ Ψ =ᶠ[𝓝 0]
      P ∘ (fun 𝒜 ↦ contourLog L N V 𝒜 y m) := by
    filter_upwards [hV] with 𝒜 h𝒜
    simp only [Function.comp_apply, P, ContinuousLinearMap.mulLeftRight_apply, Ψ,
      colourConjEquiv_apply]
    exact contourLog_gaugeTransform h V 𝒜 y m
      (contour_diameter_le_of_mem_complexBlockAverageDomain (c := ⟨y, μ⟩) (h𝒜 ⟨y, μ⟩) hm) hd'
  have key := hev.fderiv_eq (𝕜 := ℂ)
  rw [ContinuousLinearEquiv.comp_right_fderiv, map_zero,
    ContinuousLinearMap.comp_fderiv_of_leftInverse hQP] at key
  have e := congrArg (fun T : Form ι n (ι → ZMod (L * N)) →L[ℂ] Matrix n n ℂ ↦ T B) key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, P,
    ContinuousLinearMap.mulLeftRight_apply, Ψ, colourConjEquiv_apply] at e
  exact e

/-- **The gauge Hessian is invariant** (L31366–31371): on the germ of the chart domain,
`G_{V^h}^{(2)}(Ψ_h B₁, Ψ_h B₂) = G_V^{(2)}(B₁, B₂)` for every set `Θ` of coarse sites. -/
theorem contourGaugeForm_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (Θ : Finset (ι → ZMod N)) (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    contourGaugeForm L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) Θ (colourConj n (fun l ↦ h l.site) B₁)
        (colourConj n (fun l ↦ h l.site) B₂) =
      contourGaugeForm L N V Θ B₁ B₂ := by
  rw [contourGaugeForm_apply, contourGaugeForm_apply]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ⟩⟩
  · have he : ((blockOffsets L : Finset (ι → ℤ)).erase 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun m hm ↦
        (Finset.mem_erase.1 hm).1 (Subsingleton.elim m 0)
    simp only [he, Finset.sum_empty]
  · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [contourDerivative_gaugeTransform h hV y μ (Finset.mem_of_mem_erase hm),
      contourDerivative_gaugeTransform h hV y μ (Finset.mem_of_mem_erase hm),
      colourPairing_units_conj]

/-- **The fluctuation form is invariant** (L31394–31400): on the germ of the chart domain, for a
unitary gauge `h`, with the fluctuation part conjugated (`Ad_χ Δ Ad_χ⁻¹`, `Ad_χ` the colour
conjugation of the fields of `χ`), `T_Y^{V^h}(Ψ_Y B₁, Ψ_Y B₂) = T_Y^V(B₁, B₂)`. -/
theorem fluctuationFormOn_gaugeTransform (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (Θ : Finset (ι → ZMod N)) (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι))
    (Δ : Module.End ℂ (↥χ → tracelessSubmodule n))
    (Y : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (B₁ B₂ : ↥Y → tracelessSubmodule n) :
    fluctuationFormOn L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) Θ χ
        (colourConj n (fun b ↦ h b.1.site) ∘ₗ Δ ∘ₗ colourConj n (star fun b ↦ h b.1.site)) Y
        (colourConj n (fun b ↦ h b.1.1.site) B₁) (colourConj n (fun b ↦ h b.1.1.site) B₂) =
      fluctuationFormOn L N V Θ χ Δ Y B₁ B₂ := by
  have hext (B : ↥Y → tracelessSubmodule n) :
      (LinearMap.pi fun b ↦ if h : b ∈ Y then LinearMap.proj (R := ℂ)
          (φ := fun _ : ↥Y ↦ tracelessSubmodule n) ⟨b, h⟩ else 0)
        (colourConj n (fun b ↦ h b.1.1.site) B) =
      colourConj n (fun b ↦ h b.1.site) ((LinearMap.pi fun b ↦ if h : b ∈ Y then
        LinearMap.proj (R := ℂ) (φ := fun _ : ↥Y ↦ tracelessSubmodule n) ⟨b, h⟩ else 0) B) := by
    funext b
    by_cases hb : b ∈ Y <;> simp [hb]
  have hR (X : Form ι n (ι → ZMod (L * N))) :
      (LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1)
        (colourConj n (fun l ↦ h l.site) X) =
      colourConj n (fun b : ↥χ ↦ h b.1.site) ((LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1) X) := by
    funext b
    simp
  simp only [fluctuationFormOn, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, hext, pivotElimination_gaugeTransform h hV, hR,
    contourGaugeForm_gaugeTransform h hV, colourConj_star_colourConj, weightedPairing_colourConj]

end Hessian

end LatticeGauge.LargeField
