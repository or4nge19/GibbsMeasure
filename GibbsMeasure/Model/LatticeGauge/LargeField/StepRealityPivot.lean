/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.Normalizer
public import GibbsMeasure.Mathlib.LinearAlgebra.Determinant.Semilinear

/-!
# The real structure of the one-step chart and the pivot terms

YM3_main.tex (upstream `5d883a6`). The pivot terms `z_c(P) = -Log det (L m_c(𝓜^k 𝐔))`
(L38529–38531) of the normalizer bond terms (II-44-18) at a general pair, under the involution
`Θ` of `Reality.lean` (`u ↦ (u⋆)⁻¹` on units, the adjoint on the forms). `StepRealityChart` treats
the flat field `V = 1`; here `V` is any complex field and `Θ V = (fun l ↦ unitsConjHom (V l))`.

* `slStarSemilinear`: the adjoint of `𝔰𝔩(n, ℂ)` as a conjugate-linear map;
  `pivotLog_conj_of_semiconj`: if `m′ ∘ ⋆ = ⋆ ∘ m` then `det (L m′) = conj det (L m)`
  (`LinearMap.det_eq_conj_of_semiconj`) and, off the branch cut `arg = π` of `Log`,
  `-Log det (L m′) = conj (-Log det (L m))`.
* From the semiconjugation of the charts near `0`, `f_{V′}(B⋆) = f_V(B)⋆`
  (the premise `hf`; at one coarse link `c` for its component):
  `oneStepDerivative_formStar_apply_of_eventually` and `oneStepDerivative_formStar_of_eventually`
  (`ℓ_{V′}(B⋆) = (ℓ_V B)⋆`, `fderiv_apply_semiconj` componentwise),
  `oneStepLinearAverage_formStar_of_eventually`, `pivotCoefficient_slStar_of_eventually`
  (`m_c(V′) X⋆ = (m_c(V) X)⋆`, from the premise at `c` alone),
  `pivotNormalizerTerm_conj_of_eventually` (`z_c(V′) = conj z_c(V)` off the branch cut).
* The premise at `V′ = Θ V`: `eventually_oneStepConstraint_unitsConjHom_formStar_apply` at one
  coarse link `c`, if `V` lies in `𝒪′_c` (`complexBlockAverageDomain`) and every loop `W_x` of `V`
  at `c` has
  `‖log W_x‖ < log 2` (the disc where `log W⁻¹ = -log W`, `seriesLog_units_inv`); through the
  loops and relative averages of `e^{iB} V` near `B = 0` (`eventually_complexBlockLoop_twist`,
  `eventually_oneStepRatio`, by W118's holomorphy `analyticAt_complexBlockLoop`,
  `analyticAt_coe_complexBlockAverage`) and `complexBlockAverage_unitsConjHom`.

The premises are domain conditions of the totalised definitions. The one-step derivative and the
pivot coefficient are componentwise (`oneStepDerivative_apply`, `pivotCoefficient_eq_fderiv`), so
the premises of `z_c` are at `c` alone (YM3-C r18). At `SU(2)` the complex iterate and the pivot
terms of a pair are in `StepRealitySpecial` (`complexLevelAverage_unitsConjHom_of_det`,
`pairPivotTerm_configPairConj_of_det`: on the source domain, with no logarithm-disc condition,
premises at `c` only). Their verification on the analytic cores (from the tower bounds, I-93-100) is
owed, lgt Divergences YM3-STEP-PROGRAMME (YM3-REAL r3, r4).
-/

@[expose] public section

noncomputable section

open NormedSpace Filter Topology Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The pivot logarithm of conjugate pivot coefficients -/

section Pivot

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The adjoint of `𝔰𝔩(n, ℂ)` as a conjugate-linear map** (`slStar_smul`). -/
def slStarSemilinear : tracelessSubmodule n →ₛₗ[starRingEnd ℂ] tracelessSubmodule n where
  toFun := slStar n
  map_add' := map_add (slStar n)
  map_smul' := slStar_smul

theorem slStarSemilinear_apply (X : tracelessSubmodule n) : slStarSemilinear n X = slStar n X :=
  rfl

/-- **The pivot logarithm of a conjugate pivot coefficient is the conjugate logarithm**
(L38529–38531): if `m′ (X⋆) = (m X)⋆` then `det (L m′) = conj det (L m)`, and off the branch cut
of the principal logarithm `-Log det (L m′) = conj (-Log det (L m))`. -/
theorem pivotLog_conj_of_semiconj (L : ℕ) {m m' : Module.End ℂ (tracelessSubmodule n)}
    (h : ∀ X, m' (slStar n X) = slStar n (m X))
    (harg : (LinearMap.det ((L : ℂ) • m)).arg ≠ Real.pi) :
    pivotLog L m' = conj (pivotLog L m) := by
  have hdet : LinearMap.det ((L : ℂ) • m') = conj (LinearMap.det ((L : ℂ) • m)) :=
    LinearMap.det_eq_conj_of_semiconj (slStarSemilinear n) slStar_slStar fun X ↦ by
      change (L : ℂ) • m' (slStar n X) = slStar n ((L : ℂ) • m X)
      rw [h, slStar_smul, map_natCast]
  rw [pivotLog, pivotLog, hdet, Complex.log_conj _ harg, map_neg]

end Pivot

/-! ### The pivot coefficients of semiconjugate charts -/

section Chart

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **`ℓ_{V′} = f_{V′}'(0)` intertwines the adjoints at a coarse link where the chart components
do near `0`**: `ℓ_{V′}(B⋆)(c) = (ℓ_V B)(c)⋆` (L38835; `fderiv_apply_semiconj` at the
`c`-components). -/
theorem oneStepDerivative_formStar_apply_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepDerivative L N V' (formStar n _ B) c = slStar n (oneStepDerivative L N V B c) := by
  have := fderiv_apply_semiconj (𝕜 := ℂ) (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι))
    (τ := slStar n) formStar_smul slStar_smul (formStar_involutive _) (fun X ↦ slStar_slStar X)
    (f₁ := fun B ↦ oneStepConstraint L N V' B c) (f₂ := fun B ↦ oneStepConstraint L N V B c)
    (x := 0) hf B
  rw [map_zero] at this
  exact this

/-- **`ℓ_{V′} = f_{V′}'(0)` intertwines the adjoints when the charts do near `0`**:
`ℓ_{V′}(B⋆) = (ℓ_V B)⋆` (L38835). -/
theorem oneStepDerivative_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) = formStar n _ (oneStepConstraint L N V B))
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepDerivative L N V' (formStar n _ B) = formStar n _ (oneStepDerivative L N V B) :=
  funext fun c ↦ oneStepDerivative_formStar_apply_of_eventually (hf.mono fun _ h ↦ congrFun h c) B

/-- **`Q_{V′} = L⁻¹ ℓ_{V′}` intertwines the adjoints when the charts do near `0`**
(L31343–31346). -/
theorem oneStepLinearAverage_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) = formStar n _ (oneStepConstraint L N V B))
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepLinearAverage L N V' (formStar n _ B) =
      formStar n _ (oneStepLinearAverage L N V B) := by
  rw [oneStepLinearAverage, oneStepLinearAverage, _root_.smul_apply, _root_.smul_apply,
    oneStepDerivative_formStar_of_eventually hf, formStar_smul, map_inv₀, map_natCast]

/-- **The pivot coefficients of semiconjugate charts are conjugate** (L31350–31351):
`m_c(V′) X⋆ = (m_c(V) X)⋆` where the `c`-components of the charts are semiconjugate near `0`. -/
theorem pivotCoefficient_slStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (c : LatticeLink (ι → ZMod N) ι)
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (X : tracelessSubmodule n) :
    pivotCoefficient L N V' c (slStar n X) = slStar n (pivotCoefficient L N V c X) := by
  rw [pivotCoefficient_eq_fderiv, pivotCoefficient_eq_fderiv, _root_.smul_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, ← formStar_single,
    ← oneStepDerivative_apply, ← oneStepDerivative_apply,
    oneStepDerivative_formStar_apply_of_eventually hf, slStar_smul, map_inv₀, map_natCast]

/-- **The pivot terms of semiconjugate charts are conjugate** (L38529–38531):
`z_c(V′) = conj z_c(V)` off the branch cut of `Log` at `det (L m_c(V))`. -/
theorem pivotNormalizerTerm_conj_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (c : LatticeLink (ι → ZMod N) ι)
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (harg : (LinearMap.det ((L : ℂ) • (pivotCoefficient L N V c :
      Module.End ℂ (tracelessSubmodule n)))).arg ≠ Real.pi) :
    pivotNormalizerTerm L N V' c = conj (pivotNormalizerTerm L N V c) :=
  pivotLog_conj_of_semiconj L (pivotCoefficient_slStar_of_eventually c hf) harg

/-- **The pivot inverses of semiconjugate charts are conjugate** (L38838): `H_{V′}(c) X⋆ =
(H_V(c) X)⋆` where the `c`-components of the charts are semiconjugate near `0`
(`pivotCoefficient_slStar_of_eventually`, `ringInverse_apply_slStar`). -/
theorem pivotInverse_slStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (c : LatticeLink (ι → ZMod N) ι)
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (X : tracelessSubmodule n) :
    pivotInverse L N V' c (slStar n X) = slStar n (pivotInverse L N V c X) :=
  ringInverse_apply_slStar (fun Y ↦ by
    rw [_root_.smul_apply, _root_.smul_apply, pivotCoefficient_slStar_of_eventually c hf,
      slStar_smul, map_natCast]) X

/-- **The right inverses of semiconjugate charts are adjoint-conjugate** (L31355–31357):
`𝗁_{V′}(D⋆) = (𝗁_V D)⋆` where the `c`-components of the charts are semiconjugate near `0` at
every coarse link `c` with `D(c) ≠ 0` (the other terms vanish). -/
theorem pivotRightInverse_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {D : Form ι n (ι → ZMod N)}
    (hf : ∀ c, D c ≠ 0 → ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c)) :
    pivotRightInverse L N V' (formStar n _ D) = formStar n _ (pivotRightInverse L N V D) := by
  simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, formStar_apply]
  rw [map_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hD : D c = 0
  · simp only [hD, map_zero, Pi.single_zero]
  · rw [pivotInverse_slStar_of_eventually c (hf c hD)]
    exact (formStar_single _ _).symm

/-- **The elimination maps of semiconjugate charts are adjoint-conjugate** (L31350–31354):
`𝖢_{V′}(B̌⋆) = (𝖢_V B̌)⋆` where the `c`-components of the charts are semiconjugate near `0` at
every coarse link `c` whose double block `𝖯_c` meets the support of `B̌⁰` (elsewhere both
derivatives vanish, `oneStepDerivative_apply_eq_zero`). -/
theorem pivotElimination_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {B : NonpivotField ι n L N}
    (hf : ∀ c, (∃ l ∈ doubleBlockLinks L N c, extendNonpivot ι n L N B l ≠ 0) →
      ∀ᶠ B' : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        oneStepConstraint L N V' (formStar n _ B') c = slStar n (oneStepConstraint L N V B' c)) :
    pivotElimination L N V' (formStar n _ B) = formStar n _ (pivotElimination L N V B) := by
  have hℓ : oneStepDerivative L N V' (formStar n _ (extendNonpivot ι n L N B)) =
      formStar n _ (oneStepDerivative L N V (extendNonpivot ι n L N B)) := funext fun c ↦ by
    by_cases h : ∃ l ∈ doubleBlockLinks L N c, extendNonpivot ι n L N B l ≠ 0
    · exact oneStepDerivative_formStar_apply_of_eventually (hf c h) _
    · have h0 : ∀ l ∈ doubleBlockLinks L N c, extendNonpivot ι n L N B l = 0 :=
        fun l hl ↦ by_contra fun h' ↦ h ⟨l, hl, h'⟩
      rw [formStar_apply, oneStepDerivative_apply_eq_zero V h0,
        oneStepDerivative_apply_eq_zero V' (fun l hl ↦ by rw [formStar_apply, h0 l hl, map_zero]),
        map_zero]
  have hD : ∀ c, oneStepDerivative L N V (extendNonpivot ι n L N B) c ≠ 0 →
      ∃ l ∈ doubleBlockLinks L N c, extendNonpivot ι n L N B l ≠ 0 := fun c hc ↦
    by_contra fun h ↦ hc (oneStepDerivative_apply_eq_zero V fun l hl ↦
      by_contra fun h' ↦ h ⟨l, hl, h'⟩)
  simp only [pivotElimination, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    extendNonpivot_formStar, hℓ, pivotRightInverse_formStar_of_eventually fun c hc ↦ hf c (hD c hc),
    map_sub]

/-- **The second derivatives of semiconjugate charts are adjoint-conjugate at a coarse link**:
`C_{V′}^{(2)}(B₁⋆, B₂⋆)(c) = C_V^{(2)}(B₁, B₂)(c)⋆` (L31347–31348;
`fderiv_fderiv_apply_semiconj` at the `c`-components). -/
theorem oneStepSecondDerivative_formStar_apply_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (hf : ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    oneStepSecondDerivative L N V' (formStar n _ B₁) (formStar n _ B₂) c =
      slStar n (oneStepSecondDerivative L N V B₁ B₂ c) := by
  have := fderiv_fderiv_apply_semiconj (𝕜 := ℂ)
    (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι)) (τ := slStar n) formStar_smul
    slStar_smul (formStar_involutive _) (fun X ↦ slStar_slStar X)
    (f₁ := fun B ↦ oneStepConstraint L N V' B c) (f₂ := fun B ↦ oneStepConstraint L N V B c)
    (x := 0) hf B₂ B₁
  rw [map_zero] at this
  rw [oneStepSecondDerivative_apply_apply, oneStepSecondDerivative_apply_apply, this, slStar_smul]
  simp only [map_div₀, map_one, map_ofNat]

/-- **The second-order pivot corrections of semiconjugate charts are adjoint-conjugate at a fine
link `b`** (L31372–31374): `𝖣_{V′}^{(2)}(B₁⋆, B₂⋆)(b) = 𝖣_V^{(2)}(B₁, B₂)(b)⋆` where the charts are
semiconjugate near `0` at every coarse link `c` with pivot `b₀(c) = b`. -/
theorem pivotSecondCorrection_formStar_apply_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {b : LatticeLink (ι → ZMod (L * N)) ι}
    (hf : ∀ c, pivotLink L N c = b → ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    pivotSecondCorrection L N V' (formStar n _ B₁) (formStar n _ B₂) b =
      slStar n (pivotSecondCorrection L N V B₁ B₂ b) := by
  simp only [pivotSecondCorrection_apply, pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, map_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hb : pivotLink L N c = b
  · subst hb
    rw [Pi.single_eq_same, Pi.single_eq_same,
      oneStepSecondDerivative_formStar_apply_of_eventually (hf c rfl),
      pivotInverse_slStar_of_eventually c (hf c rfl)]
  · rw [Pi.single_eq_of_ne (fun h ↦ hb h.symm), Pi.single_eq_of_ne (fun h ↦ hb h.symm), map_zero]

/-- **The contour derivatives of semiconjugate contour logarithms are adjoint**:
`b_{V′}(B⋆)(y, x) = b_V(B)(y, x)⋆` (L31359–31363) where `x_{V′}(𝒜⋆)(y, x) = x_V(𝒜)(y, x)⋆` near
`0` (`fderiv_apply_semiconj`). -/
theorem contourDerivative_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {y : ι → ZMod N} {m : ι → ℤ}
    (hz : ∀ᶠ 𝒜 : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      contourLog L N V' (formStar n _ 𝒜) y m = star (contourLog L N V 𝒜 y m))
    (B : Form ι n (ι → ZMod (L * N))) :
    contourDerivative L N V' y m (formStar n _ B) = star (contourDerivative L N V y m B) := by
  have := fderiv_apply_semiconj (𝕜 := ℂ) (σ := formStar n (LatticeLink (ι → ZMod (L * N)) ι))
    (τ := (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).toContinuousLinearMap) formStar_smul
    (fun c w ↦ by simp [star_smul]) (formStar_involutive _) (fun w ↦ star_star w)
    (f₁ := fun 𝒜 ↦ contourLog L N V' 𝒜 y m) (f₂ := fun 𝒜 ↦ contourLog L N V 𝒜 y m) (x := 0)
    (by simpa using hz) B
  simpa [contourDerivative] using this

/-- **The gauge Hessians of semiconjugate contour logarithms are conjugate**:
`G_{V′}^{(2)}(B₁⋆, B₂⋆) = conj G_V^{(2)}(B₁, B₂)` (L31366–31371) where the contour logarithms are
semiconjugate near `0` at every coarse site of `Θ` and nonzero offset. -/
theorem contourGaugeForm_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (Θ : Finset (ι → ZMod N))
    (hz : ∀ y ∈ Θ, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
      ∀ᶠ 𝒜 : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        contourLog L N V' (formStar n _ 𝒜) y m = star (contourLog L N V 𝒜 y m))
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    contourGaugeForm L N V' Θ (formStar n _ B₁) (formStar n _ B₂) =
      conj (contourGaugeForm L N V Θ B₁ B₂) := by
  simp only [contourGaugeForm_apply, map_sum]
  refine sum_congr rfl fun y hy ↦ sum_congr rfl fun m hm ↦ ?_
  rw [contourDerivative_formStar_of_eventually (hz y hy m hm),
    contourDerivative_formStar_of_eventually (hz y hy m hm), colourPairing_star]

end Chart

/-! ### The chart of `Θ V` near `0` -/

section Near

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- The twisted field `e^{iB} V` is holomorphic in the form, linkwise. -/
theorem analyticAt_coe_expUnit_mul (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (l : LatticeLink (ι → ZMod (L * N)) ι) (B₀ : Form ι n (ι → ZMod (L * N))) :
    AnalyticAt ℂ (fun B : Form ι n (ι → ZMod (L * N)) ↦
      ((expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      B₀ :=
  ((analyticAt_coe_expField_coe l B₀).mul analyticAt_const).congr
    (Eventually.of_forall fun _ ↦ rfl)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- At `B = 0` the twisted field is `V`. -/
theorem expUnit_smul_zero_form_mul (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) :
      Matrix n n ℂ)) * V l) = V := by
  funext l
  simp [expUnit_zero]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The twist by the adjoint form is the `Θ`-image of the twist**:
`e^{iB⋆} Θ V = Θ (e^{iB} V)` linkwise. -/
theorem expUnit_smul_formStar_mul_unitsConjHom
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B : Form ι n (ι → ZMod (L * N))) :
    (fun l ↦ expUnit (Complex.I • (formStar n _ B l : Matrix n n ℂ)) * unitsConjHom (V l)) =
      fun l ↦ unitsConjHom (expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) := by
  funext l
  rw [map_mul, unitsConjHom_expUnit, formStar_apply, coe_slStar_apply, star_smul,
    Complex.star_def, Complex.conj_I, neg_smul, neg_neg]

variable [Nonempty n]

/-- **Near `B = 0` the loops of `e^{iB} V` stay in the logarithm disc** where those of `V` are
(`‖W_x - 1‖ < 1` from `𝒪′_c`, `‖log W_x‖ < log 2`): W118's holomorphy of the loops
(`analyticAt_complexBlockLoop`, on the contour diameters of `𝒪′_c`) and the continuity of the
logarithm series on its disc. -/
theorem eventually_complexBlockLoop_twist
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hlog : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir
        m)‖ < Real.log 2) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L
          (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l)
          (torusBlockCenter L N c.site) c.dir m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
          (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l)
          (torusBlockCenter L N c.site) c.dir m)‖ < Real.log 2 := by
  rw [eventually_all_finset]
  intro m hm
  have hA := analyticAt_complexBlockLoop (Pi.single · 1) L
    (fun B : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (p := 0)
    (fun l ↦ analyticAt_coe_expUnit_mul V l 0) (torusBlockCenter L N c.site) c.dir m
    (fun z hz Γ hΓ Γ' hΓ' ↦ by
      rw [expUnit_smul_zero_form_mul]
      rcases Set.mem_insert_iff.1 hz with rfl | hz
      · exact (hV m hm).1 Γ hΓ Γ' hΓ'
      · rw [Set.mem_singleton_iff] at hz
        subst z
        exact (hV m hm).2.1 Γ hΓ Γ' hΓ')
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦ complexBlockLoop (Pi.single · 1) L
      (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (torusBlockCenter L N c.site)
      c.dir m) (𝓝 0)
      (𝓝 (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir m)) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [expUnit_smul_zero_form_mul] at h
  have hball : complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir m ∈
      Metric.ball (1 : Matrix n n ℂ) 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hV m hm).2.2
  have hlogc := ((analyticOnNhd_seriesLog ℂ _ hball).continuousAt.norm).eventually
    (gt_mem_nhds (hlog m hm))
  have hdisc : ∀ᶠ W in 𝓝 (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site)
      c.dir m), ‖W - 1‖ < 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hball] with W hW
    rwa [Metric.mem_ball, dist_eq_norm] at hW
  exact hc.eventually (hdisc.and hlogc)

/-- **Near `B = 0` the relative block average `𝓜(e^{iB} V)(c) 𝓜(V)(c)⁻¹` lies in the logarithm
disc with `‖log‖ < log 2`** (`analyticAt_coe_complexBlockAverage` on `𝒪′_c`; its value at `0` is
`1`). -/
theorem eventually_oneStepRatio (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ < 1 ∧
        ‖seriesLog ℂ (oneStepRatio L N V B c : Matrix n n ℂ)‖ < Real.log 2 := by
  have hA := analyticAt_coe_complexBlockAverage (c := c)
    (fun B : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (p := 0)
    (fun l ↦ analyticAt_coe_expUnit_mul V l 0) (by rw [expUnit_smul_zero_form_mul]; exact hV)
  have h1 : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦
      ((complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (((complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)) (𝓝 0) (𝓝 1) := by
    have h0 : ((complexBlockAverage L N (fun l ↦ expUnit (Complex.I •
        (((0 : Form ι n (ι → ZMod (L * N))) l : tracelessSubmodule n) : Matrix n n ℂ)) * V l) c :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
        (((complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 := by
      rw [expUnit_smul_zero_form_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h := hA.continuousAt.tendsto.mul (tendsto_const_nhds (x :=
      (((complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)))
    beta_reduce at h
    rwa [h0] at h
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦
      (oneStepRatio L N V B c : Matrix n n ℂ)) (𝓝 0) (𝓝 1) :=
    h1.congr fun B ↦ (Units.val_mul _ _).symm
  have hlog : Tendsto (seriesLog ℂ) (𝓝 (1 : Matrix n n ℂ)) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (1 : Matrix n n ℂ) (Metric.mem_ball_self one_pos))
      |>.continuousAt
    rwa [ContinuousAt, seriesLog_one] at h
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (1 : Matrix n n ℂ) one_pos),
    (hlog.comp hc).eventually (Metric.ball_mem_nhds (0 : Matrix n n ℂ)
      (Real.log_pos one_lt_two))] with B h1 h2
  exact ⟨by simpa [dist_eq_norm] using h1, by simpa [dist_eq_norm] using h2⟩

/-- **At one coarse link the chart of `Θ V` is the adjoint of the chart of `V` near `0`**
(L31347–31349, L38829–38831): `f_{ΘV}(B⋆)(c) = f_V(B)(c)⋆` for `B` near `0`, if `V` lies in `𝒪′_c`
and every loop of `V` at `c` has `‖log W_x‖ < log 2`: `e^{iB⋆} Θ V = Θ (e^{iB} V)`,
`𝓜(Θ U) = Θ 𝓜(U)` (`complexBlockAverage_unitsConjHom`) at `e^{iB} V` and at `V`, and the real
logarithm series (`seriesLog_coe_unitsConjHom`) at the relative average. -/
theorem eventually_oneStepConstraint_unitsConjHom_formStar_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hlog : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir
        m)‖ < Real.log 2) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N (fun l ↦ unitsConjHom (V l)) (formStar n _ B) c =
        slStar n (oneStepConstraint L N V B c) := by
  filter_upwards [eventually_complexBlockLoop_twist V c hV hlog, eventually_oneStepRatio V c hV]
    with B hW hR
  have hratio : oneStepRatio L N (fun l ↦ unitsConjHom (V l)) (formStar n _ B) c =
      unitsConjHom (oneStepRatio L N V B c) := by
    rw [oneStepRatio, oneStepRatio, expUnit_smul_formStar_mul_unitsConjHom,
      complexBlockAverage_unitsConjHom _ c hW,
      complexBlockAverage_unitsConjHom _ c fun m hm ↦ ⟨(hV m hm).2.2, hlog m hm⟩,
      map_mul, map_inv]
  rw [oneStepConstraint_apply, oneStepConstraint_apply, hratio,
    seriesLog_coe_unitsConjHom hR.1 hR.2, ← toTraceless_star]
  congr 1
  rw [smul_neg, neg_smul, neg_neg, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]

/-- **The chart of `Θ V` is the adjoint of the chart of `V` near `0`** (L31347–31349,
L38829–38831): `f_{ΘV}(B⋆) = f_V(B)⋆` for `B` near `0`, if `V` lies in every `𝒪′_c` and every
loop of `V` has `‖log W_x‖ < log 2` (`eventually_oneStepConstraint_unitsConjHom_formStar_apply`
at every coarse link). -/
theorem eventually_oneStepConstraint_unitsConjHom_formStar
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hV : ∀ c, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hlog : ∀ (c : LatticeLink (ι → ZMod N) ι), ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir
        m)‖ < Real.log 2) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N (fun l ↦ unitsConjHom (V l)) (formStar n _ B) =
        formStar n _ (oneStepConstraint L N V B) := by
  filter_upwards [eventually_all.2 fun c ↦
    eventually_oneStepConstraint_unitsConjHom_formStar_apply V (hV c) (hlog c)] with B hB
  funext c
  exact hB c

/-- **The pivot term of `Θ V` at `c` is the conjugate of that of `V`** (L38529–38531): on the
domain of `eventually_oneStepConstraint_unitsConjHom_formStar_apply` at `c`, off the branch cut of
`Log`. -/
theorem pivotNormalizerTerm_unitsConjHom
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (hlog : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir
        m)‖ < Real.log 2)
    (harg : (LinearMap.det ((L : ℂ) • (pivotCoefficient L N V c :
      Module.End ℂ (tracelessSubmodule n)))).arg ≠ Real.pi) :
    pivotNormalizerTerm L N (fun l ↦ unitsConjHom (V l)) c = conj (pivotNormalizerTerm L N V c) :=
  pivotNormalizerTerm_conj_of_eventually c
    (eventually_oneStepConstraint_unitsConjHom_formStar_apply V hV hlog) harg

end Near

end LatticeGauge.LargeField
