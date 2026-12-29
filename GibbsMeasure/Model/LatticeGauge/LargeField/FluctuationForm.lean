/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InteractionPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundInverses

/-!
# The one-step quadratic operators of the fluctuation form

YM3_main.tex (upstream `5d883a6`), §I-73 (L31340–31405), builds the fluctuation form
`T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` (L31398) from one-step operators at the block field `V = 𝓜^k 𝐔` of a
step. Defined here on the fine torus `(ℤ/LN)^ι` of a step, at a complex field `V`:

* `contourLog V 𝒜 y m`: `x_V(𝒜)(y, x) = (1/i) log[(e^{i𝒜} V)(y, x) V(y, x)⁻¹]` (L38833), the
  logarithmic series (`NormedSpace.seriesLog`) of the relative contour variable `contourRatio`,
  `x = y + m`;
* `contourDerivative V y m`: `b_V(·)(y, x)` (L31359–31363), the native complex derivative of
  `x_V(·)(y, x)` at `0`;
* `contourGaugeForm V Θ`: the gauge Hessian `(B₁, G_V^{(2)} B₂) = ∑_{y ∈ Θ′} ∑_{x ∈ B(y) \ {y}}
  ⟨b_V(B₁)(y, x), b_V(B₂)(y, x)⟩` (L31366–31371), a bilinear form; the source defines the operator
  by this pairing, with counting measure on the positive bonds (L31335–31337). It is symmetric
  (`contourGaugeForm_comm`);
* `oneStepSecondDerivative V`: `C_V^{(2)}(B₁, B₂) = ½ ∂_s ∂_t Q̃_V(s B₁ + t B₂)|₀`
  (L31347–31348), componentwise `½` the native second derivative at `0` of the `c`-component of
  the chart `Q̃_V = f_V` (`oneStepSecondDerivative_apply_apply`; local, like `ℓ_V`); the printed
  iterated-derivative form is `oneStepSecondDerivative_apply` (that component `C²` at `0`);
* `pivotSecondCorrection V`: `𝖣_V^{(2)} = h_V C_V^{(2)}` (L31372–31374), `h_V` the right inverse
  `pivotRightInverse` (value `L⁻¹ κ_V(c)⁻¹ ν(c)` at `b₀(c)`).

* `secondMeanCorrection S J D2 j`: `𝖤^{(2)}[j₁]`, `(B₁, 𝖤^{(2)} B₂) = 2(𝖩 𝖣^{(2)}(B₁, B₂), j₁)_𝐁`
  (L31382–31385; `weightedPairing_secondMeanCorrection_self`);
* `fluctuationCorrection S J D2`: `Δ_k = 𝖩ᵀ (Q 𝖦₁ Qᵀ)⁻¹ 𝖩 - 1 - 𝖤^{(2)}[j_{1*}]` (eq:cv-form) at a
  background system `S` (Lane B's `BackgroundSystem`: `Q`, `𝖦₁`, `j_{1*}`), an extension `𝖩` of the
  bond fields to its rows and a second-order correction `𝖣^{(2)}`;
* `fluctuationFormOn V Θ χ Δ Y`: `T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` (L31394–31400), a bilinear form.

The instance at a step (the background system `backgroundSystem` of the shorter sequence of the
maximal tower over a region, its top-row extension `𝖩` and `𝖣_V^{(2)}` read on `𝔛(Θ)`) reads the
regional towers of rs113 §4 and is owed. The definitions are total (native `fderiv`,
`Ring.inverse`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator
open NormedSpace

/-- The colour pairing is symmetric, `⟨X, Y⟩ = ⟨Y, X⟩`. -/
theorem colourPairing_comm {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    colourPairing n X Y = colourPairing n Y X := by
  rw [colourPairing_apply, colourPairing_apply, Matrix.trace_mul_comm]

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### The gauge Hessian -/

omit [NeZero L] [NeZero N] in
variable (L N) in
/-- **The contour logarithm** `x_V(𝒜)(y, x) = (1/i) log[(e^{i𝒜} V)(y, x) V(y, x)⁻¹]` (L38833),
`log` the logarithmic series at `1`, `x = y + m`. -/
noncomputable def contourLog (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : Form ι n (ι → ZMod (L * N))) (y : ι → ZMod N) (m : ι → ℤ) : Matrix n n ℂ :=
  (-Complex.I) • seriesLog ℂ (contourRatio L N V 𝒜 y m)

variable (L N) in
/-- **The contour derivative** `b_V(B)(y, x) = (1/i) d/ds|₀ log((e^{isB} V)(y, x) V(y, x)⁻¹)`
(L31359–31363), the native complex derivative of `x_V(·)(y, x)` at `0`, `x = y + m`. -/
noncomputable def contourDerivative (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod N) (m : ι → ℤ) : Form ι n (ι → ZMod (L * N)) →L[ℂ] Matrix n n ℂ :=
  fderiv ℂ (fun 𝒜 ↦ contourLog L N V 𝒜 y m) 0

variable (L N) in
/-- **The gauge Hessian** `G_V^{(2)}` (L31366–31371): the bilinear form
`(B₁, G_V^{(2)} B₂) = ∑_{y ∈ Θ′} ∑_{x ∈ B(y) \ {y}} ⟨b_V(B₁)(y, x), b_V(B₂)(y, x)⟩` on the fine
fields, `⟨X, Y⟩ = ½ tr (XY)`, `x = y + m` with `m ≠ 0` a block offset. -/
noncomputable def contourGaugeForm (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (Θ : Finset (ι → ZMod N)) : LinearMap.BilinForm ℂ (Form ι n (ι → ZMod (L * N))) :=
  ∑ y ∈ Θ, ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
    (colourPairing n).compl₁₂ (contourDerivative L N V y m).toLinearMap
      (contourDerivative L N V y m).toLinearMap

omit [NeZero L] [NeZero N] in
theorem contourGaugeForm_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (Θ : Finset (ι → ZMod N)) (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    contourGaugeForm L N V Θ B₁ B₂ = ∑ y ∈ Θ, ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
      colourPairing n (contourDerivative L N V y m B₁) (contourDerivative L N V y m B₂) := by
  simp [contourGaugeForm, LinearMap.sum_apply]

omit [NeZero L] [NeZero N] in
/-- **The gauge Hessian is symmetric.** -/
theorem contourGaugeForm_comm (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (Θ : Finset (ι → ZMod N)) (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    contourGaugeForm L N V Θ B₁ B₂ = contourGaugeForm L N V Θ B₂ B₁ := by
  simp only [contourGaugeForm_apply]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun m _ ↦ colourPairing_comm _ _

/-! ### The second derivative of the chart -/

variable (L N) in
/-- **The second derivative of the one-step chart** `C_V^{(2)}(B₁, B₂) =
½ ∂_s ∂_t Q̃_V(s B₁ + t B₂)|_{s = t = 0}` (L31347–31348), componentwise: at a coarse link `c`, `½`
the native second complex derivative at `0` of the `c`-component `B ↦ Q̃_V(B)(c)` of
`Q̃_V = f_V` (`oneStepConstraint`), which reads `B` on the double block of `c` only
(`oneStepSecondDerivative_apply_apply`). -/
noncomputable def oneStepSecondDerivative
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N) :=
  (1 / 2 : ℂ) • ((ContinuousLinearMap.piEquivL ℂ (Form ι n (ι → ZMod (L * N)))
      (fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) :
        (LatticeLink (ι → ZMod N) ι → Form ι n (ι → ZMod (L * N)) →L[ℂ] tracelessSubmodule n) →L[ℂ]
          Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)).comp
    (ContinuousLinearMap.pi fun c ↦ fderiv ℂ (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c)) 0))

omit [NeZero L] [NeZero N] in
theorem oneStepSecondDerivative_apply_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B₁ B₂ : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod N) ι) :
    oneStepSecondDerivative L N V B₁ B₂ c =
      (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c)) 0 B₁ B₂ :=
  rfl

/-- **The printed form of `C_V^{(2)}`** (L31347–31348): where the `c`-component of the chart is
twice continuously differentiable at `0` (holomorphic there on the source domain, L38835),
`C_V^{(2)}(B₁, B₂)(c) = ½ ∂_s ∂_t Q̃_V(s B₁ + t B₂)(c)|_{s = t = 0}`. -/
theorem oneStepSecondDerivative_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (h : ContDiffAt ℂ 2 (fun B ↦ oneStepConstraint L N V B c) 0)
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    oneStepSecondDerivative L N V B₁ B₂ c = (1 / 2 : ℂ) • deriv (fun s : ℂ ↦
      deriv (fun t : ℂ ↦ oneStepConstraint L N V (s • B₁ + t • B₂) c) 0) 0 := by
  set f := fun B ↦ oneStepConstraint L N V B c with hf
  have hev : ∀ᶠ x in nhds (0 : Form ι n (ι → ZMod (L * N))), DifferentiableAt ℂ f x :=
    (h.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hD : DifferentiableAt ℂ (fderiv ℂ f) 0 :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hs1 (s : ℂ) : HasDerivAt (fun s : ℂ ↦ s • B₁) B₁ s := by
    simpa using (hasDerivAt_id s).smul_const B₁
  have hlim : Filter.Tendsto (fun s : ℂ ↦ s • B₁) (nhds 0) (nhds 0) := by
    simpa using (hs1 0).continuousAt.tendsto
  have heq : (fun s : ℂ ↦ deriv (fun t : ℂ ↦ f (s • B₁ + t • B₂)) 0) =ᶠ[nhds 0]
      fun s ↦ fderiv ℂ f (s • B₁) B₂ := by
    filter_upwards [hlim.eventually hev] with s hs
    have hl : HasDerivAt (fun t : ℂ ↦ s • B₁ + t • B₂) B₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B₂).const_add (s • B₁)
    have h1 : HasDerivAt (fun t : ℂ ↦ f (s • B₁ + t • B₂)) (fderiv ℂ f (s • B₁) B₂) 0 :=
      hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    exact h1.deriv
  have hd : HasDerivAt (fun s : ℂ ↦ fderiv ℂ f (s • B₁) B₂) (fderiv ℂ (fderiv ℂ f) 0 B₁ B₂) 0 := by
    have hG := hD.hasFDerivAt.clm_apply (hasFDerivAt_const B₂ 0)
    have h3 := hG.comp_hasDerivAt_of_eq (0 : ℂ) (hs1 0) (by simp)
    exact h3.congr_deriv (by simp)
  have e : (fun s : ℂ ↦ deriv (fun t : ℂ ↦ oneStepConstraint L N V (s • B₁ + t • B₂) c) 0) =
      fun s : ℂ ↦ deriv (fun t : ℂ ↦ f (s • B₁ + t • B₂)) 0 := rfl
  rw [e, heq.deriv_eq, hd.deriv]
  rfl

variable (L N) in
/-- **The second-order pivot correction** `𝖣_V^{(2)} = h_V C_V^{(2)}` (L31372–31374), `h_V` the
right inverse of `L Q_V` supported on the pivots (`pivotRightInverse`). -/
noncomputable def pivotSecondCorrection
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod (L * N)) →L[ℂ]
      Form ι n (ι → ZMod (L * N)) :=
  (ContinuousLinearMap.compL ℂ (Form ι n (ι → ZMod (L * N))) (Form ι n (ι → ZMod N))
    (Form ι n (ι → ZMod (L * N))) (pivotRightInverse L N V)).comp (oneStepSecondDerivative L N V)

theorem pivotSecondCorrection_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B₁ B₂ : Form ι n (ι → ZMod (L * N))) :
    pivotSecondCorrection L N V B₁ B₂ =
      pivotRightInverse L N V (oneStepSecondDerivative L N V B₁ B₂) :=
  rfl

/-! ### The fluctuation part and the fluctuation form -/

/-- **Lane B's weighted pairing is the weighted sum of the colour pairing** (one pairing `½ tr`,
L38768, L17926–17928): `(f, g)_w = ∑_a w(a) ⟨f(a), g(a)⟩`. -/
theorem weightedPairing_eq_sum_colourPairing {α : Type*} [Fintype α] (w : α → ℝ)
    (f g : α → tracelessSubmodule n) :
    weightedPairing w f g =
      ∑ a, (w a : ℂ) * colourPairing n (f a : Matrix n n ℂ) (g a : Matrix n n ℂ) := by
  simp only [weightedPairing_apply, colourPairing_apply]

section Correction

variable {σ β τ ρ χ : Type*} [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ] [Fintype χ]

/-- **The second-order mean operator** `𝖤^{(2)}[j₁]` (L31382–31385): the symmetric operator, for the
counting pairing of the bond fields `χ` (L31335–31337), of the bilinear form
`(B₁, B₂) ↦ 2 (𝖩 𝖣^{(2)}(B₁, B₂), j₁)_𝐁`, `(·, ·)_𝐁` the row pairing of the background system `S`
(weights `ξ_c^d`), `𝖩` the extension of the bond fields to the rows and `𝖣^{(2)}` the second-order
pivot correction read on `χ`. -/
noncomputable def secondMeanCorrection (S : BackgroundSystem n σ β τ ρ)
    (J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n)
    (D2 : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n)
    (j : ρ → tracelessSubmodule n) : Module.End ℂ (χ → tracelessSubmodule n) :=
  pairingOperator (fun _ ↦ 1) ((2 : ℂ) • D2.compr₂ ((weightedPairing S.rowWeight).flip j ∘ₗ J))

/-- **The fluctuation part** `Δ_k = 𝖩ᵀ (Q 𝖦₁ Qᵀ)⁻¹ 𝖩 - 1 - 𝖤^{(2)}[j_{1*}]` (eq:cv-form,
L31387–31393) at the background system `S` of the shorter sequence (`Q = physicalMean`,
`𝖦₁ = physicalInverseOne`, `j_{1*} = 𝖧₁ᵀ 𝐉 = rowCurrentOne`), the extension `𝖩` of the bond
fields `χ = 𝔛(Θ)` to its rows and the second-order correction `𝖣^{(2)}` read on `χ`. `𝖩ᵀ` is the
transpose for the counting pairing on `χ` and the row pairing; the inverse of `Q 𝖦₁ Qᵀ` is the
native `Ring.inverse` ("its first term uses the inverse of `Q 𝖦₁ Qᵀ`", L31403–31405). -/
noncomputable def fluctuationCorrection (S : BackgroundSystem n σ β τ ρ)
    (J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n)
    (D2 : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n) : Module.End ℂ (χ → tracelessSubmodule n) :=
  pairingTranspose (fun _ ↦ 1) S.rowWeight J ∘ₗ
      Ring.inverse (S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose) ∘ₗ J -
    1 - secondMeanCorrection S J D2 S.rowCurrentOne

omit [Fintype σ] [Fintype β] [Fintype τ] in
/-- **The quadratic form of `𝖤^{(2)}[j₁]`** (L31382–31385):
`(B, 𝖤^{(2)}[j₁] B) = 2 (𝖩 𝖣^{(2)}(B, B), j₁)_𝐁`. -/
theorem weightedPairing_secondMeanCorrection_self (S : BackgroundSystem n σ β τ ρ)
    (J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n)
    (D2 : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n)
    (j : ρ → tracelessSubmodule n) (B : χ → tracelessSubmodule n) :
    weightedPairing (fun _ ↦ 1) B (secondMeanCorrection S J D2 j B) =
      2 * weightedPairing S.rowWeight (J (D2 B B)) j := by
  rw [secondMeanCorrection, weightedPairing_pairingOperator_self fun _ ↦ one_ne_zero]
  simp

end Correction

variable (L N) in
/-- **The fluctuation form** `T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` (L31394–31400) on the fields of a set
`Y` of nonpivot bonds, `𝖢 = 𝖢_V χ_Yᵀ` the elimination map after the extension by zero from `Y`, as
a bilinear form: `G_V^{(2)}(𝖢 B₁, 𝖢 B₂)` (`contourGaugeForm` over the coarse sites `Θ`) plus
`(𝖢 B₁, Δ 𝖢 B₂)` for the counting pairing of the bonds `χ = 𝔛(Θ)` on which `Δ = Δ_k` acts
(`fluctuationCorrection`), `𝖢 B` read on `χ`. -/
noncomputable def fluctuationFormOn (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (Θ : Finset (ι → ZMod N)) (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι))
    (Δ : Module.End ℂ (↥χ → tracelessSubmodule n))
    (Y : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N}) :
    LinearMap.BilinForm ℂ (↥Y → tracelessSubmodule n) :=
  let C : (↥Y → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N)) :=
    (pivotElimination L N V).toLinearMap ∘ₗ LinearMap.pi fun b ↦
      if h : b ∈ Y then LinearMap.proj (R := ℂ) (φ := fun _ : ↥Y ↦ tracelessSubmodule n) ⟨b, h⟩
      else 0
  let R : Form ι n (ι → ZMod (L * N)) →ₗ[ℂ] ↥χ → tracelessSubmodule n :=
    LinearMap.pi fun b ↦ LinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1
  (contourGaugeForm L N V Θ).compl₁₂ C C +
    (weightedPairing (fun _ ↦ 1)).compl₁₂ (R ∘ₗ C) (Δ ∘ₗ R ∘ₗ C)

end LatticeGauge.LargeField
