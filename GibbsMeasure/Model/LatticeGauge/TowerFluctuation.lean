/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization.Basic
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic

/-!
# The linearised tower at a background field

At a background `U` of the finest torus `(ℤ/L^K N)^ι` of the tower, the fluctuations are the
Lie-algebra fields `Y` of the chart `Y ↦ exp (i Y) U` (`twistField`). The averaged fields of the
levels and the contour variables of the tower (T. Bałaban, CMP 98 (1985), (52)–(53); CMP 109
(1987), (1.3)–(1.5)) are analytic functions of `Y` near `0` as soon as the loops of the
double-contour averages of every level of `U` are near `1` (`TowerLoopsNear`), and their
derivatives at `Y = 0` are the linearised objects of the Gaussian tower
(`Matrix.towerLogNormaliser_eq_regulated`):

* `towerAverageDeriv U i`: **the linearised average of level `i`**, `Q_i(U)`, the derivatives
  of the coordinates of the right-trivialised averaged field `arg (Ū^i(exp (i Y) U) Ū^i(U)⁻¹)`
  (`levelCoord`), one row per link; where `levelCoord U i` is differentiable it is its derivative
  (`hasFDerivAt_levelCoord`), and a row never reads another row's junk value;
* `gaugeDirection e U`: **the gauge directions at `U`**, `D(U) ω = ω(x) - Ad(U(l)) ω(x′)` on the
  link `l` from `x` to `x′`, the derivative of the gauge orbit `t ↦ exp (i t ω) · U`
  (`hasDerivAt_gaugeCoord`, `eventually_twistField_gaugeCoord`);
* `contourSliceDeriv o U m`: **the linearised contour gauge of depth `m`**, the derivative of the
  left-trivialised contour variables `arg (W_m(U, x)⁻¹ W_m(exp (i Y) U, x))` (`contourCoord`).

## Main results: leaves (i)–(iii) of ID-DL2 at a background

* `exists_towerAverageDeriv_gaugeDirection_and_contourSliceDeriv`: there is `r > 0` such that at
  every background with the loops of every level within `r` of `1`, for the generators `ω`
  vanishing at the roots `R_m` of depth `m` (`towerRoots`, the embedded sites of level `K - m`):
  `Q_{K-m}(U) D(U) ω = 0` (**leaf (ii)**: the gauge directions fixing the roots are in the kernel
  of the linearised constraint), and `σ_m(U) D(U) ω = -ω` (**leaf (iii)**, contour form: the
  linearised contour gauge is minus the identity on these generators). Both are derivatives of
  exact nonlinear identities: the averaged field of level `K - m` is invariant under the gauge
  transformations equal to `1` at the roots (`levelGaugeN_eq_one_of_forall_towerRoots`), and the
  contour variables move by the frame at `x` alone (`averageFrame_gaugeTransform`).
* `fderiv_fderiv_twistField_gaugeDirection_eq_zero`: **leaf (i)**, at any background: for a
  function of the fields invariant under the gauge transformations `exp (i t ω)`, analytic in the
  twist chart and critical at `U`, the Hessian annihilates `D(U) ω`. The first derivative vanishes
  along the orbit: the twist chart intertwines the gauge action with the adjoint action
  (`twistField_gaugeTransform`), and the composition of twists `bchCoord` by `X` has derivative
  at `0` within `(C + 1) δ` of the identity when `exp (i X)` is within `δ` of `1`
  (`exists_hasFDerivAt_bchCoord`).
  `fderiv_fderiv_plaquetteAction_gaugeDirection_eq_zero`: for the plaquette action of a trace
  (`plaquetteAction_gaugeTransform_of_trace`, `analyticAt_plaquetteAction_twistField`);
  `exists_fderiv_fderiv_lagrangian_gaugeDirection_eq_zero`: for its Lagrangian on the constraint
  of level `K - m`, at a background near `1`, for the generators vanishing at the roots.

**Analyticity.** `analyticAt_coe_pathHolonomy`: transports of analytic families of fields are
analytic; with `Unitary.exists_analyticAt_coe_argSelfAdjoint` (the argument near `1`),
`analyticAt_coe_blockAverage_of_arg`: so is the double-contour average when its loops are near
`1`; `analyticAt_coe_levelFieldN_of_arg`, `analyticAt_coe_averageFrame_of_arg`: along the tower;
`analyticAt_levelCoord`, `analyticAt_contourCoord`: the coordinates.

Not here: leaf (iv) (nondegeneracy on the kernels away from the flat field) and the identification
of these operators with the matrices `q_j`, `σ_j`, `D` of `Matrix.towerLogNormaliser_eq_regulated`
in coordinates.

Searched: Mathlib at the pin (`AnalyticAt.mul`, `NormedSpace.exp_analytic`, `selfAdjointPartL`,
`HasFDerivAt.clm_apply`, `HasDerivAt.unique`); carrier: `twistField`,
`hasDerivAt_argSelfAdjoint_comp`, `exists_log_fderiv` (`LinearisedAverage`), the holomorphic
`blockAverageC` analytic at the flat field only (`BackgroundField`), `blockAverageGenerator_eq_sum`
(`AbsoluteContinuity`), `levelFieldN_gaugeTransform` (`TowerLevelBound`),
`averageFrame_gaugeTransform` (`GaugeAverageKernel`), `backgroundHessian` (`BackgroundHessian`, the
Hessian along lines).
-/

@[expose] public section

open Complex NormedSpace Filter Topology

namespace LatticeGauge

/-! ### Analytic families of fields -/

section Analytic

variable {X ι A P : Type*} [CStarAlgebra A] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddGroup X] (e : ι → X)

/-- **The transports of an analytic family of fields are analytic.** -/
theorem analyticAt_coe_pathHolonomy {F : P → LatticeLink X ι → unitary A} {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀) (x : X) (w : List (ι × Bool)) :
    AnalyticAt ℝ (fun p ↦ ((pathHolonomy e (F p) x w : unitary A) : A)) p₀ := by
  induction w generalizing x with
  | nil => simpa using analyticAt_const
  | cons s w ih =>
    simp only [pathHolonomy_cons, Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ (ih _)
    obtain ⟨μ, _ | _⟩ := s
    · have h : (fun p ↦ ((stepTransport e (F p) x (μ, false) : unitary A) : A)) =
          fun p ↦ (starL' ℝ : A ≃L[ℝ] A) (F p ⟨x - e μ, μ⟩ : A) := by
        funext p
        simp [stepTransport, ← Unitary.star_eq_inv]
      rw [h]
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp (hF _)
    · simpa [stepTransport] using hF _

variable [Fintype ι] [DecidableEq ι] in
/-- **The double-contour average of an analytic family of fields is analytic** where its loops
are within the radius `r` of analyticity of the argument. -/
theorem analyticAt_coe_blockAverage_of_arg {r : ℝ}
    (harg : ∀ {f : P → unitary A} {p₀ : P}, AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ →
      ‖(f p₀ : A) - 1‖ < r → AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (L : ℕ) {F : P → LatticeLink X ι → unitary A} {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀) (y : X) (μ : ι)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy e (F p₀) y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun p ↦ ((blockAverage e L (F p) y μ : unitary A) : A)) p₀ := by
  have hgen : AnalyticAt ℝ (fun p ↦ blockAverageGenerator e L (F p) y μ) p₀ := by
    simp only [blockAverageGenerator_eq_sum]
    refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
    exact harg (f := fun p ↦ pathHolonomy e (F p) y (blockLoopWord L μ t.2.1 t.2.2))
      (analyticAt_coe_pathHolonomy e hF _ _) (hloops t ht)
  have hexp : AnalyticAt ℝ (fun p ↦ NormedSpace.exp (I • blockAverageGenerator e L (F p) y μ))
      p₀ :=
    AnalyticAt.comp (g := NormedSpace.exp) (f := fun p ↦ I • blockAverageGenerator e L (F p) y μ)
      (NormedSpace.exp_analytic (𝕂 := ℝ) _) (hgen.const_smul (c := I))
  have h := hexp.mul (analyticAt_coe_pathHolonomy e hF y (List.replicate L (μ, true)))
  refine h.congr (Eventually.of_forall fun p ↦ ?_)
  simp [blockAverage, selfAdjoint.expUnitary_coe]

end Analytic

/-! ### The twisted field -/

section Twist

variable {X ι A : Type*} [CStarAlgebra A]

variable (A) in
/-- **The coordinate at `x`** of a Lie-algebra-valued function, `ω ↦ ω(x) ∈ A`. -/
noncomputable def coordL (x : X) : (X → selfAdjoint A) →L[ℝ] A :=
  ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ selfAdjoint A) x)

@[simp]
theorem coordL_apply (x : X) (ω : X → selfAdjoint A) : coordL A x ω = (ω x : A) :=
  rfl

variable [Fintype X] [Fintype ι]

/-- **The twisted field is analytic in the twist**: `Y ↦ exp (i Y(l)) W(l)`. -/
theorem analyticAt_coe_twistField (W : LatticeLink X ι → unitary A) (l : LatticeLink X ι)
    (Y₀ : LatticeLink X ι → selfAdjoint A) :
    AnalyticAt ℝ (fun Y : LatticeLink X ι → selfAdjoint A ↦ (twistField W Y l : A)) Y₀ := by
  have h₀ : AnalyticAt ℝ (fun Y : LatticeLink X ι → selfAdjoint A ↦ coordL A l Y) Y₀ :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A) (F := A)
      (coordL A l) Y₀
  have h₁ : AnalyticAt ℝ (fun Y : LatticeLink X ι → selfAdjoint A ↦
      NormedSpace.exp (I • coordL A l Y)) Y₀ :=
    AnalyticAt.comp (g := NormedSpace.exp)
      (f := fun Y : LatticeLink X ι → selfAdjoint A ↦ I • coordL A l Y)
      (NormedSpace.exp_analytic (𝕂 := ℝ) _) (h₀.const_smul (c := I))
  refine (h₁.mul (analyticAt_const (v := (W l : A)))).congr (Eventually.of_forall fun Y ↦ ?_)
  simp [twistField, selfAdjoint.expUnitary_coe]

end Twist

/-! ### The gauge orbit in the twist chart -/

section Orbit

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A)

/-- The gauge transformation `exp (i t ω)`. -/
noncomputable abbrev expGauge (t : ℝ) : X → unitary A :=
  fun x ↦ selfAdjoint.expUnitary (t • ω x)

/-- **The gauge coordinates**: the right-trivialised gauge transform of `W` by `exp (i ω)`,
`arg ((exp (i ω) · W)(l) W(l)⁻¹)`. -/
noncomputable def gaugeCoord (ω : X → selfAdjoint A) : LatticeLink X ι → selfAdjoint A :=
  fun l ↦ Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site (LatticeLink.target e)
    (fun x ↦ selfAdjoint.expUnitary (ω x)) W l * (W l)⁻¹)

/-- **The gauge directions at the background `W`**: `D(W) ω = ω(x) - Ad(W(l)) ω(x′)` on the link
`l` from `x` to `x′`. -/
noncomputable def gaugeDirection :
    (X → selfAdjoint A) →L[ℝ] LatticeLink X ι → selfAdjoint A :=
  ContinuousLinearMap.pi fun l ↦ (selfAdjointPartL ℝ A).comp
    (coordL A l.site - (unitaryConj (W l)).comp (coordL A (l.target e)))

theorem coe_gaugeDirection_apply (l : LatticeLink X ι) :
    (gaugeDirection e W ω l : A) =
      (ω l.site : A) - (W l : A) * (ω (l.target e) : A) * star (W l : A) := by
  have h : IsSelfAdjoint ((ω l.site : A) - (W l : A) * (ω (l.target e) : A) * star (W l : A)) :=
    (ω l.site).2.sub ((ω _).2.conjugate _)
  have e₁ : gaugeDirection e W ω l = selfAdjointPartL ℝ A
      ((ω l.site : A) - (W l : A) * (ω (l.target e) : A) * star (W l : A)) := by
    simp [gaugeDirection, unitaryConj_apply]
  rw [e₁]
  exact congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨_, h⟩)

/-- The curve `t ↦ (exp (i t ω) · W)(l) W(l)⁻¹` through `1`, in `A`, has derivative
`i D(W) ω (l)`. -/
theorem hasDerivAt_coe_gaugeCurve (l : LatticeLink X ι) :
    HasDerivAt (fun t : ℝ ↦ ((gaugeTransform LatticeLink.site (LatticeLink.target e)
        (expGauge ω t) W l * (W l)⁻¹ : unitary A) : A))
      (I • (gaugeDirection e W ω l : A)) 0 := by
  have hf : (fun t : ℝ ↦ ((gaugeTransform LatticeLink.site (LatticeLink.target e)
      (expGauge ω t) W l * (W l)⁻¹ : unitary A) : A)) =
      fun t ↦ NormedSpace.exp (t • (I • (ω l.site : A))) * (W l : A) *
        NormedSpace.exp (t • ((-I) • (ω (l.target e) : A))) * star (W l : A) := by
    funext t
    have h₁ : ((selfAdjoint.expUnitary (t • ω l.site) : unitary A) : A) =
        NormedSpace.exp (t • (I • (ω l.site : A))) := by
      rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm]
    have h₂ : (((selfAdjoint.expUnitary (t • ω (l.target e)))⁻¹ : unitary A) : A) =
        NormedSpace.exp (t • ((-I) • (ω (l.target e) : A))) := by
      rw [expUnitary_inv, selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, selfAdjoint.val_smul,
        smul_neg, smul_comm I t, neg_smul, smul_neg]
    have h₃ : (((W l)⁻¹ : unitary A) : A) = star (W l : A) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    simp only [gaugeTransform_apply, expGauge, Submonoid.coe_mul, h₁, h₂, h₃]
  rw [hf]
  have h := (((hasDerivAt_exp_smul_zero (I • (ω l.site : A))).mul_const (W l : A)).mul
    (hasDerivAt_exp_smul_zero ((-I) • (ω (l.target e) : A)))).mul_const (star (W l : A))
  refine h.congr_deriv ?_
  have hu : (W l : A) * star (W l : A) = 1 := Unitary.mul_star_self_of_mem (W l).2
  rw [coe_gaugeDirection_apply]
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, smul_sub, add_mul, hu,
    neg_smul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

theorem gaugeCoord_zero : gaugeCoord e W (0 : X → selfAdjoint A) = 0 := by
  funext l
  simp [gaugeCoord, gaugeTransform_apply, selfAdjoint.expUnitary_zero, Unitary.argSelfAdjoint_one]

/-- **The gauge orbit through `W` in the twist chart**: `t ↦ arg ((exp (i t ω) · W) W⁻¹)` has
derivative `D(W) ω` at `0`. -/
theorem hasDerivAt_gaugeCoord : HasDerivAt (fun t : ℝ ↦ gaugeCoord e W (t • ω))
    (gaugeDirection e W ω) 0 := by
  obtain ⟨ℓ, r, C, hr, hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  refine hasDerivAt_pi.2 fun l ↦ HasDerivAt.of_coe_selfAdjoint ?_
  have h₀ : ((gaugeTransform LatticeLink.site (LatticeLink.target e)
      (expGauge ω 0) W l * (W l)⁻¹ : unitary A) : A) = 1 := by
    simp [gaugeTransform_apply, expGauge, selfAdjoint.expUnitary_zero]
  have hcoe := hasDerivAt_argSelfAdjoint_comp hℓ harg (hasDerivAt_coe_gaugeCurve e W ω l)
    (by rw [h₀, sub_self, norm_zero]; exact hr)
  rw [h₀, hℓ1, ContinuousLinearMap.id_apply, smul_smul, I_mul_I, neg_one_smul, neg_neg] at hcoe
  exact hcoe

variable [Finite X] [Finite ι]

/-- **The twist chart follows the gauge orbit**: for small `t`,
`exp (i arg ((exp (i t ω) · W) W⁻¹)) W = exp (i t ω) · W`. -/
theorem eventually_twistField_gaugeCoord : ∀ᶠ t in 𝓝 (0 : ℝ),
    twistField W (gaugeCoord e W (t • ω)) = gaugeTransform LatticeLink.site
      (LatticeLink.target e) (expGauge ω t) W := by
  have hl : ∀ l, ∀ᶠ t in 𝓝 (0 : ℝ), ‖((gaugeTransform LatticeLink.site
      (LatticeLink.target e) (expGauge ω t) W l * (W l)⁻¹ : unitary A) : A) - 1‖ <
        2 := fun l ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ ‖((gaugeTransform LatticeLink.site
        (LatticeLink.target e) (expGauge ω t) W l * (W l)⁻¹ : unitary A) : A) - 1‖) 0 :=
      ((hasDerivAt_coe_gaugeCurve e W ω l).continuousAt.sub continuousAt_const).norm
    have h₀ : ‖((gaugeTransform LatticeLink.site (LatticeLink.target e)
        (expGauge ω 0) W l * (W l)⁻¹ : unitary A) : A) - 1‖ = 0 := by
      simp [gaugeTransform_apply, expGauge, selfAdjoint.expUnitary_zero]
    exact hc.eventually (gt_mem_nhds (by beta_reduce; rw [h₀]; norm_num))
  filter_upwards [eventually_all.2 hl] with t ht
  funext l
  simp only [twistField, gaugeCoord, Pi.smul_apply]
  rw [show (fun x ↦ selfAdjoint.expUnitary (t • ω x)) = expGauge ω t from rfl,
    expUnitary_argSelfAdjoint (ht l), inv_mul_cancel_right]

end Orbit

/-! ### The Hessian at a critical background annihilates the gauge directions -/

section Hessian

/-- **The Hessian annihilates the tangent of a curve of critical points**: if `g` (the derivative
of a function) vanishes along a curve `γ` near `0` and is differentiable at `γ 0`, its derivative
there kills `γ' 0`. -/
theorem HasFDerivAt.apply_eq_zero_of_eventually_comp_eq_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {g' : E →L[ℝ] G} {γ : ℝ → E} {v x : E} (hg : HasFDerivAt g g' x)
    (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = x) (h : ∀ᶠ t in 𝓝 (0 : ℝ), g (γ t) = 0) : g' v = 0 :=
  (HasFDerivAt.comp_hasDerivAt_of_eq 0 hg hγ hγ0.symm).unique
    ((hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq h)

/-- A continuous linear map `T` with `T = T ∘ K` for `‖K‖ < 1` vanishes. -/
theorem ContinuousLinearMap.eq_zero_of_eq_comp_of_norm_lt_one {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : E →L[ℝ] G} {K : E →L[ℝ] E} (hK : ‖K‖ < 1) (h : T = T.comp K) : T = 0 := by
  have h₁ : ‖T‖ ≤ ‖T‖ * ‖K‖ := by
    conv_lhs => rw [h]
    exact T.opNorm_comp_le K
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg T, norm_nonneg K])

variable {X ι A : Type*} [CStarAlgebra A]

/-- The adjoint action of the inverse frames at the starting sites of the links,
`Y(l) ↦ u(x)⁻¹ Y(l) u(x)`. -/
noncomputable def frameConjInv (u : X → unitary A) :
    (LatticeLink X ι → selfAdjoint A) →L[ℝ] LatticeLink X ι → selfAdjoint A :=
  ContinuousLinearMap.pi fun l ↦ (selfAdjointPartL ℝ A).comp
    ((unitaryConj (u l.site)⁻¹).comp (coordL A l))

theorem coe_frameConjInv_apply (u : X → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (l : LatticeLink X ι) :
    (frameConjInv u Y l : A) =
      ((u l.site)⁻¹ : unitary A) * (Y l : A) * star (((u l.site)⁻¹ : unitary A) : A) := by
  have h : IsSelfAdjoint (((u l.site)⁻¹ : unitary A) * (Y l : A) *
      star (((u l.site)⁻¹ : unitary A) : A)) := (Y l).2.conjugate _
  have e₁ : frameConjInv u Y l = selfAdjointPartL ℝ A
      (((u l.site)⁻¹ : unitary A) * (Y l : A) * star (((u l.site)⁻¹ : unitary A) : A)) := by
    simp [frameConjInv, unitaryConj_apply]
  rw [e₁]
  exact congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨_, h⟩)

variable [AddGroup X] (e : ι → X) in
/-- **The twist chart of a gauge transform**: `exp (i Y) (u · W) = u · (exp (i Ad(u⁻¹) Y) W)`. -/
theorem twistField_gaugeTransform (u : X → unitary A) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    twistField (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) Y =
      gaugeTransform LatticeLink.site (LatticeLink.target e) u
        (twistField W (frameConjInv u Y)) := by
  funext l
  have hu : (u l.site : A) * star (u l.site : A) = 1 := Unitary.mul_star_self_of_mem (u l.site).2
  have h := selfAdjoint.expUnitary_eq_mul_mul_inv (x := frameConjInv u Y l) (y := Y l)
    (u l.site) (by
      rw [coe_frameConjInv_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star,
        ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one])
  simp only [twistField, gaugeTransform_apply, h]
  group

/-- **The composition of twists**: `arg (exp (i Y) exp (i X))` on every link. -/
noncomputable def bchCoord (Xf Y : LatticeLink X ι → selfAdjoint A) :
    LatticeLink X ι → selfAdjoint A :=
  fun l ↦ Unitary.argSelfAdjoint (selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Xf l))

theorem twistField_bchCoord (W : LatticeLink X ι → unitary A)
    {Xf Y : LatticeLink X ι → selfAdjoint A}
    (h : ∀ l, ‖((selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Xf l) : unitary A) :
      A) - 1‖ < 2) :
    twistField W (bchCoord Xf Y) = twistField (twistField W Xf) Y := by
  funext l
  simp only [twistField, bchCoord, expUnitary_argSelfAdjoint (h l), mul_assoc]

variable [Fintype X] [Fintype ι]

/-- **The composition of twists is analytic, with derivative near the identity**: there are
`C ≥ 0` and `r > 0` such that for `X` with `exp (i X)` within `r` of `1` on every link,
`Y ↦ arg (exp (i Y) exp (i X))` is differentiable at `0` with derivative within `(C + 1) δ` of
the identity, `δ` any bound of `‖exp (i X) - 1‖`. -/
theorem exists_hasFDerivAt_bchCoord : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ Xf : LatticeLink X ι → selfAdjoint A,
      (∀ l, ‖(selfAdjoint.expUnitary (Xf l) : A) - 1‖ < r) →
      HasFDerivAt (bchCoord Xf) (fderiv ℝ (bchCoord Xf) 0) 0 ∧
      ∀ δ, 0 ≤ δ → (∀ l, ‖(selfAdjoint.expUnitary (Xf l) : A) - 1‖ ≤ δ) →
        ‖ContinuousLinearMap.id ℝ (LatticeLink X ι → selfAdjoint A) - fderiv ℝ (bchCoord Xf) 0‖ ≤
          (C + 1) * δ := by
  obtain ⟨ℓ, r₁, C, hr₁, hℓ, -, harg⟩ := exists_log_fderiv (A := A)
  obtain ⟨r₂, hr₂, H⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint
    (P := LatticeLink X ι → selfAdjoint A) (A := A)
  refine ⟨max C 0, min r₁ r₂, le_max_right _ _, lt_min hr₁ hr₂, fun Xf hX ↦ ?_⟩
  set a : LatticeLink X ι → unitary A := fun l ↦ selfAdjoint.expUnitary (Xf l)
  have hB : HasFDerivAt (bchCoord Xf) (fderiv ℝ (bchCoord Xf) 0) 0 := by
    have ha : AnalyticAt ℝ (bchCoord Xf) 0 := by
      change AnalyticAt ℝ (fun Y : LatticeLink X ι → selfAdjoint A ↦
        fun l ↦ Unitary.argSelfAdjoint (twistField a Y l)) 0
      refine analyticAt_pi_iff.2 fun l ↦ AnalyticAt.of_coe_selfAdjoint ?_
      exact H (f := fun Y ↦ twistField a Y l) (analyticAt_coe_twistField a l 0)
        (by simpa [twistField, selfAdjoint.expUnitary_zero, a] using
          (hX l).trans_le (min_le_right _ _))
    exact ha.differentiableAt.hasFDerivAt
  refine ⟨hB, fun δ hδ0 hδ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
  rw [show (ContinuousLinearMap.id ℝ (LatticeLink X ι → selfAdjoint A) -
      fderiv ℝ (bchCoord Xf) 0) Y = -((fderiv ℝ (bchCoord Xf) 0 -
        ContinuousLinearMap.id ℝ (LatticeLink X ι → selfAdjoint A)) Y) from
    (neg_sub (fderiv ℝ (bchCoord Xf) 0 Y) Y).symm, norm_neg]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  -- the derivative along the line `s ↦ s Y`, read in `A`
  have hline : HasDerivAt (fun s : ℝ ↦ ((bchCoord Xf (s • Y) l : selfAdjoint A) : A))
      ((fderiv ℝ (bchCoord Xf) 0 Y l : selfAdjoint A) : A) 0 := by
    have hs : HasDerivAt (fun s : ℝ ↦ s • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hB' : HasFDerivAt (bchCoord Xf) (fderiv ℝ (bchCoord Xf) 0) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hB
    have h₁ := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := LatticeLink X ι → selfAdjoint A)
      (E := LatticeLink X ι → selfAdjoint A) (0 : ℝ) hB' hs
    exact (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
      (F := A) (coordL A l)).comp_hasDerivAt (0 : ℝ) h₁
  -- the same derivative through the local logarithm
  have hG : HasDerivAt (fun s : ℝ ↦ ((selfAdjoint.expUnitary ((s • Y) l) * a l : unitary A) : A))
      ((I • (Y l : A)) * (a l : A)) 0 := by
    refine ((hasDerivAt_exp_smul_zero (I • (Y l : A))).mul_const (a l : A)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.smul_apply, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    rw [smul_comm]
  have ha : ‖(a l : A) - 1‖ < r₁ := (hX l).trans_le (min_le_left _ _)
  have hG0 : ‖((selfAdjoint.expUnitary (((0 : ℝ) • Y) l) * a l : unitary A) : A) - 1‖ < r₁ := by
    simpa [selfAdjoint.expUnitary_zero] using ha
  have hlog := hasDerivAt_argSelfAdjoint_comp hℓ harg hG hG0
  have h₀ : ((selfAdjoint.expUnitary (((0 : ℝ) • Y) l) * a l : unitary A) : A) = a l := by
    simp [selfAdjoint.expUnitary_zero]
  rw [h₀] at hlog
  have heq : ((fderiv ℝ (bchCoord Xf) 0 Y l : selfAdjoint A) : A) =
      -(I • fderiv ℝ ℓ (a l : A) ((I • (Y l : A)) * (a l : A))) := hline.unique hlog
  -- the estimate
  set y : A := (Y l : A)
  set z : A := (I • y) * (a l : A)
  set D := fderiv ℝ ℓ (a l : A)
  have hz : ‖z‖ = ‖y‖ := by
    rw [CStarRing.norm_mul_coe_unitary, norm_smul, norm_I, one_mul]
  have hD : ‖D - ContinuousLinearMap.id ℝ A‖ ≤ max C 0 * δ :=
    ((hℓ _ ha).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hδ l) (le_max_right _ _))
  have hIz : -(I • z) = y * (a l : A) := by
    simp only [z, smul_mul_assoc, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  set T := fderiv ℝ (bchCoord Xf) 0 - ContinuousLinearMap.id ℝ (LatticeLink X ι → selfAdjoint A)
    with hT
  have hdiff : ((T Y l : selfAdjoint A) : A) =
      -(I • (D - ContinuousLinearMap.id ℝ A) z) + y * ((a l : A) - 1) := by
    have e₁ : ((T Y l : selfAdjoint A) : A) =
        ((fderiv ℝ (bchCoord Xf) 0 Y l : selfAdjoint A) : A) - y := rfl
    have e₂ : (D - ContinuousLinearMap.id ℝ A) z = D z - z := rfl
    have hIz' : I • z = -(y * (a l : A)) := by rw [← hIz, neg_neg]
    rw [e₁, heq, e₂, smul_sub, hIz']
    noncomm_ring
  change ‖((T Y l : selfAdjoint A) : A)‖ ≤ (max C 0 + 1) * δ * ‖Y‖
  rw [hdiff]
  have hYl : ‖y‖ ≤ ‖Y‖ := norm_le_pi_norm Y l
  calc ‖-(I • (D - ContinuousLinearMap.id ℝ A) z) + y * ((a l : A) - 1)‖
      ≤ ‖(D - ContinuousLinearMap.id ℝ A) z‖ + ‖y‖ * ‖(a l : A) - 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
        rw [norm_neg, norm_smul, norm_I, one_mul]
    _ ≤ max C 0 * δ * ‖y‖ + ‖y‖ * δ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hδ l) (norm_nonneg _))
        exact ((D - ContinuousLinearMap.id ℝ A).le_opNorm z).trans (by rw [hz]; gcongr)
    _ = (max C 0 + 1) * δ * ‖y‖ := by ring
    _ ≤ (max C 0 + 1) * δ * ‖Y‖ := by gcongr

variable [AddGroup X] (e : ι → X)

/-- **At a critical point of a function invariant under a one-parameter group of gauge
transformations, the Hessian annihilates its direction.** Let `S` be a function of the fields,
invariant under the gauge transformations `exp (i t ω)` for all `t`, with `f(Y) = S(exp (i Y) W)`
analytic at `0` and `W` critical (`f′(0) = 0`). Then `f″(0) (D(W) ω) = 0`. -/
theorem fderiv_fderiv_twistField_gaugeDirection_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (S : (LatticeLink X ι → unitary A) → F)
    (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A)
    (hS : ∀ (t : ℝ) V, S (gaugeTransform LatticeLink.site (LatticeLink.target e)
      (expGauge ω t) V) = S V)
    (hf : AnalyticAt ℝ (fun Y ↦ S (twistField W Y)) 0)
    (hcrit : fderiv ℝ (fun Y ↦ S (twistField W Y)) 0 = 0) :
    fderiv ℝ (fderiv ℝ (fun Y ↦ S (twistField W Y))) 0 (gaugeDirection e W ω) = 0 := by
  set f : (LatticeLink X ι → selfAdjoint A) → F := fun Y ↦ S (twistField W Y) with hfdef
  set γ : ℝ → LatticeLink X ι → selfAdjoint A := fun t ↦ gaugeCoord e W (t • ω) with hγdef
  have hγ : HasDerivAt γ (gaugeDirection e W ω) 0 := hasDerivAt_gaugeCoord e W ω
  have hγ0 : γ 0 = 0 := by simp [γ, gaugeCoord_zero]
  -- the first derivative vanishes along the orbit
  have hvan : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ f (γ t) = 0 := by
    obtain ⟨Cb, rb, hCb, hrb, Hb⟩ := exists_hasFDerivAt_bchCoord (X := X) (ι := ι) (A := A)
    set δ₀ : ℝ := min (min rb 1) (1 / (2 * (Cb + 1))) with hδ₀
    have hδ₀pos : 0 < δ₀ := lt_min (lt_min hrb one_pos) (by positivity)
    have hγc : ContinuousAt γ 0 := hγ.continuousAt
    have hexp : ∀ l, ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖(selfAdjoint.expUnitary (γ t l) : A) - 1‖ < δ₀ := fun l ↦ by
      have hc : ContinuousAt (fun t ↦ ‖(selfAdjoint.expUnitary (γ t l) : A) - 1‖) 0 := by
        have h1 : ContinuousAt (fun t ↦ γ t l) 0 := (continuous_apply l).continuousAt.comp hγc
        have h2 : Continuous fun y : selfAdjoint A ↦ (selfAdjoint.expUnitary y : A) :=
          continuous_subtype_val.comp selfAdjoint.continuous_expUnitary
        exact ((h2.continuousAt.comp h1).sub continuousAt_const).norm
      refine hc.eventually (gt_mem_nhds ?_)
      simpa [hγ0, selfAdjoint.expUnitary_zero] using hδ₀pos
    have hπ : ∀ l, ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t l‖ < Real.pi := fun l ↦ by
      have h1 : ContinuousAt (fun t ↦ ‖γ t l‖) 0 :=
        ((continuous_apply l).continuousAt.comp hγc).norm
      refine h1.eventually (gt_mem_nhds ?_)
      simpa [hγ0] using Real.pi_pos
    have han : ∀ᶠ t in 𝓝 (0 : ℝ), AnalyticAt ℝ f (γ t) :=
      hγc.eventually (by rw [hγ0]; exact hf.eventually_analyticAt)
    filter_upwards [eventually_all.2 hexp, eventually_all.2 hπ, han,
      eventually_twistField_gaugeCoord e W ω] with t hts htπ htan hto
    set u := expGauge ω t
    -- the invariance in the chart: `f (arg (exp (i Y) exp (i γ t))) = f (Ad(u⁻¹) Y)` near `0`
    have hid : (fun Y ↦ f (bchCoord (γ t) Y)) =ᶠ[𝓝 0] fun Y ↦ f (frameConjInv u Y) := by
      have hY : ∀ l, ∀ᶠ Y in 𝓝 (0 : LatticeLink X ι → selfAdjoint A),
          ‖(selfAdjoint.expUnitary (Y l) : A) - 1‖ < 1 := fun l ↦ by
        have hc : ContinuousAt (fun Y : LatticeLink X ι → selfAdjoint A ↦
            ‖(selfAdjoint.expUnitary (Y l) : A) - 1‖) 0 := by
          have h2 : Continuous fun y : selfAdjoint A ↦ (selfAdjoint.expUnitary y : A) :=
            continuous_subtype_val.comp selfAdjoint.continuous_expUnitary
          exact ((h2.comp (continuous_apply l)).continuousAt.sub continuousAt_const).norm
        refine hc.eventually (gt_mem_nhds ?_)
        simp [selfAdjoint.expUnitary_zero]
      filter_upwards [eventually_all.2 hY] with Y hY
      have h2 : ∀ l, ‖((selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (γ t l) :
          unitary A) : A) - 1‖ < 2 := fun l ↦ by
        have e₁ : ((selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (γ t l) : unitary A) :
            A) - 1 = ((selfAdjoint.expUnitary (Y l) : A) - 1) *
              (selfAdjoint.expUnitary (γ t l) : A) +
                ((selfAdjoint.expUnitary (γ t l) : A) - 1) := by
          simp only [Submonoid.coe_mul]
          noncomm_ring
        rw [e₁]
        calc _ ≤ ‖((selfAdjoint.expUnitary (Y l) : A) - 1) *
                (selfAdjoint.expUnitary (γ t l) : A)‖ +
              ‖(selfAdjoint.expUnitary (γ t l) : A) - 1‖ := norm_add_le _ _
          _ < 1 + 1 := by
              rw [CStarRing.norm_mul_coe_unitary]
              exact add_lt_add (hY l) ((hts l).trans_le ((min_le_left _ _).trans
                (min_le_right _ _)))
          _ = 2 := by norm_num
      simp only [f]
      rw [twistField_bchCoord W h2, show twistField W (γ t) = _ from hto, twistField_gaugeTransform,
        hS]
    -- the derivatives at `0`
    obtain ⟨hB, hBn⟩ := Hb (γ t) fun l ↦ (hts l).trans_le ((min_le_left _ _).trans
      (min_le_left _ _))
    have hbch0 : bchCoord (γ t) 0 = γ t := by
      funext l
      simp [bchCoord, selfAdjoint.expUnitary_zero, argSelfAdjoint_expUnitary (htπ l)]
    have h₁ : HasFDerivAt (fun Y ↦ f (bchCoord (γ t) Y))
        ((fderiv ℝ f (γ t)).comp (fderiv ℝ (bchCoord (γ t)) 0)) 0 := by
      have hg : HasFDerivAt f (fderiv ℝ f (γ t)) (bchCoord (γ t) 0) := by
        rw [hbch0]
        exact htan.differentiableAt.hasFDerivAt
      exact HasFDerivAt.comp (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
        (F := LatticeLink X ι → selfAdjoint A) (G := F) (0 : LatticeLink X ι → selfAdjoint A) hg hB
    have h₂ : HasFDerivAt (fun Y ↦ f (frameConjInv u Y)) ((fderiv ℝ f 0).comp (frameConjInv u))
        0 := by
      have hg : HasFDerivAt f (fderiv ℝ f 0) (frameConjInv u 0) := by
        rw [map_zero]
        exact hf.differentiableAt.hasFDerivAt
      exact HasFDerivAt.comp (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
        (F := LatticeLink X ι → selfAdjoint A) (G := F) (0 : LatticeLink X ι → selfAdjoint A) hg
        (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
          (F := LatticeLink X ι → selfAdjoint A) (frameConjInv u))
    have h₃ : (fderiv ℝ f (γ t)).comp (fderiv ℝ (bchCoord (γ t)) 0) = 0 := by
      rw [h₁.unique (h₂.congr_of_eventuallyEq hid), hcrit, ContinuousLinearMap.zero_comp]
    -- the derivative of the composition of twists is within `1/2` of the identity
    have hK : ‖ContinuousLinearMap.id ℝ (LatticeLink X ι → selfAdjoint A) -
        fderiv ℝ (bchCoord (γ t)) 0‖ < 1 := by
      calc _ ≤ (Cb + 1) * δ₀ := hBn δ₀ hδ₀pos.le fun l ↦ (hts l).le
        _ ≤ (Cb + 1) * (1 / (2 * (Cb + 1))) := by gcongr; exact min_le_right _ _
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    refine ContinuousLinearMap.eq_zero_of_eq_comp_of_norm_lt_one
      (E := LatticeLink X ι → selfAdjoint A) (G := F) hK ?_
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, h₃, sub_zero]
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) 0 :=
    hf.fderiv.differentiableAt.hasFDerivAt
  ext w
  have hw := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := LatticeLink X ι → selfAdjoint A)
    (G := LatticeLink X ι → selfAdjoint A) (H := F) hf2 (hasFDerivAt_const (𝕜 := ℝ) w 0)
  have h := HasFDerivAt.apply_eq_zero_of_eventually_comp_eq_zero
    (E := LatticeLink X ι → selfAdjoint A) (G := F) hw hγ hγ0
    (hvan.mono fun t ht ↦ by rw [ht]; rfl)
  simpa using h

end Hessian

/-! ### The averaged fields and the contour variables along the tower -/

section Tower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

variable (A L N K) in
/-- **The loops of every level are within `r` of `1`**: for every level `i < K` and every link of
level `i`, the loops of the double-contour average of the field of level `i + 1` are within `r`
of `1`. -/
def TowerLoopsNear (r : ℝ) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) : Prop :=
  ∀ i < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, ∀ t ∈ loopIndex L,
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NeZero L] [NeZero N] in
/-- **The averaged fields of an analytic family are analytic** along the tower, at a parameter
where the loops of every level are within the radius of analyticity of the argument. -/
theorem analyticAt_coe_levelFieldN_of_arg {r : ℝ}
    (harg : ∀ {f : P → unitary A} {p₀ : P}, AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ →
      ‖(f p₀ : A) - 1‖ < r → AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {F : P → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀) (hU : TowerLoopsNear A L N K r (F p₀))
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    AnalyticAt ℝ (fun p ↦ (levelFieldN A L N K (F p) i c : A)) p₀ := by
  induction hi using Nat.decreasingInduction with
  | self => simpa only [levelFieldN_self] using hF c
  | of_succ i hiK ih =>
    have e (p : P) : levelFieldN A L N K (F p) i c = blockAverage (Pi.single · 1) L
        (levelFieldN A L N K (F p) (i + 1)) (torusBlockCenter L (towerSize L N i) c.site)
        c.dir := by
      rw [levelFieldN_succ _ hiK]
      rfl
    simp only [e]
    exact analyticAt_coe_blockAverage_of_arg _ harg L ih _ _ (hU i hiK c)

omit [NeZero L] [NeZero N] in
/-- **The contour variables of an analytic family are analytic.** -/
theorem analyticAt_coe_averageFrame_of_arg (o : List ι) {r : ℝ}
    (harg : ∀ {f : P → unitary A} {p₀ : P}, AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ →
      ‖(f p₀ : A) - 1‖ < r → AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {F : P → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀) (hU : TowerLoopsNear A L N K r (F p₀))
    {m : ℕ} (hm : m ≤ K) (x : ι → ZMod (towerSize L N K)) :
    AnalyticAt ℝ (fun p ↦ (averageFrame A L N K o (F p) m x : A)) p₀ := by
  induction m with
  | zero => simpa using analyticAt_const
  | succ m ih =>
    simp only [averageFrame_succ, Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ (ih (by omega))
    exact analyticAt_coe_pathHolonomy _
      (fun l ↦ analyticAt_coe_levelFieldN_of_arg harg hF hU (by omega) l) _ _

/-! ### The linearised objects at a background -/

variable (o : List ι) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

variable (ι A L N K) in
/-- The fluctuation fields of the finest torus: Lie-algebra fields on its links. -/
abbrev FineField := LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A

/-- **The right-trivialised averaged field of level `i`** of the twisted field `exp (i Y) U`:
`arg (Ū^i(exp (i Y) U) Ū^i(U)⁻¹)` on every link of level `i`. -/
noncomputable abbrev levelCoord (i : ℕ) (Y : FineField ι A L N K) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  levelCoordOfTower Unitary.openPartialHomeomorph (levelFieldN A L) U i Y

/-- **The linearised average of level `i` at the background `U`**: the derivatives at `Y = 0` of
the coordinates of the links of level `i`, one row `Q_i(U)(c) = d/dY (levelCoord U i Y c)|₀` per
link `c`. Where `levelCoord U i` is differentiable at `0` this is its derivative
(`hasFDerivAt_levelCoord`); a row reads only the coordinate of its own link, so a row is the
derivative of that coordinate even where another row is not differentiable (as
`stepAverageDeriv`). -/
noncomputable abbrev towerAverageDeriv (i : ℕ) :
    FineField ι A L N K →L[ℝ] LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  towerAverageDerivOfTower Unitary.openPartialHomeomorph (levelFieldN A L) U i

omit [NeZero L] [NeZero N] in
/-- **The rows of the linearised average of level `i`**: `Q_i(U) Y (c)` is the derivative of the
coordinate of `c` alone. -/
theorem towerAverageDeriv_apply_eq_fderiv_apply (i : ℕ) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    towerAverageDeriv U i Y c = fderiv ℝ (fun Y ↦ levelCoord U i Y c) 0 Y :=
  rfl

variable {U} in
/-- **Where the coordinates of level `i` are differentiable, `Q_i(U)` is their derivative.** -/
theorem hasFDerivAt_levelCoord {i : ℕ} (hU : DifferentiableAt ℝ (levelCoord U i) 0) :
    HasFDerivAt (levelCoord U i) (towerAverageDeriv U i) 0 :=
  hasFDerivAt_levelCoordOfTower Unitary.openPartialHomeomorph (levelFieldN A L) U i hU

/-- **The left-trivialised contour variables of depth `m`** of the twisted field:
`arg (W_m(U, x)⁻¹ W_m(exp (i Y) U, x))` at every site `x`. -/
noncomputable def contourCoord (m : ℕ) (Y : FineField ι A L N K) :
    (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
  fun x ↦ Unitary.argSelfAdjoint
    ((averageFrame A L N K o U m x)⁻¹ * averageFrame A L N K o (twistField U Y) m x)

/-- **The linearised contour gauge of depth `m` at the background `U`**: the derivative of
`contourCoord o U m` at `Y = 0`. -/
noncomputable def contourSliceDeriv (m : ℕ) :=
  fderiv ℝ (contourCoord o U m) 0

/-- **The coordinates of the averaged fields are analytic** at a background whose loops of every
level are within the radius `r` of analyticity of the argument. -/
theorem analyticAt_levelCoord {r : ℝ} (hr : 0 < r)
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U) {i : ℕ} (hi : i ≤ K) :
    AnalyticAt ℝ (levelCoord U i) 0 := by
  have hF : ∀ l, AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (twistField U Y l : A)) 0 :=
    fun l ↦ analyticAt_coe_twistField U l 0
  have hU0 : TowerLoopsNear A L N K r (twistField U (0 : FineField ι A L N K)) := by
    rwa [twistField_zero]
  change AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ fun c ↦ Unitary.argSelfAdjoint
    (levelFieldN A L N K (twistField U Y) i c * (levelFieldN A L N K U i c)⁻¹)) 0
  refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
  refine harg (f := fun Y ↦ levelFieldN A L N K (twistField U Y) i c *
    (levelFieldN A L N K U i c)⁻¹) ?_ ?_
  · simp only [Submonoid.coe_mul]
    exact (analyticAt_coe_levelFieldN_of_arg harg hF hU0 hi c).mul analyticAt_const
  · simp [twistField_zero, hr]

/-- **The contour coordinates are analytic** at a background whose loops of every level are
within the radius `r` of analyticity of the argument. -/
theorem analyticAt_contourCoord {r : ℝ} (hr : 0 < r)
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U) {m : ℕ} (hm : m ≤ K) :
    AnalyticAt ℝ (contourCoord o U m) 0 := by
  have hF : ∀ l, AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ (twistField U Y l : A)) 0 :=
    fun l ↦ analyticAt_coe_twistField U l 0
  have hU0 : TowerLoopsNear A L N K r (twistField U (0 : FineField ι A L N K)) := by
    rwa [twistField_zero]
  change AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ fun x ↦ Unitary.argSelfAdjoint
    ((averageFrame A L N K o U m x)⁻¹ * averageFrame A L N K o (twistField U Y) m x)) 0
  refine analyticAt_pi_iff.2 fun x ↦ AnalyticAt.of_coe_selfAdjoint ?_
  refine harg (f := fun Y ↦ (averageFrame A L N K o U m x)⁻¹ *
    averageFrame A L N K o (twistField U Y) m x) ?_ ?_
  · simp only [Submonoid.coe_mul]
    exact analyticAt_const.mul (analyticAt_coe_averageFrame_of_arg o harg hF hU0 hm x)
  · simp [twistField_zero, hr]

end Tower

/-! ### The plaquette action in the twist chart -/

section Action

variable {X ι A : Type*} [CStarAlgebra A] [Fintype X] [Fintype ι] [AddCommGroup X] [LinearOrder ι]
  (e : ι → X)

/-- **The plaquette action is analytic in the twist chart.** -/
theorem analyticAt_plaquetteAction_twistField (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) (W : LatticeLink X ι → unitary A)
    (Y₀ : LatticeLink X ι → selfAdjoint A) :
    AnalyticAt ℝ (fun Y ↦ plaquetteAction e τ P (twistField W Y)) Y₀ := by
  unfold plaquetteAction
  refine Finset.analyticAt_fun_sum _ fun p _ ↦ ?_
  have h := analyticAt_coe_pathHolonomy e (fun l ↦ analyticAt_coe_twistField W l Y₀) p.site
    (squareWord p)
  refine (τ.analyticAt _).comp (analyticAt_const.sub (h.congr (Eventually.of_forall fun Y ↦ ?_)))
  simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, squareWord]

omit [Fintype X] [Fintype ι] in
/-- **The plaquette action of a trace is gauge invariant.** -/
theorem plaquetteAction_gaugeTransform_of_trace (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (u : X → unitary A) (V : LatticeLink X ι → unitary A) :
    plaquetteAction e τ P (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) =
      plaquetteAction e τ P V := by
  unfold plaquetteAction
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy_gaugeTransform, ← Unitary.star_eq_inv]
  simp only [Submonoid.coe_mul, Unitary.coe_star]
  have hu : star (u p.site : A) * (u p.site : A) = 1 := Unitary.star_mul_self_of_mem (u p.site).2
  have hau : (u p.site : A) * star (u p.site : A) = 1 := Unitary.mul_star_self_of_mem (u p.site).2
  rw [show (1 : A) - (u p.site : A) * ((plaquetteHolonomy e V p : unitary A) : A) *
      star (u p.site : A) = (u p.site : A) * ((1 - ((plaquetteHolonomy e V p : unitary A) : A)) *
        star (u p.site : A)) by
      rw [sub_mul, one_mul, mul_sub, hau, ← mul_assoc],
    hτ, mul_assoc, hu, mul_one]

omit [Fintype X] [Fintype ι] in
/-- **ID-DL2 leaf (i) at a critical background of the action**: if `W` is a critical point of the
plaquette action of a trace in the twist chart, the Hessian there annihilates every gauge
direction `D(W) ω`. -/
theorem fderiv_fderiv_plaquetteAction_gaugeDirection_eq_zero [Finite X] [Finite ι] (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (W : LatticeLink X ι → unitary A)
    (hcrit : fderiv ℝ (fun Y ↦ plaquetteAction e τ P (twistField W Y)) 0 = 0)
    (ω : X → selfAdjoint A) :
    fderiv ℝ (fderiv ℝ (fun Y ↦ plaquetteAction e τ P (twistField W Y))) 0
      (gaugeDirection e W ω) = 0 := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite ι
  exact fderiv_fderiv_twistField_gaugeDirection_eq_zero e (plaquetteAction e τ P) W ω
    (fun _ V ↦ plaquetteAction_gaugeTransform_of_trace e τ hτ P _ V)
    (analyticAt_plaquetteAction_twistField e τ P W 0) hcrit

end Action

/-! ### The leaves of ID-DL2 at a background of the tower -/

section Leaves

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **ID-DL2 leaves (ii) and (iii) at a background.** There is `r > 0` such that at every
background `U` whose loops of every level are within `r` of `1`, for every depth `m ≤ K` and every
generator `ω` vanishing at the roots of depth `m`:

* `Q_{K-m}(U) D(U) ω = 0`: the gauge directions fixing the roots are in the kernel of the
  linearised average of level `K - m`;
* `σ_m(U) D(U) ω = -ω`: on them the linearised contour gauge of depth `m` is minus the identity,
  for every ordering `o` of the directions. -/
theorem exists_towerAverageDeriv_gaugeDirection_and_contourSliceDeriv :
    ∃ r > 0, ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r U → ∀ {m : ℕ}, m ≤ K →
      ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ x ∈ towerRoots L N K m, ω x = 0) →
        towerAverageDeriv U (K - m) (gaugeDirection (Pi.single · 1) U ω) = 0 ∧
        ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
          contourSliceDeriv o U m (gaugeDirection (Pi.single · 1) U ω) = -ω := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint
    (P := FineField ι A L N K) (A := A)
  refine ⟨r, hr, fun U hU m hm ω hω ↦ ?_⟩
  have hroot (t : ℝ) : ∀ x ∈ towerRoots L N K m, expGauge ω t x = 1 := fun x hx ↦ by
    simp [expGauge, hω x hx, selfAdjoint.expUnitary_zero]
  have hD := hasDerivAt_gaugeCoord (Pi.single · (1 : ZMod (towerSize L N K))) U ω
  have hγ0 : gaugeCoord (Pi.single · (1 : ZMod (towerSize L N K))) U ((0 : ℝ) • ω) = 0 := by
    rw [zero_smul, gaugeCoord_zero]
  refine ⟨?_, fun o ho ho' ↦ ?_⟩
  · -- (ii): the averaged field of level `K - m` does not move along the orbit
    have hQ : HasFDerivAt (levelCoord U (K - m)) (towerAverageDeriv U (K - m)) 0 :=
      hasFDerivAt_levelCoord (analyticAt_levelCoord U hr harg hU (Nat.sub_le K m)).differentiableAt
    refine HasFDerivAt.apply_eq_zero_of_eventually_comp_eq_zero (E := FineField ι A L N K)
      (G := LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A) hQ hD hγ0 ?_
    filter_upwards [eventually_twistField_gaugeCoord (Pi.single · 1) U ω] with t ht
    funext c
    change Unitary.argSelfAdjoint
      (levelFieldN A L N K (twistField U (gaugeCoord (Pi.single · 1) U (t • ω)))
        (K - m) c * (levelFieldN A L N K U (K - m) c)⁻¹) = 0
    simp only [ht, levelFieldN_gaugeTransform _ U (Nat.sub_le K m),
      gaugeTransform_apply, levelGaugeN_eq_one_of_forall_towerRoots hm (hroot t), one_mul,
      inv_one, mul_one, mul_inv_cancel, Unitary.argSelfAdjoint_one]
  · -- (iii): the contour variables move by the frame at `x` alone
    have hσ : HasFDerivAt (contourCoord o U m) (contourSliceDeriv o U m) 0 :=
      (analyticAt_contourCoord o U hr harg hU hm).differentiableAt.hasFDerivAt
    have hπ : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • ω x‖ < Real.pi := fun x ↦ by
      have hc : ContinuousAt (fun t : ℝ ↦ ‖t • ω x‖) 0 :=
        (continuous_id.smul continuous_const).norm.continuousAt
      exact hc.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
    have h₂ : HasDerivAt (fun t : ℝ ↦ contourCoord o U m (gaugeCoord (Pi.single · 1) U (t • ω)))
        (-ω) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(t • ω)) (-ω) 0 := by
        have h := (hasDerivAt_id (0 : ℝ)).smul_const (-ω)
        simp only [id, one_smul, smul_neg] at h
        exact h
      refine HasDerivAt.congr_of_eventuallyEq (𝕜 := ℝ)
        (F := (ι → ZMod (towerSize L N K)) → selfAdjoint A) hlin ?_
      filter_upwards [eventually_twistField_gaugeCoord (Pi.single · 1) U ω,
        eventually_all.2 hπ] with t ht htπ
      funext x
      simp only [contourCoord, ht, averageFrame_gaugeTransform o ho ho' _ U hm,
        levelGaugeN_eq_one_of_forall_towerRoots hm (hroot t), one_mul, ← mul_assoc,
        inv_mul_cancel, expGauge, expUnitary_inv, Pi.neg_apply, Pi.smul_apply]
      have hx : ‖-(t • ω x)‖ < Real.pi := by rw [norm_neg]; exact htπ x
      rw [argSelfAdjoint_expUnitary hx]
    have hσ' : HasFDerivAt (contourCoord o U m) (contourSliceDeriv o U m)
        (gaugeCoord (Pi.single · (1 : ZMod (towerSize L N K))) U ((0 : ℝ) • ω)) := by
      rw [hγ0]
      exact hσ
    have hcomp := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
      (E := (ι → ZMod (towerSize L N K)) → selfAdjoint A) (0 : ℝ) hσ' hD
    exact hcomp.unique h₂

/-- **ID-DL2 leaf (i) at a background of the tower**: there is `r > 0` such that at every
background `U` whose loops of every level are within `r` of `1` and which is a critical point of
the plaquette action of a trace on the constraint `Ū^{K-m} = Ū^{K-m}(U)`, with multipliers
`φ_c` on the coarse links (the Lagrange condition in the twist chart), the Hessian of the
Lagrangian annihilates the gauge directions `D(U) ω` of the generators vanishing at the roots of
depth `m`. -/
theorem exists_fderiv_fderiv_lagrangian_gaugeDirection_eq_zero (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)) :
    ∃ r > 0, ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      TowerLoopsNear A L N K r U → ∀ {m : ℕ}, m ≤ K →
      ∀ φ : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A →L[ℝ] ℝ,
        fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) -
          ∑ c, φ c (levelCoord U (K - m) Y c)) 0 = 0 →
        ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
          (∀ x ∈ towerRoots L N K m, ω x = 0) →
          fderiv ℝ (fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) -
            ∑ c, φ c (levelCoord U (K - m) Y c))) 0 (gaugeDirection (Pi.single · 1) U ω) = 0 := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_analyticAt_coe_argSelfAdjoint
    (P := FineField ι A L N K) (A := A)
  refine ⟨r, hr, fun U hU m hm φ hcrit ω hω ↦ ?_⟩
  set S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℝ := fun V ↦
    plaquetteAction (Pi.single · 1) τ P V - ∑ c, φ c (Unitary.argSelfAdjoint
      (levelFieldN A L N K V (K - m) c * (levelFieldN A L N K U (K - m) c)⁻¹)) with hSdef
  have hS : ∀ (t : ℝ) V, S (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (expGauge ω t) V) = S V := fun t V ↦ by
    have hroot : ∀ x ∈ towerRoots L N K m, expGauge ω t x = 1 := fun x hx ↦ by
      simp [expGauge, hω x hx, selfAdjoint.expUnitary_zero]
    simp only [S, plaquetteAction_gaugeTransform_of_trace _ τ hτ, levelFieldN_gaugeTransform _ V
      (Nat.sub_le K m)]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [gaugeTransform_apply, levelGaugeN_eq_one_of_forall_towerRoots hm hroot,
      levelGaugeN_eq_one_of_forall_towerRoots hm hroot, one_mul, inv_one, mul_one]
  have hlev := analyticAt_levelCoord U hr harg hU (Nat.sub_le K m)
  have hΛ : AnalyticAt ℝ (fun Y ↦ ∑ c, φ c (levelCoord U (K - m) Y c)) 0 := by
    refine Finset.analyticAt_fun_sum _ fun c _ ↦ ?_
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := selfAdjoint A) (F := ℝ) (φ c) _).comp
      ((analyticAt_pi_iff.1 hlev) c)
  have hf : AnalyticAt ℝ (fun Y ↦ S (twistField U Y)) 0 :=
    (analyticAt_plaquetteAction_twistField _ τ P U 0).sub hΛ
  exact fderiv_fderiv_twistField_gaugeDirection_eq_zero _ S U ω hS hf hcrit

end Leaves

end LatticeGauge
