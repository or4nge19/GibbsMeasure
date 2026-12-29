/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Act

/-!
# Landau gauge fixing near the flat field

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Theorem 2 (p. 83), at the flat background `U₀ = 1`, on the torus
`(ℤ/L^k N)^ι` with all the domains equal to the torus (`Ω_j = T`, `j ≤ k`): every configuration
`exp (i Z)` near `1` has exactly one gauge transform near `1`, by a gauge transformation
`u = exp (i ω)` whose generator has vanishing `k`-step block means, which is in the Landau gauge.

**Objects.**
* The gauge transform `U^{u⁻¹}`, `U^{u⁻¹}(x, x′) = u(x)⁻¹ U(x, x′) u(x′)` (CMP 99, (1.29)), in
  exponential coordinates: `coarseGaugeChart (-ω) Z` (`-i log (e^{-i ω(x)} e^{i Z} e^{i ω(x′)})`;
  near the flat field its exponential is the gauge transform,
  `eventually_expField_coarseGaugeChart`).
* The restriction (1.29) on the gauge transformations, `(\overline{R₀ u})^k = 1` on the coarse
  sites: at `U₀ = 1` its linear part is the `k`-step block mean `Q′_k ω`
  (`Abelian.iterSiteAverage`; CMP 99 (1985), 389, (3.18)–(3.19)). Here `Q′_k ω = 0` exactly: the
  generators are `ω = E c`, `E` a basis matrix of `ker Q′_k` (`Matrix.kerBasis`). Bałaban's
  restriction is on the nonlinear transported averages of gauge transformations of CMP 98 (1985),
  §C, (78)–(80), whose linear part at `U₀ = 1` is `Q′_k ω`; here the constraint is imposed on the
  generators, `Q′_k ω = 0`, and the nonlinear form (78)–(80) is owed.
* The Landau gauge (1.27), (1.38): `R ∂* A = 0`, `R` the orthogonal projection onto `Δ N(Q′_k)`,
  coordinatewise for `A`-valued fields: `matrixAct F A = 0` with
  `F = Matrix.landauGaugeMatrix G Q′_k` (`G` the gradient); in real coordinates this is
  `Abelian.IsLineLandauGauge` (`matrixAct_landauGaugeMatrix_eq_zero_iff`).

**Theorem** (`exists_landauGaugeFixing`). There is `ψ`, analytic at `0` with `ψ 0 = 0`, such that
for `Z` near `0` the generators `ω = E ψ(Z)` put `exp (i Z)` in the Landau gauge, and near
`(0, 0)` these are the only ones. The derivative of the gauge condition in `c` at the flat field
is `Kᵀ K`, `K = Gᵀ G E` (`hasFDerivAt_coarseGaugeChart_zero`), invertible because a potential with
zero gradient and zero block means vanishes.

**Differences from the quoted statement.** Theorem 2 is for a regular background `U₀`, nested
domains `Ω_j`, the axial gauge `Ax_k` as preliminary gauge, and gives the bounds (1.36)–(1.39) with
constants depending on `d` and `L` only. Here `U₀ = 1`, `Ω_j = T`, any small configuration, and the
neighbourhoods are those of the implicit function theorem: they depend on the volume. The
volume-uniform bounds need the sup-norm bounds of `G′ = (Δ + Q′* a Q′)⁻¹` and `H′` of CMP 99
(1985), 389, Theorems 3.1–3.3, which are not formalized here.
-/

@[expose] public section

open Filter Topology Complex NormedSpace Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The derivative of the link chart at the flat field -/

section LinkChart

theorem hasFDerivAt_exp_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : E →L[ℂ] A) (c : ℂ) : HasFDerivAt (fun p ↦ exp (c • π p)) (c • π) 0 := by
  have h0 : HasFDerivAt (exp : A → A) (1 : A →L[ℂ] A) ((c • π) 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact (h0.comp (0 : E) (c • π).hasFDerivAt).congr_fderiv (by ext v; simp)

/-- **The link chart at the flat field**: `linkChart a z a′ = a + z - a′` to first order. -/
theorem hasFDerivAt_linkChart_zero :
    HasFDerivAt (fun p : A × A × A ↦ linkChart p.1 p.2.1 p.2.2)
      (ContinuousLinearMap.fst ℂ A (A × A) +
        (ContinuousLinearMap.fst ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A)) -
        (ContinuousLinearMap.snd ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A))) 0 := by
  set π₁ := ContinuousLinearMap.fst ℂ A (A × A)
  set π₂ := (ContinuousLinearMap.fst ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A))
  set π₃ := (ContinuousLinearMap.snd ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A))
  have h₁ := hasFDerivAt_exp_smul_zero π₁ I
  have h₂ := hasFDerivAt_exp_smul_zero π₂ I
  have h₃ := hasFDerivAt_exp_smul_zero π₃ (-I)
  have hc : HasFDerivAt (fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2)
      (I • π₁ + I • π₂ - I • π₃) 0 := by
    have h := (h₁.mul' h₂).mul' h₃
    have e : (fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2) =
        (fun p ↦ exp (I • π₁ p)) * (fun p ↦ exp (I • π₂ p)) * (fun p ↦ exp ((-I) • π₃ p)) := by
      funext p
      simp [conjExp, π₁, π₂, π₃, neg_smul]
    rw [e]
    convert h using 1
    ext v <;> simp [π₁, π₂, π₃, neg_smul, sub_eq_add_neg]
  have hl : HasFDerivAt (localLog ℂ A) (ContinuousLinearMap.id ℂ A) (conjExp 0 0 0) := by
    rw [conjExp_zero]
    exact (localLog_spec ℂ A).2.2.1
  have h := ((hl.comp (0 : A × A × A) hc).const_smul I).neg
  convert h using 1
  · funext p
    simp [linkChart, Function.comp_def]
  · ext v <;> simp [π₁, π₂, π₃, smul_smul, sub_eq_add_neg]

end LinkChart

/-! ### The derivative of the gauge chart at the flat field -/

section GaugeChart

variable [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

variable (A M) in
/-- The derivative of the gauge chart at the flat field:
`(ω, Z) ↦ (l ↦ ω (l.site) + Z l - ω (l.target))`. -/
noncomputable def gaugeChartDeriv :
    (((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A)) →L[ℂ]
      (LatticeLink (ι → ZMod M) ι → A) :=
  ContinuousLinearMap.pi fun c ↦
    (ContinuousLinearMap.fst ℂ A (A × A) +
        (ContinuousLinearMap.fst ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A)) -
        (ContinuousLinearMap.snd ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A))).comp
      (coarseLinkTriple A c)

omit [Fintype ι] [NeZero M] in
theorem gaugeChartDeriv_apply (p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A))
    (c : LatticeLink (ι → ZMod M) ι) :
    gaugeChartDeriv A M p c = p.1 c.site + p.2 c - p.1 (c.target (Pi.single · 1)) := by
  simp [gaugeChartDeriv, coarseLinkTriple]

omit [Fintype ι] in
/-- **The gauge chart at the flat field** is, to first order, `ω (x) + Z - ω (x′)`. -/
theorem hasFDerivAt_coarseGaugeChart_zero [Finite ι] :
    HasFDerivAt (fun p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) ↦
      coarseGaugeChart p.1 p.2) (gaugeChartDeriv A M) 0 := by
  have := Fintype.ofFinite ι
  apply hasFDerivAt_pi''
  intro c
  have h0 : HasFDerivAt (fun q : A × A × A ↦ linkChart q.1 q.2.1 q.2.2)
      (ContinuousLinearMap.fst ℂ A (A × A) +
        (ContinuousLinearMap.fst ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A)) -
        (ContinuousLinearMap.snd ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A)))
      (coarseLinkTriple A c 0) := by
    rw [map_zero]
    exact hasFDerivAt_linkChart_zero
  refine (h0.comp (0 : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A))
    (coarseLinkTriple A c).hasFDerivAt).congr_fderiv ?_
  ext p <;> simp [gaugeChartDeriv]

/-- The gradient of an `A`-valued potential is the real gradient matrix acting coordinatewise. -/
theorem matrixAct_toMatrix'_gradient (ω : (ι → ZMod M) → A) :
    matrixAct (LinearMap.toMatrix' (Abelian.gradient (X := ι → ZMod M) (Pi.single · 1))) ω =
      fun c ↦ ω (c.target (Pi.single · 1)) - ω c.site := by
  funext c
  simp only [matrixAct_apply, LinearMap.toMatrix'_apply, Abelian.gradient_apply]
  simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply]

end GaugeChart

/-! ### Landau gauge fixing -/

section Fixing

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

open Abelian

variable (ι L N) in
/-- The `k`-step block means `Q′_k` as a real matrix. -/
noncomputable abbrev siteMeanMatrix (k : ℕ) : Matrix (ι → ZMod N) (ι → ZMod (towerSize L N k)) ℝ :=
  LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)

variable (ι L N) in
/-- The gradient on `(ℤ/L^k N)^ι` as a real matrix. -/
noncomputable abbrev towerGradientMatrix (k : ℕ) :
    Matrix (LatticeLink (ι → ZMod (towerSize L N k)) ι) (ι → ZMod (towerSize L N k)) ℝ :=
  LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (Pi.single · 1))

variable (ι L N) in
/-- The coordinates of the generators with vanishing `k`-step block means. -/
abbrev MeanFreeIndex (k : ℕ) : Type :=
  Fin (Module.finrank ℝ (LinearMap.ker (siteMeanMatrix ι L N k).mulVecLin))

theorem siteMeanMatrix_mul_kerBasis (k : ℕ) :
    siteMeanMatrix ι L N k * kerBasis (siteMeanMatrix ι L N k) = 0 := by
  ext z j
  have h := mulVec_kerBasis_mulVec (siteMeanMatrix ι L N k) (Pi.single j 1)
  have e : (siteMeanMatrix ι L N k * kerBasis (siteMeanMatrix ι L N k)) z j =
      (siteMeanMatrix ι L N k *ᵥ (kerBasis (siteMeanMatrix ι L N k) *ᵥ Pi.single j 1)) z := by
    rw [mulVec_mulVec, mulVec_single, MulOpposite.op_one, one_smul]
    rfl
  rw [e, h]
  rfl

/-- **The generators `E c` have vanishing `k`-step block means.** -/
theorem matrixAct_siteMeanMatrix_kerBasis (k : ℕ) (c : MeanFreeIndex ι L N k → A) :
    matrixAct (siteMeanMatrix ι L N k) (matrixAct (kerBasis (siteMeanMatrix ι L N k)) c) = 0 := by
  rw [← matrixAct_mul, siteMeanMatrix_mul_kerBasis, zero_matrixAct]

/-- **The Landau gauge of an `A`-valued field, coordinatewise**: `matrixAct F W = 0` iff every
real coordinate `φ ∘ W` is in the Landau gauge of the `k`-step block means. -/
theorem matrixAct_landauGaugeMatrix_eq_zero_iff (k : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    matrixAct (landauGaugeMatrix (towerGradientMatrix ι L N k) (siteMeanMatrix ι L N k)) W = 0 ↔
      ∀ φ : A →L[ℝ] ℝ, IsLineLandauGauge L N k (fun l ↦ φ (W l)) := by
  have hφ (φ : A →L[ℝ] ℝ) :
      (fun j ↦ φ (matrixAct (landauGaugeMatrix (towerGradientMatrix ι L N k)
        (siteMeanMatrix ι L N k)) W j)) =
      landauGaugeMatrix (towerGradientMatrix ι L N k) (siteMeanMatrix ι L N k) *ᵥ
        (fun l ↦ φ (W l)) := by
    funext j
    rw [matrixAct_apply, map_sum]
    simp [mulVec, dotProduct, map_smul]
  have hGauge (φ : A →L[ℝ] ℝ) := landauGaugeMatrix_mulVec_eq_zero_iff
    (G := towerGradientMatrix ι L N k) (Q' := siteMeanMatrix ι L N k)
    (x := fun l ↦ φ (W l))
  simp only [conjTranspose_eq_transpose_of_trivial, star_trivial] at hGauge
  constructor
  · intro h φ
    rw [isLineLandauGauge_iff, ← hGauge φ, ← hφ, h]
    funext j
    simp
  · intro h
    funext j
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
    have h' : φ (matrixAct (landauGaugeMatrix (towerGradientMatrix ι L N k)
        (siteMeanMatrix ι L N k)) W j) = (landauGaugeMatrix (towerGradientMatrix ι L N k)
          (siteMeanMatrix ι L N k) *ᵥ (fun l ↦ φ (W l))) j := congrFun (hφ φ) j
    have h₀ := (isLineLandauGauge_iff k _).1 (h φ)
    rw [← hGauge φ] at h₀
    rw [h', h₀]
    rfl

variable (L N) in
/-- **The gauge condition**: the Landau gauge of the gauge transform of `exp (i Z)` by the
generators `E c` (`E` a basis matrix of `ker Q′_k`), as a function of `(Z, c)`. -/
noncomputable def landauGaugeCondition (k : ℕ)
    (p : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) × (MeanFreeIndex ι L N k → A)) :
    MeanFreeIndex ι L N k → A :=
  matrixAct (landauGaugeMatrix (towerGradientMatrix ι L N k) (siteMeanMatrix ι L N k))
    (coarseGaugeChart (-matrixAct (kerBasis (siteMeanMatrix ι L N k)) p.2) p.1)

theorem isInvertible_matrixActCLM {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ)
    (hX : IsUnit X.det) : (matrixActCLM ℂ X : (n → A) →L[ℂ] (n → A)).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (matrixActCLM ℂ X) (matrixActCLM ℂ X⁻¹)
    (fun v ↦ by
      simp only [matrixActCLM_apply]
      rw [← matrixAct_mul, nonsing_inv_mul _ hX, one_matrixAct])
    (fun v ↦ by
      simp only [matrixActCLM_apply]
      rw [← matrixAct_mul, mul_nonsing_inv _ hX, one_matrixAct]), rfl⟩

/-- The kernel `K = Gᵀ G E` of the Landau gauge of the `k`-step block means is injective: a
potential with zero gradient and zero block means vanishes. -/
theorem injective_mulVec_towerLandauBasis (k : ℕ) :
    Function.Injective ((towerGradientMatrix ι L N k)ᵀ * towerGradientMatrix ι L N k *
      kerBasis (siteMeanMatrix ι L N k)).mulVec :=
  injective_mulVec_transpose_mul_mul_kerBasis (isAveragedComplex_iterLineAverage k).eq_zero

/-- **The derivative of the gauge condition at the flat field** in the generators is `Kᵀ K`,
`K = Gᵀ G E`. -/
theorem hasFDerivAt_landauGaugeCondition_zero (k : ℕ) :
    HasFDerivAt (landauGaugeCondition (ι := ι) (A := A) L N k)
      ((matrixActCLM ℂ (landauGaugeMatrix (towerGradientMatrix ι L N k) (siteMeanMatrix ι L N k)))
        ∘L gaugeChartDeriv A (towerSize L N k) ∘L
          (((-matrixActCLM ℂ (kerBasis (siteMeanMatrix ι L N k))) ∘L
            ContinuousLinearMap.snd ℂ _ _).prod (ContinuousLinearMap.fst ℂ _ _))) 0 := by
  set T : ((LatticeLink (ι → ZMod (towerSize L N k)) ι → A) × (MeanFreeIndex ι L N k → A)) →L[ℂ]
      (((ι → ZMod (towerSize L N k)) → A) × (LatticeLink (ι → ZMod (towerSize L N k)) ι → A)) :=
    ((-matrixActCLM ℂ (kerBasis (siteMeanMatrix ι L N k))) ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (ContinuousLinearMap.fst ℂ _ _) with hT
  have h1 : HasFDerivAt (fun q : ((ι → ZMod (towerSize L N k)) → A) ×
      (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦ coarseGaugeChart q.1 q.2)
      (gaugeChartDeriv A (towerSize L N k)) (T 0) := by
    rw [map_zero]
    exact hasFDerivAt_coarseGaugeChart_zero
  have h2 := (matrixActCLM ℂ (landauGaugeMatrix (towerGradientMatrix ι L N k)
    (siteMeanMatrix ι L N k))).hasFDerivAt.comp 0 (h1.comp 0 T.hasFDerivAt)
  exact h2

theorem landauGaugeCondition_zero (k : ℕ) : landauGaugeCondition (ι := ι) (A := A) L N k 0 = 0 := by
  simp [landauGaugeCondition, coarseGaugeChart_zero_zero, matrixAct_zero]

/-- The partial derivative in the generators at the flat field is `matrixAct (Kᵀ K)`. -/
theorem landauGaugeCondition_deriv_inr (k : ℕ) (c : MeanFreeIndex ι L N k → A) :
    fderiv ℂ (landauGaugeCondition (ι := ι) (A := A) L N k) 0 (0, c) =
      matrixAct (((towerGradientMatrix ι L N k)ᵀ * towerGradientMatrix ι L N k *
        kerBasis (siteMeanMatrix ι L N k))ᵀ * ((towerGradientMatrix ι L N k)ᵀ *
          towerGradientMatrix ι L N k * kerBasis (siteMeanMatrix ι L N k))) c := by
  rw [(hasFDerivAt_landauGaugeCondition_zero k).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', matrixActCLM_apply]
  have hg : gaugeChartDeriv A (towerSize L N k)
      ((-matrixActCLM ℂ (kerBasis (siteMeanMatrix ι L N k))) c, 0) =
      matrixAct (towerGradientMatrix ι L N k)
        (matrixAct (kerBasis (siteMeanMatrix ι L N k)) c) := by
    funext l
    rw [gaugeChartDeriv_apply, matrixAct_toMatrix'_gradient]
    simp [matrixActCLM_apply]
    abel
  rw [hg, ← matrixAct_mul, ← matrixAct_mul, landauGaugeMatrix_eq_transpose]
  congr 1
  simp only [Matrix.mul_assoc]

/-- **Landau gauge fixing near the flat field** (T. Bałaban, CMP 99 (1985), 75, Theorem 2, at
`U₀ = 1` with `Ω_j = T`): there is `ψ`, analytic at `0`, `ψ 0 = 0`, such that for `Z` near `0`
the generators `ω = E ψ(Z)`, which have vanishing `k`-step block means
(`matrixAct_siteMeanMatrix_kerBasis`), put the gauge transform `coarseGaugeChart (-ω) Z` of
`exp (i Z)` in the Landau gauge (`matrixAct_landauGaugeMatrix_eq_zero_iff`); near `(0, 0)` these
are the only generators doing so. The neighbourhoods depend on the volume. -/
theorem exists_landauGaugeFixing (k : ℕ) :
    ∃ ψ : (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) → (MeanFreeIndex ι L N k → A),
      ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ Z in 𝓝 0, landauGaugeCondition L N k (Z, ψ Z) = 0) ∧
      ∀ᶠ p in 𝓝 0, landauGaugeCondition L N k p = 0 ↔ ψ p.1 = p.2 := by
  set K := (towerGradientMatrix ι L N k)ᵀ * towerGradientMatrix ι L N k *
    kerBasis (siteMeanMatrix ι L N k) with hK
  have hpos : (Kᵀ * K).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self K (injective_mulVec_towerLandauBasis k)
  have hinv := isInvertible_matrixActCLM (A := A) (Kᵀ * K) hpos.det_pos.ne'.isUnit
  have han : AnalyticAt ℂ (landauGaugeCondition (ι := ι) (A := A) L N k) 0 := by
    set T : ((LatticeLink (ι → ZMod (towerSize L N k)) ι → A) × (MeanFreeIndex ι L N k → A))
        →L[ℂ] (((ι → ZMod (towerSize L N k)) → A) ×
          (LatticeLink (ι → ZMod (towerSize L N k)) ι → A)) :=
      ((-matrixActCLM ℂ (kerBasis (siteMeanMatrix ι L N k))) ∘L ContinuousLinearMap.snd ℂ _ _).prod
        (ContinuousLinearMap.fst ℂ _ _)
    have h1 : AnalyticAt ℂ (fun q : ((ι → ZMod (towerSize L N k)) → A) ×
        (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ↦ coarseGaugeChart q.1 q.2) (T 0) := by
      rw [map_zero]
      exact analyticAt_coarseGaugeChart
    exact ((matrixActCLM ℂ (landauGaugeMatrix (towerGradientMatrix ι L N k)
      (siteMeanMatrix ι L N k))).analyticAt _).comp (h1.comp (T.analyticAt 0))
  have hinr : fderiv ℂ (landauGaugeCondition (ι := ι) (A := A) L N k) 0 ∘L
      ContinuousLinearMap.inr ℂ _ _ = matrixActCLM ℂ (Kᵀ * K) := by
    ext1 c
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      landauGaugeCondition_deriv_inr, matrixActCLM_apply]
  obtain ⟨ψ, hψ0, hψan, -, hψeq, hψuniq⟩ := han.exists_implicitFunction (by rw [hinr]; exact hinv)
  refine ⟨ψ, hψ0, hψan, ?_, ?_⟩
  · filter_upwards [hψeq] with Z hZ
    rw [hZ, landauGaugeCondition_zero]
  · filter_upwards [hψuniq] with p hp
    rw [landauGaugeCondition_zero] at hp
    exact hp

end Fixing

end LatticeGauge
