/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Matrix
public import Mathlib.Algebra.Lie.Classical

/-!
# The exponential mean of complex matrices of determinant `1` in `sl(n, ℂ)`

T. Bałaban, CMP 109 (1987), (0.10) for `G = SU(n)`: `Gᶜ = SL(n, ℂ)` and the logarithms of the
mean take values in `𝔤ᶜ = sl(n, ℂ)`, Mathlib's `LieAlgebra.SpecialLinear.sl n ℂ` (the traceless
matrices). For the complex `n × n` matrices with the `L²` operator norm (scope
`Matrix.Norms.L2Operator`):

* `Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl`: for all small `r`, an exponential
  barycenter within `r` of a family of determinant `1` is a barycenter in `sl(n, ℂ)`: if
  `U j = exp (X j) V`, then `exp (tr (X j)) det V = 1` (`Matrix.det_exp`), the small traces are
  all equal (`exp` is injective on the strip `|im| < π`) and sum to `tr (∑ j, X j) = 0`;
* `Matrix.eventually_lieExpMean_sl_eq`, `Matrix.eventually_lieExpMean_sl_eq_lieExpMean_top`: for
  all small `r`, the mean in `sl(n, ℂ)` of a family of determinant `1` with a barycenter `V`
  within `r` is `V`, and it is the mean at `⊤` (the barycenters within `r` are unique,
  `NormedSpace.eventually_isExpBarycenter_unique`);
* `Matrix.eventually_mem_lieExpMeanDomain_sl`: near the diagonal, every family of determinant `1`
  lies in the domain of the mean in `sl(n, ℂ)` (in the ambient topology the domain is not a
  neighbourhood of the diagonal: a barycenter in `sl(n, ℂ)` forces equal determinants);
* `Matrix.eventually_analyticAt_expBarycenter_and_lieExpMean_sl_eq`: near the diagonal the mean in
  `sl(n, ℂ)` of a family of determinant `1` is `expBarycenter r`, which is analytic on the
  ambient space: the mean is the restriction to `SL(n, ℂ)^ι` of an analytic function;
* `Matrix.eventually_lieExpMean_sl_mem_specialUnitaryGroup`: (0.9), near the diagonal the mean of
  a family of `SU(n)` is in `SU(n)`; `Matrix.eventually_lieExpMean_sl_mul_mul`: (0.6) for
  `u, v ∈ SU(n)`; `Matrix.eventually_lieExpMean_sl_star`: (0.5) on `SU(n)` families;
  `Matrix.exists_lieExpMean_sl_exp`: (0.8) for traceless exponents. Permutation invariance (0.7)
  is `NormedSpace.lieExpMean_comp_equiv` for every `𝔤`.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Small barycenters of matrices of determinant `1` are barycenters in `sl(n, ℂ)`**: for every
sufficiently small `r`, an exponential barycenter within `r` of a family of complex matrices of
determinant `1` is a barycenter within `r` in `LieAlgebra.SpecialLinear.sl n ℂ`, the generators
`X j` being traceless. -/
theorem eventually_isExpBarycenter_isLieExpBarycenter_sl [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
      (∀ j, (U j).det = 1) → IsExpBarycenter r U V →
        IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r U V := by
  have htr : Continuous fun X : Matrix n n ℂ ↦ X.trace :=
    (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
  have h0 : Tendsto (fun X : Matrix n n ℂ ↦ X.trace) (𝓝 0) (𝓝 0) := by
    simpa using htr.tendsto 0
  obtain ⟨r₁, hr₁, htr₁⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos))
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr U V hU hV
  obtain ⟨X, hX, hUV, hs⟩ := hV
  have hsmall (j : ι) : ‖(X j).trace‖ < Real.pi := by
    have := htr₁ (y := X j) (by simpa using (hX j).trans hr.2)
    simpa using this
  have him (j : ι) : |((X j).trace).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (hsmall j)
  have hdet (j : ι) : Complex.exp (X j).trace * V.det = 1 := by
    have h := hU j
    rwa [hUV j, det_mul, det_exp, ← Complex.exp_eq_exp_ℂ] at h
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have heq (j : ι) : (X j).trace = (X j₀).trace := by
    have hV0 : V.det ≠ 0 := right_ne_zero_of_mul_eq_one (hdet j₀)
    have h : Complex.exp (X j).trace = Complex.exp (X j₀).trace :=
      mul_right_cancel₀ hV0 ((hdet j).trans (hdet j₀).symm)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 (him j)).1])
      ((le_abs_self _).trans (him j).le) (by linarith [(abs_lt.1 (him j₀)).1])
      ((le_abs_self _).trans (him j₀).le) h
  have hzero : (X j₀).trace = 0 := by
    have h := congrArg Matrix.trace hs
    rw [trace_sum, trace_zero, Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨X, fun j ↦ ?_, hX, hUV, hs⟩
  change X j ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [LinearMap.mem_ker, traceLinearMap_apply, heq j, hzero]

/-- **The mean in `sl(n, ℂ)` of a family of determinant `1`** is, for every sufficiently small
`r`, its barycenter within `r`: such a barycenter is in `sl(n, ℂ)`
(`eventually_isExpBarycenter_isLieExpBarycenter_sl`) and the only one within `r`
(`NormedSpace.eventually_isExpBarycenter_unique`). -/
theorem eventually_lieExpMean_sl_eq [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
      (∀ j, (U j).det = 1) → IsExpBarycenter r U V →
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U = V := by
  filter_upwards [eventually_isExpBarycenter_isLieExpBarycenter_sl (n := n) (ι := ι),
    eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := ι)] with r hsl huniq U V hU hV
  have hunit (j : ι) : IsUnit (U j) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hU j]; exact isUnit_one)
  exact lieExpMean_eq_of_unique (hsl U V hU hV)
    fun W hW ↦ huniq U W V hunit hW.isExpBarycenter hV

/-- **The means in `sl(n, ℂ)` and at `⊤` agree** on the families of determinant `1` with a
barycenter within a small radius (CMP 109 (0.10) for `SU(n)`: the logarithm in `𝔤ᶜ = sl(n, ℂ)`
gives the mean of `U(n)`; `eventually_lieExpMean_sl_eq`,
`NormedSpace.eventually_lieExpMean_top_eq`). -/
theorem eventually_lieExpMean_sl_eq_lieExpMean_top [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
      (∀ j, (U j).det = 1) → IsExpBarycenter r U V →
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U =
          lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) U := by
  filter_upwards [eventually_lieExpMean_sl_eq (n := n) (ι := ι),
    eventually_lieExpMean_top_eq ℂ (A := Matrix n n ℂ) (ι := ι) (R := ℂ)] with r hsl htop U V hU hV
  have hunit (j : ι) : IsUnit (U j) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hU j]; exact isUnit_one)
  exact (hsl U V hU hV).trans (htop U V hunit hV).symm

/-- **The domain of the mean in `sl(n, ℂ)` near the diagonal of `SL(n, ℂ)`** (CMP 109 (0.10):
`M` is defined on the families of `Gᶜ = SL(n, ℂ)` close to each other): every family of
determinant `1` close enough to the constant family of an invertible matrix `V₀` lies in
`lieExpMeanDomain sl(n, ℂ)` (`NormedSpace.eventually_exists_isExpBarycenter`,
`eventually_isExpBarycenter_isLieExpBarycenter_sl`,
`NormedSpace.eventually_isExpBarycenter_unique`).
The determinant hypothesis is needed: a barycenter in `sl(n, ℂ)` forces
`det (U j) = det V` for every `j`. -/
theorem eventually_mem_lieExpMeanDomain_sl [Nonempty ι] (V₀ : (Matrix n n ℂ)ˣ) :
    ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)), (∀ j, (U j).det = 1) →
      U ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
  obtain ⟨r, ⟨hsl, huniq⟩, hr⟩ :=
    (((eventually_isExpBarycenter_isLieExpBarycenter_sl (n := n) (ι := ι)).and
      (eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := ι))).and
        self_mem_nhdsWithin).exists
  filter_upwards [eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr V₀] with
    U hU hdet
  obtain ⟨hUu, V, -, hV⟩ := hU
  exact ⟨r, V, hsl U V hdet hV, fun W hW ↦ huniq U W V hUu hW.isExpBarycenter hV⟩

/-- **The mean in `sl(n, ℂ)` is analytic on `SL(n, ℂ)` near the diagonal** (CMP 109 (0.10) for
`Gᶜ = SL(n, ℂ)`): for every sufficiently small `r`, near the constant family of an invertible
matrix `V₀` the barycenter `expBarycenter r` is analytic on the ambient space `(Matrix n n ℂ)^ι`
(`NormedSpace.eventually_analyticAt_expBarycenter`), and on the families of determinant `1` the
mean `lieExpMean sl(n, ℂ)` is that analytic function (`eventually_lieExpMean_sl_eq`,
`NormedSpace.eventually_exists_isExpBarycenter`, `NormedSpace.eventually_isExpBarycenter_unique`).
So the mean is the restriction to `SL(n, ℂ)^ι` of a function analytic on a neighbourhood of the
diagonal; the domain of the mean is not itself a neighbourhood (`eventually_mem_lieExpMeanDomain_sl`
needs the determinant). -/
theorem eventually_analyticAt_expBarycenter_and_lieExpMean_sl_eq [Nonempty ι]
    (V₀ : (Matrix n n ℂ)ˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)),
      AnalyticAt ℂ (expBarycenter r) U ∧
        ((∀ j, (U j).det = 1) →
          lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U = expBarycenter r U) := by
  filter_upwards [eventually_analyticAt_expBarycenter (𝕂 := ℂ) (A := Matrix n n ℂ) (ι := ι),
    eventually_lieExpMean_sl_eq (n := n) (ι := ι),
    eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := ι), self_mem_nhdsWithin]
    with r ⟨ε, hε, han⟩ hsl huniq hr
  have h1 : ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)), ∀ j : ι,
      ‖U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < ε := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hc : Continuous fun U : ι → Matrix n n ℂ ↦
        U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1 := by fun_prop
    have ht : Tendsto (fun U : ι → Matrix n n ℂ ↦
        U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1)
        (𝓝 fun _ ↦ (V₀ : Matrix n n ℂ)) (𝓝 0) := by
      simpa using hc.tendsto (fun _ : ι ↦ (V₀ : Matrix n n ℂ))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε)] with U hU
    simpa using hU
  filter_upwards [h1, eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr V₀]
    with U hU hex
  obtain ⟨hUu, V, -, hV⟩ := hex
  refine ⟨han U V₀ hU, fun hdet ↦ ?_⟩
  rw [hsl U V hdet hV, hV.expBarycenter_eq fun V' hV' ↦ huniq U V' V hUu hV' hV]

/-- **The mean in `sl(n, ℂ)` of a family of `SU(n)` near the diagonal is in `SU(n)`** (CMP 109
(0.9) for `G = SU(n)`): near the constant family of an invertible matrix, the mean of a family of
special unitary matrices is its small barycenter (`eventually_lieExpMean_sl_eq`,
`NormedSpace.eventually_exists_isExpBarycenter`), special unitary
(`eventually_isExpBarycenter_mem_specialUnitaryGroup`). -/
theorem eventually_lieExpMean_sl_mem_specialUnitaryGroup [Nonempty ι] (V₀ : (Matrix n n ℂ)ˣ) :
    ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)), (∀ j, U j ∈ specialUnitaryGroup n ℂ) →
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U ∈ specialUnitaryGroup n ℂ := by
  obtain ⟨r, ⟨hsl, hsu⟩, hr⟩ :=
    (((eventually_lieExpMean_sl_eq (n := n) (ι := ι)).and
      (eventually_isExpBarycenter_mem_specialUnitaryGroup (n := n) (ι := ι))).and
        self_mem_nhdsWithin).exists
  filter_upwards [eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr V₀] with
    U hU hSU
  obtain ⟨-, V, -, hV⟩ := hU
  have hdet (j : ι) : (U j).det = 1 := ((mem_specialUnitaryGroup_iff).1 (hSU j)).2
  rw [hsl U V hdet hV]
  exact hsu U V hSU hV

/-- **Two-sided `SU(n)` covariance of the mean in `sl(n, ℂ)`** (CMP 109 (0.6) for `G = SU(n)`):
near the constant family of an invertible matrix, for a family of determinant `1` and
`u, v ∈ SU(n)`, the mean of `u U v` is `u M(U) v` (`NormedSpace.IsExpBarycenter.unitary_mul_mul`,
`eventually_lieExpMean_sl_eq`). -/
theorem eventually_lieExpMean_sl_mul_mul [Nonempty ι] (V₀ : (Matrix n n ℂ)ˣ) :
    ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)), (∀ j, (U j).det = 1) →
      ∀ u ∈ specialUnitaryGroup n ℂ, ∀ v ∈ specialUnitaryGroup n ℂ,
        lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (fun j ↦ u * U j * v) =
          u * lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U * v := by
  obtain ⟨r, hsl, hr⟩ := ((eventually_lieExpMean_sl_eq (n := n) (ι := ι)).and
    self_mem_nhdsWithin).exists
  filter_upwards [eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr V₀] with
    U hU hdet u hu v hv
  obtain ⟨-, V, -, hV⟩ := hU
  have hV' := hV.unitary_mul_mul (v := v) ((mem_specialUnitaryGroup_iff).1 hu).1
  have hdet' (j : ι) : (u * U j * v).det = 1 := by
    rw [det_mul, det_mul, hdet j, ((mem_specialUnitaryGroup_iff).1 hu).2,
      ((mem_specialUnitaryGroup_iff).1 hv).2, one_mul, one_mul]
  rw [hsl U V hdet hV, hsl _ _ hdet' hV']

/-- **Adjoints** (CMP 109 (0.5) for `G = SU(n)`, where `U⋆ = U⁻¹`): near the constant family of
an invertible matrix, the mean in `sl(n, ℂ)` of the adjoints of a family of `SU(n)` is the
adjoint of its mean (`NormedSpace.eventually_isExpBarycenter_star`, `eventually_lieExpMean_sl_eq`).
-/
theorem eventually_lieExpMean_sl_star [Nonempty ι] (V₀ : (Matrix n n ℂ)ˣ) :
    ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : Matrix n n ℂ)), (∀ j, U j ∈ specialUnitaryGroup n ℂ) →
      lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (fun j ↦ star (U j)) =
        star (lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U) := by
  obtain ⟨r, ⟨hsl, hstar⟩, hr⟩ :=
    (((eventually_lieExpMean_sl_eq (n := n) (ι := ι)).and
      (eventually_isExpBarycenter_star (A := Matrix n n ℂ) (ι := ι))).and
        self_mem_nhdsWithin).exists
  filter_upwards [eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr V₀] with
    U hU hSU
  obtain ⟨-, V, -, hV⟩ := hU
  have hdet (j : ι) : (U j).det = 1 := ((mem_specialUnitaryGroup_iff).1 (hSU j)).2
  have hdet' (j : ι) : (star (U j)).det = 1 := by
    rw [star_eq_conjTranspose, det_conjTranspose, hdet j, star_one]
  rw [hsl U V hdet hV,
    hsl _ _ hdet' (hstar U V (fun j ↦ ((mem_specialUnitaryGroup_iff).1 (hSU j)).1) hV)]

/-- **First-order expansion of the mean in `sl(n, ℂ)`** (CMP 109 (0.8) for `G = SU(n)`): there
are `C` and `δ > 0` such that for traceless `X` with `‖X‖ < δ` the mean of `exp ∘ X` is `exp Y`
with `‖Y - (card ι)⁻¹ ∑ j, X j‖ ≤ C ‖X‖²` (`NormedSpace.eventually_expBarycenter_exp` at a radius
where the mean is the barycenter). -/
theorem exists_lieExpMean_sl_exp [Nonempty ι] :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ι → Matrix n n ℂ, (∀ j, (X j).trace = 0) → ‖X‖ < δ →
      ∃ Y, lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (fun j ↦ exp (X j)) =
          exp Y ∧ ‖Y - (Fintype.card ι : ℂ)⁻¹ • ∑ j, X j‖ ≤ C * ‖X‖ ^ 2 := by
  obtain ⟨r, ⟨⟨hexp, hsl⟩, huniq⟩, hr⟩ :=
    ((((eventually_expBarycenter_exp (𝕂 := ℂ) (A := Matrix n n ℂ) (ι := ι)).and
      (eventually_lieExpMean_sl_eq (n := n) (ι := ι))).and
        (eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := ι))).and
          self_mem_nhdsWithin).exists
  obtain ⟨C, δ, hδ, hC⟩ := hexp
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hc : Continuous fun X : ι → Matrix n n ℂ ↦ fun j ↦ exp (X j) :=
    continuous_pi fun j ↦ (NormedSpace.exp_continuous).comp (continuous_apply j)
  have ht : Tendsto (fun X : ι → Matrix n n ℂ ↦ fun j ↦ exp (X j)) (𝓝 0)
      (𝓝 fun _ : ι ↦ ((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
    simpa using hc.tendsto 0
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually
    (eventually_exists_isExpBarycenter ℂ (A := Matrix n n ℂ) (ι := ι) hr 1))
  refine ⟨C, min δ δ₁, lt_min hδ hδ₁, fun X htr hX ↦ ?_⟩
  obtain ⟨Y, hY, hYC⟩ := hC X (hX.trans_le (min_le_left _ _))
  obtain ⟨hUu, V, -, hV⟩ := hball (y := X) (by
    simpa [dist_zero_right] using hX.trans_le (min_le_right _ _))
  have hdet (j : ι) : (exp (X j)).det = 1 := by
    rw [det_exp, ← Complex.exp_eq_exp_ℂ, htr j, Complex.exp_zero]
  refine ⟨Y, ?_, hYC⟩
  rw [hsl _ V hdet hV, ← hY, hV.expBarycenter_eq fun V' hV' ↦ huniq _ V' V hUu hV' hV]

end Matrix
