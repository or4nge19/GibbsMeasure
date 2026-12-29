/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Nondegenerate
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMatrix

/-!
# The mean in `sl(n, ℂ)` is analytic at every nondegenerate family

T. Bałaban, CMP 109 (1987), §0 before (0.5) and (0.10) for `G = SU(n)`: `Gᶜ = SL(n, ℂ)` and the
mean `M({U_j})` is an analytic operation. For the complex `n × n` matrices with the `L²` operator
norm (scope `Matrix.Norms.L2Operator`):

* `Matrix.mem_sl_of_det_eq_one_of_norm_trace_lt`: the logarithms of a barycenter of a family of
  determinant `1` whose traces are smaller than `π` are traceless (`Matrix.det_exp`; `exp` is
  injective on the strip `|im| < π`);
* `Matrix.eventually_lieExpMean_sl_eq_of_isNondegenerate` ((M2) at every nondegenerate family,
  off the diagonal): near a family with a nondegenerate barycenter in `sl(n, ℂ)`
  (`NormedSpace.IsNondegenerateLieExpBarycenter`) there are an analytic `ψ` on the ambient space
  and a radius `r₁` such that every nearby family of determinant `1` has the nondegenerate
  barycenter `ψ U` in `sl(n, ℂ)` within `r₁`, lies in the domain of the mean, and has mean `ψ U`:
  the mean is the restriction to `SL(n, ℂ)^ι` of a function analytic near the family
  (`NormedSpace.IsNondegenerateLieExpBarycenter.eventually_lieExpMean_eq` and the trace argument);
* witness `Matrix.eventually_isNondegenerateLieExpBarycenter_sl_const`: the constant family of an
  invertible matrix (for instance `1`, the contour families of the trivial field,
  `LatticeGauge.pathHolonomy_one`) is nondegenerate in `sl(n, ℂ)` within every small radius;
* `Matrix.exists_analyticAt_lieExpMean_sl_of_isNondegenerate`: (M1)–(M2) in terms of the mean,
  `ψ U₀ = lieExpMean sl(n, ℂ) U₀`.

This extends `Matrix.eventually_analyticAt_expBarycenter_and_lieExpMean_sl_eq` (near the
diagonal) to every nondegenerate family of the radius-free domain. The Lie-mean predicate
`LatticeGauge.IsLieMeanThreshold` asks for nondegenerate families (Divergences
DEF-AVERAGE-BRANCH).
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Logarithms with small traces of a barycenter of a family of determinant `1` are
traceless**: if `U j = exp (X j) * V`, `∑ j, X j = 0`, `det (U j) = 1` and `‖tr (X j)‖ < π` for
every `j`, then `exp (tr (X j)) det V = 1` (`Matrix.det_exp`), so the traces are all equal (`exp`
is injective on the strip `|im| < π`) and sum to `0`. -/
theorem mem_sl_of_det_eq_one_of_norm_trace_lt [Nonempty ι] {U X : ι → Matrix n n ℂ}
    {V : Matrix n n ℂ} (hU : ∀ j, (U j).det = 1) (hUV : ∀ j, U j = exp (X j) * V)
    (hs : ∑ j, X j = 0) (htr : ∀ j, ‖(X j).trace‖ < Real.pi) (j : ι) :
    X j ∈ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
  have him (j : ι) : |((X j).trace).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (htr j)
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
  change X j ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [LinearMap.mem_ker, traceLinearMap_apply, heq j, hzero]

/-- **(M2) at every nondegenerate family: the mean in `sl(n, ℂ)` is analytic there** (CMP 109 §0,
(0.10) for `Gᶜ = SL(n, ℂ)`). If `(X₀, V₀)` is a nondegenerate barycenter of `U₀` in `sl(n, ℂ)`
within `r`, there are a function `ψ` with `ψ U₀ = V₀`, analytic on the ambient space near `U₀`,
and a radius `r₁ < r` such that every family `U` of determinant `1` near `U₀` has a nondegenerate
barycenter `ψ U` in `sl(n, ℂ)` within `r₁`, lies in `lieExpMeanDomain sl(n, ℂ)` and has mean
`ψ U`. The ambient barycenter pair is the analytic local inverse of the barycenter map
(`NormedSpace.IsNondegenerateLieExpBarycenter.eventually_lieExpMean_eq` at the closed subspace
`sl(n, ℂ)`); its logarithms are traceless on `SL(n, ℂ)^ι` by continuity of the trace
(`mem_sl_of_det_eq_one_of_norm_trace_lt`). -/
theorem eventually_lieExpMean_sl_eq_of_isNondegenerate [Nonempty ι] {r : ℝ}
    {U₀ X₀ : ι → Matrix n n ℂ} {V₀ : Matrix n n ℂ}
    (h : IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r U₀ X₀
      V₀) :
    ∃ ψ : (ι → Matrix n n ℂ) → Matrix n n ℂ, ψ U₀ = V₀ ∧ ∃ r₁ < r, ∀ᶠ U in 𝓝 U₀,
      AnalyticAt ℂ ψ U ∧ ((∀ j, (U j).det = 1) →
        (∃ X, IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r₁
          U X (ψ U)) ∧ U ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
          lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U = ψ U) := by
  have : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
  have hcl : IsClosed ((LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule : Set (Matrix n n ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  have hX₀ := h.1.1
  obtain ⟨ψ, hψ₀, r₁, hr₁, hev⟩ := h.eventually_lieExpMean_eq hcl
  refine ⟨fun U ↦ (ψ U).2, by simp [hψ₀], r₁, hr₁, ?_⟩
  have hψc : ContinuousAt ψ U₀ := hev.self_of_nhds.1.continuousAt
  have htr : ∀ᶠ U in 𝓝 U₀, ∀ j, ‖((ψ U).1 j).trace‖ < Real.pi := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have h1 : ContinuousAt (fun p : (ι → Matrix n n ℂ) × Matrix n n ℂ ↦ (p.1 j).trace) (ψ U₀) :=
      ((Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional.comp
        ((continuous_apply j).comp continuous_fst)).continuousAt
    refine (h1.comp hψc).norm.eventually_lt continuousAt_const ?_
    have h0 : (X₀ j).trace = 0 := by
      have h2 : X₀ j ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ) := hX₀ j
      rwa [LinearMap.mem_ker, traceLinearMap_apply] at h2
    simpa [Function.comp_def, hψ₀, h0] using Real.pi_pos
  filter_upwards [hev, htr] with U ⟨han, hΘ, hU⟩ htrU
  refine ⟨analyticAt_snd.comp han, fun hdet ↦ ?_⟩
  have hΘ' : expBarycenterMap ((ψ U).1, (ψ U).2) = (U, 0) := hΘ
  obtain ⟨hUV, hs⟩ := expBarycenterMap_eq_iff.1 hΘ'
  obtain ⟨hN, hD, hM⟩ := hU (mem_sl_of_det_eq_one_of_norm_trace_lt hdet hUV hs htrU)
  exact ⟨⟨_, hN⟩, hD, hM⟩

/-- **(M1)–(M2) at a nondegenerate family, in terms of the mean**: if `U₀` has a nondegenerate
barycenter in `sl(n, ℂ)`, there is `ψ` with `ψ U₀ = lieExpMean sl(n, ℂ) U₀`, analytic at every
family near `U₀`, such that every family of determinant `1` near `U₀` lies in the domain of the
mean, with mean `ψ` (`eventually_lieExpMean_sl_eq_of_isNondegenerate`; the nondegenerate
barycenter is the mean,
`NormedSpace.IsNondegenerateLieExpBarycenter.mem_lieExpMeanDomain_and_lieExpMean_eq`). -/
theorem exists_analyticAt_lieExpMean_sl_of_isNondegenerate [Nonempty ι]
    {U₀ : ι → Matrix n n ℂ}
    (h : ∃ (r : ℝ) (X₀ : ι → Matrix n n ℂ) (V₀ : Matrix n n ℂ), IsNondegenerateLieExpBarycenter ℂ
      (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r U₀ X₀ V₀) :
    ∃ ψ : (ι → Matrix n n ℂ) → Matrix n n ℂ,
      ψ U₀ = lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U₀ ∧ ∀ᶠ U in 𝓝 U₀,
        AnalyticAt ℂ ψ U ∧ ((∀ j, (U j).det = 1) →
          U ∈ lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
            lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule U = ψ U) := by
  obtain ⟨r, X₀, V₀, h⟩ := h
  obtain ⟨ψ, hψ, _, _, hev⟩ := eventually_lieExpMean_sl_eq_of_isNondegenerate h
  refine ⟨ψ, hψ.trans h.mem_lieExpMeanDomain_and_lieExpMean_eq.2.symm, ?_⟩
  filter_upwards [hev] with U ⟨han, hU⟩
  exact ⟨han, fun hdet ↦ (hU hdet).2⟩

/-- **Witness at the source instance**: the constant family of an invertible matrix `V` (for
`V = 1`, the contour families of the trivial field) has the nondegenerate barycenter `V` in
`sl(n, ℂ)` with logarithms `0` within every small radius
(`NormedSpace.eventually_isNondegenerateLieExpBarycenter_const`). -/
theorem eventually_isNondegenerateLieExpBarycenter_sl_const [Nonempty ι] (V : (Matrix n n ℂ)ˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsNondegenerateLieExpBarycenter ℂ
      (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r (fun _ : ι ↦ (V : Matrix n n ℂ)) 0 V :=
  eventually_isNondegenerateLieExpBarycenter_const ℂ _ V

/-- **Uniform nondegeneracy near the diagonal of `SL(n, ℂ)`**: there are `r` and `δ > 0` such that
for every family `U` and every invertible `V₀` with `det (U j V₀⁻¹) = 1` and
`‖U j V₀⁻¹ - 1‖ < δ` for all `j`, `U` has a nondegenerate barycenter in `sl(n, ℂ)` within `r`.
The constant family `1` is nondegenerate (`eventually_isNondegenerateLieExpBarycenter_sl_const`),
nondegeneracy is open on `SL(n, ℂ)^ι` (`eventually_lieExpMean_sl_eq_of_isNondegenerate`), and it
is right covariant (`NormedSpace.IsNondegenerateLieExpBarycenter.mul_right`). -/
theorem exists_isNondegenerateLieExpBarycenter_sl_of_norm_sub_one_lt [Nonempty ι] :
    ∃ r δ : ℝ, 0 < δ ∧ ∀ (U : ι → Matrix n n ℂ) (V₀ : (Matrix n n ℂ)ˣ),
      (∀ j, (U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = 1) →
      (∀ j, ‖U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < δ) →
        ∃ X V, IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r
          U X V := by
  obtain ⟨r₀, h₀⟩ := (eventually_isNondegenerateLieExpBarycenter_sl_const (n := n) (ι := ι)
    (1 : (Matrix n n ℂ)ˣ)).exists
  obtain ⟨ψ, -, r₁, -, hev⟩ := eventually_lieExpMean_sl_eq_of_isNondegenerate h₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r₁, δ, hδ, fun U V₀ hdet hU ↦ ?_⟩
  have hW : dist (fun j ↦ U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      (fun _ : ι ↦ ((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j
    simpa [dist_eq_norm] using hU j
  obtain ⟨⟨X, hX⟩, -, -⟩ := (hδU hW).2 hdet
  refine ⟨X, ψ (fun j ↦ U j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) * V₀, ?_⟩
  convert hX.mul_right V₀ using 1
  funext j
  simp

/-- **Families of `SU(n)` of small diameter are nondegenerate**: for all small `ε`, every family
`F` of `SU(n)` with `‖F j - F k‖ < ε` for all `j`, `k` has a nondegenerate barycenter in
`sl(n, ℂ)` within some radius (`exists_isNondegenerateLieExpBarycenter_sl_of_norm_sub_one_lt` at
`V₀ = F j₀`: `F j F j₀⁻¹ - 1 = (F j - F j₀) F j₀⋆` has the norm of `F j - F j₀`). -/
theorem eventually_isNondegenerateLieExpBarycenter_sl_of_norm_sub_lt [Nonempty ι] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ F : ι → Matrix n n ℂ, (∀ j, F j ∈ specialUnitaryGroup n ℂ) →
      (∀ j k, ‖F j - F k‖ < ε) → ∃ (r : ℝ) (X : ι → Matrix n n ℂ) (V : Matrix n n ℂ),
        IsNondegenerateLieExpBarycenter ℂ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F X
          V := by
  obtain ⟨r, δ, hδ, h⟩ := exists_isNondegenerateLieExpBarycenter_sl_of_norm_sub_one_lt
    (n := n) (ι := ι)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε F hF hd
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hu₀ : F j₀ ∈ unitary (Matrix n n ℂ) := (hF j₀).1
  let V₀ : (Matrix n n ℂ)ˣ := ⟨F j₀, star (F j₀), Unitary.mul_star_self_of_mem hu₀,
    Unitary.star_mul_self_of_mem hu₀⟩
  have hV₀ : ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (F j₀) := rfl
  have hdet (j : ι) : (F j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).det = 1 := by
    rw [hV₀, det_mul, star_eq_conjTranspose, det_conjTranspose,
      (mem_specialUnitaryGroup_iff.1 (hF j)).2, (mem_specialUnitaryGroup_iff.1 (hF j₀)).2]
    simp
  have hnorm (j : ι) : ‖F j * ((V₀⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < δ := by
    have hsub : F j * star (F j₀) - 1 = (F j - F j₀) * star (F j₀) := by
      rw [sub_mul, Unitary.mul_star_self_of_mem hu₀]
    rw [hV₀, hsub]
    have h1 := CStarRing.norm_mul_coe_unitary (F j - F j₀) ⟨star (F j₀), Unitary.star_mem hu₀⟩
    exact h1.le.trans_lt ((hd j j₀).trans hε.2)
  obtain ⟨X, V, hXV⟩ := h F V₀ hdet hnorm
  exact ⟨r, X, V, hXV⟩

end Matrix
