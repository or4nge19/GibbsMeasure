/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Strong convergence of compositions and adjoints

This file owns the pointwise (strong-operator) convergence of evaluations, compositions and
adjoints of continuous linear maps, and the **Radon–Riesz** property of inner product spaces that
the adjoint step rests on. Statements are pointwise, `∀ x, Tendsto (A · x) l (𝓝 (A₀ x))`, which is
convergence in `E →SLₚₜ[σ] F` by `PointwiseConvergenceCLM.tendsto_iff_forall_tendsto` (in
`Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM`, not imported here).

Evaluation `(A, y) ↦ A y` is not jointly continuous for the pointwise topology, but it is along
eventually norm-bounded families: a uniform Lipschitz bound (equicontinuity at the limit point)
lets the argument move to its limit. For sequences on a Banach space the bound is automatic
(**Banach–Steinhaus**). Composition is the case `y i = B i x`.

Taking adjoints is not continuous for the pointwise topology either. Strong convergence of `U i`
at `U₀⋆ y` is weak convergence of `U i⋆ y` tested against `U₀⋆ y`, and in an inner product space
weak convergence without loss of norm in the limit is strong (**Radon–Riesz**). Contractions
cannot outgrow `U₀⋆ y` where `U₀⋆` is isometric, e.g. at every `y` when `U₀` is a co-isometry.

These are the "products of uniformly bounded, strongly convergent sequences" and "together with
the adjoints" steps of II.thm:strong.

## Main statements

* `tendsto_of_tendsto_inner_of_forall_gt_eventually_norm_lt`: **Radon–Riesz**:
  `⟪x₀, x i⟫ → ⟪x₀, x₀⟫` and `limsup ‖x i‖ ≤ ‖x₀‖` (unbundled: `∀ c > ‖x₀‖`, eventually
  `‖x i‖ < c`) give `x i → x₀`; `tendsto_of_tendsto_inner_of_norm_le` (eventually
  `‖x i‖ ≤ ‖x₀‖`) and `tendsto_of_tendsto_inner_of_tendsto_norm` (`‖x i‖ → ‖x₀‖`) are its cases.
* `ContinuousLinearMap.tendsto_apply_of_norm_le`: `A i (y i) → z` from `A i y₀ → z`, `y i → y₀`
  and an eventual bound on `‖A i‖`.
* `ContinuousLinearMap.tendsto_apply_of_completeSpace`: the same for pointwise convergent
  sequences on a Banach space, with no bound.
* `ContinuousLinearMap.tendsto_apply_of_tendsto_norm_sub_comp`: strong convergence of a bounded
  family from operator-norm convergence on each member of an approximate identity `P j → 1`.
* `ContinuousLinearMap.tendsto_comp_apply`,
  `ContinuousLinearMap.tendsto_comp_apply_of_completeSpace`: **strong convergence of products**.
* `ContinuousLinearMap.tendsto_adjoint_apply_of_norm_le`: `U i⋆ y → U₀⋆ y` from `‖U i‖ ≤ C`,
  `C ‖y‖ ≤ ‖U₀⋆ y‖` and `U i → U₀` at the single vector `U₀⋆ y`.
* `ContinuousLinearMap.tendsto_adjoint_apply_of_norm_le_one`: adjoints of contractions converge
  strongly to the adjoint of a co-isometry.
* `ContinuousLinearMap.tendsto_adjoint_comp_apply`: hence `U i⋆ B i → U₀⋆ B₀` strongly for any
  strongly convergent `B i`, with no bound on `B i`.
* `ContinuousLinearMap.tendsto_adjoint_comp_comp_apply`: in particular `U i⋆ a U i → U₀⋆ a U₀`.

## Upstream targets

The path is that of the pointwise-convergence topology, but a Mathlib PR splits the content:
evaluation and composition go to `Mathlib.Analysis.Normed.Operator.BanachSteinhaus`, Radon–Riesz
to `Mathlib.Analysis.InnerProductSpace.Basic`, and the adjoint lemmas to
`Mathlib.Analysis.InnerProductSpace.Adjoint`. Restatements as `Tendsto` in `E →SLₚₜ[σ] F` belong
to that PR.
-/

public section

open Filter Topology
open scoped InnerProductSpace

section RadonRiesz

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {l : Filter ι} {x : ι → E} {x₀ : E}

/-- **Radon–Riesz** (the Kadec–Klee property of inner product spaces): weak convergence tested
against the limit, with no loss of norm in the limit, is norm convergence, because
`‖x i - x₀‖² ≤ max ‖x i‖ ‖x₀‖ ^ 2 - 2 re ⟪x₀, x i⟫ + ‖x₀‖² → 0`. The hypothesis `hn` is
`limsup ‖x i‖ ≤ ‖x₀‖` unbundled as `∀ c > ‖x₀‖, ∀ᶠ i in l, ‖x i‖ < c`, so no junk real `limsup`
of an unbounded family enters. -/
theorem tendsto_of_tendsto_inner_of_forall_gt_eventually_norm_lt
    (hn : ∀ c > ‖x₀‖, ∀ᶠ i in l, ‖x i‖ < c)
    (h : Tendsto (fun i ↦ ⟪x₀, x i⟫_𝕜) l (𝓝 ⟪x₀, x₀⟫_𝕜)) : Tendsto x l (𝓝 x₀) := by
  have hm : Tendsto (fun i ↦ max ‖x i‖ ‖x₀‖) l (𝓝 ‖x₀‖) :=
    tendsto_order.2 ⟨fun _ ha ↦ .of_forall fun _ ↦ ha.trans_le (le_max_right _ _),
      fun c hc ↦ (hn c hc).mono fun _ hi ↦ max_lt hi hc⟩
  have hlim : Tendsto (fun i ↦ max ‖x i‖ ‖x₀‖ ^ 2 - 2 * RCLike.re ⟪x₀, x i⟫_𝕜 + ‖x₀‖ ^ 2) l
      (𝓝 0) := by
    have hre := ((RCLike.continuous_re.tendsto _).comp h).const_mul 2
    have hval : ‖x₀‖ ^ 2 - 2 * RCLike.re ⟪x₀, x₀⟫_𝕜 + ‖x₀‖ ^ 2 = 0 := by
      rw [inner_self_eq_norm_sq]
      ring
    rw [← hval]
    exact ((hm.pow 2).sub hre).add_const _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun i ↦ ‖x i - x₀‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ ?_) hlim
    have : ‖x i‖ ^ 2 ≤ max ‖x i‖ ‖x₀‖ ^ 2 := by
      gcongr
      exact le_max_left _ _
    rw [@norm_sub_sq 𝕜, ← inner_re_symm]
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- **Radon–Riesz** for families eventually no longer than their weak limit: the form that
adjoints of contractions meet (`ContinuousLinearMap.tendsto_adjoint_apply_of_norm_le`). -/
theorem tendsto_of_tendsto_inner_of_norm_le (hn : ∀ᶠ i in l, ‖x i‖ ≤ ‖x₀‖)
    (h : Tendsto (fun i ↦ ⟪x₀, x i⟫_𝕜) l (𝓝 ⟪x₀, x₀⟫_𝕜)) : Tendsto x l (𝓝 x₀) :=
  tendsto_of_tendsto_inner_of_forall_gt_eventually_norm_lt
    (fun _ hc ↦ hn.mono fun _ hi ↦ hi.trans_lt hc) h

/-- **Radon–Riesz**, textbook form: weak convergence (here tested against the limit only)
together with convergence of the norms is norm convergence. -/
theorem tendsto_of_tendsto_inner_of_tendsto_norm (hn : Tendsto (‖x ·‖) l (𝓝 ‖x₀‖))
    (h : Tendsto (fun i ↦ ⟪x₀, x i⟫_𝕜) l (𝓝 ⟪x₀, x₀⟫_𝕜)) : Tendsto x l (𝓝 x₀) :=
  tendsto_of_tendsto_inner_of_forall_gt_eventually_norm_lt
    (fun _ hc ↦ hn.eventually (gt_mem_nhds hc)) h

end RadonRiesz

namespace ContinuousLinearMap

section Normed

variable {ι R 𝕜₂ 𝕜₃ E F G : Type*} [Semiring R] [NontriviallyNormedField 𝕜₂]
  [NontriviallyNormedField 𝕜₃] [AddCommMonoid E] [TopologicalSpace E] [Module R E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : R →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : R →+* 𝕜₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
  [RingHomIsometric σ₂₃]

/-- **Continuous convergence on bounded families**: an eventual bound `‖A i‖ ≤ C` makes the
family eventually uniformly Lipschitz, `‖A i (y i) - A i y₀‖ ≤ C ‖y i - y₀‖`, hence equicontinuous
at `y₀`, so the argument moves to its limit and convergence of `A i` is needed at `y₀` only.
`RingHomIsometric` is what makes `‖A i‖` a bound rather than the junk `sInf ∅ = 0`. -/
theorem tendsto_apply_of_norm_le {l : Filter ι} {A : ι → F →SL[σ₂₃] G} {C : ℝ}
    (hAC : ∀ᶠ i in l, ‖A i‖ ≤ C) {y : ι → F} {y₀ : F} {z : G}
    (hA : Tendsto (fun i ↦ A i y₀) l (𝓝 z)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ A i (y i)) l (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hA hy ⊢
  have h := (hy.const_mul C).add hA
  rw [mul_zero, zero_add] at h
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [hAC] with i hi
  calc ‖A i (y i) - z‖ = ‖A i (y i - y₀) + (A i y₀ - z)‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖A i (y i - y₀)‖ + ‖A i y₀ - z‖ := norm_add_le _ _
    _ ≤ C * ‖y i - y₀‖ + ‖A i y₀ - z‖ := by
        gcongr
        exact (A i).le_of_opNorm_le hi _

/-- **Strong convergence from norm convergence on an approximate identity**: if `P j → 1`
strongly, `‖A i‖` is eventually bounded and `‖(A i - A₀) ∘ P j‖ → 0` for every `j`, then
`A i → A₀` strongly, by `‖(A i - A₀) x‖ ≤ ‖(A i - A₀) ∘ P j‖ ‖x‖ + (C + ‖A₀‖) ‖x - P j x‖`. On Fock
space the `P j` are the number cutoffs and the norms are cutoff Weyl estimates. -/
theorem tendsto_apply_of_tendsto_norm_sub_comp {l : Filter ι} {κ : Type*} {m : Filter κ} [m.NeBot]
    {A : ι → F →SL[σ₂₃] G} {A₀ : F →SL[σ₂₃] G} {C : ℝ} (hAC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    {P : κ → F →L[𝕜₂] F} (hP : ∀ x, Tendsto (fun j ↦ P j x) m (𝓝 x))
    (hA : ∀ j, Tendsto (fun i ↦ ‖(A i - A₀).comp (P j)‖) l (𝓝 0)) (x : F) :
    Tendsto (fun i ↦ A i x) l (𝓝 (A₀ x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hD : 0 < |C| + ‖A₀‖ + 1 := by positivity
  have hx : 0 < ‖x‖ + 1 := by positivity
  obtain ⟨j, hj⟩ := ((hP x).eventually
    (Metric.ball_mem_nhds x (div_pos hε (mul_pos two_pos hD)))).exists
  have hj' : ‖x - P j x‖ < ε / (2 * (|C| + ‖A₀‖ + 1)) := by
    rw [← dist_eq_norm, dist_comm]
    exact hj
  filter_upwards [hAC, (hA j).eventually (gt_mem_nhds (div_pos hε (mul_pos two_pos hx)))]
    with i hi hi'
  have hsplit : A i x - A₀ x = (A i - A₀).comp (P j) x + (A i - A₀) (x - P j x) := by
    simp only [comp_apply, map_sub, sub_apply]
    abel
  have hAi : ‖A i - A₀‖ ≤ |C| + ‖A₀‖ + 1 :=
    (norm_sub_le _ _).trans (by linarith [le_abs_self C])
  rw [dist_eq_norm, hsplit]
  calc ‖(A i - A₀).comp (P j) x + (A i - A₀) (x - P j x)‖
      ≤ ‖(A i - A₀).comp (P j)‖ * ‖x‖ + ‖A i - A₀‖ * ‖x - P j x‖ :=
        (norm_add_le _ _).trans (add_le_add (le_opNorm _ _) (le_opNorm _ _))
    _ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ +
          (|C| + ‖A₀‖ + 1) * (ε / (2 * (|C| + ‖A₀‖ + 1))) := by
        gcongr
    _ < ε := by
        have h1 : ε / (2 * (‖x‖ + 1)) * ‖x‖ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
        have h2 : (|C| + ‖A₀‖ + 1) * (ε / (2 * (|C| + ‖A₀‖ + 1))) = ε / 2 := by
          field_simp
        linarith

/-- For sequences on a Banach space no bound is assumed: a pointwise convergent sequence is
pointwise bounded, hence norm bounded by **Banach–Steinhaus** (`banach_steinhaus`), and
`tendsto_apply_of_norm_le` applies. -/
theorem tendsto_apply_of_completeSpace [CompleteSpace F] {A : ℕ → F →SL[σ₂₃] G} {A₀ : F → G}
    (hA : ∀ y, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y))) {y : ℕ → F} {y₀ : F}
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ A n (y n)) atTop (𝓝 (A₀ y₀)) := by
  obtain ⟨C, hC⟩ := banach_steinhaus fun y ↦ by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hA y)).exists_norm_le
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  exact tendsto_apply_of_norm_le (.of_forall hC) (hA y₀) hy

/-- **Strong convergence of products** of eventually bounded families: composition is evaluation
at `y i = B i x` (`tendsto_apply_of_norm_le`); no bound on `B i` is needed. -/
theorem tendsto_comp_apply {l : Filter ι} {A : ι → F →SL[σ₂₃] G} {B : ι → E →SL[σ₁₂] F}
    {A₀ : F →SL[σ₂₃] G} {B₀ : E →SL[σ₁₂] F} {C : ℝ} (hAC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hA : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y)))
    (hB : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 (B₀ x))) (x : E) :
    Tendsto (fun i ↦ (A i ∘SL B i) x) l (𝓝 ((A₀ ∘SL B₀) x)) :=
  tendsto_apply_of_norm_le hAC (hA (B₀ x)) (hB x)

/-- **Strong convergence of products** of sequences whose left factors act on a Banach space:
**Banach–Steinhaus** supplies the bound (`tendsto_apply_of_completeSpace`). -/
theorem tendsto_comp_apply_of_completeSpace [CompleteSpace F] {A : ℕ → F →SL[σ₂₃] G}
    {B : ℕ → E →SL[σ₁₂] F} {A₀ : F →SL[σ₂₃] G} {B₀ : E →SL[σ₁₂] F}
    (hA : ∀ y, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y)))
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (B₀ x))) (x : E) :
    Tendsto (fun n ↦ (A n ∘SL B n) x) atTop (𝓝 ((A₀ ∘SL B₀) x)) :=
  tendsto_apply_of_completeSpace hA (hB x)

end Normed

section InnerProduct

variable {ι 𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {l : Filter ι} {U : ι → H →L[𝕜] K} {U₀ : H →L[𝕜] K}

/-- **Adjoints converge strongly where the limit's adjoint attains the bound.** Strong convergence
of `U i` at the single vector `U₀⋆ y` is weak convergence `⟪U₀⋆ y, U i⋆ y⟫ = ⟪U i U₀⋆ y, y⟫ →
‖U₀⋆ y‖²`, and `‖U i⋆ y‖ ≤ C ‖y‖ ≤ ‖U₀⋆ y‖` forbids loss of norm, so **Radon–Riesz**
(`tendsto_of_tendsto_inner_of_norm_le`) applies. Taking adjoints is not strongly continuous in
general: for the unilateral shift `S`, `S⋆ ^ n → 0` strongly while `S ^ n` does not converge. -/
theorem tendsto_adjoint_apply_of_norm_le {C : ℝ} (hU : ∀ᶠ i in l, ‖U i‖ ≤ C) {y : K}
    (hy : C * ‖y‖ ≤ ‖adjoint U₀ y‖)
    (h : Tendsto (fun i ↦ U i (adjoint U₀ y)) l (𝓝 (U₀ (adjoint U₀ y)))) :
    Tendsto (fun i ↦ adjoint (U i) y) l (𝓝 (adjoint U₀ y)) := by
  refine tendsto_of_tendsto_inner_of_norm_le (𝕜 := 𝕜) ?_ ?_
  · filter_upwards [hU] with i hi
    exact ((adjoint (U i)).le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map]) y).trans hy
  · simp only [adjoint_inner_right]
    exact h.inner tendsto_const_nhds

/-- **Adjoints of contractions converge strongly to a co-isometry's adjoint**: `U₀⋆` is an
isometry (`norm_map_iff_adjoint_comp_self`), so `tendsto_adjoint_apply_of_norm_le` with `C = 1`
applies at every `y`. -/
theorem tendsto_adjoint_apply_of_norm_le_one (hU : ∀ᶠ i in l, ‖U i‖ ≤ 1)
    (hU₀ : U₀ ∘L adjoint U₀ = ContinuousLinearMap.id 𝕜 K)
    (h : ∀ x, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x))) (y : K) :
    Tendsto (fun i ↦ adjoint (U i) y) l (𝓝 (adjoint U₀ y)) := by
  refine tendsto_adjoint_apply_of_norm_le hU ?_ (h _)
  rw [one_mul, (norm_map_iff_adjoint_comp_self _).2 (by rw [adjoint_adjoint, hU₀, one_def])]

/-- **Strong convergence of products with an adjoint on the left**: the adjoints of contractions
converging strongly to a co-isometry converge strongly (`tendsto_adjoint_apply_of_norm_le_one`) and
are contractions, so `tendsto_comp_apply` applies and the right factors `B i` need no bound. The
case `B i = a ∘L W i` is the two-family sandwich `U i⋆ a W i`, with no bound on `W i` and no
completeness or inner product on its codomain. -/
theorem tendsto_adjoint_comp_apply {R E : Type*} [Semiring R] [AddCommMonoid E]
    [TopologicalSpace E] [Module R E] {σ : R →+* 𝕜} {B : ι → E →SL[σ] K} {B₀ : E →SL[σ] K}
    (hU : ∀ᶠ i in l, ‖U i‖ ≤ 1) (hU₀ : U₀ ∘L adjoint U₀ = ContinuousLinearMap.id 𝕜 K)
    (h : ∀ x, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x)))
    (hB : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 (B₀ x))) (x : E) :
    Tendsto (fun i ↦ (adjoint (U i) ∘SL B i) x) l (𝓝 ((adjoint U₀ ∘SL B₀) x)) := by
  have hA : ∀ᶠ i in l, ‖adjoint (U i)‖ ≤ 1 := by
    filter_upwards [hU] with i hi
    rwa [LinearIsometryEquiv.norm_map]
  exact tendsto_comp_apply hA (tendsto_adjoint_apply_of_norm_le_one hU hU₀ h) hB x

/-- **Strong convergence of sandwiches** `U i⋆ a U i`: `tendsto_adjoint_comp_apply` with right
factors `a ∘L U i`. In II.thm:strong this is the step `Z_R⋆ (a ⊗ I) Z_R → Z⋆ (a ⊗ I) Z` for the
unitary `Z = e^{iλq₀Q_A} ⊗ I`. -/
theorem tendsto_adjoint_comp_comp_apply (hU : ∀ᶠ i in l, ‖U i‖ ≤ 1)
    (hU₀ : U₀ ∘L adjoint U₀ = ContinuousLinearMap.id 𝕜 K)
    (h : ∀ x, Tendsto (fun i ↦ U i x) l (𝓝 (U₀ x))) (a : K →L[𝕜] K) (x : H) :
    Tendsto (fun i ↦ (adjoint (U i) ∘L a ∘L U i) x) l (𝓝 ((adjoint U₀ ∘L a ∘L U₀) x)) :=
  -- `B₀` is pinned: otherwise elaborating `a.continuous.tendsto _` first solves `B₀ := a`.
  tendsto_adjoint_comp_apply (B₀ := a ∘L U₀) hU hU₀ h
    (fun x ↦ (a.continuous.tendsto _).comp (h x)) x

end InnerProduct

end ContinuousLinearMap

/-!
### Summability in the topology of pointwise convergence (from QuantumlibCore)

`PointwiseConvergenceCLM.tendsto_iff_forall_tendsto` reduces convergence in `E →SLₚₜ[σ] F` to
pointwise convergence.  Summability is the case of that statement one meets in practice -- an
operator-valued measure is countably additive for this topology precisely when it is countably
additive after evaluation at each vector -- but the specialisation is not recorded upstream.

Note that there is no `Summable` analogue of `hasSum_iff`.  Pointwise summability of a family of
continuous linear maps does not make the family summable: the pointwise sum is linear, but its
continuity is exactly what the Banach--Steinhaus theorem is needed for, and it can fail without
completeness.  The sum has to be supplied as a continuous linear map, which is what `hasSum_iff`
does.

We also record the equivalence `PointwiseConvergenceCLM.toCLM` back to `E →SL[σ] F`.  Mathlib has
the forward map `ContinuousLinearMap.toPointwiseConvergenceCLM` and, for a general family `𝔖`, the
equivalence `ContinuousLinearMap.toUniformConvergenceCLM`; the latter takes `σ`, `F` and `𝔖` as
explicit arguments, which makes it unusable inside ordinary statements.  Since the two types differ
only in their topology, algebraic statements about operators have to be transported across this
equivalence, and doing so has to be cheap.

## Main results

* `PointwiseConvergenceCLM.hasSum_iff`
* `PointwiseConvergenceCLM.tsum_apply`
* `PointwiseConvergenceCLM.toCLM`

Ported to DeSitterObservers from AxiomaticX/QuantumlibCore
`QuantumlibCore/ToMathlib/Topology/Algebra/Module/Spaces/PointwiseConvergenceCLM.lean` @`d34b1e24`
(branch `minlos`, Lean v4.31) to the module system at Lean v4.34.1; notices kept.
-/

@[expose] public section

open Filter Topology

namespace PointwiseConvergenceCLM

variable {ι 𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
variable {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜₂ F]
  [ContinuousConstSMul 𝕜₂ F]

/-- The pointwise-convergence copy of `E →SL[σ] F`, reinterpreted as `E →SL[σ] F` itself.

This is `ContinuousLinearMap.toUniformConvergenceCLM` for the family of finite sets, with its type
arguments implicit.  Being a linear equivalence, it carries `map_add`, `map_sum` and friends. -/
def toCLM : (E →SLₚₜ[σ] F) ≃ₗ[𝕜₂] (E →SL[σ] F) :=
  (ContinuousLinearMap.toUniformConvergenceCLM σ F _).symm

@[simp]
theorem toCLM_apply (T : E →SLₚₜ[σ] F) (x : E) : toCLM T x = T x := rfl

@[simp]
theorem toCLM_symm_apply (A : E →SL[σ] F) (x : E) : toCLM.symm A x = A x := rfl

/-- In the topology of pointwise convergence, a family of continuous linear maps sums to `a`
exactly when it sums to `a x` at every `x`. -/
theorem hasSum_iff {f : ι → (E →SLₚₜ[σ] F)} {a : E →SLₚₜ[σ] F} :
    HasSum f a ↔ ∀ x, HasSum (fun i => f i x) (a x) := by
  rw [HasSum, tendsto_iff_forall_tendsto]
  exact forall_congr' fun x => tendsto_congr fun s => map_sum (evalCLM σ F x) f s

/-- Evaluation commutes with infinite sums in the topology of pointwise convergence. -/
theorem tsum_apply [T2Space F] {f : ι → (E →SLₚₜ[σ] F)} (hf : Summable f) (x : E) :
    (∑' i, f i) x = ∑' i, f i x :=
  (hasSum_iff.mp hf.hasSum x).tsum_eq.symm

end PointwiseConvergenceCLM

end
