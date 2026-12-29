/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceContractionChain
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# A cyclic chain of group-averaged feature kernels and its contraction bound

Let a group `𝒢` with a probability `γ` invariant under right multiplication act on a probability
space `(X, μ)` by measure-preserving maps `act g`, let `M ≥ 0` be a bounded measurable
`𝒢`-invariant weight on `X` and `r : X → ℝ^κ` bounded measurable features, `κ` finite. For a
matrix `O`, the **averaged kernel** of `O` is

  `k_O(u, u') = ∫ ⟨r(u), O r(g • u')⟩ dγ(g)`,

and for `O_0, …, O_{n+1}` the cyclic chain integral is
`Z(O) = ∫ ∏_t M(u_t) k_{O_t}(u_t, u_{t+1}) dμ^{n+2}(u)`, indices modulo `n + 2`.

* `MeasureTheory.integral_prod_averagedKernel_eq_trace`: `Z(O) = tr (O_0 A O_1 A ⋯ O_{n+1} A)`
  with the **averaged Gram matrix** `A β α = ∫ M(u) r_α(u) (P r_β)(u) dμ` (`averagedGram`),
  `P f(u) = ∫ f(g • u) dγ(g)` the group average (`orbitAverage`).
* `MeasureTheory.integral_mul_mul_orbitAverage_eq`: `∫ M f (P h) = ∫ M (P f) (P h)` (move each
  `act g` onto the integration variable and average); hence `A` is symmetric and positive
  semidefinite, `A = ∫ M (P r) (P r)ᵀ` (`posSemidef_map_ofReal_averagedGram`).
* `MeasureTheory.abs_integral_prod_averagedKernel_le` (**the contraction bound**): for orthogonal
  `O_t`, `|Z(O)| ≤ Z(1)`, from `Matrix.norm_trace_prod_ofFn_mul_le_re_trace_pow`.
* `MeasureTheory.averagedChainIntegral` (the chain integral `Z(k)` of general kernels `k_t`),
  `MeasureTheory.tendsto_averagedChainIntegral` (continuity under uniform convergence of the
  kernels) and `MeasureTheory.abs_averagedChainIntegral_le_of_tendstoUniformly`: `|Z(k)| ≤ Z(C)`
  when `k_t` and `C` are uniform limits of `⟨r^N, O^N_t r^N⟩` and `⟨r^N, r^N⟩` for common finite
  features `r^N` and orthogonal `O^N_t` (kernels with infinitely many features).

This is the abstract inequality behind YM4/LP (eq:lp-transfer-contraction), `YM4/LP/YM4_LP.tex`
L780–804 (upstream `58f1e2e`), in the form `|Z(k)| ≤ Z(C)` of a chain of kernels (a reduction,
NOT LP's statement about torus partition functions): `X` the spatial arrays of a layer, `𝒢` the
vertex gauges carried by the time links, `M` the spatial Wilson factor, the perturbed crossing
kernel `R Ξ Rᵀ` with an orthogonal `Ξ` in place of LP's `C^{1/2} Ξ C^{1/2}`; the time-link
integral inserts LP's projection `P_g`. Not in this file: the feature approximations of the Wilson
kernel and of its perturbations, the identification of `Z` with the torus partition function, and
the lower tangent (L803).
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped ComplexOrder MatrixOrder Topology

namespace MeasureTheory

variable {X 𝒢 κ : Type*} [MeasurableSpace X] [MeasurableSpace 𝒢]

/-- **The group average** `(P f)(u) = ∫ f(g • u) dγ(g)`. -/
def orbitAverage (γ : Measure 𝒢) (act : 𝒢 → X → X) (f : X → ℝ) (u : X) : ℝ :=
  ∫ g, f (act g u) ∂γ

/-- **The averaged Gram matrix** `A β α = ∫ M(u) r_α(u) (P r_β)(u) dμ(u)` of the features `r`. -/
def averagedGram (μ : Measure X) (γ : Measure 𝒢) (act : 𝒢 → X → X) (M : X → ℝ)
    (r : X → κ → ℝ) : Matrix κ κ ℝ :=
  fun β α ↦ ∫ u, M u * r u α * orbitAverage γ act (fun v ↦ r v β) u ∂μ

variable {μ : Measure X} [IsProbabilityMeasure μ] {γ : Measure 𝒢} [IsProbabilityMeasure γ]
  {act : 𝒢 → X → X}

theorem measurable_orbitAverage (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2) {f : X → ℝ}
    (hf : Measurable f) : Measurable (orbitAverage γ act f) := by
  have h : StronglyMeasurable fun p : X × 𝒢 ↦ f (act p.2 p.1) :=
    (hf.comp (hact.comp measurable_swap)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := γ)).measurable

omit [MeasurableSpace X] in
theorem abs_orbitAverage_le {f : X → ℝ} {C : ℝ} (hf : ∀ u, |f u| ≤ C) (u : X) :
    |orbitAverage γ act f u| ≤ C := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ g, |f (act g u)| ∂γ ≤ ∫ _g, C ∂γ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
          (ae_of_all _ fun g ↦ hf _)
    _ = C := by simp

omit [MeasurableSpace X] [IsProbabilityMeasure γ] in
/-- **The group average is invariant** (`γ` invariant under right multiplication). -/
theorem orbitAverage_act [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant]
    (hmul : ∀ g h u, act g (act h u) = act (g * h) u) (f : X → ℝ) (h : 𝒢) (u : X) :
    orbitAverage γ act f (act h u) = orbitAverage γ act f u := by
  simp only [orbitAverage, hmul]
  exact integral_mul_right_eq_self (fun g ↦ f (act g u)) h

/-- **Averaging moves onto the first factor**: for a bounded measurable invariant weight `M`,
`∫ M f (P h) dμ = ∫ M (P f) (P h) dμ`. -/
theorem integral_mul_mul_orbitAverage_eq [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant]
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2) (hμ : ∀ g, MeasurePreserving (act g) μ μ)
    (hmul : ∀ g h u, act g (act h u) = act (g * h) u) {M f h : X → ℝ} (hM : Measurable M)
    (hf : Measurable f) (hh : Measurable h) {CM Cf Ch : ℝ} (hMb : ∀ u, |M u| ≤ CM)
    (hfb : ∀ u, |f u| ≤ Cf) (hhb : ∀ u, |h u| ≤ Ch) (hMg : ∀ g u, M (act g u) = M u) :
    ∫ u, M u * f u * orbitAverage γ act h u ∂μ =
      ∫ u, M u * orbitAverage γ act f u * orbitAverage γ act h u ∂μ := by
  have hPh := measurable_orbitAverage (γ := γ) hact hh
  have hPhb := abs_orbitAverage_le (γ := γ) (act := act) hhb
  -- the integrand on the product space
  have hF : Measurable fun p : X × 𝒢 ↦ M p.1 * f (act p.2 p.1) * orbitAverage γ act h p.1 :=
    ((hM.comp measurable_fst).mul (hf.comp (hact.comp measurable_swap))).mul
      (hPh.comp measurable_fst)
  have hFint : Integrable (fun p : X × 𝒢 ↦ M p.1 * f (act p.2 p.1) * orbitAverage γ act h p.1)
      (μ.prod γ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable (CM * Cf * Ch) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h0 : 0 ≤ CM := (abs_nonneg _).trans (hMb p.1)
    have h1 : 0 ≤ Cf := (abs_nonneg _).trans (hfb p.1)
    exact mul_le_mul (mul_le_mul (hMb _) (hfb _) (abs_nonneg _) h0) (hPhb _) (abs_nonneg _)
      (mul_nonneg h0 h1)
  calc ∫ u, M u * f u * orbitAverage γ act h u ∂μ
      = ∫ _g, ∫ u, M u * f u * orbitAverage γ act h u ∂μ ∂γ := by simp
    _ = ∫ g, ∫ u, M u * f (act g u) * orbitAverage γ act h u ∂μ ∂γ := by
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        have hm : Measurable fun u ↦ M u * f u * orbitAverage γ act h u := (hM.mul hf).mul hPh
        have e := integral_map (μ := μ) (hμ g).measurable.aemeasurable
          (f := fun u ↦ M u * f u * orbitAverage γ act h u)
          (hm.aestronglyMeasurable : AEStronglyMeasurable _ (Measure.map (act g) μ))
        rw [(hμ g).map_eq] at e
        rw [e]
        simp only [hMg, orbitAverage_act hmul]
    _ = ∫ u, ∫ g, M u * f (act g u) * orbitAverage γ act h u ∂γ ∂μ :=
        integral_integral_swap (f := fun g u ↦ M u * f (act g u) * orbitAverage γ act h u)
          hFint.swap
    _ = ∫ u, M u * orbitAverage γ act f u * orbitAverage γ act h u ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        simp only [orbitAverage]
        rw [integral_mul_const, integral_const_mul]

/-! ### The chain integral as a matrix trace -/

section Trace

variable [Fintype κ]

/-- **The averaged kernel of a matrix in the features**:
`∫ ⟨r u, O r (g • u')⟩ dγ(g) = ∑_{(α, α')} r(u)_α O_{α α'} (P r_{α'})(u')`. -/
theorem integral_dotProduct_mulVec_act_eq (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    {r : X → κ → ℝ} (hr : ∀ α, Measurable fun u ↦ r u α) {Cr : ℝ} (hrb : ∀ u α, |r u α| ≤ Cr)
    (O : Matrix κ κ ℝ) (u u' : X) :
    ∫ g, r u ⬝ᵥ (O *ᵥ r (act g u')) ∂γ =
      ∑ p : κ × κ, r u p.1 * O p.1 p.2 * orbitAverage γ act (fun v ↦ r v p.2) u' := by
  have hint : ∀ α', Integrable (fun g ↦ r (act g u') α') γ := fun α' ↦
    Integrable.of_bound ((hr α').comp (hact.comp (measurable_id.prodMk
      measurable_const))).aestronglyMeasurable Cr (ae_of_all _ fun g ↦
        (Real.norm_eq_abs _).trans_le (hrb _ _))
  have e1 : ∀ g, r u ⬝ᵥ (O *ᵥ r (act g u')) =
      ∑ p : κ × κ, r u p.1 * O p.1 p.2 * r (act g u') p.2 := fun g ↦ by
    simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
  rw [integral_congr_ae (ae_of_all _ e1),
    integral_finsetSum _ fun p _ ↦ (hint p.2).const_mul (r u p.1 * O p.1 p.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, orbitAverage]

/-- **The chain integral of averaged kernels is a matrix trace**:
`∫ ∏_t M(u_t) k_{O_t}(u_t, u_{t+1}) dμ^{n+2}(u) = tr (O_0 A O_1 A ⋯ O_{n+1} A)`, `A` the averaged
Gram matrix. -/
theorem integral_prod_averagedKernel_eq_trace [DecidableEq κ]
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    {M : X → ℝ} (hM : Measurable M) {CM : ℝ} (hMb : ∀ u, |M u| ≤ CM) {r : X → κ → ℝ}
    (hr : ∀ α, Measurable fun u ↦ r u α) {Cr : ℝ} (hrb : ∀ u α, |r u α| ≤ Cr) {n : ℕ}
    (O : Fin (n + 2) → Matrix κ κ ℝ) :
    ∫ u, ∏ t, M (u t) * ∫ g, r (u t) ⬝ᵥ (O t *ᵥ r (act g (u (finRotate (n + 2) t)))) ∂γ
        ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
      trace (List.ofFn fun t ↦ O t * averagedGram μ γ act M r).prod := by
  set σ := finRotate (n + 2)
  set A := averagedGram μ γ act M r with hAdef
  set ρ : κ → X → ℝ := fun β ↦ orbitAverage γ act (fun v ↦ r v β) with hρ
  set F : (Fin (n + 2) → κ × κ) → Fin (n + 2) → X → ℝ := fun c t v ↦
    M v * r v (c t).1 * ρ (c (σ.symm t)).2 v with hF
  -- expand the integrand
  have hexp : ∀ u : Fin (n + 2) → X,
      ∏ t, M (u t) * ∫ g, r (u t) ⬝ᵥ (O t *ᵥ r (act g (u (σ t)))) ∂γ =
        ∑ c : Fin (n + 2) → κ × κ, (∏ t, O t (c t).1 (c t).2) * ∏ t, F c t (u t) := by
    intro u
    simp only [integral_dotProduct_mulVec_act_eq hact hr hrb, Finset.mul_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hreidx : ∏ t, ρ (c t).2 (u (σ t)) = ∏ t, ρ (c (σ.symm t)).2 (u t) := by
      refine Eq.trans ?_ (Equiv.prod_comp σ (fun t ↦ ρ (c (σ.symm t)).2 (u t)))
      exact Finset.prod_congr rfl fun t _ ↦ by simp only [Equiv.symm_apply_apply]
    calc ∏ t, M (u t) * (r (u t) (c t).1 * O t (c t).1 (c t).2 * ρ (c t).2 (u (σ t)))
        = (∏ t, O t (c t).1 (c t).2) * ((∏ t, (M (u t) * r (u t) (c t).1)) *
            ∏ t, ρ (c t).2 (u (σ t))) := by
          simp only [Finset.prod_mul_distrib]; ring
      _ = (∏ t, O t (c t).1 (c t).2) * ∏ t, F c t (u t) := by
          rw [hreidx, ← Finset.prod_mul_distrib]
  have hρm : ∀ β, Measurable (ρ β) := fun β ↦ measurable_orbitAverage hact (hr β)
  have hρb : ∀ β v, |ρ β v| ≤ Cr := fun β v ↦ abs_orbitAverage_le (fun u ↦ hrb u β) v
  have hFm : ∀ c t, Measurable (F c t) := fun c t ↦ (hM.mul (hr _)).mul (hρm _)
  have hFint : ∀ c, Integrable (fun u : Fin (n + 2) → X ↦
      (∏ t, O t (c t).1 (c t).2) * ∏ t, F c t (u t)) (Measure.pi fun _ ↦ μ) := by
    intro c
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (Finset.measurable_prod _ fun t _ ↦
      (hFm c t).comp (measurable_pi_apply t)).aestronglyMeasurable
      (∏ _t : Fin (n + 2), CM * Cr * Cr) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
    simp only [hF, abs_mul]
    have h0 : 0 ≤ CM := (abs_nonneg _).trans (hMb (u t))
    have h1 : 0 ≤ Cr := (abs_nonneg _).trans (hrb (u t) (c t).1)
    exact mul_le_mul (mul_le_mul (hMb _) (hrb _ _) (abs_nonneg _) h0) (hρb _ _) (abs_nonneg _)
      (mul_nonneg h0 h1)
  have hL : ∀ c : Fin (n + 2) → κ × κ, ∫ u, (∏ t, O t (c t).1 (c t).2) * ∏ t, F c t (u t)
      ∂(Measure.pi fun _ ↦ μ) =
        (∏ t, O t (c t).1 (c t).2) * ∏ t, A (c t).2 (c (σ t)).1 := by
    intro c
    rw [integral_const_mul, integral_fintype_prod_eq_prod (F c)]
    congr 1
    refine (Equiv.prod_comp σ _).symm.trans (Finset.prod_congr rfl fun t _ ↦ ?_)
    change ∫ v, M v * r v (c (σ t)).1 * ρ (c (σ.symm (σ t))).2 v ∂μ = A (c t).2 (c (σ t)).1
    rw [Equiv.symm_apply_apply]
    rfl
  rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ fun c _ ↦ hFint c,
    Finset.sum_congr rfl fun c _ ↦ hL c, trace_list_ofFn_prod]
  simp only [Matrix.mul_apply, Fintype.prod_sum]
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ ↦ κ)
    (fun _ ↦ κ)) _ (fun p ↦ ∏ t, O t (p.1 t) (p.2 t) * A (p.2 t) (p.1 (σ t))) fun c ↦ ?_).trans
    (Fintype.sum_prod_type' (fun (x y : Fin (n + 2) → κ) ↦
      ∏ t, O t (x t) (y t) * A (y t) (x (σ t))))
  rw [← Finset.prod_mul_distrib]
  rfl

end Trace

/-! ### Positivity of the averaged Gram matrix and the contraction bound -/

section Positive

variable [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant] {M : X → ℝ} {r : X → κ → ℝ}
  {CM Cr : ℝ}

/-- **The averaged Gram matrix is the Gram matrix of the averaged features**:
`A β α = ∫ M (P r_α) (P r_β) dμ`. -/
theorem averagedGram_eq (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    (hμ : ∀ g, MeasurePreserving (act g) μ μ) (hmul : ∀ g h u, act g (act h u) = act (g * h) u)
    (hM : Measurable M) (hMb : ∀ u, |M u| ≤ CM) (hMg : ∀ g u, M (act g u) = M u)
    (hr : ∀ α, Measurable fun u ↦ r u α) (hrb : ∀ u α, |r u α| ≤ Cr) (β α : κ) :
    averagedGram μ γ act M r β α = ∫ u, M u * orbitAverage γ act (fun v ↦ r v α) u *
      orbitAverage γ act (fun v ↦ r v β) u ∂μ :=
  integral_mul_mul_orbitAverage_eq hact hμ hmul hM (hr α) (hr β) hMb (fun u ↦ hrb u α)
    (fun u ↦ hrb u β) hMg

/-- **The averaged Gram matrix is positive semidefinite** (as a complex matrix) for a nonnegative
weight: `x* A x = ∫ M |∑_α x_α P r_α|² dμ ≥ 0`. -/
theorem posSemidef_map_ofReal_averagedGram [Finite κ]
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    (hμ : ∀ g, MeasurePreserving (act g) μ μ) (hmul : ∀ g h u, act g (act h u) = act (g * h) u)
    (hM : Measurable M) (hMb : ∀ u, |M u| ≤ CM) (hM0 : ∀ u, 0 ≤ M u)
    (hMg : ∀ g u, M (act g u) = M u) (hr : ∀ α, Measurable fun u ↦ r u α)
    (hrb : ∀ u α, |r u α| ≤ Cr) :
    ((averagedGram μ γ act M r).map fun x : ℝ ↦ (x : ℂ)).PosSemidef := by
  have := Fintype.ofFinite κ
  set ρ : κ → X → ℝ := fun β ↦ orbitAverage γ act (fun v ↦ r v β) with hρ
  have hA := averagedGram_eq (γ := γ) hact hμ hmul hM hMb hMg hr hrb
  have hρm : ∀ β, Measurable (ρ β) := fun β ↦ measurable_orbitAverage hact (hr β)
  have hρb : ∀ β v, |ρ β v| ≤ Cr := fun β v ↦ abs_orbitAverage_le (fun u ↦ hrb u β) v
  have hsymm : ∀ β α, averagedGram μ γ act M r β α = averagedGram μ γ act M r α β :=
    fun β α ↦ by
      rw [hA, hA]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun β α ↦ ?_, fun x ↦ ?_⟩
  · simp only [map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg _ (hsymm α β)
  -- the quadratic form is an integral of a square
  set w : X → ℂ := fun u ↦ ∑ α, x α * (ρ α u : ℂ) with hw
  have hterm : ∀ β α, Integrable (fun u ↦ ((M u * ρ α u * ρ β u : ℝ) : ℂ)) μ := fun β α ↦
    (Integrable.of_bound ((hM.mul (hρm α)).mul (hρm β)).aestronglyMeasurable (CM * Cr * Cr)
      (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
      have h0 : 0 ≤ CM := (abs_nonneg _).trans (hMb u)
      have h1 : 0 ≤ Cr := (abs_nonneg _).trans (hρb α u)
      exact mul_le_mul (mul_le_mul (hMb _) (hρb _ _) (abs_nonneg _) h0) (hρb _ _)
        (abs_nonneg _) (mul_nonneg h0 h1))).ofReal
  have hq : star x ⬝ᵥ ((averagedGram μ γ act M r).map (fun x : ℝ ↦ (x : ℂ)) *ᵥ x) =
      ∫ u, ((M u * ‖w u‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    have hsq : ∀ u, ((M u * ‖w u‖ ^ 2 : ℝ) : ℂ) =
        ∑ β, ∑ α, star (x β) * x α * ((M u * ρ α u * ρ β u : ℝ) : ℂ) := fun u ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', hw, map_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, RCLike.star_def, Complex.ofReal_mul]
      ring
    rw [integral_congr_ae (ae_of_all _ hsq), integral_finsetSum _ fun β _ ↦
      integrable_finsetSum _ fun α _ ↦ (hterm β α).const_mul _]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [integral_finsetSum _ fun α _ ↦ (hterm β α).const_mul _]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal, map_apply, hA]
    ring
  rw [hq, integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun u ↦ mul_nonneg (hM0 u) (by positivity))

/-- A real orthogonal matrix is a unitary complex matrix. -/
theorem map_ofReal_mem_unitaryGroup [Fintype κ] [DecidableEq κ] {O : Matrix κ κ ℝ}
    (hO : O ∈ orthogonalGroup κ ℝ) :
    O.map (fun x : ℝ ↦ (x : ℂ)) ∈ unitaryGroup κ ℂ := by
  have hstar : star (O.map fun x : ℝ ↦ (x : ℂ)) = (star O).map fun x : ℝ ↦ (x : ℂ) := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_map _ fun x ↦ (Complex.conj_ofReal x).symm]
  have hmap : ∀ P Q : Matrix κ κ ℝ, (P * Q).map (fun x : ℝ ↦ (x : ℂ)) =
      P.map (fun x : ℝ ↦ (x : ℂ)) * Q.map (fun x : ℝ ↦ (x : ℂ)) := fun P Q ↦
    Matrix.map_mul (f := Complex.ofRealHom)
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hstar, ← hmap, Unitary.star_mul_self_of_mem hO, Matrix.map_one _ Complex.ofReal_zero
      Complex.ofReal_one]
  · rw [hstar, ← hmap, Unitary.mul_star_self_of_mem hO, Matrix.map_one _ Complex.ofReal_zero
      Complex.ofReal_one]

/-- **The contraction bound for a chain of averaged kernels** (the abstract inequality behind
YM4/LP (eq:lp-transfer-contraction) L796–800, finitely many features): for orthogonal `O_t`,
`|∫ ∏_t M(u_t) k_{O_t}(u_t, u_{t+1})| ≤ ∫ ∏_t M(u_t) k_1(u_t, u_{t+1})`. -/
theorem abs_integral_prod_averagedKernel_le [Fintype κ] [DecidableEq κ]
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    (hμ : ∀ g, MeasurePreserving (act g) μ μ) (hmul : ∀ g h u, act g (act h u) = act (g * h) u)
    (hM : Measurable M) (hMb : ∀ u, |M u| ≤ CM) (hM0 : ∀ u, 0 ≤ M u)
    (hMg : ∀ g u, M (act g u) = M u) (hr : ∀ α, Measurable fun u ↦ r u α)
    (hrb : ∀ u α, |r u α| ≤ Cr) {n : ℕ} (O : Fin (n + 2) → Matrix κ κ ℝ)
    (hO : ∀ t, O t ∈ orthogonalGroup κ ℝ) :
    |∫ u, ∏ t, M (u t) * ∫ g, r (u t) ⬝ᵥ (O t *ᵥ r (act g (u (finRotate (n + 2) t)))) ∂γ
        ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ)| ≤
      ∫ u, ∏ t, M (u t) * ∫ g, r (u t) ⬝ᵥ r (act g (u (finRotate (n + 2) t))) ∂γ
        ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) := by
  set A := averagedGram μ γ act M r
  have hone := integral_prod_averagedKernel_eq_trace (μ := μ) (γ := γ) hact hM hMb hr hrb
    (fun _ : Fin (n + 2) ↦ (1 : Matrix κ κ ℝ))
  simp only [one_mulVec, one_mul] at hone
  rw [integral_prod_averagedKernel_eq_trace (μ := μ) (γ := γ) hact hM hMb hr hrb O, hone]
  set f : Matrix κ κ ℝ →+* Matrix κ κ ℂ := Complex.ofRealHom.mapMatrix
  have hf : ∀ P : Matrix κ κ ℝ, f P = P.map (fun x : ℝ ↦ (x : ℂ)) := fun P ↦ rfl
  have htr : ∀ P : Matrix κ κ ℝ, ((trace P : ℝ) : ℂ) = trace (f P) := fun P ↦
    AddMonoidHom.map_trace Complex.ofRealHom.toAddMonoidHom P
  have hAc := posSemidef_map_ofReal_averagedGram (μ := μ) (γ := γ) hact hμ hmul hM hMb hM0 hMg
    hr hrb
  have key := norm_trace_prod_ofFn_mul_le_re_trace_pow hAc (fun t ↦ f (O t))
    fun t ↦ norm_toEuclideanCLM_le_one_of_mem_unitaryGroup (map_ofReal_mem_unitaryGroup (hO t))
  have hL : f (List.ofFn fun t ↦ O t * A).prod = (List.ofFn fun t ↦ f (O t) * f A).prod := by
    rw [map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun t ↦ map_mul f _ _))
  have hR : (List.ofFn fun _ : Fin (n + 2) ↦ A).prod = A ^ (n + 2) := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [← hf] at key
  rw [← hL, ← htr, Complex.norm_real, Real.norm_eq_abs, ← map_pow, ← htr,
    Complex.ofReal_re] at key
  rwa [hR]

end Positive

/-! ### The chain integral of general kernels and the limit of feature approximations -/

section Limit

variable [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant] {M : X → ℝ} {CM : ℝ}

/-- **The cyclic chain integral of gauge-averaged kernels** `k_t`:
`Z(k) = ∫ ∏_t M(u_t) ∫ k_t(u_t, g • u_{t+1}) dγ(g) dμ^{n+2}(u)`, indices modulo `n + 2`. -/
def averagedChainIntegral (μ : Measure X) (γ : Measure 𝒢) (act : 𝒢 → X → X) (M : X → ℝ) {n : ℕ}
    (k : Fin (n + 2) → X → X → ℝ) : ℝ :=
  ∫ u, ∏ t, M (u t) * ∫ g, k t (u t) (act g (u (finRotate (n + 2) t))) ∂γ
    ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ)

omit [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant] in
/-- **The chain integral is continuous under uniform convergence of the kernels**: for measurable
kernels `k^N_t → k_t` uniformly, `k_t` bounded, `Z(k^N) → Z(k)`. -/
theorem tendsto_averagedChainIntegral (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2)
    (hM : Measurable M) (hMb : ∀ u, |M u| ≤ CM) {n : ℕ} {k : Fin (n + 2) → X → X → ℝ}
    {B : ℝ} (hkb : ∀ t a b, |k t a b| ≤ B)
    {kN : ℕ → Fin (n + 2) → X → X → ℝ} (hkN : ∀ N t, Measurable (Function.uncurry (kN N t)))
    (hconv : ∀ t, TendstoUniformly (fun N p ↦ Function.uncurry (kN N t) p)
      (Function.uncurry (k t)) atTop) :
    Tendsto (fun N ↦ averagedChainIntegral μ γ act M (kN N)) atTop
      (𝓝 (averagedChainIntegral μ γ act M k)) := by
  set σ := finRotate (n + 2)
  -- eventually the kernels are bounded by `B + 1`
  have hev : ∀ᶠ N in atTop, ∀ t a b, |kN N t a b| ≤ B + 1 := by
    have h := fun t ↦ (Metric.tendstoUniformly_iff.1 (hconv t)) 1 one_pos
    filter_upwards [Filter.eventually_all.2 h] with N hN t a b
    have := hN t (a, b)
    rw [Real.dist_eq, Function.uncurry_apply_pair, abs_sub_comm] at this
    calc |kN N t a b| = |k t a b + (kN N t a b - k t a b)| := by ring_nf
      _ ≤ |k t a b| + |kN N t a b - k t a b| := abs_add_le _ _
      _ ≤ B + 1 := add_le_add (hkb t a b) this.le
  -- measurability of the averaged kernels
  have hmeas : ∀ (K : X → X → ℝ), Measurable (Function.uncurry K) → ∀ t,
      Measurable fun u : Fin (n + 2) → X ↦ ∫ g, K (u t) (act g (u (σ t))) ∂γ := by
    intro K hK t
    have hm : Measurable fun p : (Fin (n + 2) → X) × 𝒢 ↦ (p.1 t, act p.2 (p.1 (σ t))) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        (hact.comp (measurable_snd.prodMk ((measurable_pi_apply (σ t)).comp measurable_fst)))
    have h : StronglyMeasurable fun p : (Fin (n + 2) → X) × 𝒢 ↦ K (p.1 t) (act p.2 (p.1 (σ t))) :=
      (hK.comp hm).stronglyMeasurable
    exact (h.integral_prod_right' (ν := γ)).measurable
  -- the inner integrals converge pointwise
  have hinner : ∀ t (a b : X), Tendsto (fun N ↦ ∫ g, kN N t a (act g b) ∂γ) atTop
      (𝓝 (∫ g, k t a (act g b) ∂γ)) := by
    intro t a b
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B + 1) ?_ ?_
      (integrable_const _) (ae_of_all _ fun g ↦ ((hconv t).tendsto_at (a, act g b)))
    · exact Eventually.of_forall fun N ↦ ((hkN N t).comp (measurable_const.prodMk
        (hact.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    · filter_upwards [hev] with N hN
      exact ae_of_all _ fun g ↦ (Real.norm_eq_abs _).trans_le (hN t a _)
  -- the integrands are bounded and converge pointwise
  have hI : ∀ (K : X → X → ℝ) (C : ℝ), (∀ a b, |K a b| ≤ C) → ∀ a b,
      |∫ g, K a (act g b) ∂γ| ≤ |C| := by
    intro K C hK a b
    have h := norm_integral_le_of_norm_le_const (μ := γ) (f := fun g ↦ K a (act g b)) (C := |C|)
      (ae_of_all _ fun g ↦ (Real.norm_eq_abs _).trans_le ((hK a _).trans (le_abs_self C)))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ∏ _t : Fin (n + 2), |CM| * |B + 1|) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun N ↦ (Finset.measurable_prod _ fun t _ ↦
      (hM.comp (measurable_pi_apply t)).mul (hmeas _ (hkN N t) t)).aestronglyMeasurable
  · filter_upwards [hev] with N hN
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul ((hMb _).trans (le_abs_self CM)) (hI _ _ (hN t) _ _) (abs_nonneg _)
      (abs_nonneg _)
  · exact ae_of_all _ fun u ↦ tendsto_finsetProd _ fun t _ ↦
      tendsto_const_nhds.mul (hinner t _ _)

omit [Group 𝒢] [MeasurableMul 𝒢] [γ.IsMulRightInvariant] in
/-- The kernel `⟨r a, O r b⟩` of finitely many measurable features is measurable. -/
theorem measurable_dotProduct_mulVec_uncurry [Fintype κ] {r : X → κ → ℝ}
    (hr : ∀ α, Measurable fun u ↦ r u α) (O : Matrix κ κ ℝ) :
    Measurable fun p : X × X ↦ r p.1 ⬝ᵥ (O *ᵥ r p.2) := by
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ ↦ ((hr i).comp measurable_fst).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((hr j).comp measurable_snd))

/-- **The contraction bound passes to uniform limits of feature kernels** (the abstract
inequality behind YM4/LP (eq:lp-transfer-contraction) L796–800 for kernels with infinitely many
features, such as the
Wilson time-step kernel `e^{β ⟨s(u), s(v)⟩}`): if the kernels `k_t` and `C` are uniform limits of
`⟨r^N(a), O^N_t r^N(b)⟩` and `⟨r^N(a), r^N(b)⟩` for common bounded measurable finite features
`r^N` and orthogonal `O^N_t`, then `|Z(k)| ≤ Z(C)`. -/
theorem abs_averagedChainIntegral_le_of_tendstoUniformly
    (hact : Measurable fun p : 𝒢 × X ↦ act p.1 p.2) (hμ : ∀ g, MeasurePreserving (act g) μ μ)
    (hmul : ∀ g h u, act g (act h u) = act (g * h) u) (hM : Measurable M)
    (hMb : ∀ u, |M u| ≤ CM) (hM0 : ∀ u, 0 ≤ M u) (hMg : ∀ g u, M (act g u) = M u) {n : ℕ}
    {k : Fin (n + 2) → X → X → ℝ} {B : ℝ} (hkb : ∀ t a b, |k t a b| ≤ B) {C : X → X → ℝ}
    {BC : ℝ} (hCb : ∀ a b, |C a b| ≤ BC) {κ : ℕ → Type*} [∀ N, Fintype (κ N)]
    [∀ N, DecidableEq (κ N)] (r : ∀ N, X → κ N → ℝ) (hr : ∀ N α, Measurable fun u ↦ r N u α)
    (hrb : ∀ N, ∃ c, ∀ u α, |r N u α| ≤ c) (O : ∀ N, Fin (n + 2) → Matrix (κ N) (κ N) ℝ)
    (hO : ∀ N t, O N t ∈ orthogonalGroup (κ N) ℝ)
    (hk : ∀ t, TendstoUniformly (fun N (p : X × X) ↦ r N p.1 ⬝ᵥ (O N t *ᵥ r N p.2))
      (Function.uncurry (k t)) atTop)
    (hC : TendstoUniformly (fun N (p : X × X) ↦ r N p.1 ⬝ᵥ r N p.2) (Function.uncurry C) atTop) :
    |averagedChainIntegral μ γ act M k| ≤
      averagedChainIntegral μ γ act M fun _ : Fin (n + 2) ↦ C := by
  have h1 := tendsto_averagedChainIntegral (μ := μ) (γ := γ) hact hM hMb hkb
    (kN := fun N t a b ↦ r N a ⬝ᵥ (O N t *ᵥ r N b))
    (fun N t ↦ measurable_dotProduct_mulVec_uncurry (hr N) (O N t)) hk
  have h2 := tendsto_averagedChainIntegral (μ := μ) (γ := γ) hact hM hMb
    (k := fun _ : Fin (n + 2) ↦ C)
    (fun _ ↦ hCb) (kN := fun N _ a b ↦ r N a ⬝ᵥ (1 *ᵥ r N b))
    (fun N _ ↦ measurable_dotProduct_mulVec_uncurry (hr N) 1)
    (fun _ ↦ by simp only [one_mulVec]; exact hC)
  refine le_of_tendsto_of_tendsto' h1.abs h2 fun N ↦ ?_
  obtain ⟨c, hc⟩ := hrb N
  have h := abs_integral_prod_averagedKernel_le (μ := μ) (γ := γ) hact hμ hmul hM hMb hM0 hMg
    (hr N) hc (O N) (hO N)
  simp only [one_mulVec]
  exact h

end Limit

end MeasureTheory
