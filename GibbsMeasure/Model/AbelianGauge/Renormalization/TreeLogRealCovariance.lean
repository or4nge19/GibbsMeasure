/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TreeLogConnectedSeries
public import GibbsMeasure.Model.AbelianGauge.Renormalization.RealCovarianceDecay
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The tree logarithm at the real covariance

QED3.tex 31a47c5 prop:interacting-tree-log (l.18792–18809) at `G = D_*(𝒜)⁻¹`: the reduction
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree` with its covariance premises
eq:interacting-Gaussian-covariance (l.17798–17804) discharged at the coarse operator of a `U(1)`
connection with averaging phases of modulus one
(`AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance`), and its
analyticity premises on `V_+` and `V_0` (l.18499–18508: "It is even and analytic") reduced to the
complex differentiability of the coarse kernel `K(t)`, of the substitution `H_*^#` and of the
activities on the polydisc of radius `t_x`.

* `AbelianGauge.differentiableOn_repr_polymerInteraction`,
  `AbelianGauge.analyticOnNhd_repr_polymerInteraction`: the coefficients of
  `V_+ = -⟨Ψ̄, K Ψ⟩ + ∑_X E^a(X)[H Ψ] - V_0` are holomorphic, hence analytic (Osgood's lemma,
  `DifferentiableOn.analyticOnNhd_of_finiteDimensional`), where `K`, `H` and the activities are.
* `AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`:
  prop:interacting-tree-log at `G = D_*(u)⁻¹`, a REDUCTION.

## References

* QED3.tex 31a47c5: l.17780–17805, l.18499–18508, l.18792–18946.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- **The covariance bounds under a relabelling of the indices**: if `A` has `‖A‖ ≤ c₁` and its
rows and columns with the weight `e^{ϑ₀ d}` have sums at most `c₂`, then so has
`A.submatrix e e` for an equivalence `e`, with the weight `e^{ϑ₀ d(e ·, e ·)}`. -/
theorem l2_opNorm_and_sum_norm_submatrix_le {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) {A : Matrix Y Y ℂ} {d : Y → Y → ℝ} {ϑ₀ c₁ c₂ : ℝ}
    (h : ‖A‖ ≤ c₁ ∧ (∀ y, ∑ y', ‖A y y'‖ * Real.exp (ϑ₀ * d y y') ≤ c₂) ∧
      ∀ y', ∑ y, ‖A y y'‖ * Real.exp (ϑ₀ * d y y') ≤ c₂) :
    ‖A.submatrix e e‖ ≤ c₁ ∧
      (∀ x, ∑ z, ‖A.submatrix e e x z‖ * Real.exp (ϑ₀ * d (e x) (e z)) ≤ c₂) ∧
      ∀ z, ∑ x, ‖A.submatrix e e x z‖ * Real.exp (ϑ₀ * d (e x) (e z)) ≤ c₂ :=
  ⟨(l2_opNorm_submatrix_equiv A e e).trans_le h.1, fun x ↦
    (Equiv.sum_comp e fun y' ↦ ‖A (e x) y'‖ * Real.exp (ϑ₀ * d (e x) y')).trans_le (h.2.1 (e x)),
    fun z ↦
    (Equiv.sum_comp e fun y ↦ ‖A y (e z)‖ * Real.exp (ϑ₀ * d y (e z))).trans_le (h.2.2 (e z))⟩

end Matrix

namespace AbelianGauge

/-- **The coefficients of the polymer interaction are holomorphic** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499–18508): if the entries of `K s`, the coordinates of the
substitution `F s` and the coefficients of the activities `E X s` are complex differentiable on
`U`, so are the coefficients of
`V_+(s) = -∑_{j, j'} K s j j' Ψ_j Ψ_{j'} + ∑_X F(s)(E X s) - ∑_X (E X s)_∅`. -/
theorem differentiableOn_repr_polymerInteraction {E M N I J P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Finite I]
    [LinearOrder I] [Fintype J] [LinearOrder J] (bM : Module.Basis I ℂ M)
    (bN : Module.Basis J ℂ N) {U : Set E} {K : E → J → J → ℂ} {F : E → M →ₗ[ℂ] N}
    (𝒳 : Finset P) {Ea : P → E → ExteriorAlgebra ℂ M}
    (hK : ∀ j j', DifferentiableOn ℂ (fun s ↦ K s j j') U)
    (hF : ∀ m j, DifferentiableOn ℂ (fun s ↦ bN.repr (F s m) j) U)
    (hE : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (Ea X s) S) U)
    (S : Finset J) :
    DifferentiableOn ℂ (fun s ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', K s j j' •
      (ι ℂ (bN j) * ι ℂ (bN j'))) + ∑ X ∈ 𝒳, ExteriorAlgebra.map (F s) (Ea X s) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (Ea X s))) S) U := by
  have hE0 : ∀ X ∈ 𝒳, DifferentiableOn ℂ (fun s ↦ algebraMapInv (Ea X s)) U :=
    fun X hX ↦ (hE X hX ∅).congr fun s _ ↦ (repr_empty_eq_algebraMapInv bM _).symm
  have h : ∀ s, bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', K s j j' •
      (ι ℂ (bN j) * ι ℂ (bN j'))) + ∑ X ∈ 𝒳, ExteriorAlgebra.map (F s) (Ea X s) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (Ea X s))) S =
      -(∑ j, ∑ j', K s j j' * bN.ExteriorAlgebra.repr (ι ℂ (bN j) * ι ℂ (bN j')) S) +
        ∑ X ∈ 𝒳, bN.ExteriorAlgebra.repr (ExteriorAlgebra.map (F s) (Ea X s)) S -
          (∑ X ∈ 𝒳, algebraMapInv (Ea X s)) * bN.ExteriorAlgebra.repr 1 S := fun s ↦ by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [map_sub, map_add, map_neg, map_sum, map_smul, Finsupp.coe_sub, Finsupp.coe_add,
      Finsupp.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [h]
  exact ((DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.fun_sum fun j' _ ↦
    (hK j j').mul_const _).neg.add (DifferentiableOn.fun_sum fun X hX ↦
      differentiableOn_repr_map_of_differentiableOn bM bN F hF (hE X hX) S)).sub
    ((DifferentiableOn.fun_sum fun X hX ↦ hE0 X hX).mul_const _)

/-- **Witness at non-constant data** for `differentiableOn_repr_polymerInteraction`: the kernel
`K s = s`, the substitution `s • F₀` and the activities `s · 1` on `ℂ`. -/
theorem differentiableOn_repr_polymerInteraction_witness {M N I J P : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Finite I] [LinearOrder I] [Fintype J]
    [LinearOrder J] (bM : Module.Basis I ℂ M) (bN : Module.Basis J ℂ N) (F₀ : M →ₗ[ℂ] N)
    (𝒳 : Finset P) (S : Finset J) :
    DifferentiableOn ℂ (fun s : ℂ ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', s •
      (ι ℂ (bN j) * ι ℂ (bN j'))) +
      ∑ _X ∈ 𝒳, ExteriorAlgebra.map (s • F₀) (algebraMap ℂ (ExteriorAlgebra ℂ M) s) -
      algebraMap ℂ (ExteriorAlgebra ℂ N)
        (∑ _X ∈ 𝒳, algebraMapInv (algebraMap ℂ (ExteriorAlgebra ℂ M) s))) S) Set.univ :=
  differentiableOn_repr_polymerInteraction bM bN (K := fun s _ _ ↦ s) (F := fun s ↦ s • F₀) 𝒳
    (Ea := fun _ s ↦ algebraMap ℂ (ExteriorAlgebra ℂ M) s) (fun _ _ ↦ differentiableOn_id)
    (fun m j ↦ by
      simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact differentiableOn_id.mul_const _)
    (fun _ _ S' ↦ by
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact differentiableOn_id.mul_const _) S

/-- **The coefficients of the polymer interaction are analytic** on an open set of a
finite-dimensional complex space where those of `K`, `F` and the activities are complex
differentiable (Osgood's lemma, `DifferentiableOn.analyticOnNhd_of_finiteDimensional`). -/
theorem analyticOnNhd_repr_polymerInteraction {E M N I J P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [Finite I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (bM : Module.Basis I ℂ M) (bN : Module.Basis J ℂ N) {U : Set E} (hU : IsOpen U)
    {K : E → J → J → ℂ} {F : E → M →ₗ[ℂ] N} (𝒳 : Finset P) {Ea : P → E → ExteriorAlgebra ℂ M}
    (hK : ∀ j j', DifferentiableOn ℂ (fun s ↦ K s j j') U)
    (hF : ∀ m j, DifferentiableOn ℂ (fun s ↦ bN.repr (F s m) j) U)
    (hE : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (Ea X s) S) U)
    (S : Finset J) :
    AnalyticOnNhd ℂ (fun s ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', K s j j' •
      (ι ℂ (bN j) * ι ℂ (bN j'))) + ∑ X ∈ 𝒳, ExteriorAlgebra.map (F s) (Ea X s) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (Ea X s))) S) U :=
  (differentiableOn_repr_polymerInteraction bM bN 𝒳 hK hF hE S).analyticOnNhd_of_finiteDimensional
    hU

/-- **The analyticity premises at the polymer interaction**: if `V` and `V_0` are given by
eq:interacting-tree-interaction (l.18499–18508) from `K`, `F` and activities `E X`, with `K` and
`F` complex differentiable on the open polydisc of radius `t_x` and the activities on the closed
one, then the coefficients of `V` are analytic on the open polydisc, `V` has no constant
coefficient there, and `V_0` is analytic there: the premises `hV`, `hV0`, `hV₀` of
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree`. -/
theorem analyticOnNhd_and_repr_empty_of_polymerInteraction {σ M N I J P : Type*} [Fintype σ]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Finite I] [LinearOrder I]
    [Fintype J] [LinearOrder J] (bM : Module.Basis I ℂ M) (bN : Module.Basis J ℂ N)
    (𝒳 : Finset P) {Ea : P → (σ → ℂ) → ExteriorAlgebra ℂ M} {K : (σ → ℂ) → J → J → ℂ}
    {F : (σ → ℂ) → M →ₗ[ℂ] N} {V : (σ → ℂ) → ExteriorAlgebra ℂ N} {V₀ : (σ → ℂ) → ℂ}
    (hVd : ∀ s, V s = -(∑ j, ∑ j', K s j j' • (ι ℂ (bN j) * ι ℂ (bN j'))) +
      ∑ X ∈ 𝒳, ExteriorAlgebra.map (F s) (Ea X s) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (Ea X s)))
    (hV₀d : ∀ s, V₀ s = ∑ X ∈ 𝒳, algebraMapInv (Ea X s)) {tx : ℝ}
    (hK : ∀ j j', DifferentiableOn ℂ (fun s ↦ K s j j')
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hF : ∀ m j, DifferentiableOn ℂ (fun s ↦ bN.repr (F s m) j)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (Ea X s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx)) :
    (∀ S, AnalyticOnNhd ℂ (fun s ↦ bN.ExteriorAlgebra.repr (V s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx)) ∧
    (∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, bN.ExteriorAlgebra.repr (V s) ∅ = 0) ∧
    AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) := by
  have hU : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hEo : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (Ea X s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) := fun X hX S ↦
    (hEan X hX S).mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  refine ⟨fun S ↦ ?_, fun s _ ↦ ?_, ?_⟩
  · simp only [hVd]
    exact analyticOnNhd_repr_polymerInteraction bM bN hU 𝒳 hK hF hEo S
  · rw [hVd]
    exact repr_empty_polymerInteraction_eq_zero bN (K s) (F s) 𝒳 fun X ↦ Ea X s
  · have h : V₀ = fun s ↦ ∑ X ∈ 𝒳, bM.ExteriorAlgebra.repr (Ea X s) ∅ := funext fun s ↦ by
      rw [hV₀d]
      exact sum_congr rfl fun X _ ↦ (repr_empty_eq_algebraMapInv bM _).symm
    rw [h]
    exact (DifferentiableOn.fun_sum fun X hX ↦ hEo X hX ∅).analyticOnNhd_of_finiteDimensional hU

/-- **eq:interacting-Gaussian-covariance at a matrix equal to `D_*(u)⁻¹`**: the conclusion of
`AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance` for a matrix
`G` over `(ℤ/N)³ × (Fin 2 ⊕ Fin 2)` with `G = D_*(u)⁻¹`. -/
theorem l2_opNorm_and_sum_norm_le_gaussianCovariance_of_eq {a N : ℕ} [NeZero a] [NeZero N]
    {γs : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ ν, (γs ν).IsHermitian)
    (hγγ : ∀ μ ν, γs μ * γs ν + γs ν * γs μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK6 : |w (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6) {b bm μ μm ϑ₀ : ℝ} (hbm0 : 0 < bm)
    (hbm : bm ≤ b) (hμm0 : 0 < μm) (hμm : μm ≤ μ) (hμe : μm ≤ 12 * Real.exp 1)
    (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (u : CubicalCell (Fin 3 → ZMod (a * N)) (Fin 3) 1 → Circle)
    (ψ : (Fin 3 → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    {G : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    (hGd : G = (coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) γs w ρ
      (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹) :
    ‖G‖ ≤ √(bm⁻¹ + μm⁻¹) ^ 2 ∧
      (∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) ∧
      ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3 := by
  subst hGd
  exact l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance hγ hγγ hw0 hwb hρ hK6
    hbm0 hbm hμm0 hμm hμe hϑ₀ hϑ₀θ u ψ hψ

/-- REDUCTION, premises first: the physical hypotheses of
`AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance` (a `U(1)`
connection `u`, averaging phases of modulus one, `η = a⁻¹`, `(|w_3|/2)(|ρ| + 1) ≤ 6`,
`0 < b₋ ≤ b`, `0 < μ₋ ≤ μ`, `θ_CT = μ₋/(12e) ≤ 1`, `0 ≤ ϑ₀ ≤ θ_CT/2`); `G = D_*(u)⁻¹` relabelled
along an equivalence `eX` of an ordered index type with `(ℤ/N)³ × (Fin 2 ⊕ Fin 2)`; `V_+` and
`V_0` given by eq:interacting-tree-interaction (l.18499–18508) from a coarse kernel `K`, a
substitution `H` and activities `E^a`, with `K` and `H` complex differentiable on the open polydisc
of radius `t_x` and the activities on the closed one (the premise `hEan` of the reference frame);
the premises of `analyticOnNhd_and_treeMixed_of_tsum_connectedTree` on the norms and derivatives,
at `γ = g = (b₋⁻¹ + μ₋⁻¹)^{1/2}`, `α_G = 2b₋⁻¹ + 4eμ₋⁻¹(24/θ_CT)³` and the periodic sup distance
of the coarse sites through `eX`. DISCHARGED: eq:interacting-Gaussian-covariance (the premises
`hG`, `hrow`, `hcol` and the metric premises), the analyticity of `V_+` and `V_0`, and `V_+`
without constant coefficient. WEAKER THAN THE PRINT, said next: as
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree`.
**prop:interacting-tree-log at the real covariance** (QED3.tex 31a47c5 l.18792–18809): the
conclusion of `analyticOnNhd_and_treeMixed_of_tsum_connectedTree` at these data. -/
theorem analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle {a N : ℕ} [NeZero a]
    [NeZero N] {X : Type*} [Fintype X] [LinearOrder X]
    (eX : X ≃ (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) {σ : Type*} [Fintype σ]
    [DecidableEq σ] {γs : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hγ : ∀ ν, (γs ν).IsHermitian)
    (hγγ : ∀ μ ν, γs μ * γs ν + γs ν * γs μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK6 : |w (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6) {b bm μ μm ϑ₀ : ℝ} (hbm0 : 0 < bm)
    (hbm : bm ≤ b) (hμm0 : 0 < μm) (hμm : μm ≤ μ) (hμe : μm ≤ 12 * Real.exp 1)
    (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (u : CubicalCell (Fin 3 → ZMod (a * N)) (Fin 3) 1 → Circle)
    (ψ : (Fin 3 → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    {A : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    (hAd : A = (coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) γs w ρ
      (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹)
    (e : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) {Mg Pg I : Type*} [AddCommGroup Mg]
    [Module ℂ Mg] [Finite I] [LinearOrder I] (bM : Module.Basis I ℂ Mg) (𝒳 : Finset Pg)
    {Ea : Pg → (σ → ℂ) → ExteriorAlgebra ℂ Mg}
    {Kc : (σ → ℂ) → X ×ₗ Fin 2 →
      X ×ₗ Fin 2 → ℂ}
    {Hf : (σ → ℂ) → Mg →ₗ[ℂ] (X ×ₗ Fin 2 → ℂ)}
    {V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {V₀ : (σ → ℂ) → ℂ}
    (hVd : ∀ s, V s = -(∑ j, ∑ j', Kc s j j' •
      (ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j) *
        ι ℂ (Pi.basisFun ℂ (X ×ₗ Fin 2) j'))) +
      ∑ X ∈ 𝒳, ExteriorAlgebra.map (Hf s) (Ea X s) -
      algebraMap ℂ _ (∑ X ∈ 𝒳, algebraMapInv (Ea X s)))
    (hV₀d : ∀ s, V₀ s = ∑ X ∈ 𝒳, algebraMapInv (Ea X s)) {tx : ℝ} (htx : 0 < tx)
    (hKc : ∀ j j', DifferentiableOn ℂ (fun s ↦ Kc s j j')
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hHf : ∀ m j, DifferentiableOn ℂ (fun s ↦
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).repr (Hf s m) j)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hEan : ∀ X ∈ 𝒳, ∀ S, DifferentiableOn ℂ (fun s ↦ bM.ExteriorAlgebra.repr (Ea X s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) tx)) {rbar : ℝ}
    (dJ : X ×ₗ Fin 2 →
      X ×ₗ Fin 2 → ℕ)
    (hdJ : ∀ q q', (ZMod.torusSupDist (eX (ofLex q).1).1 (eX (ofLex q').1).1 : ℝ) ≤ dJ q q')
    (dP : σ → X ×ₗ Fin 2 → ℕ)
    (dPX : σ → X → ℝ)
    (hdP : ∀ c q, dPX c (ofLex q).1 ≤ dP c q) (dσ : σ → σ → ℝ)
    (hD : ∀ c c', c ≠ c' → ∀ x x',
      dσ c c' ≤ dPX c x + ZMod.torusSupDist (eX x).1 (eX x').1 + dPX c' x')
    (hρb : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2))
        (1 + √(bm⁻¹ + μm⁻¹)) (diamWeight ϑ₀ dJ) (V s) ≤ rbar)
    (hsmall : (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤
      1 / 2)
    {DVf : σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {DDVf : σ → σ → (σ → ℂ) →
      ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ z' in 𝓝 (t c'), ∀ S,
      HasDerivAt (fun z ↦
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (V (Function.update (Function.update t c' z') c z)) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (DVf c (Function.update t c' z')) S) (t c))
    (hdDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
      HasDerivAt (fun z' ↦
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (DVf c (Function.update t c' z')) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
          (DDVf c c' t) S) (t c')) :
    AnalyticOnNhd ℂ (fun s ↦ V₀ s + ∑' n, connectedTree (A.submatrix eX eX) (e (n + 1))
        (fun _ ↦ V s) / ((n + 1).factorial : ℂ)) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) ∧
    ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 ((fun s ↦ V₀ s + ∑' n, connectedTree (A.submatrix eX eX) (e (n + 1))
          (fun _ ↦ V s) / ((n + 1).factorial : ℂ)) - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2))
            (1 + √(bm⁻¹ + μm⁻¹)) (fun _ ↦ 1) (DDVf c c' t) +
          2 * (2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) *
            treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2))
              (1 + √(bm⁻¹ + μm⁻¹)) (setDistWeight ϑ₀ (dP c)) (DVf c t) *
            treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2))
              (1 + √(bm⁻¹ + μm⁻¹)) (setDistWeight ϑ₀ (dP c')) (DVf c' t) *
            Real.exp (-ϑ₀ * dσ c c') := by
  have hV := analyticOnNhd_and_repr_empty_of_polymerInteraction bM _ 𝒳 hVd hV₀d hKc hHf hEan
  have hcov := Matrix.l2_opNorm_and_sum_norm_submatrix_le eX
    (d := fun y y' : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ (ZMod.torusSupDist y.1 y'.1 : ℝ))
    (l2_opNorm_and_sum_norm_le_gaussianCovariance_of_eq hγ hγγ hw0 hwb hρ hK6 hbm0 hbm hμm0 hμm
      hμe hϑ₀ hϑ₀θ u ψ hψ hAd)
  have hα : 0 ≤ 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3 := by
    positivity
  exact analyticOnNhd_and_treeMixed_of_tsum_connectedTree (A.submatrix eX eX) e htx hV.1 hV.2.1
    hV.2.2 (Real.sqrt_nonneg _) hα hcov.1 (fun x z ↦ (ZMod.torusSupDist (eX x).1 (eX z).1 : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun x y ↦ congrArg (Nat.cast : ℕ → ℝ) (ZMod.torusSupDist_comm (eX x).1 (eX y).1))
    (fun x y z ↦ by exact_mod_cast ZMod.torusSupDist_triangle (eX x).1 (eX y).1 (eX z).1) hϑ₀
    hcov.2.1 hcov.2.2 dJ hdJ dP dPX hdP dσ hD hρb hsmall hDV hdDV

end AbelianGauge

/-- info:
'AbelianGauge.differentiableOn_repr_polymerInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_repr_polymerInteraction

/-- info:
'AbelianGauge.analyticOnNhd_repr_polymerInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_repr_polymerInteraction

/-- info:
'AbelianGauge.differentiableOn_repr_polymerInteraction_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_repr_polymerInteraction_witness

/-- info:
'AbelianGauge.analyticOnNhd_and_repr_empty_of_polymerInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_and_repr_empty_of_polymerInteraction

/-- info:
'AbelianGauge.l2_opNorm_and_sum_norm_le_gaussianCovariance_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.l2_opNorm_and_sum_norm_le_gaussianCovariance_of_eq

/-- info:
'Matrix.l2_opNorm_and_sum_norm_submatrix_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.l2_opNorm_and_sum_norm_submatrix_le

open AbelianGauge

/-- info:
'AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle
