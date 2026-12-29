/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDerivTreeNorm
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SymmetricUpdate

/-!
# The tree logarithm at the connected tree series, in the binder form of the reference frame

QED3.tex 31a47c5 prop:interacting-tree-log (l.18792–18809, proof l.18811–18946): for
`W(t) = V_0(t) + ∑_{n ≥ 1} T_n(V_+(t), …, V_+(t)) / n!`, `W` is analytic on the polydisc of
radius `t_x` and eq:interacting-tree-mixed bounds `∂_c ∂_{c'} (W - V_0)` by the tree norms of the
derivatives of `V_+`, with the weights `w_P = e^{ϑ_0 max_i d(u_i, P)}` and
`w_δ = e^{ϑ_0 max_{i,j} d(u_i, u_j)}` (eq:interacting-tree-norms, l.18440–18455). The reference
frame keeps both as premises (`hmixed`, `hW` of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`), with the derivatives of
`V_+` as binders given by derivatives along coordinate lines. This file proves both at the
connected tree series from the covariance bounds eq:interacting-Gaussian-covariance
(l.17798–17804), the smallness `α_G ρ_G(V_+(t); w_δ) ≤ 1/2` at every mark of the polydisc
(l.18913–18921, from the first line of eq:interacting-differentiated-norms and
eq:interacting-tree-smallness), the analyticity of `V_+` (l.18508) and the path condition of the
proof (l.18937–18946).

* `repr_empty_polymerInteraction_eq_zero`: `V_+` has no constant coefficient.
* `analyticOnNhd_and_treeMixed_of_tsum_connectedTree`

## References

* QED3.tex 31a47c5: l.17798–17804, l.18440–18455, l.18508, l.18792–18946.
* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra

namespace AbelianGauge

/-- **`V_+` has no constant coefficient** (QED3.tex 31a47c5 eq:interacting-tree-interaction
l.18499-18508: `V_+ = V - V_0`, `V_0(t) = ∑_X E^a_{00}(X; t)`, "`V_+` has no constant term"): for
every coarse kernel `K`, field map `F` and activities `E`, the element
`-∑_{j, j'} K j j' Ψ_j Ψ_{j'} + ∑_X F(E X) - ∑_X (E X)_∅` has constant coefficient `0` in every
basis. This is the premise `hV0` of `analyticOnNhd_and_treeMixed_of_tsum_connectedTree` at the
interaction of the reference frame (the premise `hDV` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` writes it). -/
theorem repr_empty_polymerInteraction_eq_zero {M N J P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [LinearOrder J] [Fintype J] (b' : Module.Basis J ℂ N)
    (K : J → J → ℂ) (F : M →ₗ[ℂ] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra ℂ M) :
    b'.ExteriorAlgebra.repr (-(∑ j, ∑ j', K j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      ∑ X ∈ 𝒳, ExteriorAlgebra.map F (E X) -
      algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (E X))) ∅ = 0 := by
  have hι : ∀ x : N, (algebraMapInv (ι ℂ x) : ℂ) = 0 := fun x ↦ by simp [algebraMapInv]
  rw [repr_empty_eq_algebraMapInv]
  simp [hι, algebraMapInv_map]

open scoped Matrix.Norms.L2Operator in
/-- REDUCTION, premises first: the covariance bounds eq:interacting-Gaussian-covariance
(l.17798–17804: `‖G‖ ≤ γ²`, the weighted row and column sums at most `α_G`, `d` a pseudometric on
the coarse sites); `V_+` without constant coefficient with coefficients analytic on the polydisc of
radius `t_x` (l.18508) and `V_0` analytic there; the smallness
`α_G ρ_G(V_+(t); w_δ) ≤ α_G r̄ ≤ 1/2` at every mark of the polydisc (l.18913–18921); the path
condition `d(P_c, P_{c'}) ≤ d(P_c, x) + d(x, x') + d(x', P_{c'})` (l.18937–18946), with the
index distances `d_J` and `d_P` above the site distances; the derivatives `∂_c V_+` and
`∂_{c'} ∂_c V_+` given along coordinate lines, as in the reference frame. WEAKER THAN THE PRINT,
said next: one field; the Gaussian is the replicated expectation of `G` with no invertibility; the
tree norms are those of `treeSumNorm`, `treeRootNorm` at `h_G = 1 + γ`.
**prop:interacting-tree-log at the connected tree series** (QED3.tex 31a47c5 l.18792–18809):
`W = V_0 + ∑_{n ≥ 0} T_{n+1}(V_+, …, V_+)/(n + 1)!` is analytic on the polydisc of radius `t_x`,
and for `c ≠ c'` and `|t|_∞ ≤ t_x/2`, eq:interacting-tree-mixed
`|∂_c ∂_{c'} (W - V_0)(t)| ≤ 2 N_G(∂_{c'} ∂_c V_+; 1) + 2 α_G N_G(∂_c V_+; w_{P_c})
ρ_G(∂_{c'} V_+; w_{P_{c'}}) e^{-ϑ_0 d(P_c, P_{c'})}` in the form of the premise `hmixed` of the
reference frame. Proof: `ExteriorAlgebra.analyticOnNhd_of_sub_eq_tsum_connectedTree` and
`ExteriorAlgebra.norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree` at the per-mark
degree bounds of `ρ_G(V_+(t); w_δ)` (`treeRootNorm_eq_sum_Icc`), the derivative elements
identified by `DifferentiableAt.hasDerivAt_update_apply` and
`AnalyticAt.iteratedFDeriv_two_single_eq_of_hasDerivAt`. -/
theorem analyticOnNhd_and_treeMixed_of_tsum_connectedTree {X σ : Type*} [Fintype X]
    [LinearOrder X] [Fintype σ] [DecidableEq σ] (G : Matrix X X ℂ)
    (e : ∀ n, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s)
    {V : (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} {V₀ : (σ → ℂ) → ℂ} {tx : ℝ}
    (htx : 0 < tx)
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV0 : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) ∅ = 0)
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    {γ αG ϑ₀ rbar : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ αG) (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) (hϑ₀ : 0 ≤ ϑ₀)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ αG)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ αG)
    (dJ : X ×ₗ Fin 2 → X ×ₗ Fin 2 → ℕ) (hdJ : ∀ q q', d (ofLex q).1 (ofLex q').1 ≤ dJ q q')
    (dP : σ → X ×ₗ Fin 2 → ℕ) (dPX : σ → X → ℝ) (hdP : ∀ c q, dPX c (ofLex q).1 ≤ dP c q)
    (dσ : σ → σ → ℝ) (hD : ∀ c c', c ≠ c' → ∀ x x', dσ c c' ≤ dPX c x + d x x' + dPX c' x')
    (hρ : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (diamWeight ϑ₀ dJ) (V s) ≤ rbar)
    (hsmall : αG * rbar ≤ 1 / 2)
    {DVf : σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {DDVf : σ → σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
      HasDerivAt (fun z ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
        (V (Function.update (Function.update t c' w) c z)) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (DVf c (Function.update t c' w)) S)
        (t c))
    (hdDV : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S,
      HasDerivAt (fun w ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr
        (DVf c (Function.update t c' w)) S)
        ((Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (DDVf c c' t) S) (t c')) :
    AnalyticOnNhd ℂ (fun s ↦ V₀ s + ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
        ((n + 1).factorial : ℂ)) (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx) ∧
    ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 ((fun s ↦ V₀ s + ∑' n, connectedTree G (e (n + 1))
          (fun _ ↦ V s) / ((n + 1).factorial : ℂ)) - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ) (fun _ ↦ 1) (DDVf c c' t) +
          2 * αG * treeSumNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ)
            (setDistWeight ϑ₀ (dP c)) (DVf c t) *
            treeRootNorm (Pi.basisFun ℂ (X ×ₗ Fin 2)) (1 + γ)
              (setDistWeight ϑ₀ (dP c')) (DVf c' t) * Real.exp (-ϑ₀ * dσ c c') := by
  set b := Pi.basisFun ℂ (X ×ₗ Fin 2)
  have hWV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      (fun s ↦ V₀ s + ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) /
        ((n + 1).factorial : ℂ)) s - V₀ s =
      ∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V s) / ((n + 1).factorial : ℂ) :=
    fun s _ ↦ add_sub_cancel_left _ _
  -- the degree bounds of `ρ_G(V_+(s); w_δ)` at every mark
  obtain ⟨MV, hMVd⟩ : ∃ MV : (σ → ℂ) → ℕ → ℝ, ∀ s k, MV s k = ⨆ u : X ×ₗ Fin 2,
      ∑ S ∈ univ.filter (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = k),
        ‖b.ExteriorAlgebra.repr (V s) S‖ * diamWeight ϑ₀ dJ S := ⟨_, fun _ _ ↦ rfl⟩
  have hw0 : ∀ S, 0 ≤ diamWeight ϑ₀ dJ S := fun S ↦ zero_le_one.trans (one_le_diamWeight hϑ₀ dJ S)
  have hMV0 : ∀ s k, 0 ≤ MV s k := fun s k ↦ by
    rw [hMVd]
    exact Real.iSup_nonneg fun u ↦ sum_nonneg fun S _ ↦ mul_nonneg (norm_nonneg _) (hw0 S)
  have hMV : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx, ∀ u k,
      ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖b.ExteriorAlgebra.repr (V s) S‖ * diamWeight ϑ₀ dJ S ≤ MV s k := fun s _ u k ↦ by
    rw [hMVd]
    exact le_ciSup (f := fun u : X ×ₗ Fin 2 ↦ ∑ S ∈ univ.filter
      (fun S : Finset (X ×ₗ Fin 2) ↦ u ∈ S ∧ #S = k),
        ‖b.ExteriorAlgebra.repr (V s) S‖ * diamWeight ϑ₀ dJ S) (Set.finite_range _).bddAbove u
  have hsm : ∀ s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx,
      αG * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q ≤ 1 / 2 := by
    intro s hs
    have heq : ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV s q =
        treeRootNorm b (1 + γ) (diamWeight ϑ₀ dJ) (V s) := by
      rw [treeRootNorm_eq_sum_Icc]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [hMVd]
      congr 1
      refine iSup_congr fun u ↦ ?_
      exact Finset.sum_congr (Finset.filter_congr fun S _ ↦ and_comm) fun _ _ ↦ rfl
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (hρ s hs) hα).trans hsmall
  -- the weights
  have hwP0 : ∀ c S, 0 ≤ setDistWeight ϑ₀ (dP c) S :=
    fun c S ↦ zero_le_one.trans (one_le_setDistWeight hϑ₀ (dP c) S)
  have hwP : ∀ c S, ∀ q ∈ S, Real.exp (ϑ₀ * dPX c (ofLex q).1) ≤ setDistWeight ϑ₀ (dP c) S := by
    intro c S q hq
    rw [setDistWeight]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hdP c q).trans ?_) hϑ₀)
    exact_mod_cast Finset.le_sup (f := dP c) hq
  have hwδ : ∀ S, ∀ q ∈ S, ∀ q' ∈ S,
      Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ diamWeight ϑ₀ dJ S := by
    intro S q hq q' hq'
    rw [diamWeight]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hdJ q q').trans ?_) hϑ₀)
    have h1 : dJ q q' ≤ S.sup fun j ↦ dJ q j := Finset.le_sup (f := fun j ↦ dJ q j) hq'
    have h2 : (S.sup fun j ↦ dJ q j) ≤ S.sup fun i ↦ S.sup fun j ↦ dJ i j :=
      Finset.le_sup (f := fun i ↦ S.sup fun j ↦ dJ i j) hq
    exact_mod_cast h1.trans h2
  -- the canonical derivative elements
  obtain ⟨A, hA⟩ : ∃ A : σ → σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ c c' t S,
      b.ExteriorAlgebra.repr (A c c' t) S = iteratedFDeriv ℂ 2
        (fun s ↦ b.ExteriorAlgebra.repr (V s) S) t ![Pi.single c 1, Pi.single c' 1] :=
    ⟨fun c c' t ↦ b.ExteriorAlgebra.equivFun.symm fun S ↦ iteratedFDeriv ℂ 2
        (fun s ↦ b.ExteriorAlgebra.repr (V s) S) t ![Pi.single c 1, Pi.single c' 1],
      fun c c' t S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨B, hB⟩ : ∃ B : σ → (σ → ℂ) → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ), ∀ c t S,
      b.ExteriorAlgebra.repr (B c t) S =
        fderiv ℂ (fun s ↦ b.ExteriorAlgebra.repr (V s) S) t (Pi.single c 1) :=
    ⟨fun c t ↦ b.ExteriorAlgebra.equivFun.symm fun S ↦
        fderiv ℂ (fun s ↦ b.ExteriorAlgebra.repr (V s) S) t (Pi.single c 1),
      fun c t S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  have H := norm_iteratedFDeriv_two_sub_le_treeNorm_of_tsum_connectedTree G e htx hWV hV hV0
    hγ hα hG d hd0 hds hdt hϑ₀ hrow hcol dPX dσ hD (fun c ↦ setDistWeight ϑ₀ (dP c))
    (diamWeight ϑ₀ dJ) hwP0 (one_le_diamWeight hϑ₀ dJ) hwP hwδ MV hMV0 hMV hsm hA hB
  refine ⟨analyticOnNhd_of_sub_eq_tsum_connectedTree G e hWV hV₀ hV hV0 hγ hα hG d hd0 hϑ₀ hrow
    hcol (diamWeight ϑ₀ dJ) (one_le_diamWeight hϑ₀ dJ) MV hMV0 hMV hsm, ?_⟩
  intro c c' hcc t ht
  have htU : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx :=
    Set.mem_univ_pi.2 fun i ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [ht i]
  have hBe : ∀ a a', a ≠ a' → B a t = DVf a t := fun a a' haa ↦ by
    refine b.ExteriorAlgebra.ext_elem fun S ↦ ?_
    rw [hB]
    have h1 := (hV S t htU).differentiableAt.hasDerivAt_update_apply a
    have h2 := (hDV a a' haa t ht).self_of_nhds S
    rw [Function.update_eq_self] at h2
    exact h1.unique h2
  have hAe : A c c' t = DDVf c c' t := by
    refine b.ExteriorAlgebra.ext_elem fun S ↦ ?_
    rw [hA]
    exact (hV S t htU).iteratedFDeriv_two_single_eq_of_hasDerivAt
      (g := fun u ↦ b.ExteriorAlgebra.repr (DVf c u) S) hcc
      ((hDV c c' hcc t ht).mono fun w hw ↦ hw S) (hdDV c c' hcc t ht S)
  have h := H c c' hcc t ht
  rw [hAe, hBe c c' hcc, hBe c' c hcc.symm] at h
  exact h

end AbelianGauge

/-- info:
'AbelianGauge.repr_empty_polymerInteraction_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.repr_empty_polymerInteraction_eq_zero

/-- info:
'AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree
