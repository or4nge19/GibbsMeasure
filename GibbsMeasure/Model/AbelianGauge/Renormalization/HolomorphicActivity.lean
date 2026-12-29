/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The activity space as a Banach space

The analytic part of the activity space `K_k^{x,ℂ}` of [RN1, §2.2] is a space of functions on
the connection domain: families `E(X; ζ)`, `ζ ∈ dom`, holomorphic on the domain, local, reading
the connections only on the bonds of their polymer, with the norm
`‖E‖ = sup_X e^{κ d(X)} sup_{ζ ∈ dom} ‖E(X; ζ)‖_w` ([RN1, eq:rg-activity-norm]). Here the
families live on the subtype `dom` (`holomorphicActivitySpace`): their coefficients are continuous
on `dom` and holomorphic on the open domain `interior dom` (the extension by zero,
`extendFamily`, is complex differentiable there). For positive generator weights the activity
norm is a norm on it (`eq_zero_of_activityNorm_eq_zero`) and the space is a complex Banach space
(the instances `NormedAddCommGroup`, `NormedSpace ℂ`, `CompleteSpace`).

Completeness is the closedness of the defining conditions under uniform limits:

* a Cauchy sequence in the activity norm converges coefficientwise, uniformly in the polymer and
  the connection, to a family of the same kind (`exists_tendsto_activityNorm`);
* holomorphy passes to uniform limits on an open subset of a complex normed space
  (`TendstoUniformlyOn.differentiableOn_of_normedSpace`: the Cauchy estimate
  `norm_fderiv_le_of_forall_mem_ball` makes the derivatives uniformly Cauchy, and the limit of the
  derivatives is the derivative of the limit, `hasFDerivAt_of_tendstoUniformlyOn`); Mathlib has
  the case of the complex line (`TendstoLocallyUniformlyOn.differentiableOn`);
* continuity, locality (a finite-dimensional, hence closed, subspace of coefficients) and
  connection locality (pointwise equalities) pass to the limit.

On an open domain (the domains of [RN1] are open) the continuity clause follows from holomorphy
and the members are exactly [RN1]'s families (`mem_holomorphicActivitySpace_of_isOpen`); on a
closed domain they are the families continuous up to the boundary. The generator weights
`h_{k,1}, h_{k,2}` of [RN1] are positive (`fact_activityLegWeight_pos`).

The families of `activitySpace`, holomorphic on a neighbourhood `U` of the domain, restrict into
the space with the same norm (`restrictFamily_mem_holomorphicActivitySpace`,
`activityNorm_restrictFamily`); on an open domain the extension by zero of a member lies in
`activitySpace` with `U = dom` (`extendFamily_mem_activitySpace`). The normalized remainder of the
extraction maps the space to itself (`remainderFamily_mem_holomorphicActivitySpace`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 (eq:rg-activity-norm).
-/

@[expose] public section

open Filter Finset Metric Module Topology ExteriorAlgebra
open scoped ENNReal

section Weierstrass

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {l : Filter ι} [l.NeBot]

/-- **Weierstrass' theorem on a complex normed space**: a uniform limit on an open set of
complex differentiable maps is complex differentiable. On a ball inside the set the derivatives
are uniformly Cauchy on the half ball by the Cauchy estimate, and the limit of the derivatives is
the derivative of the limit. -/
theorem TendstoUniformlyOn.differentiableOn_of_normedSpace {f : ι → E → F} {g : E → F}
    {U : Set E} (hU : IsOpen U) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hfg : TendstoUniformlyOn f g l U) : DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  have hdiff : ∀ n, ∀ y ∈ ball x R, DifferentiableAt ℂ (f n) y := fun n y hy ↦
    (hf n y (hRU hy)).differentiableAt (hU.mem_nhds (hRU hy))
  have hR2 : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hC : UniformCauchySeqOn (fun n ↦ fderiv ℂ (f n)) l (ball x (R / 2)) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    filter_upwards [(hfg.mono hRU).uniformCauchySeqOn _
      (Metric.dist_mem_uniformity (by positivity : 0 < ε * R / 4))] with m hm y hy
    apply hεu
    have hy' : y ∈ ball x R := hR2 hy
    have hsub : DifferentiableOn ℂ (f m.1 - f m.2) (ball x R) := fun z hz ↦
      ((hdiff m.1 z hz).sub (hdiff m.2 z hz)).differentiableWithinAt
    have hb : ∀ z ∈ ball x R, ‖(f m.1 - f m.2) z‖ ≤ ε * R / 4 := fun z hz ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hm z hz).le
    have key := norm_fderiv_le_of_forall_mem_ball hsub hb hy'
    rw [fderiv_sub (hdiff m.1 y hy') (hdiff m.2 y hy')] at key
    have hd : dist y x < R / 2 := hy
    rw [dist_eq_norm]
    calc ‖fderiv ℂ (f m.1) y - fderiv ℂ (f m.2) y‖ ≤ ε * R / 4 / (R - dist y x) := key
      _ ≤ ε * R / 4 / (R / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hε hR]
  have hT : TendstoUniformlyOn (fun n ↦ fderiv ℂ (f n))
      (fun y ↦ limUnder l fun n ↦ fderiv ℂ (f n) y) l (ball x (R / 2)) :=
    hC.tendstoUniformlyOn_of_tendsto fun y hy ↦
      tendsto_nhds_limUnder (CompleteSpace.complete (hC.cauchy_map hy))
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hT
    (fun n y hy ↦ (hdiff n y (hR2 hy)).hasFDerivAt)
    (fun y hy ↦ hfg.tendsto_at (hRU (hR2 hy)))
    (mem_ball_self (by linarith))).differentiableAt.differentiableWithinAt

end Weierstrass

namespace ExteriorAlgebra

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I]

/-- **One monomial is at most the weighted coefficient norm**: `‖xₛ‖ ∏_{i ∈ s} w i ≤ ‖x‖_w`. -/
theorem norm_repr_mul_prod_le_weightedCoeffNorm (b : Basis I R M) {w : I → ℝ} (hw : 0 ≤ w)
    (x : ExteriorAlgebra R M) (s : Finset I) :
    ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i ≤ weightedCoeffNorm b w x :=
  single_le_sum (f := fun s ↦ ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i)
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)) (mem_univ s)

end ExteriorAlgebra

namespace ExteriorAlgebra

variable {ι M I : Type*} [AddCommGroup M] [Module ℂ M] [Finite I] [LinearOrder I]

/-- **Subspaces are closed under coefficientwise limits**: the coefficients range over the
finite-dimensional space `Finset I → ℂ`, where every subspace is closed. -/
theorem mem_of_tendsto_repr (b : Basis I ℂ M) {W : Submodule ℂ (ExteriorAlgebra ℂ M)}
    {l : Filter ι} [l.NeBot] {x : ι → ExteriorAlgebra ℂ M} {y : ExteriorAlgebra ℂ M}
    (hx : ∀ᶠ n in l, x n ∈ W)
    (hy : ∀ s, Tendsto (fun n ↦ b.ExteriorAlgebra.repr (x n) s) l
      (𝓝 (b.ExteriorAlgebra.repr y s))) : y ∈ W := by
  let Φ := b.ExteriorAlgebra.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Finset I))
  have hW : IsClosed ((W.map (Φ : ExteriorAlgebra ℂ M →ₗ[ℂ] Finset I → ℂ)) :
      Set (Finset I → ℂ)) := Submodule.closed_of_finiteDimensional _
  obtain ⟨z, hz, hzy⟩ := hW.mem_of_tendsto (tendsto_pi_nhds.2 hy)
    (hx.mono fun n hn ↦ Submodule.mem_map_of_mem hn)
  rwa [Φ.injective hzy] at hz

end ExteriorAlgebra

namespace AbelianGauge.Extraction

section Families

variable {C T G : Type*} [Fintype G] [LinearOrder G] {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ}

theorem activityNorm_neg {s : Set T} (E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d s (-E) = activityNorm w κ d s E := by
  simp only [activityNorm, Pi.neg_apply, weightedCoeffNorm_neg]

/-- **A coefficient is controlled by the activity norm**:
`‖E(X; ζ)_S‖ ≤ ‖E‖ e^{-κ d(X)} / ∏_{g ∈ S} w g`. -/
theorem norm_repr_le_of_activityNorm_le (hw : ∀ g, 0 < w g) {s : Set T}
    {E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)} {B : ℝ} (hB : 0 ≤ B)
    (h : activityNorm w κ d s E ≤ ENNReal.ofReal B) (X : Finset C) {ζ : T} (hζ : ζ ∈ s)
    (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S‖ ≤
      B * (Real.exp (-κ * d X) / ∏ g ∈ S, w g) := by
  have h1 := (activityNorm_le_iff hB).1 h X ζ hζ
  have h2 := norm_repr_mul_prod_le_weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (hw g).le)
    (E X ζ) S
  rw [← mul_div_assoc, le_div_iff₀ (prod_pos fun g _ ↦ hw g)]
  linarith

/-- **The activity norm is definite** on families over the whole parameter type, for positive
generator weights. -/
theorem eq_zero_of_activityNorm_eq_zero (hw : ∀ g, 0 < w g)
    {E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)} (h : activityNorm w κ d Set.univ E = 0) :
    E = 0 := by
  funext X ζ
  refine (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)
  have := norm_repr_le_of_activityNorm_le hw le_rfl (h.trans ENNReal.ofReal_zero.symm).le X
    (Set.mem_univ ζ) S
  simpa using this

/-- **Convergence in the activity norm is uniform convergence of every coefficient**. -/
theorem tendstoUniformly_repr_of_activityNorm (hw : ∀ g, 0 < w g)
    {u : ℕ → Finset C → T → ExteriorAlgebra ℂ (G → ℂ)}
    {E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)}
    (hu : ∀ ε > 0, ∃ N, ∀ n ≥ N, activityNorm w κ d Set.univ (u n - E) ≤ ENNReal.ofReal ε)
    (X : Finset C) (S : Finset G) :
    TendstoUniformly (fun n ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (u n X ζ) S)
      (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S) atTop := by
  have hK : 0 < Real.exp (-κ * d X) / ∏ g ∈ S, w g :=
    div_pos (Real.exp_pos _) (prod_pos fun g _ ↦ hw g)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / (2 * (Real.exp (-κ * d X) / ∏ g ∈ S, w g))) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn ζ
  have h := norm_repr_le_of_activityNorm_le hw (by positivity) (hN n hn) X (Set.mem_univ ζ) S
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, Finsupp.sub_apply] at h
  rw [dist_comm, dist_eq_norm]
  refine h.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε hK]

/-- **Completeness of the weighted supremum**: a Cauchy sequence in the activity norm converges
coefficientwise to a family `E`, and in the activity norm. -/
theorem exists_tendsto_activityNorm (hw : ∀ g, 0 < w g)
    {u : ℕ → Finset C → T → ExteriorAlgebra ℂ (G → ℂ)}
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      activityNorm w κ d Set.univ (u m - u n) ≤ ENNReal.ofReal ε) :
    ∃ E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ),
      (∀ X ζ S, Tendsto (fun n ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (u n X ζ) S) atTop
        (𝓝 ((Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S))) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, activityNorm w κ d Set.univ (u n - E) ≤ ENNReal.ofReal ε := by
  set r := (Pi.basisFun ℂ G).ExteriorAlgebra.repr
  have hc : ∀ X ζ S, CauchySeq fun n ↦ r (u n X ζ) S := by
    intro X ζ S
    have hK : 0 < Real.exp (-κ * d X) / ∏ g ∈ S, w g :=
      div_pos (Real.exp_pos _) (prod_pos fun g _ ↦ hw g)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (2 * (Real.exp (-κ * d X) / ∏ g ∈ S, w g))) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := norm_repr_le_of_activityNorm_le hw (by positivity) (hN m hm n hn) X
      (Set.mem_univ ζ) S
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, Finsupp.sub_apply] at h
    rw [dist_eq_norm]
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε hK]
  set E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ) := fun X ζ ↦
    r.symm (Finsupp.equivFunOnFinite.symm fun S ↦ limUnder atTop fun n ↦ r (u n X ζ) S)
  have hrE : ∀ X ζ S, r (E X ζ) S = limUnder atTop fun n ↦ r (u n X ζ) S := fun X ζ S ↦ by
    simp [E]
  have hlim : ∀ X ζ S, Tendsto (fun n ↦ r (u n X ζ) S) atTop (𝓝 (r (E X ζ) S)) :=
    fun X ζ S ↦ by rw [hrE]; exact (hc X ζ S).tendsto_limUnder
  refine ⟨E, hlim, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn ↦ (activityNorm_le_iff hε.le).2 fun X ζ _ ↦ ?_⟩
  have hb : ∀ m ≥ N, weightedCoeffNorm (Pi.basisFun ℂ G) w (u n X ζ - u m X ζ) ≤
      ε * Real.exp (-κ * d X) := fun m hm ↦
    (activityNorm_le_iff hε.le).1 (hN n hn m hm) X ζ (Set.mem_univ ζ)
  simp only [weightedCoeffNorm, Pi.sub_apply, map_sub, Finsupp.sub_apply]
  refine le_of_tendsto (tendsto_finsetSum _ fun S _ ↦
    (((tendsto_const_nhds (x := r (u n X ζ) S)).sub (hlim X ζ S)).norm.mul_const
      (∏ g ∈ S, w g))) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  simpa [weightedCoeffNorm, r] using hb m hm

end Families

section Restriction

variable {C T G : Type*}

open scoped Classical in
/-- **Extension by zero** of a family on the domain `dom` to all connections. -/
noncomputable def extendFamily (dom : Set T) :
    (Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) →ₗ[ℂ]
      Finset C → T → ExteriorAlgebra ℂ (G → ℂ) where
  toFun E X ζ := if h : ζ ∈ dom then E X ⟨ζ, h⟩ else 0
  map_add' E E' := by
    funext X ζ
    by_cases h : ζ ∈ dom <;> simp [h]
  map_smul' c E := by
    funext X ζ
    by_cases h : ζ ∈ dom <;> simp [h]

theorem extendFamily_apply_of_mem {dom : Set T} (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ))
    {X : Finset C} {ζ : T} (h : ζ ∈ dom) : extendFamily dom E X ζ = E X ⟨ζ, h⟩ := by
  simp [extendFamily, h]

theorem extendFamily_apply_of_notMem {dom : Set T}
    (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) {X : Finset C} {ζ : T} (h : ζ ∉ dom) :
    extendFamily dom E X ζ = 0 := by
  simp [extendFamily, h]

/-- **Restriction** of a family to the domain `dom`. -/
def restrictFamily (dom : Set T) (E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)) :
    Finset C → dom → ExteriorAlgebra ℂ (G → ℂ) :=
  fun X ζ ↦ E X ζ

@[simp]
theorem restrictFamily_extendFamily {dom : Set T}
    (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) :
    restrictFamily dom (extendFamily dom E) = E := by
  funext X ζ
  simp [restrictFamily, extendFamily_apply_of_mem E ζ.2]

/-- **The activity norm is the supremum over the domain**: the norm of the restriction to `dom`
is the norm over `dom`. -/
theorem activityNorm_restrictFamily [Fintype G] [LinearOrder G] {w : G → ℝ} {κ : ℝ}
    {d : Finset C → ℝ} {dom : Set T}
    (E : Finset C → T → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d Set.univ (restrictFamily dom E) = activityNorm w κ d dom E := by
  simp only [activityNorm, restrictFamily, Set.mem_univ, iSup_pos, iSup_subtype']

end Restriction

section Space

variable {C D G : Type*} [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **The analytic local activity space** on the connection domain `dom`: the families on `dom`
whose coefficients are holomorphic on the open domain `interior dom` (`IsAnalyticOn` of the
extension by zero) and continuous on `dom`, local, reading the connections only through `rd`, of
finite activity norm `sup_X e^{κ d(X)} sup_{ζ ∈ dom} ‖E(X; ζ)‖_w`; a submodule, `w` the generator
weights. These are the analytic, locality and norm conditions of RN1's `K_k^{x,ℂ}` ([RN1, §2.2]);
`K_k^{x,ℂ}` itself adds balance and the gauge, charge and lattice requirements
(`chamberActivitySpace`, ChamberActivitySpace). -/
def holomorphicActivitySpace (w : G → NNReal) (κ : ℝ) (d : Finset C → ℝ) (dom : Set D)
    (legs : Finset C → Set G) (rd : Finset C → dom → dom → Prop) :
    Submodule ℂ (Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) where
  carrier := {E | IsAnalyticOn (interior dom) (extendFamily dom E) ∧ IsLocal legs E ∧
    (∀ X S, Continuous fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S) ∧
    activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E < ⊤ ∧ IsReadLocal rd E}
  add_mem' {E E'} hE hE' := ⟨fun X S ↦ ((hE.1 X S).add (hE'.1 X S)).congr fun ζ _ ↦ by
      simp only [map_add, Pi.add_apply, Finsupp.add_apply],
    fun X ζ ↦ add_mem (hE.2.1 X ζ) (hE'.2.1 X ζ),
    fun X S ↦ by
      simp only [Pi.add_apply, map_add, Finsupp.add_apply]
      exact (hE.2.2.1 X S).add (hE'.2.2.1 X S),
    (activityNorm_add_le (fun g ↦ NNReal.coe_nonneg (w g)) E E').trans_lt
      (ENNReal.add_lt_top.2 ⟨hE.2.2.2.1, hE'.2.2.2.1⟩),
    fun X ζ ζ' h ↦ by simp only [Pi.add_apply, hE.2.2.2.2 X ζ ζ' h, hE'.2.2.2.2 X ζ ζ' h]⟩
  zero_mem' := ⟨fun X S ↦ (differentiableOn_const 0).congr fun ζ _ ↦ by simp,
    fun X ζ ↦ zero_mem _, fun X S ↦ by simpa using continuous_const,
    by rw [activityNorm_zero]; exact ENNReal.zero_lt_top, fun _ _ _ _ ↦ rfl⟩
  smul_mem' c {E} hE := ⟨fun X S ↦ ((hE.1 X S).const_mul c).congr fun ζ _ ↦ by
      simp only [map_smul, Pi.smul_apply, Finsupp.smul_apply, smul_eq_mul],
    fun X ζ ↦ Subalgebra.smul_mem _ (hE.2.1 X ζ) c,
    fun X S ↦ by
      simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact continuous_const.mul (hE.2.2.1 X S),
    (activityNorm_smul_le (fun g ↦ NNReal.coe_nonneg (w g)) c E).trans_lt
      (ENNReal.mul_lt_top enorm_lt_top hE.2.2.2.1),
    fun X ζ ζ' h ↦ by simp only [Pi.smul_apply, hE.2.2.2.2 X ζ ζ' h]⟩

variable {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D} {legs : Finset C → Set G}
  {rd : Finset C → dom → dom → Prop}

theorem mem_holomorphicActivitySpace {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)} :
    E ∈ holomorphicActivitySpace w κ d dom legs rd ↔
      IsAnalyticOn (interior dom) (extendFamily dom E) ∧ IsLocal legs E ∧
        (∀ X S, Continuous fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S) ∧
        activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E < ⊤ ∧ IsReadLocal rd E :=
  Iff.rfl

/-- **On an open domain the space is [RN1]'s**: the continuity clause follows from holomorphy on
the domain, so the members are the families holomorphic on `dom`, local, of finite norm and
reading the connections only through `rd`. -/
theorem mem_holomorphicActivitySpace_of_isOpen (hdom : IsOpen dom)
    {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)} :
    E ∈ holomorphicActivitySpace w κ d dom legs rd ↔
      IsAnalyticOn dom (extendFamily dom E) ∧ IsLocal legs E ∧
        activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E < ⊤ ∧ IsReadLocal rd E := by
  rw [mem_holomorphicActivitySpace, hdom.interior_eq]
  refine ⟨fun ⟨han, hloc, _, hn, hrd⟩ ↦ ⟨han, hloc, hn, hrd⟩, fun ⟨han, hloc, hn, hrd⟩ ↦
    ⟨han, hloc, fun X S ↦ ((han X S).continuousOn.domRestrict).congr fun ζ ↦ ?_, hn, hrd⟩⟩
  simp [extendFamily_apply_of_mem _ ζ.2]

theorem activityNorm_lt_top (E : holomorphicActivitySpace w κ d dom legs rd) :
    activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
      (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) < ⊤ :=
  E.2.2.2.2.1

variable [Fact (∀ g, 0 < w g)]

/-- **The activity norm** `‖E‖ = sup_X e^{κ d(X)} sup_{ζ ∈ dom} ‖E(X; ζ)‖_w` ([RN1,
eq:rg-activity-norm]) is a norm on the activity space, for positive generator weights. -/
noncomputable instance instNormedAddCommGroupHolomorphicActivitySpace :
    NormedAddCommGroup (holomorphicActivitySpace w κ d dom legs rd) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun E ↦ (activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
        (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ))).toReal
      map_zero' := by simp
      add_le' := fun E E' ↦ by
        rw [Submodule.coe_add, ← ENNReal.toReal_add (activityNorm_lt_top E).ne
          (activityNorm_lt_top E').ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(activityNorm_lt_top E).ne,
          (activityNorm_lt_top E').ne⟩) (activityNorm_add_le (fun g ↦ NNReal.coe_nonneg (w g)) _ _)
      neg' := fun E ↦ by rw [Submodule.coe_neg, activityNorm_neg]
      eq_zero_of_map_eq_zero' := fun E h ↦ by
        rw [ENNReal.toReal_eq_zero_iff] at h
        refine Subtype.ext (eq_zero_of_activityNorm_eq_zero (fun g ↦ ?_)
          (h.resolve_right (activityNorm_lt_top E).ne))
        exact NNReal.coe_pos.2 ((Fact.out : ∀ g, 0 < w g) g) }

theorem norm_holomorphicActivitySpace (E : holomorphicActivitySpace w κ d dom legs rd) :
    ‖E‖ = (activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
      (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ))).toReal :=
  rfl

noncomputable instance instNormedSpaceHolomorphicActivitySpace :
    NormedSpace ℂ (holomorphicActivitySpace w κ d dom legs rd) where
  norm_smul_le c E := by
    rw [norm_holomorphicActivitySpace, norm_holomorphicActivitySpace, Submodule.coe_smul,
      ← toReal_enorm c, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top (activityNorm_lt_top E).ne)
      (activityNorm_smul_le (fun g ↦ NNReal.coe_nonneg (w g)) c _)

/-- **The activity space is complete**: the limit family of a Cauchy sequence
(`exists_tendsto_activityNorm`) is holomorphic on the open domain (uniform limits of holomorphic
coefficients, `TendstoUniformlyOn.differentiableOn_of_normedSpace`), continuous on the domain,
local (`ExteriorAlgebra.mem_of_tendsto_repr`), reads the connections only through `rd`, and has
finite norm. -/
instance instCompleteSpaceHolomorphicActivitySpace :
    CompleteSpace (holomorphicActivitySpace w κ d dom legs rd) := by
  have hw : ∀ g, 0 < (w g : ℝ) := fun g ↦ NNReal.coe_pos.2 ((Fact.out : ∀ g, 0 < w g) g)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let v : ℕ → Finset C → dom → ExteriorAlgebra ℂ (G → ℂ) := fun n ↦ u n
  have hu' : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
      (v m - v n) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    have hfin := activityNorm_lt_top (u m - u n)
    rw [dist_eq_norm, norm_holomorphicActivitySpace, Submodule.coe_sub] at h
    rw [Submodule.coe_sub] at hfin
    exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne hε.le).2 h.le
  obtain ⟨E, hlim, hconv⟩ := exists_tendsto_activityNorm hw hu'
  have hunif := tendstoUniformly_repr_of_activityNorm hw hconv
  have hE : E ∈ holomorphicActivitySpace w κ d dom legs rd := by
    refine ⟨fun X S ↦ ?_, fun X ζ ↦ ?_, fun X S ↦ ?_, ?_, fun X ζ ζ' h ↦ ?_⟩
    · have hext : TendstoUniformly
          (fun n ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom (u n) X ζ) S)
          (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S)
          atTop := by
        have h := hunif X S
        rw [Metric.tendstoUniformly_iff] at h ⊢
        intro ε hε
        filter_upwards [h ε hε] with n hn ζ
        by_cases hζ : ζ ∈ dom
        · simpa [extendFamily_apply_of_mem _ hζ] using hn ⟨ζ, hζ⟩
        · simp [extendFamily_apply_of_notMem _ hζ, hε]
      exact hext.tendstoUniformlyOn.differentiableOn_of_normedSpace isOpen_interior
        fun n ↦ (u n).2.1 X S
    · exact mem_of_tendsto_repr (Pi.basisFun ℂ G)
        (W := Subalgebra.toSubmodule (Algebra.adjoin ℂ (gen '' legs X)))
        (Eventually.of_forall fun n ↦ (Subalgebra.mem_toSubmodule _).2 ((u n).2.2.1 X ζ))
        (hlim X ζ)
    · exact (hunif X S).continuous (Eventually.of_forall fun n ↦ (u n).2.2.2.1 X S).frequently
    · obtain ⟨N, hN⟩ := hconv 1 one_pos
      have h1 := hN N le_rfl
      rw [← activityNorm_neg, neg_sub] at h1
      calc activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E
          = activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
              (v N + (E - v N)) := by
            rw [add_sub_cancel]
        _ ≤ _ := activityNorm_add_le (fun g ↦ NNReal.coe_nonneg (w g)) _ _
        _ < ⊤ := ENNReal.add_lt_top.2
            ⟨activityNorm_lt_top (u N), h1.trans_lt ENNReal.ofReal_lt_top⟩
    · refine (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)
      refine tendsto_nhds_unique (hlim X ζ S) ((hlim X ζ' S).congr' ?_)
      exact Eventually.of_forall fun n ↦ by
        simp only [v]
        rw [(u n).2.2.2.2.2 X ζ ζ' h]
  refine ⟨⟨E, hE⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hconv (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_holomorphicActivitySpace, Submodule.coe_sub]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hN n hn)).trans_lt (by linarith)

end Space

section Bridge

variable {C D G : Type*} [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]
  {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D} {legs : Finset C → Set G}

/-- **Families holomorphic on a neighbourhood of the domain restrict into the activity space**,
with the same norm (`activityNorm_restrictFamily`). -/
theorem restrictFamily_mem_holomorphicActivitySpace {U : Set D} (hDU : dom ⊆ U)
    {rd : Finset C → D → D → Prop} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ activitySpace w κ d U dom legs rd) :
    restrictFamily dom E ∈
      holomorphicActivitySpace w κ d dom legs fun X ζ ζ' ↦ rd X ζ ζ' := by
  obtain ⟨⟨han, hloc⟩, hnorm, hrd⟩ := mem_activitySpace.1 hE
  refine ⟨fun X S ↦ ((han X S).mono (interior_subset.trans hDU)).congr fun ζ hζ ↦ ?_,
    fun X ζ ↦ hloc X ζ, fun X S ↦ ((han X S).continuousOn.mono hDU).domRestrict,
    by rwa [activityNorm_restrictFamily], fun X ζ ζ' h ↦ hrd X ζ ζ' h⟩
  rw [extendFamily_apply_of_mem _ (interior_subset hζ)]
  rfl

/-- **On an open domain the extension by zero of a member of the activity space is holomorphic on
the domain**: it lies in `activitySpace` with `U = dom`, with the same norm, reading the
connections through the relation `rd` between points of the domain. -/
theorem extendFamily_mem_activitySpace (hdom : IsOpen dom) {rd : Finset C → dom → dom → Prop}
    {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs rd) :
    extendFamily dom E ∈ activitySpace w κ d dom dom legs
      fun X ζ ζ' ↦ ∃ (h : ζ ∈ dom) (h' : ζ' ∈ dom), rd X ⟨ζ, h⟩ ⟨ζ', h'⟩ := by
  obtain ⟨han, hloc, -, hnorm, hrd⟩ := hE
  refine mem_activitySpace.2 ⟨⟨by rwa [hdom.interior_eq] at han, fun X ζ ↦ ?_⟩, ?_, ?_⟩
  · by_cases h : ζ ∈ dom
    · rw [extendFamily_apply_of_mem _ h]
      exact hloc X _
    · rw [extendFamily_apply_of_notMem _ h]
      exact zero_mem _
  · rwa [← activityNorm_restrictFamily, restrictFamily_extendFamily]
  · rintro X ζ ζ' ⟨h, h', hr⟩
    rw [extendFamily_apply_of_mem _ h, extendFamily_apply_of_mem _ h']
    exact hrd X _ _ hr

end Bridge

section Remainder

variable {C D G V s : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  [NormedAddCommGroup D] [NormedSpace ℂ D] {cube : V → C} {ψ ψb : V × s → G}

/-- **The remainder maps the activity space to itself** ([RN1, eq:rg-remainder-properties]), on
the families over the domain: the extracted coefficients are read at a point `ζ₀` of the domain,
and `‖R𝓔‖ ≤ 2 ‖𝓔‖` is `activityNorm_remainderFamily_le` over the whole domain. -/
theorem remainderFamily_mem_holomorphicActivitySpace (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {w : G → NNReal} {h : ℝ}
    (hψw : ∀ a, (w (ψ a) : ℝ) = h) (hψbw : ∀ a, (w (ψb a) : ℝ) = h) {𝒮 : Finset (Finset C)}
    {ν : ℝ} (hν : 0 < ν) (σ : Finset C → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {κ : ℝ} (d : Finset C → ℝ) {dom : Set D}
    {legs : Finset C → Set G} {rd : Finset C → dom → dom → Prop}
    (hlegs : ∀ X ∈ 𝒮, ∀ x ∈ sitesOver cube X, ∀ β, ψ (x, β) ∈ legs X ∧ ψb (x, β) ∈ legs X)
    (ζ₀ : dom) {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom legs rd) :
    remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E ∈ holomorphicActivitySpace w κ d dom legs rd := by
  obtain ⟨han, hloc, hcont, hnorm, hrd⟩ := hE
  have hR : ∀ X ζ, remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ =
      E X ζ + remainder cube ψ ψb 𝒮 ν σ (fun Y ↦ E Y ζ₀) X 0 := fun X ζ ↦
    eq_add_of_sub_eq (by
      simpa [remainderFamily] using
        remainder_sub_remainder cube ψ ψb 𝒮 ν σ (fun Y ↦ E Y ζ₀) X (E X ζ) 0)
  refine ⟨fun X S ↦ ((han X S).add_const ((Pi.basisFun ℂ G).ExteriorAlgebra.repr
      (remainder cube ψ ψb 𝒮 ν σ (fun Y ↦ E Y ζ₀) X 0) S)).congr fun ζ hζ ↦ ?_,
    isLocal_remainderFamily hlegs hloc, fun X S ↦ ?_,
    (activityNorm_remainderFamily_le hψ hψb hdisj (fun g ↦ NNReal.coe_nonneg (w g)) hψw hψbw hν
      σ hσ hne d (Set.mem_univ ζ₀) E).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hnorm),
    isReadLocal_remainderFamily hrd⟩
  · rw [extendFamily_apply_of_mem _ (interior_subset hζ),
      extendFamily_apply_of_mem _ (interior_subset hζ), hR, map_add, Finsupp.add_apply]
  · simp only [hR, map_add, Finsupp.add_apply]
    exact (hcont X S).add continuous_const

end Remainder

/-- **The generator weights of [RN1, eq:rg-activity-coefficient-norm] are positive**: the
`Fact` making the activity norm a norm at `h_{k,1} = e^{-1/4}`, `h_{k,2} = e^{-1/4+ε}`. -/
theorem fact_activityLegWeight_pos {N sc : ℕ} {s : Type*} {e ε : ℝ} (he : 0 < e) :
    Fact (∀ g : ActivityLeg N sc s ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) := by
  refine ⟨fun g ↦ Real.toNNReal_pos.2 ?_⟩
  rcases (ofLex g).1 with ξ | ζ
  · exact Real.rpow_pos_of_pos he _
  · exact Real.rpow_pos_of_pos he _

end AbelianGauge.Extraction
