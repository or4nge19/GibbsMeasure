/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffDifferentiable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Scaling

/-!
# The shortest-chain adjustment

After extraction the remainder `R𝓔` of a small polymer has zero quadratic-kernel integral at the
zero connection; [RN1, §3.2] makes the kernel itself vanish by rewriting every ordinary leg as a
transported average plus Hölder differences. This file owns the algebra of that step.

A **transport chain** (`TransportChain`) carries, for each step `p_i → p_{i+1}`, a transport `u_i`,
a Hölder weight `d_i` and a Hölder leg `χ_i`, and the leg `last` at its endpoint. Its image
`U_n last - ∑_{i<n} U_i d_i χ_i`, `U_i = ∏_{j<i} u_j` (`TransportChain.image`), evaluates to the
starting leg whenever the covariant Hölder relations `a_i = u_i a_{i+1} - d_i χ_i` hold along the
chain (`TransportChain.map_image`, by telescoping); so does a mean over chains
(`TransportChain.map_sum_smul_image`). With `|u_i| ≤ e^{t_i}` the partial transports are bounded
by `e^{∑ t_i}` (`TransportChain.norm_partialTransport_le`) and the image has norm at most
`e^T (w₁ + D w₂)` (`TransportChain.weightedCoeffNorm_ι_image_le`).

The **chain homomorphism** `Θ` ([RN1, eq:rg-chain-homomorphism]) is the algebra endomorphism
sending each generator `e_g` to `ι (img g)` (`chainHom`, a substitution `ExteriorAlgebra.map`). If
an evaluation fixes the generator images, it is unchanged by `Θ` (`comp_chainHom`). The **adjusted
element** `x - x|ₚ + Θ (x|ₚ)` ([RN1, eq:rg-adjustment-definition]; `adjust`, with `p` selecting the
ordinary quadratic monomials) has the same evaluation (`map_adjust`), the same constant
coefficient (`constCoeff_adjust`), and norm at most `l² ‖x‖` when `Θ` inflates every generator by
at most `l ≥ 1` (`weightedCoeffNorm_adjust_le`); `l = e (1 + 1/30)` gives the factor `10` of
[RN1, eq:rg-adjustment-norm] (`weightedCoeffNorm_adjust_le_ten`).

At the zero connection all transports are one and the image of a chain, with the Hölder legs
projected away, is its endpoint (`TransportChain.map_image_of_transport_eq_one`). When the
projected images of `ψ(v, β)` and `ψ̄(v, β)` are `σ_v ψ_av(β)` and `σ_v ψ̄_av(β)`, the image of the
`ψ̄ψ` part (`pairPart`) is `ψ̄_avᵀ (∫∫ K) ψ_av` (`map_pairPart`), and it vanishes for the remainder
(`map_pairPart_remainder`): the normalization [RN1, eq:rg-adjusted-kernel-normalization].

On families (`adjustFamily`, the adjustment on the small polymers with generator images
`img X ζ` depending on the polymer and the connection) the evaluations are unchanged
(`map_adjustFamily`), and the adjustment maps the activity space `K_k^{x,ℂ}` to itself with
`‖𝓔^{nat}‖ ≤ 10 ‖𝓔‖` (`adjustFamily_mem_activitySpace`): analyticity from generator images
differentiable in the connection (`isAnalyticOn_adjustFamily`), locality from images supported on
the legs of the polymer (`isLocal_adjustFamily`), and the norm from the inflation bound
(`activityNorm_adjustFamily_le`). The restriction to a sub-connection (the restriction to
`C = 0`) commutes with the adjustment (`adjustFamily_comp`), and the normalized activity
`𝓔_n = (R𝓔)^{nat}` of [RN1, §4] has `‖𝓔_n‖ ≤ 20 ‖𝓔‖`
(`activityNorm_adjustFamily_remainderFamily_le`). **Covariance**: a substitution carrying the
chain images of `Θ` to those of `Θ'` intertwines them (`map_comp_chainHom`), and a monomial
substitution (the lattice, gauge, charge and reality actions) carrying also the selected
monomials intertwines the adjustments (`map_adjust_monomialSubst`).

The shortest face chains of a polymer and their length bound [RN1, eq:rg-chain-length] are
`chainLength_le_dist`, `chainLength_add_three_le` (ShortestChainImage) and
`sum_natAbs_torusOffset_le_of_isChainPair` (ChainPairGeometry); the concrete chain images
`chainImg` and their hypotheses on `img` are in ShortestChainImage (`hH` of `map_ι_chainImg_ψ`
not yet discharged: owed, AUDIT-2).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2: eq:rg-chain-homomorphism, eq:rg-adjustment-definition,
  eq:rg-adjusted-kernel-normalization, eq:rg-adjustment-norm.
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### Transport chains -/

/-- **A transport chain** `p₀, …, p_n` ([RN1, §3.2]) in a module `M` of generators. -/
structure TransportChain (M : Type*) where
  /-- The number `n` of steps. -/
  length : ℕ
  /-- The transport `u_i = u_B(p_i, p_{i+1})` of each step. -/
  transport : ℕ → ℂ
  /-- The Hölder weight `d_i = d_X(p_i, p_{i+1})^α` of each step. -/
  weight : ℕ → ℂ
  /-- The Hölder leg `χ_i = χ(p_i, p_{i+1})` of each step. -/
  holder : ℕ → M
  /-- The leg at the endpoint `p_n`. -/
  last : M

namespace TransportChain

variable {M N A : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup A] [Module ℂ A] (c : TransportChain M)

/-- The partial transport `U_i = ∏_{j<i} u_j`. -/
def partialTransport (i : ℕ) : ℂ := ∏ j ∈ range i, c.transport j

omit [AddCommGroup M] [Module ℂ M] in
theorem partialTransport_succ (i : ℕ) :
    c.partialTransport (i + 1) = c.partialTransport i * c.transport i :=
  prod_range_succ _ _

/-- **The chain image** `U_n last - ∑_{i<n} U_i d_i χ_i` ([RN1, eq:rg-chain-homomorphism]). -/
noncomputable def image : M :=
  c.partialTransport c.length • c.last -
    ∑ i ∈ range c.length, (c.partialTransport i * c.weight i) • c.holder i

/-- **The covariant Hölder relations along the chain** for the values `a i` of a field at the
points `p_i`, the legs read by `f`: `a₀ = f v`, `a_n = f last` and
`a_i = u_i a_{i+1} - d_i f(χ_i)`. -/
def IsHolder (f : M →ₗ[ℂ] A) (a : ℕ → A) (v : M) : Prop :=
  a 0 = f v ∧ a c.length = f c.last ∧
    ∀ i < c.length, a i = c.transport i • a (i + 1) - c.weight i • f (c.holder i)

/-- **Repeated substitution** of the Hölder relations. -/
theorem eq_partialTransport_smul_sub {f : M →ₗ[ℂ] A} {a : ℕ → A}
    (h : ∀ i < c.length, a i = c.transport i • a (i + 1) - c.weight i • f (c.holder i))
    (n : ℕ) (hn : n ≤ c.length) :
    a 0 = c.partialTransport n • a n -
      ∑ i ∈ range n, (c.partialTransport i * c.weight i) • f (c.holder i) := by
  induction n with
  | zero => simp [partialTransport]
  | succ n ih =>
    rw [c.partialTransport_succ, sum_range_succ, ih (by omega), h n (by omega), smul_sub,
      smul_smul, smul_smul]
    abel

/-- **The chain image evaluates to the starting leg** under the Hölder relations. -/
theorem map_image {f : M →ₗ[ℂ] A} {a : ℕ → A} {v : M} (h : c.IsHolder f a v) :
    f c.image = f v := by
  rw [image, map_sub, map_smul, map_sum, ← h.1, c.eq_partialTransport_smul_sub h.2.2 _ le_rfl,
    h.2.1]
  simp only [map_smul]

/-- **A mean of chain images evaluates to the starting leg.** -/
theorem map_sum_smul_image {K : Type*} (S : Finset K) (wt : K → ℂ) (hwt : ∑ k ∈ S, wt k = 1)
    (c : K → TransportChain M) {f : M →ₗ[ℂ] A} (a : K → ℕ → A) {v : M}
    (h : ∀ k ∈ S, (c k).IsHolder f (a k) v) :
    f (∑ k ∈ S, wt k • (c k).image) = f v := by
  rw [map_sum]
  simp only [map_smul]
  rw [sum_congr rfl fun k hk ↦ by rw [(c k).map_image (h k hk)], ← sum_smul, hwt, one_smul]

/-- **At the zero connection** (transports one), with the Hölder legs projected away, the image of
a chain is its endpoint leg. -/
theorem map_image_of_transport_eq_one (π : M →ₗ[ℂ] N)
    (hu : ∀ i < c.length, c.transport i = 1) (hχ : ∀ i < c.length, π (c.holder i) = 0) :
    π c.image = π c.last := by
  have hP : c.partialTransport c.length = 1 := prod_eq_one fun i hi ↦ hu i (mem_range.1 hi)
  rw [image, map_sub, map_smul, hP, one_smul, map_sum,
    sum_eq_zero fun i hi ↦ by rw [map_smul, hχ i (mem_range.1 hi), smul_zero], sub_zero]

/-- **The zero-connection mean**: `π (∑ₖ wₖ image_k) = ∑ₖ wₖ π (last_k)`. -/
theorem map_sum_smul_image_of_transport_eq_one {K : Type*} (S : Finset K) (wt : K → ℂ)
    (c : K → TransportChain M) (π : M →ₗ[ℂ] N)
    (hu : ∀ k ∈ S, ∀ i < (c k).length, (c k).transport i = 1)
    (hχ : ∀ k ∈ S, ∀ i < (c k).length, π ((c k).holder i) = 0) :
    π (∑ k ∈ S, wt k • (c k).image) = ∑ k ∈ S, wt k • π (c k).last := by
  rw [map_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, (c k).map_image_of_transport_eq_one π (hu k hk) (hχ k hk)]

omit [AddCommGroup M] [Module ℂ M] in
/-- **The transport bound**: `|u_i| ≤ e^{t_i}` with `∑ t_i ≤ T` gives `|U_i| ≤ e^T`. -/
theorem norm_partialTransport_le {t : ℕ → ℝ} {T : ℝ} (ht : ∀ i, 0 ≤ t i)
    (hu : ∀ i < c.length, ‖c.transport i‖ ≤ Real.exp (t i))
    (hT : ∑ i ∈ range c.length, t i ≤ T) {i : ℕ} (hi : i ≤ c.length) :
    ‖c.partialTransport i‖ ≤ Real.exp T := by
  rw [partialTransport, norm_prod]
  calc ∏ j ∈ range i, ‖c.transport j‖ ≤ ∏ j ∈ range i, Real.exp (t j) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hu j (by
          have := mem_range.1 hj
          omega)
    _ = Real.exp (∑ j ∈ range i, t j) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp T := Real.exp_le_exp.2 ((sum_le_sum_of_subset_of_nonneg (range_mono hi)
          fun j _ _ ↦ ht j).trans hT)

variable {G : Type*} [Fintype G] [LinearOrder G]

/-- **The norm of a chain image**: `‖ι image‖ ≤ e^T (w₁ + D w₂)` for `|U_i| ≤ e^T`,
`‖ι last‖ ≤ w₁`, `‖ι χ_i‖ ≤ w₂` and `∑ |d_i| ≤ D`. -/
theorem weightedCoeffNorm_ι_image_le (c : TransportChain (G → ℂ)) {w : G → ℝ} (hw : 0 ≤ w)
    {T w₁ w₂ D : ℝ} (hP : ∀ i ≤ c.length, ‖c.partialTransport i‖ ≤ Real.exp T)
    (hlast : weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ c.last) ≤ w₁)
    (hχ : ∀ i < c.length, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (c.holder i)) ≤ w₂)
    (hw₂ : 0 ≤ w₂) (hD : ∑ i ∈ range c.length, ‖c.weight i‖ ≤ D) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ c.image) ≤ Real.exp T * (w₁ + D * w₂) := by
  have he := (Real.exp_pos T).le
  have hw₁ : 0 ≤ w₁ := (weightedCoeffNorm_nonneg hw _).trans hlast
  calc weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ c.image)
      ≤ weightedCoeffNorm (Pi.basisFun ℂ G) w (c.partialTransport c.length • ι ℂ c.last) +
          ∑ i ∈ range c.length, weightedCoeffNorm (Pi.basisFun ℂ G) w
            ((c.partialTransport i * c.weight i) • ι ℂ (c.holder i)) := by
        rw [image, map_sub, map_smul, map_sum, sub_eq_add_neg]
        simp only [map_smul]
        refine (weightedCoeffNorm_add_le hw _ _).trans (add_le_add le_rfl ?_)
        rw [weightedCoeffNorm_neg]
        exact weightedCoeffNorm_sum_le hw _ _
    _ ≤ Real.exp T * w₁ + ∑ i ∈ range c.length, Real.exp T * ‖c.weight i‖ * w₂ := by
        refine add_le_add ((weightedCoeffNorm_smul_le hw _ _).trans
          (mul_le_mul (hP _ le_rfl) hlast (weightedCoeffNorm_nonneg hw _) he)) ?_
        refine sum_le_sum fun i hi ↦ (weightedCoeffNorm_smul_le hw _ _).trans ?_
        have hi' := mem_range.1 hi
        rw [norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hP i hi'.le) (norm_nonneg _))
          (hχ i hi') (weightedCoeffNorm_nonneg hw _) (by positivity)
    _ = Real.exp T * (w₁ + (∑ i ∈ range c.length, ‖c.weight i‖) * w₂) := by
        rw [sum_mul, mul_add, mul_sum]
        simp only [mul_assoc]
    _ ≤ Real.exp T * (w₁ + D * w₂) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD hw₂)) he

end TransportChain

/-! ### The chain homomorphism and the adjusted element -/

section Chain

variable {G A : Type*} [Fintype G] [LinearOrder G] [Ring A] [Algebra ℂ A]

/-- **The chain homomorphism** `Θ` ([RN1, eq:rg-chain-homomorphism]): the algebra endomorphism of
the Grassmann algebra sending each generator `e_g` to `ι (img g)`. -/
noncomputable def chainHom (img : G → G → ℂ) :
    ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (G → ℂ) :=
  map ((Pi.basisFun ℂ G).constr ℂ img)

theorem chainHom_gen (img : G → G → ℂ) (g : G) : chainHom img (gen g) = ι ℂ (img g) := by
  rw [chainHom, gen, map_apply_ι, ← Pi.basisFun_apply, Module.Basis.constr_basis]

/-- **Equality after evaluation**: an evaluation fixing the generator images is unchanged by
`Θ`. -/
theorem comp_chainHom {img : G → G → ℂ} (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A)
    (h : ∀ g, ev (ι ℂ (img g)) = ev (gen g)) : ev.comp (chainHom img) = ev := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ G).ext fun g ↦ ?_)
  simpa [Pi.basisFun_apply, ← chainHom_gen] using h g

variable (img : G → G → ℂ) (p : Finset G → Prop) [DecidablePred p]

/-- **The adjusted element** `x - x|ₚ + Θ (x|ₚ)` ([RN1, eq:rg-adjustment-definition]), `x|ₚ` the
part on the monomials selected by `p` (the ordinary quadratic part `𝓔^{[2,0]}`). -/
noncomputable def adjust (x : ExteriorAlgebra ℂ (G → ℂ)) : ExteriorAlgebra ℂ (G → ℂ) :=
  x - coeffRestrict (Pi.basisFun ℂ G) p x + chainHom img (coeffRestrict (Pi.basisFun ℂ G) p x)

/-- **The adjusted element has the same evaluation.** -/
theorem map_adjust {img} (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A)
    (h : ∀ g, ev (ι ℂ (img g)) = ev (gen g)) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    ev (adjust img p x) = ev x := by
  rw [adjust, map_add, map_sub, ← AlgHom.comp_apply, comp_chainHom ev h]
  abel

/-- **The adjusted element has the same constant coefficient** when `p` keeps no constant. -/
theorem constCoeff_adjust (hp : ¬ p ∅) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    constCoeff (adjust img p x) = constCoeff x := by
  simp only [adjust, map_add, map_sub, constCoeff_apply, repr_empty_eq_algebraMapInv, chainHom,
    algebraMapInv_map, algebraMapInv_coeffRestrict _ _ hp, sub_zero, add_zero]

/-- **The norm of the adjustment** ([RN1, eq:rg-adjustment-norm]): if `Θ` inflates every generator
by at most `l ≥ 1` and `p` selects monomials with at most two legs, `‖x^{nat}‖ ≤ l² ‖x‖`. -/
theorem weightedCoeffNorm_adjust_le {w : G → ℝ} (hw : 0 ≤ w) {l : ℝ} (hl : 1 ≤ l)
    (himg : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (img g)) ≤ l * w g)
    (hp : ∀ s, p s → s.card ≤ 2) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (adjust img p x) ≤
      l ^ 2 * weightedCoeffNorm (Pi.basisFun ℂ G) w x := by
  set F := coeffRestrict (Pi.basisFun ℂ G) p x with hF_def
  have hF : weightedCoeffNorm (Pi.basisFun ℂ G) w (chainHom img F) ≤
      l ^ 2 * weightedCoeffNorm (Pi.basisFun ℂ G) w F := by
    refine weightedCoeffNorm_map_le_sq_mul _ hw hw hl (fun g ↦ ?_) fun s hs ↦ hp s ?_
    · rw [Module.Basis.constr_basis]
      exact himg g
    · by_contra hps
      exact hs (by simp [hF_def, repr_coeffRestrict, hps])
  have h := weightedCoeffNorm_sub_coeffRestrict_add_le (Pi.basisFun ℂ G) hw p x _ hF
  rwa [max_eq_right (one_le_pow₀ hl)] at h

/-- **`‖x^{nat}‖ ≤ 10 ‖x‖`** ([RN1, eq:rg-adjustment-norm]) when `Θ` inflates every generator by at
most `e (1 + 1/30)`. -/
theorem weightedCoeffNorm_adjust_le_ten {w : G → ℝ} (hw : 0 ≤ w)
    (himg : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (img g)) ≤
      Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ s, p s → s.card ≤ 2) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (adjust img p x) ≤
      10 * weightedCoeffNorm (Pi.basisFun ℂ G) w x := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hl : 1 ≤ Real.exp 1 * (1 + 1 / 30) := by nlinarith
  refine (weightedCoeffNorm_adjust_le img p hw hl himg hp x).trans
    (mul_le_mul_of_nonneg_right ?_ (weightedCoeffNorm_nonneg hw x))
  have h := exp_two_mul_one_add_sq_le (t := 1 / 30) (by norm_num) le_rfl
  rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num] at h
  nlinarith

/-- **Covariance of the chain homomorphism**: if a substitution `f` of the generators carries the
generator images of `Θ` to those of `Θ'`, `f (img g) = Θ'-image of f(e_g)`, then
`f ∘ Θ = Θ' ∘ f` ([RN1, §3.2]: the symmetries carry shortest chains to the image chains). -/
theorem map_comp_chainHom (f : (G → ℂ) →ₗ[ℂ] (G → ℂ)) {img img' : G → G → ℂ}
    (h : ∀ g, f (img g) = (Pi.basisFun ℂ G).constr ℂ img' (f (Pi.single g 1))) :
    (map f).comp (chainHom img) = (chainHom img').comp (map f) := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ G).ext fun g ↦ ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Pi.basisFun_apply]
  rw [← gen, AlgHom.comp_apply, AlgHom.comp_apply, chainHom_gen, map_apply_ι, h, gen,
    map_apply_ι, chainHom, map_apply_ι]

/-- **Covariance of the adjustment** ([RN1, §3.2], the activity symmetries for the adjustment):
for a monomial substitution `f` of the generators (a lattice, gauge, charge or reality action)
carrying the chain images of `Θ` to those of `Θ'` and the selected monomials `p` to `p'`,
`f (x^{nat}) = (f x)^{nat}`. -/
theorem map_adjust_monomialSubst (σ : G ≃ G) (lam : G → ℂ) {img img' : G → G → ℂ}
    (h : ∀ g, monomialSubst σ lam (img g) =
      (Pi.basisFun ℂ G).constr ℂ img' (monomialSubst σ lam (Pi.single g 1)))
    (p p' : Finset G → Prop) [DecidablePred p] [DecidablePred p']
    (hp : ∀ S, p' (S.map σ.toEmbedding) ↔ p S) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    map (monomialSubst σ lam) (adjust img p x) =
      adjust img' p' (map (monomialSubst σ lam) x) := by
  rw [adjust, adjust, map_add, map_sub, coeffRestrict_map_monomialSubst σ lam p p' hp,
    ← AlgHom.comp_apply, map_comp_chainHom _ h, AlgHom.comp_apply]

end Chain

/-! ### The zero-connection normalization -/

section Normalization

variable {G C V s A : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [Fintype V]
  [Fintype s] [Ring A] [Algebra ℂ A] (cube : V → C) (ψ ψb : V × s → G)

/-- **The `ψ̄ψ` part over `X`** of a Grassmann element:
`∑_{β β'} ∑_{x, x' over X} c_{ψ̄(x,β) ψ(x',β')} ψ̄(x, β) ψ(x', β')`. -/
noncomputable def pairPart (X : Finset C) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    ExteriorAlgebra ℂ (G → ℂ) :=
  ∑ β, ∑ β', ∑ v ∈ sitesOver cube X, ∑ v' ∈ sitesOver cube X,
    pairCoeff (ψb (v, β)) (ψ (v', β')) x • (gen (ψb (v, β)) * gen (ψ (v', β')))

/-- **The image of the `ψ̄ψ` part under averaging**: if `Φ ψ(v, β) = σ_v a_β` and
`Φ ψ̄(v, β) = σ_v b_β` over `X`, then `Φ` of the `ψ̄ψ` part is `∑_{β β'} (∫∫ K)_{ββ'} b_β a_β'`,
the kernel integral taken with the signs `σ`. -/
theorem map_pairPart (Φ : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (σ : V → ℂ) (a b : s → A)
    (X : Finset C) (hψ : ∀ v ∈ sitesOver cube X, ∀ β, Φ (gen (ψ (v, β))) = σ v • a β)
    (hψb : ∀ v ∈ sitesOver cube X, ∀ β, Φ (gen (ψb (v, β))) = σ v • b β)
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    Φ (pairPart cube ψ ψb X x) = ∑ β, ∑ β', (∑ v ∈ sitesOver cube X, ∑ v' ∈ sitesOver cube X,
      σ v * σ v' * pairCoeff (ψb (v, β)) (ψ (v', β')) x) • (b β * a β') := by
  simp only [pairPart, map_sum, map_smul, map_mul, Finset.sum_smul]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun β' _ ↦ sum_congr rfl fun v hv ↦
    sum_congr rfl fun v' hv' ↦ ?_
  rw [hψb v hv, hψ v' hv', smul_mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **The adjusted kernel normalization** ([RN1, eq:rg-adjusted-kernel-normalization]): the image
of the `ψ̄ψ` part of the zero-connection remainder of a small polymer vanishes. -/
theorem map_pairPart_remainder (hψi : Function.Injective ψ)
    (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {𝒮 : Finset (Finset C)} {ν : ℝ}
    (hν : ν ≠ 0) (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    {X : Finset C} (hX : X ∈ 𝒮) (hne : (sitesOver cube X).Nonempty)
    (hσ : ∀ v, σ X v ^ 2 = 1) (Φ : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (a b : s → A)
    (hψ : ∀ v ∈ sitesOver cube X, ∀ β, Φ (gen (ψ (v, β))) = σ X v • a β)
    (hψb : ∀ v ∈ sitesOver cube X, ∀ β, Φ (gen (ψb (v, β))) = σ X v • b β) :
    Φ (pairPart cube ψ ψb X (remainder cube ψ ψb 𝒮 ν σ E₀ X (E₀ X))) = 0 := by
  rw [map_pairPart cube ψ ψb Φ (σ X) a b X hψ hψb]
  exact sum_eq_zero fun β _ ↦ sum_eq_zero fun β' _ ↦ by
    rw [sum_pairCoeff_remainder hψi hψbi hdisj hν σ E₀ hX hne hσ β β', zero_smul]

/-- **The zero-connection images under `Θ`** with the Hölder legs projected away by `π`. -/
theorem map_chainHom_gen (π : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (img : G → G → ℂ) (g : G) :
    map π (chainHom img (gen g)) = ι ℂ (π (img g)) := by
  rw [chainHom_gen, map_apply_ι]

/-- **The adjusted kernel normalization through `Θ`**: if, with the Hölder legs projected away by
`π`, the images of `ψ(v, β)` and `ψ̄(v, β)` are `σ_v ψ_av(β)` and `σ_v ψ̄_av(β)` (the transported
averages at the zero connection, `TransportChain.map_sum_smul_image_of_transport_eq_one`), then
the projected image of the `ψ̄ψ` part of the zero-connection remainder vanishes. -/
theorem map_chainHom_pairPart_remainder (hψi : Function.Injective ψ)
    (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) {𝒮 : Finset (Finset C)} {ν : ℝ}
    (hν : ν ≠ 0) (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    {X : Finset C} (hX : X ∈ 𝒮) (hne : (sitesOver cube X).Nonempty)
    (hσ : ∀ v, σ X v ^ 2 = 1) (π : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (img : G → G → ℂ)
    (av avb : s → G → ℂ) (hψ : ∀ v ∈ sitesOver cube X, ∀ β, π (img (ψ (v, β))) = σ X v • av β)
    (hψb : ∀ v ∈ sitesOver cube X, ∀ β, π (img (ψb (v, β))) = σ X v • avb β) :
    map π (chainHom img (pairPart cube ψ ψb X (remainder cube ψ ψb 𝒮 ν σ E₀ X (E₀ X)))) = 0 :=
  map_pairPart_remainder cube ψ ψb hψi hψbi hdisj hν σ E₀ hX hne hσ ((map π).comp (chainHom img))
    (fun β ↦ ι ℂ (av β)) (fun β ↦ ι ℂ (avb β))
    (fun v hv β ↦ by rw [AlgHom.comp_apply, map_chainHom_gen, hψ v hv β, map_smul])
    (fun v hv β ↦ by rw [AlgHom.comp_apply, map_chainHom_gen, hψb v hv β, map_smul])

end Normalization

/-! ### The adjusted family on the activity space -/

section Family

variable {G C D A : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [NormedAddCommGroup D]
  [NormedSpace ℂ D] (p : Finset G → Prop) [DecidablePred p]

/-- **The adjusted family** ([RN1, eq:rg-adjustment-definition]): on the small polymers
`X ∈ 𝒮`, `𝓔^{nat}(X; ζ) = 𝓔(X; ζ) - 𝓔^{[p]}(X; ζ) + Θ_{X, ζ} 𝓔^{[p]}(X; ζ)` with the chain
homomorphism of the generator images `img X ζ`; unchanged on large polymers. -/
noncomputable def adjustFamily (𝒮 : Finset (Finset C)) (img : Finset C → D → G → G → ℂ)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) : Finset C → D → ExteriorAlgebra ℂ (G → ℂ) :=
  fun X ζ ↦ if X ∈ 𝒮 then adjust (img X ζ) p (E X ζ) else E X ζ

omit [Fintype G] [DecidableEq C] [NormedAddCommGroup D] [NormedSpace ℂ D] in
theorem gen_image_eq_image_basisFun [Finite G] (L : Set G) :
    gen '' L = (fun g ↦ ι ℂ (Pi.basisFun ℂ G g)) '' L := by
  refine Set.image_congr fun g _ ↦ ?_
  rw [Pi.basisFun_apply]

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **The adjusted family has the same evaluations** when each evaluation fixes the generator
images of its polymer and connection. -/
theorem map_adjustFamily [Ring A] [Algebra ℂ A] {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ))
    (X : Finset C) (ζ : D) (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A)
    (h : X ∈ 𝒮 → ∀ g, ev (ι ℂ (img X ζ g)) = ev (gen g)) :
    ev (adjustFamily p 𝒮 img E X ζ) = ev (E X ζ) := by
  by_cases hX : X ∈ 𝒮
  · simp only [adjustFamily, hX, ↓reduceIte]
    exact map_adjust p ev (h hX) _
  · simp only [adjustFamily, hX, ↓reduceIte]

/-- **The adjustment preserves analyticity**: the generator images are differentiable in the
connection ([RN1, §3.2]: the transports are entire). -/
theorem isAnalyticOn_adjustFamily {U : Set D} {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsAnalyticOn U E)
    (himg : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun ζ ↦ img X ζ g g') U) :
    IsAnalyticOn U (adjustFamily p 𝒮 img E) := by
  intro X S
  by_cases hX : X ∈ 𝒮
  · have hEX : (fun ζ ↦ E X ζ) ∈ coeffDifferentiableOn (Pi.basisFun ℂ G) U := fun S ↦ hE X S
    have hF := coeffRestrict_mem_coeffDifferentiableOn p hEX
    have hΘ : (fun ζ ↦ map ((Pi.basisFun ℂ G).constr ℂ (img X ζ))
        (coeffRestrict (Pi.basisFun ℂ G) p (E X ζ))) ∈ coeffDifferentiableOn (Pi.basisFun ℂ G) U :=
      map_mem_coeffDifferentiableOn (fun i j ↦ (himg X hX i j).congr fun ζ _ ↦ by
        rw [Module.Basis.constr_basis, Pi.basisFun_repr]) hF
    have hmem := add_mem (sub_mem hEX hF) hΘ
    refine (hmem S).congr fun ζ _ ↦ ?_
    simp only [adjustFamily, hX, ↓reduceIte, adjust, chainHom, Pi.add_apply, Pi.sub_apply]
  · exact (hE X S).congr fun ζ _ ↦ by simp only [adjustFamily, hX, ↓reduceIte]

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **The adjustment preserves locality** when the generator images of a leg of `X` only involve
legs of `X` ([RN1, §3.2]: the new legs lie over `X` or at its admissible chain pairs). -/
theorem isLocal_adjustFamily {legs : Finset C → Set G} {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsLocal legs E)
    (himg : ∀ X ∈ 𝒮, ∀ ζ, ∀ g ∈ legs X, ∀ g', img X ζ g g' ≠ 0 → g' ∈ legs X) :
    IsLocal legs (adjustFamily p 𝒮 img E) := by
  intro X ζ
  rw [gen_image_eq_image_basisFun]
  have hx : E X ζ ∈ Algebra.adjoin ℂ ((fun g ↦ ι ℂ (Pi.basisFun ℂ G g)) '' legs X) := by
    rw [← gen_image_eq_image_basisFun]
    exact hE X ζ
  by_cases hX : X ∈ 𝒮
  · simp only [adjustFamily, hX, ↓reduceIte, adjust, chainHom]
    have hF := coeffRestrict_mem_adjoin (Pi.basisFun ℂ G) p hx
    refine add_mem (sub_mem hx hF) (map_mem_adjoin (Pi.basisFun ℂ G) (fun i hi ↦ ?_) hF)
    rw [Module.Basis.constr_basis]
    exact ι_mem_adjoin _ fun j hj ↦ himg X hX ζ i hi j (by rwa [Pi.basisFun_repr] at hj)
  · simp only [adjustFamily, hX, ↓reduceIte]
    exact hx

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **`‖𝓔^{nat}‖ ≤ 10 ‖𝓔‖`** for the activity norm ([RN1, eq:rg-adjustment-norm]) when on the
connection domain the chain homomorphisms inflate every generator by at most `e (1 + 1/30)`. -/
theorem activityNorm_adjustFamily_le {w : G → ℝ} (hw : 0 ≤ w) {κ : ℝ} {d : Finset C → ℝ}
    {dom : Set D} {𝒮 : Finset (Finset C)} {img : Finset C → D → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (img X ζ g)) ≤
      Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ s, p s → s.card ≤ 2) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom (adjustFamily p 𝒮 img E) ≤ 10 * activityNorm w κ d dom E := by
  refine iSup₂_le fun X ζ ↦ iSup_le fun hζ ↦ ?_
  have hle : weightedCoeffNorm (Pi.basisFun ℂ G) w (adjustFamily p 𝒮 img E X ζ) ≤
      10 * weightedCoeffNorm (Pi.basisFun ℂ G) w (E X ζ) := by
    by_cases hX : X ∈ 𝒮
    · simp only [adjustFamily, hX, ↓reduceIte]
      exact weightedCoeffNorm_adjust_le_ten (img X ζ) p hw (himg X hX ζ hζ) hp _
    · simp only [adjustFamily, hX, ↓reduceIte]
      exact le_mul_of_one_le_left (weightedCoeffNorm_nonneg hw _) (by norm_num)
  calc ENNReal.ofReal (Real.exp (κ * d X) *
        weightedCoeffNorm (Pi.basisFun ℂ G) w (adjustFamily p 𝒮 img E X ζ))
      ≤ ENNReal.ofReal (10 * (Real.exp (κ * d X) *
          weightedCoeffNorm (Pi.basisFun ℂ G) w (E X ζ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = 10 * ENNReal.ofReal (Real.exp (κ * d X) *
          weightedCoeffNorm (Pi.basisFun ℂ G) w (E X ζ)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ 10 * activityNorm w κ d dom E := mul_le_mul_right (le_activityNorm E X hζ) 10

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **The adjustment preserves connection locality** when the generator images of each polymer
read the connections only through `rd`. -/
theorem isReadLocal_adjustFamily {rd : Finset C → D → D → Prop} {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsReadLocal rd E) (hrd : ∀ X ∈ 𝒮, ∀ ζ ζ', rd X ζ ζ' → img X ζ = img X ζ') :
    IsReadLocal rd (adjustFamily p 𝒮 img E) := fun X ζ ζ' h ↦ by
  simp only [adjustFamily]
  split_ifs with hX
  · rw [hrd X hX ζ ζ' h, hE X ζ ζ' h]
  · exact hE X ζ ζ' h

/-- **The adjustment maps the activity space `K_k^{x,ℂ}` to itself** ([RN1, §3.2]), with
`‖𝓔^{nat}‖ ≤ 10 ‖𝓔‖`: generator images differentiable in the connection, supported on the legs
of the polymer, reading the connections through `rd`, and inflating the generators by at most
`e (1 + 1/30)` on the domain. -/
theorem adjustFamily_mem_activitySpace {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ}
    {U dom : Set D} {legs : Finset C → Set G} {rd : Finset C → D → D → Prop}
    {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ activitySpace w κ d U dom legs rd)
    (han : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun ζ ↦ img X ζ g g') U)
    (hloc : ∀ X ∈ 𝒮, ∀ ζ, ∀ g ∈ legs X, ∀ g', img X ζ g g' ≠ 0 → g' ∈ legs X)
    (hnorm : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ))
      (ι ℂ (img X ζ g)) ≤ Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ s, p s → s.card ≤ 2) (hrd : ∀ X ∈ 𝒮, ∀ ζ ζ', rd X ζ ζ' → img X ζ = img X ζ') :
    adjustFamily p 𝒮 img E ∈ activitySpace w κ d U dom legs rd :=
  ⟨⟨isAnalyticOn_adjustFamily p hE.1.1 han, isLocal_adjustFamily p hE.1.2 hloc⟩,
    (activityNorm_adjustFamily_le p (fun g ↦ NNReal.coe_nonneg (w g)) hnorm hp E).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hE.2.1), isReadLocal_adjustFamily p hE.2.2 hrd⟩

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **The restriction to a sub-connection commutes with the adjustment** ([RN1, §3.2]): if the
generator images read the connection only through `r` (the total connection, for the restriction
to `C = 0`), adjusting the restricted family is restricting the adjusted family. -/
theorem adjustFamily_comp {𝒮 : Finset (Finset C)} {img : Finset C → D → G → G → ℂ}
    (r : D → D) (himg : ∀ X ζ, img X (r ζ) = img X ζ)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) (ζ : D) :
    adjustFamily p 𝒮 img (fun Y ζ' ↦ E Y (r ζ')) X ζ = adjustFamily p 𝒮 img E X (r ζ) := by
  simp only [adjustFamily, himg]

omit [NormedAddCommGroup D] [NormedSpace ℂ D] in
/-- **The normalized activity** `𝓔_n = (R𝓔)^{nat}` ([RN1, §4]) has `‖𝓔_n‖ ≤ 20 ‖𝓔‖`: the remainder
costs `2` (`activityNorm_remainderFamily_le`) and the adjustment `10`
(`activityNorm_adjustFamily_le`). -/
theorem activityNorm_adjustFamily_remainderFamily_le {V s : Type*} [Fintype V] [Fintype s]
    {cube : V → C} {ψ ψb : V × s → G} (hψ : Function.Injective ψ) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {w : G → ℝ} (hw : 0 ≤ w) {h : ℝ} (hψw : ∀ a, w (ψ a) = h)
    (hψbw : ∀ a, w (ψb a) = h) {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : 0 < ν)
    (σ : Finset C → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {κ : ℝ} (d : Finset C → ℝ) {dom : Set D}
    {ζ₀ : D} (hζ₀ : ζ₀ ∈ dom) {𝒮' : Finset (Finset C)} {img : Finset C → D → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮', ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (img X ζ g)) ≤
      Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ S, p S → S.card ≤ 2) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom (adjustFamily p 𝒮' img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E)) ≤
      20 * activityNorm w κ d dom E := by
  refine (activityNorm_adjustFamily_le p hw himg hp _).trans ?_
  rw [show (20 : ENNReal) = 10 * 2 by norm_num, mul_assoc]
  exact mul_le_mul_right
    (activityNorm_remainderFamily_le hψ hψb hdisj hw hψw hψbw hν σ hσ hne d hζ₀ E) 10

end Family

end AbelianGauge.Extraction
