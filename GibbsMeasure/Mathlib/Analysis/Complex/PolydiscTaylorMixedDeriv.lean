/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.CenteredMixedDerivExpansion
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJet
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The centred mixed derivative of a holomorphic function as a tensor functional

Let `Φ` be holomorphic on the polydisc `|z|_∞ < R` of `ℂ^ι` and real on the real box, `f` its
restriction to real coordinates. For a list `l` enumerating `ι` without repetitions the centred
mixed derivative `∏_{c ∈ l} (∂_c^m - c₀) f (0)` (`ProbabilityTheory.centeredMixedDeriv`) is the
tensor functional `ℓ = ⊗_c ℓ_c`, `ℓ_c (t^j) = m! 1_{j = m} - c₀ 1_{j = 0}`, of the Taylor
polynomial of any order `M ≥ m |ι|`,
`T_M Φ = ∑_{n ≤ M} ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ Φ (0) (e_{v 1}, …, e_{v n}) t_{v 1} ⋯ t_{v n}`.

* `List.sum_univ_single_get`, `List.sum_map_single_flatMap_replicate`,
  `Finsupp.degree_sum_univ_single`: exponents of words.
* `MvPolynomial.tensorFunctional_sub_eq_sum_powerset`: `ℓ (P) = ∑_T (-c₀)^{|ι| - |T|} (m!)^{|T|}
  P_{m 1_T}`.
* `coeff_sum_taylor_eq_inv_prod_factorial_mul`: `(T_M F)_α = (∏_i α_i!)⁻¹ D^{|α|} F (0) (e_w)` for
  any word `w` of exponent `α`.
* `contDiffOn_pi_Ioo_of_ofReal_eq`, `ofReal_iteratedFDeriv_eq_iteratedFDeriv_of_ofReal_eq`: the
  real restriction is smooth, with the complex derivatives along real coordinate vectors.
* `centeredMixedDeriv_eq_tensorFunctional_sum_taylor`: the identity.

## Searches

The carrier has the real `ProbabilityTheory.centeredMixedDeriv` (`Probability/Moments/Hermite`)
and the Taylor polynomial `T_M` of `Analysis/Complex/PolydiscTaylor`; no coefficient formula of
`T_M` in derivatives (declaration search `coeff[^ ]*iteratedFDeriv|coeff_eq_iteratedFDeriv`).
Mathlib `d13f23b7` has `ContDiffAt.iteratedFDeriv_comp_perm`, `coeff_sum_X_pow_of_fintype` and
`ContDiffAt.restrictScalars_iteratedFDeriv`.
-/

@[expose] public section

open Finset Function MvPolynomial
open scoped ContDiff Topology

/-- The exponent of a word read as a list: `∑_k e_{L k} = ∑_{x ∈ L} e_x`. -/
theorem List.sum_univ_single_get {α : Type*} (L : List α) :
    ∑ k : Fin L.length, Finsupp.single (L.get k) (1 : ℕ) =
      (L.map fun j ↦ Finsupp.single j 1).sum := by
  induction L with
  | nil =>
    change ∑ k : Fin 0, Finsupp.single (([] : List α).get k) (1 : ℕ) = _
    simp
  | cons a L ih =>
    change ∑ k : Fin (L.length + 1), Finsupp.single ((a :: L).get k) (1 : ℕ) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The exponent of the word of `l` that repeats `m` times each coordinate of `T`. -/
theorem List.sum_map_single_flatMap_replicate {α : Type*} [DecidableEq α] (m : ℕ)
    (T : Finset α) {l : List α} (hl : l.Nodup) :
    ((l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).map
        fun j ↦ Finsupp.single j (1 : ℕ)).sum =
      ∑ i ∈ l.toFinset.filter (· ∈ T), Finsupp.single i m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
    have hal' : a ∉ l.toFinset.filter (· ∈ T) := fun h ↦
      hal (List.mem_toFinset.1 (Finset.mem_filter.1 h).1)
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih hl', List.toFinset_cons,
      Finset.filter_insert]
    by_cases haT : a ∈ T
    · rw [ite_eq_left haT, ite_eq_left haT, Finset.sum_insert hal', List.map_replicate,
        List.sum_replicate, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [ite_eq_right haT, ite_eq_right haT, List.map_nil, List.sum_nil, zero_add]

/-- The exponent of a word of length `n` has degree `n`. -/
theorem Finsupp.degree_sum_univ_single {ι : Type*} {n : ℕ} (w : Fin n → ι) :
    (∑ l, Finsupp.single (w l) (1 : ℕ)).degree = n := by
  rw [map_sum]
  simp [Finsupp.degree_single]

/-- **A centred tensor functional through the coefficients at the vertices of the box**: for
`ℓ_c (j) = m! 1_{j = m} - c 1_{j = 0}`,
`ℓ (P) = ∑_{T ⊆ σ} (-c)^{|σ| - |T|} (m!)^{|T|} P_{∑_{i ∈ T} m e_i}`. -/
theorem MvPolynomial.tensorFunctional_sub_eq_sum_powerset {σ : Type*} [Fintype σ]
    (m : ℕ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    tensorFunctional (fun _ j ↦ (if j = m then (m.factorial : ℂ) else 0) - if j = 0 then c else 0)
        P =
      ∑ T ∈ (univ : Finset σ).powerset, (-c) ^ (Fintype.card σ - T.card) *
        (m.factorial : ℂ) ^ T.card * P.coeff (∑ i ∈ T, Finsupp.single i m) := by
  classical
  have hβ : ∀ (T : Finset σ) (i : σ),
      (∑ j ∈ T, Finsupp.single j m : σ →₀ ℕ) i = if i ∈ T then m else 0 := by
    intro T i
    rw [Finset.sum_apply']
    simp [Finsupp.single_apply]
  have key : ∀ α : σ →₀ ℕ,
      ∏ i, ((if α i = m then (m.factorial : ℂ) else 0) - if α i = 0 then c else 0) =
        ∑ T ∈ (univ : Finset σ).powerset, (-c) ^ (Fintype.card σ - T.card) *
          (m.factorial : ℂ) ^ T.card * if α = ∑ i ∈ T, Finsupp.single i m then 1 else 0 := by
    intro α
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h : α = ∑ i ∈ T, Finsupp.single i m
    · rw [ite_eq_left h, mul_one]
      have h1 : ∏ i ∈ T, (if α i = m then (m.factorial : ℂ) else 0) =
          (m.factorial : ℂ) ^ T.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [h, hβ, ite_eq_left hi, ite_eq_left rfl]
      have h2 : ∏ i ∈ univ \ T, -(if α i = 0 then c else 0) = (-c) ^ (Fintype.card σ - T.card) := by
        rw [show Fintype.card σ - T.card = (univ \ T).card by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ], ← Finset.prod_const]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [h, hβ, ite_eq_right (Finset.mem_sdiff.1 hi).2, ite_eq_left rfl]
      rw [h1, h2, mul_comm]
    · rw [ite_eq_right h, mul_zero]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ (∑ j ∈ T, Finsupp.single j m : σ →₀ ℕ) i := by
        by_contra hne
        exact h (Finsupp.ext fun i ↦ by_contra fun hi' ↦ hne ⟨i, hi'⟩)
      rw [hβ] at hi
      by_cases hiT : i ∈ T
      · rw [ite_eq_left hiT] at hi
        have h0 : ∏ j ∈ T, (if α j = m then (m.factorial : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hiT (by rw [ite_eq_right hi])
        rw [h0, zero_mul]
      · rw [ite_eq_right hiT] at hi
        have h0 : ∏ j ∈ univ \ T, -(if α j = 0 then c else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiT⟩)
            (by rw [ite_eq_right hi, neg_zero])
        rw [h0, mul_zero]
  rw [tensorFunctional_apply]
  calc ∑ α ∈ P.support, P.coeff α *
        ∏ i, ((if α i = m then (m.factorial : ℂ) else 0) - if α i = 0 then c else 0)
      = ∑ α ∈ P.support, ∑ T ∈ (univ : Finset σ).powerset,
          (-c) ^ (Fintype.card σ - T.card) * (m.factorial : ℂ) ^ T.card *
            if α = ∑ i ∈ T, Finsupp.single i m then P.coeff α else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [key, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ T ∈ (univ : Finset σ).powerset,
          (-c) ^ (Fintype.card σ - T.card) * (m.factorial : ℂ) ^ T.card *
            ∑ α ∈ P.support, if α = ∑ i ∈ T, Finsupp.single i m then P.coeff α else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.sum_ite_eq']
        split_ifs with hT
        · rfl
        · rw [notMem_support_iff.1 hT]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Taylor coefficient is the mixed derivative over the factorials**: for `F` analytic at
`0`, a word `w : Fin n → ι` with `n ≤ M` and its exponent `α = ∑_l e_{w l}`,
`(T_M F)_α = (∏_i α_i!)⁻¹ Dⁿ F (0) (e_{w 1}, …, e_{w n})`. -/
theorem coeff_sum_taylor_eq_inv_prod_factorial_mul {F : (ι → ℂ) → ℂ}
    (hF : ContDiffAt ℂ ω F 0) {M n : ℕ} (hn : n ≤ M) (w : Fin n → ι) :
    (∑ k ∈ range (M + 1), ∑ v : Fin k → ι, C (((k.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ k F 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff
        (∑ l, Finsupp.single (w l) 1) =
      (∏ i, (((∑ l, Finsupp.single (w l) 1 : ι →₀ ℕ) i).factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (w l) 1) := by
  obtain ⟨α, hα⟩ : ∃ α : ι →₀ ℕ, α = ∑ l, Finsupp.single (w l) 1 := ⟨_, rfl⟩
  rw [← hα]
  have hαdeg : α.degree = n := by
    rw [hα]
    exact Finsupp.degree_sum_univ_single w
  have hμ : ∀ {k : ℕ} (v : Fin k → ι) (i : ι),
      (∑ l, Finsupp.single (v l) 1 : ι →₀ ℕ) i = #{l | v l = i} := by
    intro k v i
    rw [Finset.sum_apply', Finset.card_filter]
    simp [Finsupp.single_apply]
  have hmon : ∀ {k : ℕ} (v : Fin k → ι) (a : ℂ), C a * ∏ l, (X (v l) : MvPolynomial ι ℂ) =
      monomial (∑ l, Finsupp.single (v l) 1) a := fun v a ↦
    (monomial_sum_index Finset.univ (fun l ↦ Finsupp.single (v l) 1) a).symm
  -- the homogeneous part of degree `n`
  rw [coeff_sum, Finset.sum_eq_single_of_mem n (mem_range.2 (Nat.lt_succ_of_le hn))
    fun k _ hk ↦ (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero (hαdeg.trans_ne (Ne.symm hk))]
  -- every word of exponent `α` gives the derivative along `w`
  have hsym : ∀ v : Fin n → ι, ∑ l, Finsupp.single (v l) 1 = α →
      iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (v l) 1) =
        iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (w l) 1) := by
    intro v hv
    have hfib : ∀ i, Fintype.card {l // v l = i} = Fintype.card {l // w l = i} := by
      intro i
      rw [Fintype.card_subtype, Fintype.card_subtype, ← hμ v i, ← hμ w i, hv, hα]
    set e := Equiv.ofFiberEquiv fun i ↦ Fintype.equivOfCardEq (hfib i) with he
    have hve : (fun l ↦ (Pi.single (v l) (1 : ℂ) : ι → ℂ)) =
        (fun l ↦ (Pi.single (w l) (1 : ℂ) : ι → ℂ)) ∘ e := by
      funext l
      simp only [comp_apply, he, Equiv.ofFiberEquiv_map]
    rw [hve, hF.iteratedFDeriv_comp_perm]
  -- the number of words of exponent `α`
  have hcount : (#{v : Fin n → ι | ∑ l, Finsupp.single (v l) 1 = α} : ℂ) *
      ∏ i, ((α i).factorial : ℂ) = (n.factorial : ℂ) := by
    have hX : (∑ v : Fin n → ι, ∏ l, (X (v l) : MvPolynomial ι ℂ)) = (∑ i, X i) ^ n := by
      have h := Finset.prod_univ_sum (fun _ : Fin n ↦ (univ : Finset ι))
        fun _ i ↦ (X i : MvPolynomial ι ℂ)
      rw [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have h1 : (∑ v : Fin n → ι, ∏ l, (X (v l) : MvPolynomial ι ℂ)).coeff α =
        (#{v : Fin n → ι | ∑ l, Finsupp.single (v l) 1 = α} : ℂ) := by
      rw [coeff_sum, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← one_mul (∏ l, (X (v l) : MvPolynomial ι ℂ)), ← C_1, hmon, coeff_monomial]
    have h2 : ((∑ i, X i : MvPolynomial ι ℂ) ^ n).coeff α = (α.multinomial : ℂ) := by
      rw [coeff_sum_X_pow_of_fintype, ite_eq_left]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
      exact hαdeg
    have h3 : (∏ i, ((α i).factorial : ℂ)) * (α.multinomial : ℂ) = (n.factorial : ℂ) := by
      have hs := Nat.multinomial_spec (s := α.support) (f := ⇑α)
      rw [← Finsupp.multinomial_eq] at hs
      have hp : ∏ i ∈ α.support, (α i).factorial = ∏ i, (α i).factorial :=
        Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.1 hi, Nat.factorial_zero]
      have hsum : ∑ i ∈ α.support, α i = n := by
        rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi,
          ← Finsupp.degree_eq_sum]
        exact hαdeg
      rw [hp, hsum] at hs
      exact_mod_cast hs
    rw [← h1, hX, h2, mul_comm]
    exact h3
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hP0 : (∏ i, ((α i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hcount' : (#{v : Fin n → ι | ∑ l, Finsupp.single (v l) 1 = α} : ℂ) =
      (n.factorial : ℂ) * (∏ i, ((α i).factorial : ℂ))⁻¹ := by
    rw [← hcount, mul_inv_cancel_right₀ hP0]
  rw [coeff_sum]
  simp_rw [hmon, coeff_monomial]
  calc ∑ v : Fin n → ι, (if ∑ l, Finsupp.single (v l) 1 = α then ((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (v l) 1) else 0)
      = ∑ v : Fin n → ι, (if ∑ l, Finsupp.single (v l) 1 = α then (1 : ℂ) else 0) *
          (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (w l) 1)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hv
        · rw [hsym v hv, one_mul]
        · rw [zero_mul]
    _ = (#{v : Fin n → ι | ∑ l, Finsupp.single (v l) 1 = α} : ℂ) *
          (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (w l) 1)) := by
        rw [← Finset.sum_mul, Finset.sum_boole]
    _ = (∏ i, ((α i).factorial : ℂ))⁻¹ * ((n.factorial : ℂ) * ((n.factorial : ℂ))⁻¹) *
          iteratedFDeriv ℂ n F 0 (fun l ↦ Pi.single (w l) 1) := by
        rw [hcount']
        ring
    _ = _ := by rw [mul_inv_cancel₀ hn0, mul_one]

omit [DecidableEq ι] in
/-- **The real restriction of a holomorphic function is smooth**: if `Φ` is holomorphic on the
polydisc `|z|_∞ < R` and `f (x) = Φ (x)` at real `x` with `|x|_∞ < R`, then `f` is `C^∞` on the box
`|x|_∞ < R`. -/
theorem contDiffOn_pi_Ioo_of_ofReal_eq {Φ : (ι → ℂ) → ℂ} {f : (ι → ℝ) → ℝ} {R : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) R))
    (hf : ∀ x : ι → ℝ, (∀ i, |x i| < R) → (f x : ℂ) = Φ fun i ↦ (x i : ℂ)) :
    ContDiffOn ℝ ∞ f (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R) := by
  have hP : IsOpen (Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hB : IsOpen (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  set J : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) with hJ
  have hJx : ∀ x, J x = fun i ↦ (x i : ℂ) := fun x ↦ by
    ext i
    simp [hJ]
  intro x hx
  have hJmem : J x ∈ Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R := by
    rw [hJx]
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 (Set.mem_univ_pi.1 hx i)
  have hΦa : ContDiffAt ℂ ∞ Φ (J x) :=
    (hΦ.contDiffOn_of_finiteDimensional hP).contDiffAt (hP.mem_nhds hJmem)
  have hF : ContDiffAt ℝ ∞ (Φ ∘ J) x :=
    (hΦa.restrict_scalars ℝ).comp x J.contDiff.contDiffAt
  have hev : (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 x] Φ ∘ J := by
    filter_upwards [hB.mem_nhds hx] with y hy
    rw [comp_apply, hJx]
    exact hf y fun i ↦ abs_lt.2 (Set.mem_univ_pi.1 hy i)
  have hc : ContDiffAt ℝ ∞ (fun y ↦ (f y : ℂ)) x := hF.congr_of_eventuallyEq hev
  have hre := (Complex.reCLM.contDiff (n := ∞)).contDiffAt.comp x hc
  have hfx : ContDiffAt ℝ ∞ f x :=
    hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
  exact hfx.contDiffWithinAt

/-- **Real and complex derivatives of a real restriction**: if `Φ` is holomorphic on the polydisc
`|z|_∞ < R` and `f (x) = Φ (x)` at real `x` with `|x|_∞ < R`, then
`Dⁿ f (0) (e_{w 1}, …, e_{w n}) = Dⁿ Φ (0) (e_{w 1}, …, e_{w n})`. -/
theorem ofReal_iteratedFDeriv_eq_iteratedFDeriv_of_ofReal_eq {Φ : (ι → ℂ) → ℂ}
    {f : (ι → ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hΦ : DifferentiableOn ℂ Φ (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) R))
    (hf : ∀ x : ι → ℝ, (∀ i, |x i| < R) → (f x : ℂ) = Φ fun i ↦ (x i : ℂ)) {n : ℕ}
    (w : Fin n → ι) :
    ((iteratedFDeriv ℝ n f 0 (fun l ↦ Pi.single (w l) 1) : ℝ) : ℂ) =
      iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (w l) 1) := by
  have hP : IsOpen (Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hB : IsOpen (Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hle : ∀ k : ℕ, (k : ℕ∞ω) ≤ ∞ := fun k ↦ by exact_mod_cast le_top
  set J : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) with hJ
  have hJx : ∀ x, J x = fun i ↦ (x i : ℂ) := fun x ↦ by
    ext i
    simp [hJ]
  have hJe : ∀ j : ι, J (Pi.single j 1) = Pi.single j 1 := fun j ↦ by
    rw [hJx]
    ext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  have hB0 : (0 : ι → ℝ) ∈ Set.univ.pi fun _ : ι ↦ Set.Ioo (-R) R :=
    Set.mem_univ_pi.2 fun _ ↦ ⟨neg_lt_zero.2 hR, hR⟩
  have hP0 : (0 : ι → ℂ) ∈ Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R :=
    Set.mem_univ_pi.2 fun _ ↦ Metric.mem_ball_self hR
  have hf0 : ContDiffAt ℝ ∞ f 0 :=
    (contDiffOn_pi_Ioo_of_ofReal_eq hΦ hf).contDiffAt (hB.mem_nhds hB0)
  have hΦs : ContDiffOn ℝ ∞ Φ (Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R) :=
    (hΦ.contDiffOn_of_finiteDimensional hP).restrict_scalars ℝ
  have hΦ0 : ContDiffAt ℂ n Φ 0 :=
    (hΦ.contDiffOn_of_finiteDimensional hP).contDiffAt (hP.mem_nhds hP0)
  have hev : Complex.ofRealCLM ∘ f =ᶠ[𝓝 0] Φ ∘ J := by
    filter_upwards [hB.mem_nhds hB0] with y hy
    rw [comp_apply, comp_apply, hJx, Complex.ofRealCLM_apply]
    exact hf y fun i ↦ abs_lt.2 (Set.mem_univ_pi.1 hy i)
  have h1 := Complex.ofRealCLM.iteratedFDeriv_comp_left hf0 (i := n) (hle n)
  have h2 := (hev.iteratedFDeriv ℝ n).eq_of_nhds
  have hJ0 : J 0 ∈ Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R := by
    rw [map_zero]
    exact hP0
  have h3 := J.iteratedFDeriv_comp_right_of_isOpen hP hΦs hJ0 (hle n)
  have h4 := hΦ0.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  calc ((iteratedFDeriv ℝ n f 0 (fun l ↦ Pi.single (w l) 1) : ℝ) : ℂ)
      = iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ f) 0 (fun l ↦ Pi.single (w l) 1) := by
        rw [h1]
        simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
    _ = iteratedFDeriv ℝ n (Φ ∘ J) 0 (fun l ↦ Pi.single (w l) 1) := by rw [h2]
    _ = iteratedFDeriv ℝ n Φ 0 (fun l ↦ Pi.single (w l) 1) := by
        rw [h3, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
        simp only [hJe]
    _ = iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (w l) 1) := by
        rw [← h4]
        rfl

/-- **The centred mixed derivative of a holomorphic function is a tensor functional of its Taylor
polynomial**: let `Φ` be holomorphic on the polydisc `|z|_∞ < R`, `f (x) = Φ (x)` at real `x` with
`|x|_∞ < R`, and `l` a list enumerating `ι` without repetitions. For `M ≥ m |ι|`,
`∏_{c ∈ l} (∂_c^m - c₀) f (0) = ℓ (T_M Φ)` with `ℓ = ⊗_c ℓ_c`,
`ℓ_c (t^j) = m! 1_{j = m} - c₀ 1_{j = 0}`. -/
theorem centeredMixedDeriv_eq_tensorFunctional_sum_taylor {Φ : (ι → ℂ) → ℂ}
    {f : (ι → ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hΦ : DifferentiableOn ℂ Φ (Set.univ.pi fun _ ↦ Metric.ball (0 : ℂ) R))
    (hf : ∀ x : ι → ℝ, (∀ i, |x i| < R) → (f x : ℂ) = Φ fun i ↦ (x i : ℂ)) (m : ℕ) (c : ℝ)
    {l : List ι} (hl : l.Nodup) (hlu : ∀ i, i ∈ l) {M : ℕ} (hM : m * Fintype.card ι ≤ M) :
    (ProbabilityTheory.centeredMixedDeriv m c l f : ℂ) =
      tensorFunctional
        (fun _ j ↦ (if j = m then (m.factorial : ℂ) else 0) - if j = 0 then (c : ℂ) else 0)
        (∑ k ∈ range (M + 1), ∑ v : Fin k → ι, C (((k.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ k Φ 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) := by
  have hP : IsOpen (Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hP0 : (0 : ι → ℂ) ∈ Set.univ.pi fun _ : ι ↦ Metric.ball (0 : ℂ) R :=
    Set.mem_univ_pi.2 fun _ ↦ Metric.mem_ball_self hR
  have hΦω : ContDiffAt ℂ ω Φ 0 :=
    (hΦ.contDiffOn_of_finiteDimensional hP).contDiffAt (hP.mem_nhds hP0)
  have hlt : l.toFinset = univ := Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.2 (hlu i)
  have hlen : l.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hl, hlt, Finset.card_univ]
  rw [ProbabilityTheory.centeredMixedDeriv_eq_sum_powerset hR
      (contDiffOn_pi_Ioo_of_ofReal_eq hΦ hf) m c hl,
    MvPolynomial.tensorFunctional_sub_eq_sum_powerset, hlt, hlen]
  push_cast
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hβ : ∀ i, (∑ j ∈ T, Finsupp.single j m : ι →₀ ℕ) i = if i ∈ T then m else 0 := by
    intro i
    rw [Finset.sum_apply']
    simp [Finsupp.single_apply]
  have hW := List.sum_univ_single_get
    (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else [])
  rw [List.sum_map_single_flatMap_replicate m T hl, hlt, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hW
  have hlenW : (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).length ≤ M := by
    have h1 := Finsupp.degree_sum_univ_single
      (l.flatMap fun j ↦ if j ∈ T then List.replicate m j else []).get
    rw [hW, Finsupp.degree_eq_sum] at h1
    simp_rw [hβ] at h1
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul] at h1
    rw [← h1]
    calc T.card * m ≤ Fintype.card ι * m := Nat.mul_le_mul_right m (Finset.card_le_univ T)
      _ = m * Fintype.card ι := mul_comm _ _
      _ ≤ M := hM
  have hfac : ∏ i, (((∑ j ∈ T, Finsupp.single j m : ι →₀ ℕ) i).factorial : ℂ) =
      (m.factorial : ℂ) ^ T.card := by
    calc ∏ i, (((∑ j ∈ T, Finsupp.single j m : ι →₀ ℕ) i).factorial : ℂ)
        = ∏ i, (if i ∈ T then (m.factorial : ℂ) else 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hβ]
          split_ifs <;> simp
      _ = (m.factorial : ℂ) ^ T.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hm0 : (m.factorial : ℂ) ^ T.card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
  rw [ofReal_iteratedFDeriv_eq_iteratedFDeriv_of_ofReal_eq hR hΦ hf, ← hW,
    coeff_sum_taylor_eq_inv_prod_factorial_mul hΦω hlenW, hW, hfac, mul_assoc,
    ← mul_assoc ((m.factorial : ℂ) ^ T.card), mul_inv_cancel₀ hm0, one_mul]
