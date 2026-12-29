/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor
public import GibbsMeasure.Mathlib.Analysis.Complex.VariableSetComponent
public import GibbsMeasure.Mathlib.Analysis.Complex.WeightedBall
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExp
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Taylor polynomials of functions vanishing on coordinate hyperplanes

Let `F` be holomorphic on the polydisc `U = ∏ᵢ {|zᵢ| < rᵢ}`, vanish on `U ∩ {z_c = 0}` for every
`c ∈ S`, and not depend on the coordinates outside `S`. Every monomial of its Taylor polynomial
`T_m F = ∑_{n ≤ m} ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n}) t_{v 1} ⋯ t_{v n}` then
contains every variable of `S` and no other variable, and Cauchy's estimate on the polydisc
(`norm_coeff_sum_taylor_mul_prod_pow_le`) gives `‖T_m F‖_ρ ≤ K ∏_{c ∈ S} ∑_{1 ≤ j ≤ m} (ρ / r_c)^j`,
which is at most `K` when `2ρ ≤ rᵢ` for every `i`.

* `MvPolynomial.exists_eq_sum_single_of_mem_support_sum_C_mul_prod_X`: an exponent of
  `∑_v a_v t_{v 1} ⋯ t_{v n}` is `∑_l e_{v l}` for some `v` with `a_v ≠ 0`.
* `MvPolynomial.vars_sum_expPoly_subset`: the exponential polynomial of `P` involves only the
  variables of `P`.
* `iteratedFDeriv_apply_pi_single_eq_zero_of_update_eq_zero`: a mixed derivative at `0` in
  directions avoiding `c` vanishes when the function vanishes on `{z_c = 0}`.
* `apply_of_mem_support_sum_taylor_of_update`: the exponents of `T_m F`.
* `weightedCoeffNorm_sum_taylor_le_mul_prod_of_update`, `weightedCoeffNorm_sum_taylor_le_of_update`,
  `vars_sum_taylor_subset_of_update`, `weightedCoeffNorm_sum_expPoly_sum_taylor_le_of_update`: the
  norm of `T_m F`, its variables, and the exponential polynomial `∑_{k<m'} (T_m F)^{k+1}/(k+1)!`.
* `DifferentiableOn.variableSetComponent`, `ContinuousOn.variableSetComponent`,
  `Function.variableSetComponent_update_of_notMem`: the variable-set component of a function
  holomorphic on a polydisc is holomorphic there and does not depend on the coordinates outside
  its set.
-/

@[expose] public section

open Finset Metric Set Function MvPolynomial

namespace MvPolynomial

variable {ι : Type*}

/-- **The exponents of a sum of monomials of degree `n`**: an exponent `α` of
`∑_{v : Fin n → ι} a_v t_{v 1} ⋯ t_{v n}` is `∑_l e_{v l}` for some `v` with `a_v ≠ 0`. -/
theorem exists_eq_sum_single_of_mem_support_sum_C_mul_prod_X [Fintype ι] {n : ℕ}
    {a : (Fin n → ι) → ℂ} {α : ι →₀ ℕ}
    (hα : α ∈ (∑ v : Fin n → ι, C (a v) * ∏ l, X (v l)).support) :
    ∃ v : Fin n → ι, a v ≠ 0 ∧ α = ∑ l, Finsupp.single (v l) 1 := by
  classical
  have hmon : ∀ v : Fin n → ι, C (a v) * ∏ l, (X (v l) : MvPolynomial ι ℂ) =
      monomial (∑ l, Finsupp.single (v l) 1) (a v) := fun v =>
    (monomial_sum_index Finset.univ (fun l => Finsupp.single (v l) 1) (a v)).symm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hα
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  rw [hmon, MvPolynomial.coeff_monomial] at hv
  split_ifs at hv with h
  · exact ⟨v, hv, h.symm⟩
  · exact absurd rfl hv

/-- The exponential polynomial `∑_{k<m} P^{k+1}/(k+1)!` involves only the variables of `P`. -/
theorem vars_sum_expPoly_subset {P : MvPolynomial ι ℂ} {s : Finset ι} (hP : P.vars ⊆ s)
    (m : ℕ) : (∑ k ∈ range m, C (((k + 1).factorial : ℂ)⁻¹) * P ^ (k + 1)).vars ⊆ s := by
  classical
  refine (vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun k _ => ?_
  refine (vars_mul _ _).trans ?_
  rw [vars_C, Finset.empty_union]
  exact (vars_pow _ _).trans hP

end MvPolynomial

/-- **A mixed derivative vanishes when the function vanishes on a coordinate hyperplane**: if `F`
is analytic on an open `U ∋ 0` and `F (update z j 0) = 0` on `U`, then
`∂_{v 1} ⋯ ∂_{v n} F (0) = 0` whenever no `v l` is `j`. -/
theorem iteratedFDeriv_apply_pi_single_eq_zero_of_update_eq_zero {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : (ι → ℂ) → E} {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : AnalyticOnNhd ℂ F U) {j : ι} (hFj : ∀ z ∈ U, F (update z j 0) = 0) {n : ℕ}
    (v : Fin n → ι) (hv : ∀ l, v l ≠ j) :
    iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1) = 0 := by
  -- the projection killing the coordinate `j`
  set π : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun i => if i = j then 0 else LinearMap.proj i)
    with hπ
  have hπ_apply : ∀ z, π z = update z j 0 := fun z => by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [hπ]
    · simp [hπ, hi]
  have hU' : IsOpen (π ⁻¹' U) := hU.preimage π.continuous
  have h0' : (0 : ι → ℂ) ∈ π ⁻¹' U := by simpa [Set.mem_preimage] using h0
  have hcomp := π.iteratedFDerivWithin_comp_right (n := n) (i := n)
    (hF.contDiffOn_of_completeSpace) hU.uniqueDiffOn hU'.uniqueDiffOn h0' le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hU' h0', iteratedFDerivWithin_of_isOpen n hU h0'] at hcomp
  -- `F ∘ π = 0` near `0`
  have hev : F ∘ π =ᶠ[nhds 0] fun _ => (0 : E) := by
    filter_upwards [hU.mem_nhds h0] with z hz
    simp only [Function.comp_apply, hπ_apply]
    exact hFj z hz
  have hπv : (fun l => π (Pi.single (v l) (1 : ℂ))) = fun l => Pi.single (v l) (1 : ℂ) := by
    funext l
    rw [hπ_apply]
    ext i
    by_cases hi : i = j
    · subst hi
      simp [Ne.symm (hv l)]
    · simp [hi]
  calc iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)
      = iteratedFDeriv ℂ n F (π 0) (fun l => π (Pi.single (v l) 1)) := by rw [hπv, map_zero]
    _ = iteratedFDeriv ℂ n (F ∘ π) 0 (fun l => Pi.single (v l) 1) := by
        rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    _ = 0 := by
        rw [(hev.iteratedFDeriv ℂ n).eq_of_nhds]
        simp

section Taylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exponents of the Taylor polynomial of a function vanishing on coordinate hyperplanes**:
let `F` be holomorphic on `U = ∏ᵢ {|zᵢ| < rᵢ}`, with `F (update z c 0) = 0` on `U` for `c ∈ S` and
`F (update z c 0) = F z` on `U` for `c ∉ S`. Every exponent `α` of the Taylor polynomial `T_m F`
has `1 ≤ α_c ≤ m` for `c ∈ S` and `α_c = 0` for `c ∉ S`. -/
theorem apply_of_mem_support_sum_taylor_of_update {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    {S : Finset ι}
    (hS : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∈ S, F (update z c 0) = 0)
    (hSc : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∉ S, F (update z c 0) = F z)
    (m : ℕ) {α : ι →₀ ℕ}
    (hα : α ∈ (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).support) :
    (∀ c ∈ S, 1 ≤ α c ∧ α c ≤ m) ∧ ∀ c ∉ S, α c = 0 := by
  have hU : IsOpen (univ.pi fun i => ball (0 : ℂ) (r i)) :=
    isOpen_set_pi Set.finite_univ fun i _ => Metric.isOpen_ball
  have h0 : (0 : ι → ℂ) ∈ univ.pi fun i => ball (0 : ℂ) (r i) :=
    fun i _ => Metric.mem_ball_self (hr i)
  have hFa := hF.analyticOnNhd_of_finiteDimensional hU
  have hUc : ∀ c, ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)),
      update z c 0 ∈ univ.pi fun i => ball (0 : ℂ) (r i) := by
    intro c z hz i _
    rcases eq_or_ne i c with rfl | h
    · rw [Function.update_self]
      exact Metric.mem_ball_self (hr _)
    · rw [Function.update_of_ne h]
      exact hz i (Set.mem_univ i)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hα
  obtain ⟨n, hn, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have hdeg : α.degree = n := by
    by_contra h
    exact hne ((isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero h)
  have hnm : n ≤ m := by
    have := Finset.mem_range.1 hn
    omega
  obtain ⟨v, hv, hαv⟩ :=
    exists_eq_sum_single_of_mem_support_sum_C_mul_prod_X (MvPolynomial.mem_support_iff.2 hne)
  have hDv : iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1) ≠ 0 := fun h =>
    hv (by rw [h, mul_zero])
  refine ⟨fun c hc => ⟨?_, ?_⟩, fun c hc => ?_⟩
  · by_contra h1
    have hvc : ∀ l, v l ≠ c := by
      intro l hl
      apply h1
      calc 1 = (Finsupp.single (v l) 1 : ι →₀ ℕ) c := by rw [hl, Finsupp.single_eq_same]
        _ ≤ ∑ l', (Finsupp.single (v l') 1 : ι →₀ ℕ) c :=
            Finset.single_le_sum
              (fun l' _ => Nat.zero_le ((Finsupp.single (v l') 1 : ι →₀ ℕ) c))
              (Finset.mem_univ l)
        _ = α c := by rw [hαv, Finsupp.finsetSum_apply]
    exact hDv (iteratedFDeriv_apply_pi_single_eq_zero_of_update_eq_zero hU h0 hFa
      (fun z hz => hS z hz c hc) v hvc)
  · have := Finsupp.le_degree c α
    omega
  · rw [hαv, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun l _ => Finsupp.single_eq_of_ne fun hcl => ?_
    exact hDv (iteratedFDeriv_apply_pi_single_eq_zero hU h0 hFa (hUc c)
      (fun z hz => hSc z hz c hc) v hcl.symm)

/-- **Cauchy's estimate on a polydisc for a function vanishing on coordinate hyperplanes**: under
the hypotheses of `norm_coeff_sum_taylor_mul_prod_pow_le` and of
`apply_of_mem_support_sum_taylor_of_update`, for `ρ ≥ 0`,
`‖T_m F‖_ρ ≤ K ∏_{c ∈ S} ∑_{1 ≤ j ≤ m} (ρ / r_c)^j`. -/
theorem weightedCoeffNorm_sum_taylor_le_mul_prod_of_update {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) {S : Finset ι}
    (hS : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∈ S, F (update z c 0) = 0)
    (hSc : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∉ S, F (update z c 0) = F z)
    (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    weightedCoeffNorm ρ (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ≤
      K * ∏ c ∈ S, ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r c) ^ j := by
  refine (weightedCoeffNorm_le_mul_prod_sum hr hρ
    (norm_coeff_sum_taylor_mul_prod_pow_le hr hF hFc hK m)
    (J := fun c => if c ∈ S then Finset.Ico 1 (m + 1) else {0}) fun α hα c => ?_).trans_eq ?_
  · obtain ⟨h1, h2⟩ := apply_of_mem_support_sum_taylor_of_update hr hF hS hSc m hα
    show α c ∈ if c ∈ S then Finset.Ico 1 (m + 1) else {0}
    split_ifs with hc
    · rw [Finset.mem_Ico]
      obtain ⟨ha, hb⟩ := h1 c hc
      exact ⟨ha, by omega⟩
    · rw [Finset.mem_singleton]
      exact h2 c hc
  · congr 1
    rw [← Fintype.prod_ite_mem S (fun c => ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r c) ^ j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ∑ j ∈ (if i ∈ S then Finset.Ico 1 (m + 1) else {0}), (ρ / r i) ^ j =
      if i ∈ S then ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r i) ^ j else 1
    split_ifs <;> simp

/-- **Cauchy's estimate on a polydisc at half the radius**: under the hypotheses of
`weightedCoeffNorm_sum_taylor_le_mul_prod_of_update`, if `2ρ ≤ rᵢ` for every `i`, then
`‖T_m F‖_ρ ≤ K`. -/
theorem weightedCoeffNorm_sum_taylor_le_of_update {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) {S : Finset ι}
    (hS : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∈ S, F (update z c 0) = 0)
    (hSc : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∉ S, F (update z c 0) = F z)
    (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ∀ i, 2 * ρ ≤ r i) :
    weightedCoeffNorm ρ (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ≤ K := by
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _)).trans
      (norm_coeff_sum_taylor_mul_prod_pow_le hr hF hFc hK m 0)
  have hx : ∀ c, ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r c) ^ j ≤ 1 := by
    intro c
    have h0 : 0 ≤ ρ / r c := div_nonneg hρ (hr c).le
    have h1 : ρ / r c ≤ 1 / 2 := by
      rw [div_le_iff₀ (hr c)]
      linarith [hρr c]
    calc ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r c) ^ j ≤ (ρ / r c) ^ 1 / (1 - ρ / r c) :=
          geom_sum_Ico_le_of_lt_one h0 (by linarith)
      _ ≤ 1 := by
          rw [pow_one, div_le_one₀ (by linarith)]
          linarith
  refine (weightedCoeffNorm_sum_taylor_le_mul_prod_of_update hr hF hFc hK hS hSc m hρ).trans ?_
  calc K * ∏ c ∈ S, ∑ j ∈ Finset.Ico 1 (m + 1), (ρ / r c) ^ j ≤ K * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun c _ => Finset.sum_nonneg
          fun j _ => pow_nonneg (div_nonneg hρ (hr c).le) j) fun c _ => hx c) hK0
    _ = K := mul_one K

/-- Under the hypotheses of `apply_of_mem_support_sum_taylor_of_update`, the Taylor polynomial
`T_m F` involves only the variables of `S`. -/
theorem vars_sum_taylor_subset_of_update {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    {S : Finset ι}
    (hS : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∈ S, F (update z c 0) = 0)
    (hSc : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∉ S, F (update z c 0) = F z)
    (m : ℕ) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).vars ⊆ S := by
  intro c hc
  obtain ⟨α, hα, hcα⟩ := (MvPolynomial.mem_vars_iff_mem_support c).1 hc
  by_contra hcS
  exact (Finsupp.mem_support_iff.1 hcα)
    ((apply_of_mem_support_sum_taylor_of_update hr hF hS hSc m hα).2 c hcS)

/-- **The exponential polynomial of the Taylor polynomial**: under the hypotheses of
`weightedCoeffNorm_sum_taylor_le_of_update`, if moreover `K ≤ 1`, the polynomial
`∑_{k<m'} (T_m F)^{k+1}/(k+1)!` of `e^{T_m F} - 1` has weighted coefficient norm at most `2K`
and involves only the variables of `S`. -/
theorem weightedCoeffNorm_sum_expPoly_sum_taylor_le_of_update {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) (hK1 : K ≤ 1) {S : Finset ι}
    (hS : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∈ S, F (update z c 0) = 0)
    (hSc : ∀ z ∈ univ.pi (fun i => ball (0 : ℂ) (r i)), ∀ c ∉ S, F (update z c 0) = F z)
    (m m' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ∀ i, 2 * ρ ≤ r i) :
    weightedCoeffNorm ρ (∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)) ≤
        2 * K ∧
      (∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
        (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)).vars ⊆
        S := by
  have h := weightedCoeffNorm_sum_taylor_le_of_update hr hF hFc hK hS hSc m hρ hρr
  exact ⟨(weightedCoeffNorm_sum_expPoly_le hρ _ (h.trans hK1) m').trans (by linarith),
    vars_sum_expPoly_subset (vars_sum_taylor_subset_of_update hr hF hS hSc m) m'⟩

end Taylor

namespace Function

variable {ι : Type*} [DecidableEq ι]

/-- Restricting to the coordinates of `T` is differentiable. -/
theorem differentiable_restrictCoordinates [Finite ι] (T : Finset ι) :
    Differentiable ℂ (restrictCoordinates T : (ι → ℂ) → ι → ℂ) := by
  cases nonempty_fintype ι
  refine differentiable_pi.2 fun i => ?_
  by_cases hi : i ∈ T
  · have h : (fun z : ι → ℂ => restrictCoordinates T z i) = fun z => z i := by
      funext z
      simp [hi]
    rw [h]
    exact differentiable_apply i
  · have h : (fun z : ι → ℂ => restrictCoordinates T z i) = fun _ => 0 := by
      funext z
      simp [hi]
    rw [h]
    exact differentiable_const 0

/-- Restricting to the coordinates of `T` maps a product `∏ᵢ sᵢ` with `0 ∈ sᵢ` into itself. -/
theorem mapsTo_restrictCoordinates_pi {M : Type*} [AddCommMonoid M] {s : ι → Set M}
    (h0 : ∀ i, (0 : M) ∈ s i) (T : Finset ι) :
    MapsTo (restrictCoordinates T) (univ.pi s) (univ.pi s) := by
  intro z hz i _
  by_cases hi : i ∈ T
  · simpa [hi] using hz i (Set.mem_univ i)
  · simpa [hi] using h0 i

/-- The `S`-component does not depend on a coordinate outside `S`. -/
theorem variableSetComponent_update_of_notMem {M E : Type*} [AddCommMonoid M]
    [NormedAddCommGroup E] (f : (ι → M) → E) {S : Finset ι} {c : ι} (hc : c ∉ S)
    (z : ι → M) (w : M) :
    variableSetComponent f S (update z c w) = variableSetComponent f S z := by
  rw [← variableSetComponent_restrictCoordinates f S (update z c w),
    ← variableSetComponent_restrictCoordinates f S z]
  congr 1
  ext i
  by_cases hi : i ∈ S
  · have hic : i ≠ c := fun h => hc (h ▸ hi)
    simp [hi, hic]
  · simp [hi]

end Function

/-- **The variable-set component of a holomorphic function**: if `F` is holomorphic on a product
`∏ᵢ sᵢ` with `0 ∈ sᵢ`, so is every variable-set component of `F`. -/
theorem DifferentiableOn.variableSetComponent {ι E : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : (ι → ℂ) → E} {s : ι → Set ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi s)) (h0 : ∀ i, (0 : ℂ) ∈ s i) (S : Finset ι) :
    DifferentiableOn ℂ (Function.variableSetComponent F S) (univ.pi s) := by
  cases nonempty_fintype ι
  have hT : ∀ T : Finset ι,
      DifferentiableOn ℂ (fun z => F (Function.restrictCoordinates T z)) (univ.pi s) := fun T =>
    hF.comp (Function.differentiable_restrictCoordinates T).differentiableOn
      (Function.mapsTo_restrictCoordinates_pi h0 T)
  have hfun : Function.variableSetComponent F S = fun z => ∑ T ∈ S.powerset,
      (((-1 : ℤ) ^ #(S \ T) : ℤ) : ℂ) • F (Function.restrictCoordinates T z) := by
    funext z
    simp only [Function.variableSetComponent]
    exact Finset.sum_congr rfl fun T _ => (Int.cast_smul_eq_zsmul ℂ _ _).symm
  rw [hfun]
  exact DifferentiableOn.fun_sum fun T _ =>
    (hT T).const_smul (((-1 : ℤ) ^ #(S \ T) : ℤ) : ℂ)

/-- **The variable-set component of a continuous function**: if `F` is continuous on a product
`∏ᵢ sᵢ` with `0 ∈ sᵢ`, so is every variable-set component of `F`. -/
theorem ContinuousOn.variableSetComponent {ι E : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : (ι → ℂ) → E} {s : ι → Set ℂ}
    (hF : ContinuousOn F (univ.pi s)) (h0 : ∀ i, (0 : ℂ) ∈ s i) (S : Finset ι) :
    ContinuousOn (Function.variableSetComponent F S) (univ.pi s) := by
  cases nonempty_fintype ι
  have hT : ∀ T : Finset ι,
      ContinuousOn (fun z => F (Function.restrictCoordinates T z)) (univ.pi s) := fun T =>
    hF.comp (Function.differentiable_restrictCoordinates T).continuous.continuousOn
      (Function.mapsTo_restrictCoordinates_pi h0 T)
  have hfun : Function.variableSetComponent F S = fun z => ∑ T ∈ S.powerset,
      (((-1 : ℤ) ^ #(S \ T) : ℤ) : ℂ) • F (Function.restrictCoordinates T z) := by
    funext z
    simp only [Function.variableSetComponent]
    exact Finset.sum_congr rfl fun T _ => (Int.cast_smul_eq_zsmul ℂ _ _).symm
  rw [hfun]
  exact continuousOn_finsetSum S.powerset fun T _ =>
    (hT T).const_smul (((-1 : ℤ) ^ #(S \ T) : ℤ) : ℂ)
