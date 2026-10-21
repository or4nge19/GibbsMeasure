/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Covering bounds for tensor functionals of polynomials

For polynomials in variables `t_c`, `c ∈ σ`, with complex coefficients:

* `MvPolynomial.weightedCoeffNorm r P = ∑_α |P_α| r^{|α|}`, the weighted `ℓ¹` norm of the
  coefficients; it is subadditive and submultiplicative
  (`MvPolynomial.weightedCoeffNorm_add_le`, `MvPolynomial.weightedCoeffNorm_mul_le`).
* `MvPolynomial.tensorFunctional l`, the linear functional `t^α ↦ ∏_c l c (α c)`, the tensor
  product of the one-variable functionals `l c`; if `|l c j| ≤ D r^j`, then
  `|tensorFunctional l P| ≤ D^{|σ|} ‖P‖_r` (`MvPolynomial.norm_tensorFunctional_le`). It factors
  through every truncation `t_c^{p+1} = 0` on which the `l c` vanish, so it is the functional of
  the truncated jets as well.
* **Annihilation** (`MvPolynomial.tensorFunctional_mul_eq_zero`): if `P` involves only `t_c`,
  `l c` annihilates `P`, and `Q` does not involve `t_c`, then `tensorFunctional l (P Q) = 0`.
* **Covering bound** (`MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le`): let
  `φ c` involve only `t_c`, be annihilated by `l c`, with `‖φ c‖_r ≤ A`; let `k S` involve only
  the variables of `S`, with `‖k {c}‖_r ≤ κ` and `‖k S‖_r ≤ κ ^ |σ|` for `|S| ≥ 2`, `κ ≤ 1`.
  Then for `0 ≤ s`, with `N = |σ|`,
  `|ℓ(∏_c φ c · ∏_{S ≠ ∅} (1 + k S))| ≤ D^N A^N κ^{sN} exp(N κ^{1-s} + 2^N κ^{(1-s)N})`.
  Expanding the product over families of sets, only the families covering `σ` survive
  annihilation; a covering family has cost at least `N` (it contains a set of two or more
  elements or every singleton), and the remaining sum factors over the sets.
* With a remainder `L`, `‖L‖_r ≤ μ ^ N`, and `N κ^{1-s} + 2^N κ^{(1-s)N} ≤ 1`:
  `|ℓ(∏_c φ c · ∏_{S ≠ ∅} (1 + k S) + L)| ≤ (D (e A κ^s + μ)) ^ N`
  (`MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_add_le`).
-/

@[expose] public section

open Finset

namespace MvPolynomial

variable {σ : Type*}

/-! ### The weighted coefficient norm -/

/-- The weighted `ℓ¹` norm of the coefficients, `‖P‖_r = ∑_α |P_α| r^{|α|}`. -/
noncomputable def weightedCoeffNorm (r : ℝ) (P : MvPolynomial σ ℂ) : ℝ :=
  ∑ α ∈ P.support, ‖P.coeff α‖ * r ^ α.degree

theorem weightedCoeffNorm_eq_sum_of_subset {r : ℝ} {P : MvPolynomial σ ℂ}
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    weightedCoeffNorm r P = ∑ α ∈ s, ‖P.coeff α‖ * r ^ α.degree :=
  sum_subset h fun α _ hα ↦ by rw [notMem_support_iff.1 hα, norm_zero, zero_mul]

theorem weightedCoeffNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (P : MvPolynomial σ ℂ) :
    0 ≤ weightedCoeffNorm r P :=
  sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem weightedCoeffNorm_zero (r : ℝ) : weightedCoeffNorm r (0 : MvPolynomial σ ℂ) = 0 := by
  simp [weightedCoeffNorm]

theorem weightedCoeffNorm_add_le {r : ℝ} (hr : 0 ≤ r) (P Q : MvPolynomial σ ℂ) :
    weightedCoeffNorm r (P + Q) ≤ weightedCoeffNorm r P + weightedCoeffNorm r Q := by
  classical
  rw [weightedCoeffNorm_eq_sum_of_subset (support_add (p := P) (q := Q)),
    weightedCoeffNorm_eq_sum_of_subset (subset_union_left (s₂ := Q.support)),
    weightedCoeffNorm_eq_sum_of_subset (subset_union_right (s₁ := P.support)), ← sum_add_distrib]
  refine sum_le_sum fun α _ ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
  simpa using norm_add_le (P.coeff α) (Q.coeff α)

theorem weightedCoeffNorm_sum_le {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι)
    (P : ι → MvPolynomial σ ℂ) :
    weightedCoeffNorm r (∑ i ∈ s, P i) ≤ ∑ i ∈ s, weightedCoeffNorm r (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedCoeffNorm_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (weightedCoeffNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

theorem weightedCoeffNorm_monomial (r : ℝ) (α : σ →₀ ℕ) (a : ℂ) :
    weightedCoeffNorm r (monomial α a) = ‖a‖ * r ^ α.degree := by
  classical
  by_cases ha : a = 0
  · simp [ha, weightedCoeffNorm_zero]
  · simp [weightedCoeffNorm, support_monomial, ha]

theorem mul_eq_sum_sum_monomial (P Q : MvPolynomial σ ℂ) :
    P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support, monomial (α + β) (P.coeff α * Q.coeff β) := by
  conv_lhs => rw [as_sum P, as_sum Q]
  rw [sum_mul_sum]
  exact sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ monomial_mul_monomial

theorem weightedCoeffNorm_mul_le {r : ℝ} (hr : 0 ≤ r) (P Q : MvPolynomial σ ℂ) :
    weightedCoeffNorm r (P * Q) ≤ weightedCoeffNorm r P * weightedCoeffNorm r Q := by
  rw [mul_eq_sum_sum_monomial]
  calc weightedCoeffNorm r (∑ α ∈ P.support, ∑ β ∈ Q.support,
        monomial (α + β) (P.coeff α * Q.coeff β))
      ≤ ∑ α ∈ P.support, ∑ β ∈ Q.support,
          weightedCoeffNorm r (monomial (α + β) (P.coeff α * Q.coeff β)) :=
        (weightedCoeffNorm_sum_le hr _ _).trans
          (sum_le_sum fun α _ ↦ weightedCoeffNorm_sum_le hr _ _)
    _ = ∑ α ∈ P.support, ∑ β ∈ Q.support,
          (‖P.coeff α‖ * r ^ α.degree) * (‖Q.coeff β‖ * r ^ β.degree) := by
        refine sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
        rw [weightedCoeffNorm_monomial, map_add, pow_add, norm_mul]
        ring
    _ = weightedCoeffNorm r P * weightedCoeffNorm r Q := by
        rw [weightedCoeffNorm, weightedCoeffNorm, sum_mul_sum]

theorem weightedCoeffNorm_one (r : ℝ) : weightedCoeffNorm r (1 : MvPolynomial σ ℂ) = 1 := by
  rw [← C_1, C_apply, weightedCoeffNorm_monomial]
  simp

theorem weightedCoeffNorm_prod_le {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι)
    (P : ι → MvPolynomial σ ℂ) :
    weightedCoeffNorm r (∏ i ∈ s, P i) ≤ ∏ i ∈ s, weightedCoeffNorm r (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedCoeffNorm_one]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (weightedCoeffNorm_mul_le hr _ _).trans
      (mul_le_mul_of_nonneg_left ih (weightedCoeffNorm_nonneg hr _))

/-! ### Tensor functionals -/

variable [Fintype σ]

/-- The tensor product of the one-variable functionals `l c`: `t^α ↦ ∏_c l c (α c)`. -/
noncomputable def tensorFunctional (l : σ → ℕ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ fun α : σ →₀ ℕ ↦ ∏ c, l c (α c)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ : MvPolynomial σ ℂ ≃ₗ[ℂ] _).toLinearMap

theorem tensorFunctional_monomial (l : σ → ℕ → ℂ) (α : σ →₀ ℕ) (a : ℂ) :
    tensorFunctional l (monomial α a) = a * ∏ c, l c (α c) := by
  have h : (monomial α a).coeff = Finsupp.single α a := rfl
  simp [tensorFunctional, h, Finsupp.linearCombination_single]

theorem tensorFunctional_apply (l : σ → ℕ → ℂ) (P : MvPolynomial σ ℂ) :
    tensorFunctional l P = ∑ α ∈ P.support, P.coeff α * ∏ c, l c (α c) := by
  conv_lhs => rw [as_sum P]
  rw [map_sum]
  exact sum_congr rfl fun α _ ↦ tensorFunctional_monomial l α _

/-- **The tensor functional is bounded by the weighted norm.** -/
theorem norm_tensorFunctional_le {l : σ → ℕ → ℂ} {D r : ℝ}
    (hl : ∀ c j, ‖l c j‖ ≤ D * r ^ j) (P : MvPolynomial σ ℂ) :
    ‖tensorFunctional l P‖ ≤ D ^ Fintype.card σ * weightedCoeffNorm r P := by
  rw [tensorFunctional_apply, weightedCoeffNorm, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun α _ ↦ ?_)
  rw [norm_mul, norm_prod]
  have h : ∏ c, ‖l c (α c)‖ ≤ D ^ Fintype.card σ * r ^ α.degree := by
    calc ∏ c, ‖l c (α c)‖ ≤ ∏ c, D * r ^ α c :=
          Finset.prod_le_prod₀ (fun c _ ↦ norm_nonneg _) (fun c _ ↦ hl c _)
      _ = D ^ Fintype.card σ * r ^ α.degree := by
          rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  calc ‖P.coeff α‖ * ∏ c, ‖l c (α c)‖ ≤ ‖P.coeff α‖ * (D ^ Fintype.card σ * r ^ α.degree) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

/-- **Annihilation**: if `P` involves only the variable `c`, the functional `l c` annihilates
`P`, and `Q` does not involve `c`, then `tensorFunctional l (P * Q) = 0`. -/
theorem tensorFunctional_mul_eq_zero (l : σ → ℕ → ℂ) {c : σ}
    {P Q : MvPolynomial σ ℂ} (hP : P.vars ⊆ {c})
    (hPl : ∑ α ∈ P.support, P.coeff α * l c (α c) = 0) (hQ : c ∉ Q.vars) :
    tensorFunctional l (P * Q) = 0 := by
  classical
  set g : (σ →₀ ℕ) → ℂ := fun β ↦ ∏ c' ∈ univ.erase c, l c' (β c')
  have hα : ∀ α ∈ P.support, ∀ c', c' ≠ c → α c' = 0 := fun α hα c' hc' ↦ by
    by_contra h
    have : c' ∈ P.vars := (mem_vars_iff_mem_support c').2 ⟨α, hα, Finsupp.mem_support_iff.2 h⟩
    exact hc' (mem_singleton.1 (hP this))
  have hβ : ∀ β ∈ Q.support, β c = 0 := fun β hβ ↦ by
    by_contra h
    exact hQ ((mem_vars_iff_mem_support c).2 ⟨β, hβ, Finsupp.mem_support_iff.2 h⟩)
  have key : ∀ α ∈ P.support, ∀ β ∈ Q.support,
      tensorFunctional l (monomial (α + β) (P.coeff α * Q.coeff β)) =
        (P.coeff α * l c (α c)) * (Q.coeff β * g β) := fun α hα' β hβ' ↦ by
    rw [tensorFunctional_monomial, ← mul_prod_erase univ _ (mem_univ c)]
    have h1 : (α + β) c = α c := by rw [Finsupp.add_apply, hβ β hβ', add_zero]
    have h2 : ∏ c' ∈ univ.erase c, l c' ((α + β) c') = g β :=
      prod_congr rfl fun c' hc' ↦ by
        rw [Finsupp.add_apply, hα α hα' c' (ne_of_mem_erase hc'), zero_add]
    rw [h1, h2]
    ring
  rw [mul_eq_sum_sum_monomial, map_sum]
  simp_rw [map_sum]
  rw [sum_congr rfl fun α hα' ↦ sum_congr rfl fun β hβ' ↦ key α hα' β hβ', ← sum_mul_sum, hPl,
    zero_mul]

/-! ### The covering bound -/

/-- The cost of a set of variables: `1` for a singleton, `|σ|` otherwise. -/
def coveringCost (S : Finset σ) : ℕ := if S.card = 1 then 1 else Fintype.card σ

/-- A family of sets covering `σ` has total cost at least `|σ|`. -/
theorem card_le_sum_coveringCost {𝒴 : Finset (Finset σ)} (hcov : ∀ c, ∃ S ∈ 𝒴, c ∈ S) :
    Fintype.card σ ≤ ∑ S ∈ 𝒴, coveringCost S := by
  classical
  by_cases h : ∃ S ∈ 𝒴, S.card ≠ 1
  · obtain ⟨S, hS, hS1⟩ := h
    calc Fintype.card σ = coveringCost S := by rw [coveringCost, ite_eq_right hS1]
      _ ≤ ∑ S ∈ 𝒴, coveringCost S := single_le_sum (fun _ _ ↦ Nat.zero_le _) hS
  · push Not at h
    -- every set is a singleton, so `c ↦ {c}` maps `σ` into `𝒴`
    have hmem : ∀ c, ({c} : Finset σ) ∈ 𝒴 := fun c ↦ by
      obtain ⟨S, hS, hcS⟩ := hcov c
      obtain ⟨a, rfl⟩ := card_eq_one.1 (h S hS)
      rw [mem_singleton.1 hcS]
      exact hS
    calc Fintype.card σ = ∑ c : σ, coveringCost ({c} : Finset σ) := by
          simp [coveringCost]
      _ = ∑ S ∈ univ.image (fun c : σ ↦ ({c} : Finset σ)), coveringCost S :=
          (sum_image fun a _ b _ h ↦ singleton_injective h).symm
      _ ≤ ∑ S ∈ 𝒴, coveringCost S :=
          sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
            obtain ⟨c, -, rfl⟩ := mem_image.1 hS
            exact hmem c) fun _ _ _ ↦ Nat.zero_le _

theorem sum_rpow_coveringCost_le [DecidableEq σ] {x : ℝ} (hx0 : 0 ≤ x) :
    ∑ S ∈ (univ : Finset (Finset σ)).erase ∅, x ^ coveringCost S ≤
      Fintype.card σ * x + 2 ^ Fintype.card σ * x ^ Fintype.card σ := by
  classical
  have h1 : (univ.filter fun S : Finset σ ↦ S.card = 1).card = Fintype.card σ := by
    rw [← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ,
      Nat.choose_one_right]
  have h2 : (univ.filter fun S : Finset σ ↦ ¬S.card = 1).card ≤ 2 ^ Fintype.card σ :=
    (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset])
  calc ∑ S ∈ (univ : Finset (Finset σ)).erase ∅, x ^ coveringCost S
      ≤ ∑ S : Finset σ, x ^ coveringCost S :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ pow_nonneg hx0 _
    _ = ∑ S ∈ univ.filter (fun S : Finset σ ↦ S.card = 1), x +
          ∑ S ∈ univ.filter (fun S : Finset σ ↦ ¬S.card = 1), x ^ Fintype.card σ := by
        rw [← sum_filter_add_sum_filter_not univ (fun S : Finset σ ↦ S.card = 1)]
        congr 1 <;> refine sum_congr rfl fun S hS ↦ ?_ <;>
          simp [coveringCost, (mem_filter.1 hS).2]
    _ ≤ Fintype.card σ * x + 2 ^ Fintype.card σ * x ^ Fintype.card σ := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, h1]
        gcongr
        exact_mod_cast h2

/-- **The covering bound for tensor functionals of products** (`N = |σ|`): if `φ c` involves
only `t_c` and is annihilated by `l c`, with `‖φ c‖_r ≤ A`, and `k S` involves only the variables
of `S`, with `‖k {c}‖_r ≤ κ` and `‖k S‖_r ≤ κ ^ N` for `|S| ≥ 2`, then for `0 ≤ κ ≤ 1`,
`0 ≤ s`,
`|ℓ(∏_c φ c · ∏_{S ≠ ∅} (1 + k S))| ≤ D^N A^N κ^{sN} exp(N κ^{1-s} + 2^N κ^{(1-s)N})`. -/
theorem norm_tensorFunctional_prod_mul_prod_one_add_le [DecidableEq σ] {l : σ → ℕ → ℂ}
    {D r A κ s : ℝ} (hr : 0 ≤ r) (hl : ∀ c j, ‖l c j‖ ≤ D * r ^ j)
    (φ : σ → MvPolynomial σ ℂ) (hφv : ∀ c, (φ c).vars ⊆ {c})
    (hφl : ∀ c, ∑ α ∈ (φ c).support, (φ c).coeff α * l c (α c) = 0)
    (hφA : ∀ c, weightedCoeffNorm r (φ c) ≤ A)
    (k : Finset σ → MvPolynomial σ ℂ) (hkv : ∀ S, (k S).vars ⊆ S)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s)
    (hk1 : ∀ c, weightedCoeffNorm r (k {c}) ≤ κ)
    (hk2 : ∀ S : Finset σ, 2 ≤ S.card → weightedCoeffNorm r (k S) ≤ κ ^ Fintype.card σ) :
    ‖tensorFunctional l ((∏ c, φ c) * ∏ S ∈ (univ : Finset (Finset σ)).erase ∅, (1 + k S))‖ ≤
      D ^ Fintype.card σ * A ^ Fintype.card σ * κ ^ (s * Fintype.card σ) *
        Real.exp (Fintype.card σ * κ ^ (1 - s) +
          2 ^ Fintype.card σ * κ ^ ((1 - s) * Fintype.card σ)) := by
  set N := Fintype.card σ
  set 𝒮 : Finset (Finset σ) := (univ : Finset (Finset σ)).erase ∅
  set x : ℝ := κ ^ (1 - s)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hκ0 _
  have hκs : κ = κ ^ s * x := by
    rw [← Real.rpow_add' hκ0 (by norm_num), add_sub_cancel, Real.rpow_one]
  have hκs1 : κ ^ s ≤ 1 := Real.rpow_le_one hκ0 hκ1 hs0
  have hκs0 : 0 ≤ κ ^ s := Real.rpow_nonneg hκ0 s
  have hDN : 0 ≤ D ^ N := by
    rcases isEmpty_or_nonempty σ with h | h
    · simp [N, Fintype.card_eq_zero]
    · obtain ⟨c⟩ := h
      exact pow_nonneg ((norm_nonneg (l c 0)).trans (by simpa using hl c 0)) _
  have hAN : 0 ≤ A ^ N := by
    rcases isEmpty_or_nonempty σ with h | h
    · simp [N, Fintype.card_eq_zero]
    · obtain ⟨c⟩ := h
      exact pow_nonneg ((weightedCoeffNorm_nonneg hr _).trans (hφA c)) _
  have hpre : 0 ≤ D ^ N * A ^ N * κ ^ (s * N) :=
    mul_nonneg (mul_nonneg hDN hAN) (Real.rpow_nonneg hκ0 _)
  have hkS : ∀ S ∈ 𝒮, weightedCoeffNorm r (k S) ≤ κ ^ coveringCost S := fun S hS ↦ by
    have hne : S.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)
    unfold coveringCost
    split_ifs with h1
    · obtain ⟨c, rfl⟩ := card_eq_one.1 h1
      simpa using hk1 c
    · exact hk2 S (by have := hne.card_pos; omega)
  have hterm : ∀ 𝒴 ∈ 𝒮.powerset, ‖tensorFunctional l ((∏ c, φ c) * ∏ S ∈ 𝒴, k S)‖ ≤
      D ^ N * A ^ N * κ ^ (s * N) * ∏ S ∈ 𝒴, x ^ coveringCost S := by
    intro 𝒴 h𝒴
    have h𝒴S : 𝒴 ⊆ 𝒮 := mem_powerset.1 h𝒴
    by_cases hcov : ∀ c, ∃ S ∈ 𝒴, c ∈ S
    · have hA : ∏ c, weightedCoeffNorm r (φ c) ≤ A ^ N := by
        calc ∏ c, weightedCoeffNorm r (φ c) ≤ ∏ _c : σ, A :=
              prod_le_prod₀ (fun c _ ↦ weightedCoeffNorm_nonneg hr _) fun c _ ↦ hφA c
          _ = A ^ N := by rw [prod_const, card_univ]
      have hK : ∏ S ∈ 𝒴, weightedCoeffNorm r (k S) ≤ ∏ S ∈ 𝒴, κ ^ coveringCost S :=
        prod_le_prod₀ (fun S _ ↦ weightedCoeffNorm_nonneg hr _) fun S hS ↦ hkS S (h𝒴S hS)
      have h1 : weightedCoeffNorm r ((∏ c, φ c) * ∏ S ∈ 𝒴, k S) ≤
          A ^ N * ∏ S ∈ 𝒴, κ ^ coveringCost S :=
        (weightedCoeffNorm_mul_le hr _ _).trans (mul_le_mul
          ((weightedCoeffNorm_prod_le hr _ _).trans hA)
          ((weightedCoeffNorm_prod_le hr _ _).trans hK) (weightedCoeffNorm_nonneg hr _) hAN)
      have h2 : ∏ S ∈ 𝒴, κ ^ coveringCost S ≤ κ ^ (s * N) * ∏ S ∈ 𝒴, x ^ coveringCost S := by
        rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
        have ha : N ≤ ∑ S ∈ 𝒴, coveringCost S := card_le_sum_coveringCost hcov
        calc κ ^ (∑ S ∈ 𝒴, coveringCost S) =
              (κ ^ s) ^ (∑ S ∈ 𝒴, coveringCost S) * x ^ (∑ S ∈ 𝒴, coveringCost S) := by
              rw [← mul_pow, ← hκs]
          _ ≤ (κ ^ s) ^ N * x ^ (∑ S ∈ 𝒴, coveringCost S) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκs0 hκs1 ha) (pow_nonneg hx0 _)
          _ = κ ^ (s * N) * x ^ (∑ S ∈ 𝒴, coveringCost S) := by
              rw [Real.rpow_mul_natCast hκ0]
      calc ‖tensorFunctional l ((∏ c, φ c) * ∏ S ∈ 𝒴, k S)‖
          ≤ D ^ N * weightedCoeffNorm r ((∏ c, φ c) * ∏ S ∈ 𝒴, k S) :=
            norm_tensorFunctional_le hl _
        _ ≤ D ^ N * (A ^ N * (κ ^ (s * N) * ∏ S ∈ 𝒴, x ^ coveringCost S)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hAN)) hDN
        _ = _ := by ring
    · push Not at hcov
      obtain ⟨c, hc⟩ := hcov
      have hzero : tensorFunctional l ((∏ c, φ c) * ∏ S ∈ 𝒴, k S) = 0 := by
        rw [← mul_prod_erase univ φ (mem_univ c), mul_assoc]
        refine tensorFunctional_mul_eq_zero l (hφv c) (hφl c) fun hmem ↦ ?_
        rcases mem_union.1 (vars_mul _ _ hmem) with h | h
        · obtain ⟨c', hc', hcc'⟩ := mem_biUnion.1 (vars_prod _ h)
          exact ne_of_mem_erase hc' (mem_singleton.1 (hφv c' hcc')).symm
        · obtain ⟨S, hS, hcS⟩ := mem_biUnion.1 (vars_prod _ h)
          exact hc S hS (hkv S hcS)
      rw [hzero, norm_zero]
      exact mul_nonneg hpre (prod_nonneg fun _ _ ↦ pow_nonneg hx0 _)
  have hsum := sum_rpow_coveringCost_le (σ := σ) hx0
  have hxN : x ^ N = κ ^ ((1 - s) * N) := (Real.rpow_mul_natCast hκ0 _ _).symm
  rw [prod_one_add, mul_sum, map_sum]
  calc ‖∑ 𝒴 ∈ 𝒮.powerset, tensorFunctional l ((∏ c, φ c) * ∏ S ∈ 𝒴, k S)‖
      ≤ ∑ 𝒴 ∈ 𝒮.powerset, ‖tensorFunctional l ((∏ c, φ c) * ∏ S ∈ 𝒴, k S)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ 𝒴 ∈ 𝒮.powerset, D ^ N * A ^ N * κ ^ (s * N) * ∏ S ∈ 𝒴, x ^ coveringCost S :=
        sum_le_sum hterm
    _ = D ^ N * A ^ N * κ ^ (s * N) * ∏ S ∈ 𝒮, (1 + x ^ coveringCost S) := by
        rw [← mul_sum, prod_one_add]
    _ ≤ D ^ N * A ^ N * κ ^ (s * N) * Real.exp (N * x + 2 ^ N * κ ^ ((1 - s) * N)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpre
        calc ∏ S ∈ 𝒮, (1 + x ^ coveringCost S) ≤ ∏ S ∈ 𝒮, Real.exp (x ^ coveringCost S) :=
              prod_le_prod₀ (fun _ _ ↦ by positivity) fun S _ ↦ by
                linarith [Real.add_one_le_exp (x ^ coveringCost S)]
          _ = Real.exp (∑ S ∈ 𝒮, x ^ coveringCost S) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (N * x + 2 ^ N * κ ^ ((1 - s) * N)) :=
              Real.exp_le_exp.2 (hxN ▸ hsum)

/-- **The covering bound with a remainder**, `N = |σ| ≥ 1`: under the hypotheses of
`MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le`, if moreover
`N κ^{1-s} + 2^N κ^{(1-s)N} ≤ 1` and `‖L‖_r ≤ μ ^ N`, then
`|ℓ(∏_c φ c · ∏_{S ≠ ∅} (1 + k S) + L)| ≤ (D (e A κ^s + μ)) ^ N`. -/
theorem norm_tensorFunctional_prod_mul_prod_one_add_add_le [DecidableEq σ] [Nonempty σ]
    {l : σ → ℕ → ℂ} {D r A κ s μ : ℝ} (hr : 0 ≤ r) (hl : ∀ c j, ‖l c j‖ ≤ D * r ^ j)
    (φ : σ → MvPolynomial σ ℂ) (hφv : ∀ c, (φ c).vars ⊆ {c})
    (hφl : ∀ c, ∑ α ∈ (φ c).support, (φ c).coeff α * l c (α c) = 0)
    (hφA : ∀ c, weightedCoeffNorm r (φ c) ≤ A)
    (k : Finset σ → MvPolynomial σ ℂ) (hkv : ∀ S, (k S).vars ⊆ S)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s)
    (hk1 : ∀ c, weightedCoeffNorm r (k {c}) ≤ κ)
    (hk2 : ∀ S : Finset σ, 2 ≤ S.card → weightedCoeffNorm r (k S) ≤ κ ^ Fintype.card σ)
    (hsmall : Fintype.card σ * κ ^ (1 - s) + 2 ^ Fintype.card σ * κ ^ ((1 - s) * Fintype.card σ)
      ≤ 1)
    (hμ : 0 ≤ μ) (L : MvPolynomial σ ℂ) (hL : weightedCoeffNorm r L ≤ μ ^ Fintype.card σ) :
    ‖tensorFunctional l ((∏ c, φ c) * ∏ S ∈ (univ : Finset (Finset σ)).erase ∅, (1 + k S) + L)‖
      ≤ (D * (Real.exp 1 * A * κ ^ s + μ)) ^ Fintype.card σ := by
  set N := Fintype.card σ
  obtain ⟨c₀⟩ := ‹Nonempty σ›
  have hN : N ≠ 0 := Fintype.card_ne_zero
  have hD : 0 ≤ D := (norm_nonneg (l c₀ 0)).trans (by simpa using hl c₀ 0)
  have hA : 0 ≤ A := (weightedCoeffNorm_nonneg hr _).trans (hφA c₀)
  have hκs : 0 ≤ κ ^ s := Real.rpow_nonneg hκ0 s
  have hmain := norm_tensorFunctional_prod_mul_prod_one_add_le hr hl φ hφv hφl hφA k hkv hκ0 hκ1
    hs0 hk1 hk2
  have hrem := (norm_tensorFunctional_le hl L).trans
    (mul_le_mul_of_nonneg_left hL (pow_nonneg hD _))
  have he : Real.exp (N * κ ^ (1 - s) + 2 ^ N * κ ^ ((1 - s) * N)) ≤ Real.exp 1 ^ N :=
    (Real.exp_le_exp.2 hsmall).trans (le_self_pow₀ (Real.one_le_exp zero_le_one) hN)
  have hκN : κ ^ (s * N) = (κ ^ s) ^ N := Real.rpow_mul_natCast hκ0 _ _
  rw [map_add]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ D ^ N * A ^ N * κ ^ (s * N) * Real.exp 1 ^ N + D ^ N * μ ^ N :=
        add_le_add (hmain.trans (mul_le_mul_of_nonneg_left he (by positivity))) hrem
    _ = D ^ N * ((Real.exp 1 * A * κ ^ s) ^ N + μ ^ N) := by rw [hκN]; ring
    _ ≤ D ^ N * (Real.exp 1 * A * κ ^ s + μ) ^ N :=
        mul_le_mul_of_nonneg_left (pow_add_pow_le (by positivity) hμ hN) (pow_nonneg hD _)
    _ = _ := by rw [mul_pow]

end MvPolynomial
