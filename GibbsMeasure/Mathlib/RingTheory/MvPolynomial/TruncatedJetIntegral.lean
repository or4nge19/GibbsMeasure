/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJet
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tensor functionals of integrals of polynomials

For polynomials in variables `t_c`, `c ∈ σ`, with complex coefficients, and the tensor functional
`ℓ = MvPolynomial.tensorFunctional l` (`GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJet`)
whose one-variable functionals `l c` vanish above a degree `p`:

* `MvPolynomial.tensorFunctional_eq_sum_Icc`: `ℓ(P)` is the sum over the box `α_c ≤ p` of
  `P_α ∏_c l c (α_c)`.
* `MvPolynomial.tensorFunctional_eq_integral_add_of_coeff`: if the box coefficients of `P` are
  `∫ (Q x)_α dμ + L_α`, with `x ↦ (Q x)_α` integrable on the box, then
  `ℓ(P) = ∫ ℓ(Q x) dμ + ℓ(L)`.
* `Finset.prod_erase_empty_eq_prod_singleton_mul_prod`: the product over the nonempty subsets of
  a finite type is the product over the singletons times the product over the subsets with at
  least two elements.
* `MvPolynomial.norm_tensorFunctional_le_of_integral`: **the covering bound against a measure**,
  `N = |σ| ≥ 1`: if every `Q x` is `∏_c φ c · ∏_c (1 + a x c) · ∏_{|S| ≥ 2} (1 + b x S)` under the
  hypotheses of `MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le` uniformly in `x`, the
  measure has mass at most one, `N κ^{1-s} + 2^N κ^{(1-s)N} ≤ 1` and `‖L‖_r ≤ ν^N`, then
  `|ℓ(P)| ≤ (D (e A κ^s + ν))^N`.
-/

@[expose] public section

open Finset MeasureTheory

namespace Finset

/-- **The nonempty subsets split into singletons and larger subsets**: for `f` on the subsets of a
finite type `σ`, `∏_{S ≠ ∅} f S = ∏_c f {c} · ∏_{|S| ≥ 2} f S`. -/
theorem prod_erase_empty_eq_prod_singleton_mul_prod {σ M : Type*} [Fintype σ] [DecidableEq σ]
    [CommMonoid M] (f : Finset σ → M) :
    ∏ S ∈ (univ : Finset (Finset σ)).erase ∅, f S =
      (∏ c, f {c}) * ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S, f S := by
  rw [← prod_filter_mul_prod_filter_not ((univ : Finset (Finset σ)).erase ∅)
    (fun S => Finset.card S = 1)]
  have h1 : ((univ : Finset (Finset σ)).erase ∅).filter (fun S => Finset.card S = 1) =
      (univ : Finset σ).map ⟨fun c => {c}, singleton_injective⟩ := by
    ext S
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_map, true_and,
      Function.Embedding.coeFn_mk, card_eq_one]
    constructor
    · rintro ⟨-, a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨singleton_ne_empty a, a, rfl⟩
  have h2 : ((univ : Finset (Finset σ)).erase ∅).filter (fun S => ¬Finset.card S = 1) =
      (univ : Finset σ).powerset.filter (fun S => 2 ≤ Finset.card S) := by
    ext S
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_powerset, subset_univ, true_and]
    constructor
    · rintro ⟨h0, h1⟩
      have : Finset.card S ≠ 0 := fun h => h0 (card_eq_zero.1 h)
      omega
    · intro h
      refine ⟨fun h0 => ?_, by omega⟩
      rw [h0, card_empty] at h
      omega
  rw [h1, h2, prod_map]
  rfl

end Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- **A tensor functional vanishing above degree `p` is a sum over the box**: if `l c j = 0` for
`j > p`, then `ℓ(P) = ∑_{α_c ≤ p} P_α ∏_c l c (α_c)`. -/
theorem tensorFunctional_eq_sum_Icc [DecidableEq σ] {l : σ → ℕ → ℂ} {p : ℕ}
    (hl : ∀ c j, p < j → l c j = 0) (P : MvPolynomial σ ℂ) :
    tensorFunctional l P = ∑ α ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ => p),
      P.coeff α * ∏ c, l c (α c) := by
  have hz : ∀ α ∉ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ => p),
      ∏ c, l c (α c) = 0 := by
    intro α hα
    have h : ¬∀ c, α c ≤ p := fun h =>
      hα (mem_Icc.2 ⟨Finsupp.le_def.2 fun _ => Nat.zero_le _, Finsupp.le_def.2 h⟩)
    obtain ⟨c, hc⟩ := not_forall.1 h
    exact prod_eq_zero (mem_univ c) (hl c (α c) (not_le.1 hc))
  rw [tensorFunctional_apply]
  calc ∑ α ∈ P.support, P.coeff α * ∏ c, l c (α c)
      = ∑ α ∈ P.support ∪ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ => p),
          P.coeff α * ∏ c, l c (α c) :=
        sum_subset subset_union_left fun α _ hα => by rw [notMem_support_iff.1 hα, zero_mul]
    _ = _ := (sum_subset subset_union_right fun α _ hα => by rw [hz α hα, mul_zero]).symm

/-- **A tensor functional of an integral**: let `l c j = 0` for `j > p`. If for every `α` with
`α_c ≤ p` for all `c` the coefficient `x ↦ (Q x)_α` is integrable and
`P_α = ∫ (Q x)_α dμ + L_α`, then `ℓ(P) = ∫ ℓ(Q x) dμ + ℓ(L)`. -/
theorem tensorFunctional_eq_integral_add_of_coeff {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {l : σ → ℕ → ℂ} {p : ℕ} (hl : ∀ c j, p < j → l c j = 0)
    {P L : MvPolynomial σ ℂ} {Q : Ω → MvPolynomial σ ℂ}
    (hQ : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ p) → Integrable (fun x => (Q x).coeff α) μ)
    (hP : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ p) → P.coeff α = ∫ x, (Q x).coeff α ∂μ + L.coeff α) :
    tensorFunctional l P = ∫ x, tensorFunctional l (Q x) ∂μ + tensorFunctional l L := by
  classical
  have hB : ∀ α ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ => p), ∀ c, α c ≤ p :=
    fun α hα c => Finsupp.le_def.1 (mem_Icc.1 hα).2 c
  simp only [tensorFunctional_eq_sum_Icc hl]
  rw [integral_finsetSum _ fun α hα => (hQ α (hB α hα)).mul_const _, ← sum_add_distrib]
  refine sum_congr rfl fun α hα => ?_
  rw [hP α (hB α hα), integral_mul_const, add_mul]

/-- **The covering bound against a measure** (`N = |σ| ≥ 1`): let `l c j = 0` for `j > p` and
`|l c j| ≤ D r^j`; let `φ c` involve only `t_c`, be annihilated by `l c`, with `‖φ c‖_r ≤ A`; for
every `x` let `a x c` involve only `t_c` with `‖a x c‖_r ≤ κ`, and `b x S`, `|S| ≥ 2`, involve only
the variables of `S` with `‖b x S‖_r ≤ κ^N`, `0 ≤ κ ≤ 1`, `0 ≤ s`,
`N κ^{1-s} + 2^N κ^{(1-s)N} ≤ 1`; let `μ` be a finite measure of mass at most one and
`‖L‖_r ≤ ν^N`. If for every `α` with `α_c ≤ p` the coefficient of
`Q x = ∏_c φ c · ∏_c (1 + a x c) · ∏_{|S| ≥ 2} (1 + b x S)` is integrable in `x` and
`P_α = ∫ (Q x)_α dμ + L_α`, then `|ℓ(P)| ≤ (D (e A κ^s + ν))^N`. -/
theorem norm_tensorFunctional_le_of_integral [Nonempty σ] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    {l : σ → ℕ → ℂ} {p : ℕ} (hlp : ∀ c j, p < j → l c j = 0) {D r A κ s ν : ℝ} (hr : 0 ≤ r)
    (hl : ∀ c j, ‖l c j‖ ≤ D * r ^ j)
    (φ : σ → MvPolynomial σ ℂ) (hφv : ∀ c, (φ c).vars ⊆ {c})
    (hφl : ∀ c, ∑ α ∈ (φ c).support, (φ c).coeff α * l c (α c) = 0)
    (hφA : ∀ c, weightedCoeffNorm r (φ c) ≤ A)
    (a : Ω → σ → MvPolynomial σ ℂ) (hav : ∀ x c, (a x c).vars ⊆ {c})
    (b : Ω → Finset σ → MvPolynomial σ ℂ) (hbv : ∀ x S, 2 ≤ Finset.card S → (b x S).vars ⊆ S)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s) (ha1 : ∀ x c, weightedCoeffNorm r (a x c) ≤ κ)
    (hb2 : ∀ x S, 2 ≤ Finset.card S → weightedCoeffNorm r (b x S) ≤ κ ^ Fintype.card σ)
    (hsmall : Fintype.card σ * κ ^ (1 - s) + 2 ^ Fintype.card σ * κ ^ ((1 - s) * Fintype.card σ)
      ≤ 1)
    (hν : 0 ≤ ν) (L : MvPolynomial σ ℂ) (hL : weightedCoeffNorm r L ≤ ν ^ Fintype.card σ)
    {P : MvPolynomial σ ℂ}
    (hQ : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ p) → Integrable (fun x => ((∏ c, φ c) *
      ((∏ c, (1 + a x c)) * ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S,
        (1 + b x S))).coeff α) μ)
    (hP : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ p) → P.coeff α = ∫ x, ((∏ c, φ c) *
      ((∏ c, (1 + a x c)) * ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S,
        (1 + b x S))).coeff α ∂μ + L.coeff α) :
    ‖tensorFunctional l P‖ ≤ (D * (Real.exp 1 * A * κ ^ s + ν)) ^ Fintype.card σ := by
  classical
  set N := Fintype.card σ
  obtain ⟨c₀⟩ := ‹Nonempty σ›
  have hN : N ≠ 0 := Fintype.card_ne_zero
  have hD : 0 ≤ D := (norm_nonneg (l c₀ 0)).trans (by simpa using hl c₀ 0)
  have hA : 0 ≤ A := (weightedCoeffNorm_nonneg hr _).trans (hφA c₀)
  have hκs : 0 ≤ κ ^ s := Real.rpow_nonneg hκ0 s
  have hpre : 0 ≤ D ^ N * A ^ N * κ ^ (s * N) :=
    mul_nonneg (mul_nonneg (pow_nonneg hD _) (pow_nonneg hA _)) (Real.rpow_nonneg hκ0 _)
  have hsplit : ∀ x, (∏ c, (1 + a x c)) *
      ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S, (1 + b x S) =
        ∏ S ∈ (univ : Finset (Finset σ)).erase ∅,
          (1 + if 2 ≤ Finset.card S then b x S else ∑ c ∈ S, a x c) := by
    intro x
    rw [prod_erase_empty_eq_prod_singleton_mul_prod]
    congr 1
    · refine prod_congr rfl fun c _ => ?_
      rw [ite_eq_right (by simp : ¬2 ≤ Finset.card ({c} : Finset σ)), sum_singleton]
    · refine prod_congr rfl fun S hS => ?_
      rw [ite_eq_left (mem_filter.1 hS).2]
  have hkv : ∀ x S, (if 2 ≤ Finset.card S then b x S else ∑ c ∈ S, a x c).vars ⊆ S := by
    intro x S
    split_ifs with h
    · exact hbv x S h
    · exact (vars_sum_subset _ _).trans
        (biUnion_subset.2 fun c hc => (hav x c).trans (singleton_subset_iff.2 hc))
  have hk1 : ∀ x c, weightedCoeffNorm r
      (if 2 ≤ Finset.card ({c} : Finset σ) then b x {c} else ∑ c' ∈ {c}, a x c') ≤ κ := by
    intro x c
    rw [ite_eq_right (by simp : ¬2 ≤ Finset.card ({c} : Finset σ)), sum_singleton]
    exact ha1 x c
  have hk2 : ∀ x (S : Finset σ), 2 ≤ Finset.card S → weightedCoeffNorm r
      (if 2 ≤ Finset.card S then b x S else ∑ c ∈ S, a x c) ≤ κ ^ N := by
    intro x S hS
    rw [ite_eq_left hS]
    exact hb2 x S hS
  have hpt : ∀ x, ‖tensorFunctional l ((∏ c, φ c) * ((∏ c, (1 + a x c)) *
      ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S, (1 + b x S)))‖ ≤
        D ^ N * A ^ N * κ ^ (s * N) * Real.exp 1 := by
    intro x
    rw [hsplit x]
    exact (norm_tensorFunctional_prod_mul_prod_one_add_le hr hl φ hφv hφl hφA
      (fun S => if 2 ≤ Finset.card S then b x S else ∑ c ∈ S, a x c) (hkv x) hκ0 hκ1 hs0 (hk1 x)
      (hk2 x)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsmall) hpre)
  have hint := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpt)
  have hrem := (norm_tensorFunctional_le hl L).trans
    (mul_le_mul_of_nonneg_left hL (pow_nonneg hD _))
  have he : Real.exp 1 ≤ Real.exp 1 ^ N := le_self_pow₀ (Real.one_le_exp zero_le_one) hN
  have hκN : κ ^ (s * N) = (κ ^ s) ^ N := Real.rpow_mul_natCast hκ0 _ _
  rw [tensorFunctional_eq_integral_add_of_coeff hlp hQ hP]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ D ^ N * A ^ N * κ ^ (s * N) * Real.exp 1 * 1 + D ^ N * ν ^ N :=
        add_le_add (hint.trans (mul_le_mul_of_nonneg_left hμ
          (mul_nonneg hpre (Real.exp_pos 1).le))) hrem
    _ ≤ D ^ N * A ^ N * κ ^ (s * N) * Real.exp 1 ^ N + D ^ N * ν ^ N := by
        rw [mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_left he hpre) le_rfl
    _ = D ^ N * ((Real.exp 1 * A * κ ^ s) ^ N + ν ^ N) := by
        rw [hκN, mul_pow, mul_pow]
        ring
    _ ≤ D ^ N * (Real.exp 1 * A * κ ^ s + ν) ^ N :=
        mul_le_mul_of_nonneg_left
          (pow_add_pow_le (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hA) hκs) hν hN)
          (pow_nonneg hD _)
    _ = (D * (Real.exp 1 * A * κ ^ s + ν)) ^ N := by rw [mul_pow]

end MvPolynomial
