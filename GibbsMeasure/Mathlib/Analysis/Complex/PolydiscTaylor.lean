/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJet
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cauchy's estimate on a polydisc for the Taylor polynomial

For `F : (ι → ℂ) → ℂ`, `ι` finite, the Taylor polynomial of order `m` at `0` is the polynomial
`T_m F = ∑_{n ≤ m} ∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n}) t_{v 1} ⋯ t_{v n}`
in variables `t_i`, `i ∈ ι`; its value at `z` is `∑_{n ≤ m} Dⁿ F (0) (z, …, z) / n!`
(`eval_sum_C_mul_prod_X_iteratedFDeriv`), and its `n`-th summand is homogeneous of degree `n`.

* `IsPrimitiveRoot.sum_range_pow_mul_mul_inv_pow_mul`: for a primitive `N`-th root of unity and
  `a, b < N`, `∑_{k < N} ζ^{k a} (ζ^{k b})⁻¹` is `N` if `a = b` and `0` otherwise.
* `MvPolynomial.norm_coeff_mul_prod_pow_le_of_norm_eval_le`: **Cauchy's inequality for
  polynomials on a torus**, `|P_α| ∏ᵢ ρᵢ^{αᵢ} ≤ sup_{|zᵢ| = ρᵢ} |P (z)|`, by averaging over the
  points `(ρᵢ ζ^{kᵢ})ᵢ` of the torus.
* `norm_coeff_sum_taylor_mul_prod_pow_le`: **Cauchy's estimate on a polydisc**: if `F` is
  holomorphic on the polydisc `∏ᵢ {|zᵢ| < rᵢ}`, continuous on its closure and `|F| ≤ K` on the
  distinguished boundary `|zᵢ| = rᵢ`, every coefficient of `T_m F` has `|c_α| ∏ᵢ rᵢ^{αᵢ} ≤ K`. On a
  point `z` of the boundary `λ ↦ F (λ z)` is holomorphic on the unit disc, so the one-variable
  estimate bounds `Dⁿ F (0) (z, …, z) / n!` by `K`; the inequality on the torus then bounds the
  coefficients.
* `MvPolynomial.weightedCoeffNorm_le_mul_prod_sum`: if `|P_α| ∏ᵢ rᵢ^{αᵢ} ≤ K` and every exponent
  `αᵢ` of `P` lies in `Jᵢ`, then `‖P‖_ρ ≤ K ∏ᵢ ∑_{j ∈ Jᵢ} (ρ / rᵢ)^j`; hence
  `weightedCoeffNorm_sum_taylor_le`: `‖T_m F‖_ρ ≤ K ∏ᵢ ∑_{j ≤ m} (ρ / rᵢ)^j`.

Mathlib's `torusIntegral` carries no Cauchy formula and no coefficient formula, and Mathlib has no
power series of a function of several variables indexed by multi-indices. On a polydisc the
mixed derivatives in distinct directions are bounded by `norm_iteratedFDeriv_apply_pi_single_le`
(`GibbsMeasure.Mathlib.Analysis.Complex.Polydisc`); exponents above one need the estimate here.
-/

@[expose] public section

open Finset Metric Set

namespace IsPrimitiveRoot

/-- **Orthogonality of the powers of a root of unity**: for a primitive `N`-th root of unity `ζ`
and `a, b < N`, `∑_{k < N} ζ^{k a} (ζ^{k b})⁻¹` is `N` if `a = b` and `0` otherwise. -/
theorem sum_range_pow_mul_mul_inv_pow_mul {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    ∑ k ∈ range N, ζ ^ (k * a) * (ζ ^ (k * b))⁻¹ = if a = b then (N : ℂ) else 0 := by
  have hN : N ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN
  have hk : ∀ k : ℕ, ζ ^ (k * a) * (ζ ^ (k * b))⁻¹ = (ζ ^ a * (ζ ^ b)⁻¹) ^ k := by
    intro k
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a k, mul_comm b k]
  simp_rw [hk]
  split_ifs with hab
  · subst hab
    rw [mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
    simp
  · have hne : ζ ^ a * (ζ ^ b)⁻¹ ≠ 1 := by
      intro h
      exact hab (hζ.pow_inj ha hb ((mul_inv_eq_one₀ (pow_ne_zero _ hζ0)).1 h))
    have hω : (ζ ^ a * (ζ ^ b)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm b N, pow_mul, pow_mul,
        hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hne, hω, sub_self, zero_div]

end IsPrimitiveRoot

namespace MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **Cauchy's inequality for polynomials on a torus**: if `|P (z)| ≤ M` whenever `|zᵢ| = ρᵢ`
for every `i`, then every coefficient has `|P_α| ∏ᵢ ρᵢ^{αᵢ} ≤ M`. The average of
`P (ρ ζ^k) ζ^{-k·α}` over `k ∈ (ℤ/N)^ι`, `ζ` a primitive `N`-th root of unity with `N` above
every exponent, is `P_α ρ^α`. -/
theorem norm_coeff_mul_prod_pow_le_of_norm_eval_le {P : MvPolynomial ι ℂ} {ρ : ι → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) {M : ℝ} (hM : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = ρ i) → ‖eval z P‖ ≤ M)
    (α : ι →₀ ℕ) : ‖P.coeff α‖ * ∏ i, ρ i ^ α i ≤ M := by
  classical
  set N : ℕ := (insert α P.support).sup (fun β => ∑ i, β i) + 1 with hNdef
  have hlt : ∀ β ∈ insert α P.support, ∀ i, β i < N := by
    intro β hβ i
    have h1 : β i ≤ ∑ j, β j := single_le_sum (fun j _ => Nat.zero_le (β j)) (mem_univ i)
    have h2 : ∑ j, β j ≤ (insert α P.support).sup (fun β => ∑ i, β i) :=
      le_sup (f := fun β : ι →₀ ℕ => ∑ i, β i) hβ
    omega
  have hN : N ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN
  have hzt : ∀ (k : ι → Fin N) (i : ι), ‖(ρ i : ℂ) * ζ ^ (k i : ℕ)‖ = ρ i := by
    intro k i
    rw [norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_of_nonneg (hρ i)]
  -- the character sums
  have hchar : ∀ β ∈ insert α P.support,
      ∑ k : ι → Fin N, ∏ i, ζ ^ ((k i : ℕ) * β i) * (ζ ^ ((k i : ℕ) * α i))⁻¹ =
        if β = α then (N : ℂ) ^ Fintype.card ι else 0 := by
    intro β hβ
    have hi : ∀ i, ∑ a : Fin N, ζ ^ ((a : ℕ) * β i) * (ζ ^ ((a : ℕ) * α i))⁻¹ =
        if β i = α i then (N : ℂ) else 0 := by
      intro i
      rw [Fin.sum_univ_eq_sum_range (fun a => ζ ^ (a * β i) * (ζ ^ (a * α i))⁻¹) N]
      exact hζ.sum_range_pow_mul_mul_inv_pow_mul (hlt β hβ i) (hlt α (mem_insert_self _ _) i)
    calc ∑ k : ι → Fin N, ∏ i, ζ ^ ((k i : ℕ) * β i) * (ζ ^ ((k i : ℕ) * α i))⁻¹
        = ∏ i, ∑ a : Fin N, ζ ^ ((a : ℕ) * β i) * (ζ ^ ((a : ℕ) * α i))⁻¹ :=
          (Fintype.prod_sum fun i (a : Fin N) => ζ ^ ((a : ℕ) * β i) *
            (ζ ^ ((a : ℕ) * α i))⁻¹).symm
      _ = ∏ i, if β i = α i then (N : ℂ) else 0 := prod_congr rfl fun i _ => hi i
      _ = if β = α then (N : ℂ) ^ Fintype.card ι else 0 := by
          rw [Fintype.prod_ite_zero]
          by_cases h : β = α
          · subst h
            simp
          · have h' : ¬ ∀ i, β i = α i := fun h' => h (Finsupp.ext h')
            rw [ite_eq_right h', ite_eq_right h]
  -- the average over the torus points
  have hev : ∀ k : ι → Fin N,
      eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P * ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹ =
        ∑ β ∈ insert α P.support, P.coeff β * (∏ i, (ρ i : ℂ) ^ β i) *
          ∏ i, ζ ^ ((k i : ℕ) * β i) * (ζ ^ ((k i : ℕ) * α i))⁻¹ := by
    intro k
    rw [eval_eq', sum_mul]
    refine (sum_subset (subset_insert α P.support) fun β _ hβ => ?_).trans
      (sum_congr rfl fun β _ => ?_)
    · rw [notMem_support_iff.1 hβ]
      simp
    · rw [mul_assoc, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul]
      ring
  have hsum : ∑ k : ι → Fin N,
      eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P * ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹ =
        (N : ℂ) ^ Fintype.card ι * (P.coeff α * ∏ i, (ρ i : ℂ) ^ α i) := by
    calc ∑ k : ι → Fin N,
          eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P * ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹
        = ∑ k : ι → Fin N, ∑ β ∈ insert α P.support, P.coeff β * (∏ i, (ρ i : ℂ) ^ β i) *
            ∏ i, ζ ^ ((k i : ℕ) * β i) * (ζ ^ ((k i : ℕ) * α i))⁻¹ :=
          sum_congr rfl fun k _ => hev k
      _ = ∑ β ∈ insert α P.support, P.coeff β * (∏ i, (ρ i : ℂ) ^ β i) *
            ∑ k : ι → Fin N, ∏ i, ζ ^ ((k i : ℕ) * β i) * (ζ ^ ((k i : ℕ) * α i))⁻¹ := by
          rw [sum_comm]
          simp_rw [mul_sum]
      _ = ∑ β ∈ insert α P.support, P.coeff β * (∏ i, (ρ i : ℂ) ^ β i) *
            (if β = α then (N : ℂ) ^ Fintype.card ι else 0) :=
          sum_congr rfl fun β hβ => by rw [hchar β hβ]
      _ = (N : ℂ) ^ Fintype.card ι * (P.coeff α * ∏ i, (ρ i : ℂ) ^ α i) := by
          simp_rw [mul_ite, mul_zero]
          rw [sum_ite_eq' (insert α P.support) α, ite_eq_left (mem_insert_self _ _)]
          ring
  have hnorm : ‖∑ k : ι → Fin N,
      eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P * ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹‖ ≤
        (N : ℝ) ^ Fintype.card ι * M := by
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k : ι → Fin N, ‖eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P *
        ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹‖ ≤ M := by
      intro k
      rw [norm_mul, norm_prod]
      simp only [norm_inv, norm_pow, hζ1, one_pow, inv_one, prod_const_one, mul_one]
      exact hM _ (hzt k)
    calc ∑ k : ι → Fin N, ‖eval (fun i => (ρ i : ℂ) * ζ ^ (k i : ℕ)) P *
          ∏ i, (ζ ^ ((k i : ℕ) * α i))⁻¹‖ ≤ ∑ _k : ι → Fin N, M := sum_le_sum fun k _ => hk k
      _ = (N : ℝ) ^ Fintype.card ι * M := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  rw [hsum, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_prod] at hnorm
  have hρn : ∏ i, ‖(ρ i : ℂ) ^ α i‖ = ∏ i, ρ i ^ α i :=
    prod_congr rfl fun i _ => by rw [norm_pow, Complex.norm_of_nonneg (hρ i)]
  rw [hρn] at hnorm
  have hNpos : (0 : ℝ) < (N : ℝ) ^ Fintype.card ι :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hN) _
  exact le_of_mul_le_mul_left hnorm hNpos

/-- The polynomial `∑_{v : Fin n → ι} a_v t_{v 1} ⋯ t_{v n}` is homogeneous of degree `n`. -/
theorem isHomogeneous_sum_C_mul_prod_X {n : ℕ} (a : (Fin n → ι) → ℂ) :
    (∑ v : Fin n → ι, C (a v) * ∏ l, X (v l)).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun v _ => ?_
  have h := IsHomogeneous.prod (univ : Finset (Fin n)) (fun l => (X (v l) : MvPolynomial ι ℂ))
    (fun _ => 1) fun l _ => isHomogeneous_X ℂ (v l)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h.C_mul _

/-- **The weighted coefficient norm from coefficient bounds**: if `|P_α| ∏ᵢ rᵢ^{αᵢ} ≤ K` for every
`α` and every exponent `αᵢ` of a monomial of `P` lies in `Jᵢ`, then
`‖P‖_ρ ≤ K ∏ᵢ ∑_{j ∈ Jᵢ} (ρ / rᵢ)^j`. -/
theorem weightedCoeffNorm_le_mul_prod_sum {P : MvPolynomial ι ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {K ρ : ℝ} (hρ : 0 ≤ ρ) (hP : ∀ α, ‖P.coeff α‖ * ∏ i, r i ^ α i ≤ K)
    {J : ι → Finset ℕ} (hJ : ∀ α ∈ P.support, ∀ i, α i ∈ J i) :
    weightedCoeffNorm ρ P ≤ K * ∏ i, ∑ j ∈ J i, (ρ / r i) ^ j := by
  classical
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hr i).le _)).trans (hP 0)
  have hw : ∀ (i : ι) (j : ℕ), 0 ≤ (ρ / r i) ^ j := fun i j =>
    pow_nonneg (div_nonneg hρ (hr i).le) j
  set A : Finset (ι →₀ ℕ) :=
    (Fintype.piFinset J).map Finsupp.equivFunOnFinite.symm.toEmbedding with hA
  have hsub : P.support ⊆ A := by
    intro α hα
    rw [hA, mem_map]
    exact ⟨α, Fintype.mem_piFinset.2 fun i => hJ α hα i, by simp⟩
  have hterm : ∀ α : ι →₀ ℕ, ‖P.coeff α‖ * ρ ^ α.degree ≤ K * ∏ i, (ρ / r i) ^ α i := by
    intro α
    have hsplit : ρ ^ α.degree = (∏ i, r i ^ α i) * ∏ i, (ρ / r i) ^ α i := by
      rw [Finsupp.degree_eq_sum, ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun i _ => ?_
      have := (hr i).ne'
      rw [div_pow]
      field_simp
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP α) (prod_nonneg fun i _ => hw i _)
  calc weightedCoeffNorm ρ P = ∑ α ∈ P.support, ‖P.coeff α‖ * ρ ^ α.degree := rfl
    _ ≤ ∑ α ∈ P.support, K * ∏ i, (ρ / r i) ^ α i := sum_le_sum fun α _ => hterm α
    _ ≤ ∑ α ∈ A, K * ∏ i, (ρ / r i) ^ α i :=
        sum_le_sum_of_subset_of_nonneg hsub fun α _ _ =>
          mul_nonneg hK0 (prod_nonneg fun i _ => hw i _)
    _ = K * ∏ i, ∑ j ∈ J i, (ρ / r i) ^ j := by
        rw [hA, sum_map, ← mul_sum, Finset.prod_univ_sum]
        rfl

end MvPolynomial

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **The value of the Taylor summand**: `∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n})
z_{v 1} ⋯ z_{v n} = Dⁿ F (0) (z, …, z) / n!`, by multilinearity. -/
theorem eval_sum_C_mul_prod_X_iteratedFDeriv [DecidableEq ι] (F : (ι → ℂ) → ℂ) (n : ℕ)
    (z : ι → ℂ) :
    eval z (∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) =
      ((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n F 0 (fun _ => z) := by
  have hz : (fun _ : Fin n => z) = fun _ => ∑ i, z i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
    funext _ j
    simp [Finset.sum_apply, Pi.single_apply]
  have hD : iteratedFDeriv ℂ n F 0 (fun _ => ∑ i, z i • (Pi.single i (1 : ℂ) : ι → ℂ)) =
      ∑ v : Fin n → ι,
        iteratedFDeriv ℂ n F 0 (fun l => z (v l) • (Pi.single (v l) (1 : ℂ) : ι → ℂ)) :=
    (iteratedFDeriv ℂ n F 0).map_sum fun _ i => z i • (Pi.single i (1 : ℂ) : ι → ℂ)
  have hD' : ∀ v : Fin n → ι,
      iteratedFDeriv ℂ n F 0 (fun l => z (v l) • (Pi.single (v l) (1 : ℂ) : ι → ℂ)) =
        (∏ l, z (v l)) * iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1) := by
    intro v
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hz, hD]
  simp only [hD', map_sum, map_mul, eval_C, map_prod, eval_X, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  ring

/-- **The derivatives along a complex line**: if `F` is analytic on an open `U ∋ 0`, the `n`-th
derivative at `0` of `λ ↦ F (λ z)` is `Dⁿ F (0) (z, …, z)`. -/
theorem iteratedDeriv_comp_smul_eq {F : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)} (hU : IsOpen U)
    (h0 : (0 : ι → ℂ) ∈ U) (hF : AnalyticOnNhd ℂ F U) (z : ι → ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => F (t • z)) 0 = iteratedFDeriv ℂ n F 0 (fun _ => z) := by
  set L : ℂ →L[ℂ] (ι → ℂ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) z
    with hL
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h0' : (0 : ℂ) ∈ L ⁻¹' U := by simpa [Set.mem_preimage] using h0
  have hcomp := L.iteratedFDerivWithin_comp_right (n := n) (i := n)
    (hF.contDiffOn_of_completeSpace) hU.uniqueDiffOn hU'.uniqueDiffOn h0' le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hU' h0', iteratedFDerivWithin_of_isOpen n hU h0',
    map_zero] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℂ n (F ∘ L) 0 (fun _ => 1) = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext l
  simp [hL]

/-- **Cauchy's estimate along the distinguished boundary**: if `F` is holomorphic on the polydisc
`∏ᵢ {|zᵢ| < rᵢ}`, continuous on its closure and `|F| ≤ K` where `|zᵢ| = rᵢ` for all `i`, then
`|Dⁿ F (0) (z, …, z)| ≤ n! K` for every such `z` (Cauchy's estimate for `λ ↦ F (λ z)` on the
unit disc). -/
theorem norm_iteratedFDeriv_apply_const_le {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = r i)
    (n : ℕ) : ‖iteratedFDeriv ℂ n F 0 (fun _ => z)‖ ≤ n.factorial * K := by
  have hU : IsOpen (univ.pi fun i => ball (0 : ℂ) (r i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_ball
  have h0 : (0 : ι → ℂ) ∈ univ.pi fun i => ball (0 : ℂ) (r i) :=
    fun i _ => mem_ball_self (hr i)
  rw [← iteratedDeriv_comp_smul_eq hU h0 (hF.analyticOnNhd_of_finiteDimensional hU) z n]
  have hmem : ∀ t : ℂ, ‖t‖ < 1 → t • z ∈ univ.pi fun i => ball (0 : ℂ) (r i) := by
    intro t ht i _
    rw [mem_ball_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul, hz i]
    calc ‖t‖ * r i < 1 * r i := mul_lt_mul_of_pos_right ht (hr i)
      _ = r i := one_mul _
  have hmemc : ∀ t : ℂ, ‖t‖ ≤ 1 → t • z ∈ univ.pi fun i => closedBall (0 : ℂ) (r i) := by
    intro t ht i _
    rw [mem_closedBall_zero_iff, Pi.smul_apply, smul_eq_mul, norm_mul, hz i]
    calc ‖t‖ * r i ≤ 1 * r i := mul_le_mul_of_nonneg_right ht (hr i).le
      _ = r i := one_mul _
  have hd : DiffContOnCl ℂ (fun t : ℂ => F (t • z)) (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.comp (g := F) (f := fun t : ℂ => t • z) hF
        (differentiable_id.smul_const z).differentiableOn fun t ht => hmem t ?_
      simpa using ht
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      refine ContinuousOn.comp (g := F) (f := fun t : ℂ => t • z) hFc
        (continuous_id.smul continuous_const).continuousOn fun t ht => hmemc t ?_
      simpa using ht
  have hC : ∀ t ∈ sphere (0 : ℂ) 1, ‖F (t • z)‖ ≤ K := by
    intro t ht
    refine hK _ fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hz i, mem_sphere_zero_iff_norm.1 ht, one_mul]
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos hd hC
  simpa using this

/-- **Cauchy's estimate on a polydisc for one Taylor summand**: under the hypotheses of
`norm_iteratedFDeriv_apply_const_le`, every coefficient of the homogeneous polynomial
`∑_{v : Fin n → ι} (n!)⁻¹ Dⁿ F (0) (e_{v 1}, …, e_{v n}) t_{v 1} ⋯ t_{v n}` has
`|c_α| ∏ᵢ rᵢ^{αᵢ} ≤ K`. -/
theorem norm_coeff_sum_C_mul_prod_X_iteratedFDeriv_le [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) (n : ℕ) (α : ι →₀ ℕ) :
    ‖(∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α‖ *
      ∏ i, r i ^ α i ≤ K := by
  refine norm_coeff_mul_prod_pow_le_of_norm_eval_le (fun i => (hr i).le) (fun z hz => ?_) α
  rw [eval_sum_C_mul_prod_X_iteratedFDeriv, norm_mul, norm_inv, Complex.norm_natCast]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [inv_mul_le_iff₀ hfac]
  exact norm_iteratedFDeriv_apply_const_le hr hF hFc hK hz n

/-- **Cauchy's estimate on a polydisc**: if `F` is holomorphic on `∏ᵢ {|zᵢ| < rᵢ}`, continuous on
its closure and `|F| ≤ K` on the distinguished boundary `|zᵢ| = rᵢ`, every coefficient of the
Taylor polynomial `T_m F` of order `m` at `0` has `|c_α| ∏ᵢ rᵢ^{αᵢ} ≤ K`. -/
theorem norm_coeff_sum_taylor_mul_prod_pow_le [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) (m : ℕ) (α : ι →₀ ℕ) :
    ‖(∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α‖ *
      ∏ i, r i ^ α i ≤ K := by
  have hb := norm_coeff_sum_C_mul_prod_X_iteratedFDeriv_le hr hF hFc hK
  rw [coeff_sum]
  by_cases hα : α.degree ∈ range (m + 1)
  · rw [sum_eq_single_of_mem _ hα fun n _ hn =>
      (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero (Ne.symm hn)]
    exact hb _ _
  · rw [sum_eq_zero fun n hn => (isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero
      fun h => hα (by rw [h]; exact hn), norm_zero, zero_mul]
    exact (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hr i).le _)).trans
      (hb 0 0)

/-- **The weighted coefficient norm of the Taylor polynomial on a polydisc**: under the hypotheses
of `norm_coeff_sum_taylor_mul_prod_pow_le`, `‖T_m F‖_ρ ≤ K ∏ᵢ ∑_{j ≤ m} (ρ / rᵢ)^j` for `ρ ≥ 0`. -/
theorem weightedCoeffNorm_sum_taylor_le [DecidableEq ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {F : (ι → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (univ.pi fun i => ball 0 (r i)))
    (hFc : ContinuousOn F (univ.pi fun i => closedBall 0 (r i))) {K : ℝ}
    (hK : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → ‖F z‖ ≤ K) (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    weightedCoeffNorm ρ (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)) ≤
      K * ∏ i, ∑ j ∈ range (m + 1), (ρ / r i) ^ j := by
  refine weightedCoeffNorm_le_mul_prod_sum hr hρ
    (norm_coeff_sum_taylor_mul_prod_pow_le hr hF hFc hK m) fun α hα i => ?_
  rw [mem_support_iff, coeff_sum] at hα
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero hα
  have hdeg : α.degree = n := by
    by_contra h
    exact hne ((isHomogeneous_sum_C_mul_prod_X _).coeff_eq_zero h)
  rw [Finset.mem_range] at hn ⊢
  have := Finsupp.le_degree i α
  omega
