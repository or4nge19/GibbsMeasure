/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The weighted coefficient norm on a Grassmann algebra

Let `b : Basis I R M` be a basis indexed by a finite linearly ordered type, over a seminormed
commutative ring `R`, and let `w : I → ℝ` be weights. Every element `x` of the Grassmann algebra
`ExteriorAlgebra R M` is a unique combination `∑ₛ xₛ bₛ` of the ordered monomials `bₛ`
(`Module.Basis.ExteriorAlgebra`). Its **weighted coefficient norm** is
`weightedCoeffNorm b w x = ∑ₛ ‖xₛ‖ ∏_{i ∈ s} w i`.

## Main results

* `weightedCoeffNorm_add_le`, `weightedCoeffNorm_sum_le`, `weightedCoeffNorm_smul_le`: for
  `0 ≤ w` it is subadditive and `‖r • x‖ ≤ ‖r‖ ‖x‖`; `weightedCoeffNorm_smul_basis`:
  `‖r • bₛ‖ = ‖r‖ ∏_{i ∈ s} w i`; `weightedCoeffNorm_ι`: `‖ι m‖ = ∑ᵢ ‖mᵢ‖ w i`.
* `weightedCoeffNorm_mul_le`: it is submultiplicative, since a product of two ordered monomials
  vanishes or is `± b_{s ∪ t}` with `s`, `t` disjoint; `weightedCoeffNorm_pow_le`,
  `weightedCoeffNorm_list_prod_le` (and the primed versions without `NormOneClass`).
* `weightedCoeffNorm_exp_sub_one_le`: `‖exp x - 1‖ ≤ exp ‖x‖ - 1` for every nilpotent `x`, over a
  real normed space `R` (no evenness is needed).
* `weightedCoeffNorm_map_le`: a linear substitution `f` of the generators which does not increase
  the norm of any generator, `‖ι (f (b i))‖' ≤ w i`, does not increase the norm of any element;
  `weightedCoeffNorm_map_le_of_sum_le` is the row-sum form `∑ⱼ ‖(f (b i))ⱼ‖ w' j ≤ w i`.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/ExteriorAlgebra/*`, `ExteriorPower/*`,
`Analysis/Normed/*` and `rg -i "weighted.*norm|coeffNorm|ExteriorAlgebra.*norm"`: Mathlib has no
norm on the exterior algebra; the sign rules used are `ExteriorAlgebra.basis_mul_of_disjoint` and
`basis_mul_of_not_disjoint`.

## References

* FBM1 (*Chamber fermion locality and local integration*) §5.1: the norm `‖F‖_w` is
  `weightedCoeffNorm`; (grassmann-product-bound) is `weightedCoeffNorm_mul_le` and
  `weightedCoeffNorm_exp_sub_one_le`; the last assertion of Proposition 5.1 is
  `weightedCoeffNorm_map_le_of_sum_le`.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- A generator is the basis monomial of its singleton. -/
theorem ι_eq_basis_singleton (b : Basis I R M) (i : I) :
    ι R (b i) = b.ExteriorAlgebra {i} := by
  simpa [basis_empty] using ι_mul_basis_of_forall_lt b (j := i) (s := ∅) (by simp)

/-- The coordinates of a generator `ι m` are those of `m`, carried by the singletons. -/
theorem basis_repr_ι (b : Basis I R M) (m : M) :
    b.ExteriorAlgebra.repr (ι R m) = Finsupp.mapDomain (fun i ↦ ({i} : Finset I)) (b.repr m) := by
  have : (b.ExteriorAlgebra.repr : ExteriorAlgebra R M →ₗ[R] Finset I →₀ R) ∘ₗ ι R =
      Finsupp.lmapDomain R R (fun i ↦ ({i} : Finset I)) ∘ₗ (b.repr : M →ₗ[R] I →₀ R) :=
    b.ext fun i ↦ by simp [ι_eq_basis_singleton]
  exact LinearMap.congr_fun this m

end ExteriorAlgebra

namespace ExteriorAlgebra

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I]

/-- The **weighted coefficient norm** `∑ₛ ‖xₛ‖ ∏_{i ∈ s} w i` of an element `x = ∑ₛ xₛ bₛ` of the
Grassmann algebra in the ordered-monomial basis `b.ExteriorAlgebra`. -/
noncomputable def weightedCoeffNorm (b : Basis I R M) (w : I → ℝ) (x : ExteriorAlgebra R M) :
    ℝ :=
  ∑ s : Finset I, ‖b.ExteriorAlgebra.repr x s‖ * ∏ i ∈ s, w i

variable {b : Basis I R M} {w : I → ℝ}

theorem weightedCoeffNorm_nonneg (hw : 0 ≤ w) (x : ExteriorAlgebra R M) :
    0 ≤ weightedCoeffNorm b w x :=
  sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)

@[simp]
theorem weightedCoeffNorm_zero : weightedCoeffNorm b w 0 = 0 := by
  simp [weightedCoeffNorm]

@[simp]
theorem weightedCoeffNorm_neg (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (-x) = weightedCoeffNorm b w x := by
  simp [weightedCoeffNorm]

theorem weightedCoeffNorm_add_le (hw : 0 ≤ w) (x y : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (x + y) ≤ weightedCoeffNorm b w x + weightedCoeffNorm b w y := by
  rw [weightedCoeffNorm, weightedCoeffNorm, weightedCoeffNorm, ← sum_add_distrib]
  refine sum_le_sum fun s _ ↦ ?_
  rw [map_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (prod_nonneg fun i _ ↦ hw i)

theorem weightedCoeffNorm_sum_le (hw : 0 ≤ w) {ι : Type*} (s : Finset ι)
    (f : ι → ExteriorAlgebra R M) :
    weightedCoeffNorm b w (∑ k ∈ s, f k) ≤ ∑ k ∈ s, weightedCoeffNorm b w (f k) :=
  le_sum_of_subadditive _ weightedCoeffNorm_zero.le (weightedCoeffNorm_add_le hw) s f

theorem weightedCoeffNorm_smul_le (hw : 0 ≤ w) (r : R) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (r • x) ≤ ‖r‖ * weightedCoeffNorm b w x := by
  rw [weightedCoeffNorm, weightedCoeffNorm, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (prod_nonneg fun i _ ↦ hw i)

theorem weightedCoeffNorm_smul [NormMulClass R] (r : R) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (r • x) = ‖r‖ * weightedCoeffNorm b w x := by
  simp only [weightedCoeffNorm, mul_sum, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul,
    mul_assoc]

/-- The norm of a multiple of a basis monomial: `‖r • bₛ‖ = ‖r‖ ∏_{i ∈ s} w i`. -/
theorem weightedCoeffNorm_smul_basis (r : R) (s : Finset I) :
    weightedCoeffNorm b w (r • b.ExteriorAlgebra s) = ‖r‖ * ∏ i ∈ s, w i := by
  rw [weightedCoeffNorm, Fintype.sum_eq_single s fun t ht ↦ by simp [ht]]
  simp

theorem weightedCoeffNorm_basis [NormOneClass R] (s : Finset I) :
    weightedCoeffNorm b w (b.ExteriorAlgebra s) = ∏ i ∈ s, w i := by
  simpa using weightedCoeffNorm_smul_basis (b := b) (w := w) (1 : R) s

@[simp]
theorem weightedCoeffNorm_algebraMap (r : R) :
    weightedCoeffNorm b w (algebraMap R (ExteriorAlgebra R M) r) = ‖r‖ := by
  simpa [basis_empty, Algebra.algebraMap_eq_smul_one] using
    weightedCoeffNorm_smul_basis (b := b) (w := w) r ∅

@[simp]
theorem weightedCoeffNorm_one [NormOneClass R] : weightedCoeffNorm b w 1 = 1 := by
  simpa using weightedCoeffNorm_algebraMap (b := b) (w := w) (M := M) (1 : R)

/-- The norm of a generator: `‖ι m‖ = ∑ᵢ ‖mᵢ‖ w i`. -/
theorem weightedCoeffNorm_ι (m : M) :
    weightedCoeffNorm b w (ι R m) = ∑ i, ‖b.repr m i‖ * w i := by
  rw [weightedCoeffNorm, basis_repr_ι]
  refine (Fintype.sum_of_injective (fun i ↦ ({i} : Finset I)) Finset.singleton_injective _ _
    (fun s hs ↦ ?_) (fun i ↦ ?_)).symm
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hs, norm_zero, zero_mul]
  · rw [Finsupp.mapDomain_apply_of_injective Finset.singleton_injective, prod_singleton]

theorem weightedCoeffNorm_ι_basis [NormOneClass R] (i : I) :
    weightedCoeffNorm b w (ι R (b i)) = w i := by
  rw [ι_eq_basis_singleton, weightedCoeffNorm_basis, prod_singleton]

/-- Products of two multiples of basis monomials: `bₛ bₜ` vanishes or is `± b_{s ∪ t}` with `s` and
`t` disjoint, so the weights multiply. -/
theorem weightedCoeffNorm_smul_basis_mul_smul_basis_le (hw : 0 ≤ w) (r r' : R)
    (s t : Finset I) :
    weightedCoeffNorm b w (r • b.ExteriorAlgebra s * (r' • b.ExteriorAlgebra t)) ≤
      ‖r‖ * (∏ i ∈ s, w i) * (‖r'‖ * ∏ i ∈ t, w i) := by
  have hs : 0 ≤ ∏ i ∈ s, w i := prod_nonneg fun i _ ↦ hw i
  have ht : 0 ≤ ∏ i ∈ t, w i := prod_nonneg fun i _ ↦ hw i
  rw [smul_mul_smul_comm]
  by_cases h : Disjoint s t
  · have hmul := basis_mul_of_disjoint b (Set.powersetCard.ofCard (rfl : s.card = s.card))
      (Set.powersetCard.ofCard (rfl : t.card = t.card)) h
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, b.ExteriorAlgebra s * b.ExteriorAlgebra t =
        σ • b.ExteriorAlgebra (s.disjUnion t h) := ⟨_, hmul⟩
    rw [Finset.disjUnion_eq_union] at hσ
    have key : weightedCoeffNorm b w ((r * r') • (σ • b.ExteriorAlgebra (s ∪ t))) =
        ‖r * r'‖ * ∏ i ∈ s ∪ t, w i := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [one_smul, weightedCoeffNorm_smul_basis]
      · rw [Units.neg_smul, one_smul, smul_neg, weightedCoeffNorm_neg,
          weightedCoeffNorm_smul_basis]
    rw [hσ, key, prod_union h]
    calc ‖r * r'‖ * ((∏ i ∈ s, w i) * ∏ i ∈ t, w i) ≤
          ‖r‖ * ‖r'‖ * ((∏ i ∈ s, w i) * ∏ i ∈ t, w i) :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (mul_nonneg hs ht)
      _ = _ := by ring
  · have h0 : b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 :=
      basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (rfl : s.card = s.card))
        (Set.powersetCard.ofCard (rfl : t.card = t.card)) h
    rw [h0, smul_zero, weightedCoeffNorm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hs) (mul_nonneg (norm_nonneg _) ht)

/-- **The weighted coefficient norm is submultiplicative.** -/
theorem weightedCoeffNorm_mul_le (hw : 0 ≤ w) (x y : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (x * y) ≤ weightedCoeffNorm b w x * weightedCoeffNorm b w y := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x, ← b.ExteriorAlgebra.sum_repr y, sum_mul_sum]
  calc _ ≤ ∑ s, ∑ t, weightedCoeffNorm b w (b.ExteriorAlgebra.repr x s • b.ExteriorAlgebra s *
          (b.ExteriorAlgebra.repr y t • b.ExteriorAlgebra t)) :=
        (weightedCoeffNorm_sum_le hw _ _).trans
          (sum_le_sum fun s _ ↦ weightedCoeffNorm_sum_le hw _ _)
    _ ≤ ∑ s, ∑ t, ‖b.ExteriorAlgebra.repr x s‖ * (∏ i ∈ s, w i) *
          (‖b.ExteriorAlgebra.repr y t‖ * ∏ i ∈ t, w i) :=
        sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
          weightedCoeffNorm_smul_basis_mul_smul_basis_le hw _ _ s t
    _ = _ := by rw [weightedCoeffNorm, weightedCoeffNorm, sum_mul_sum]

theorem weightedCoeffNorm_pow_le' (hw : 0 ≤ w) (x : ExteriorAlgebra R M) {n : ℕ} (hn : 0 < n) :
    weightedCoeffNorm b w (x ^ n) ≤ weightedCoeffNorm b w x ^ n := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp
    · rw [pow_succ, pow_succ]
      exact (weightedCoeffNorm_mul_le hw _ _).trans
        (mul_le_mul_of_nonneg_right (ih hn') (weightedCoeffNorm_nonneg hw x))

theorem weightedCoeffNorm_pow_le [NormOneClass R] (hw : 0 ≤ w) (x : ExteriorAlgebra R M)
    (n : ℕ) : weightedCoeffNorm b w (x ^ n) ≤ weightedCoeffNorm b w x ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact weightedCoeffNorm_pow_le' hw x hn

theorem weightedCoeffNorm_list_prod_le' (hw : 0 ≤ w) {l : List (ExteriorAlgebra R M)}
    (hl : l ≠ []) : weightedCoeffNorm b w l.prod ≤ (l.map (weightedCoeffNorm b w)).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · simp
    · rw [List.prod_cons, List.map_cons, List.prod_cons]
      exact (weightedCoeffNorm_mul_le hw _ _).trans
        (mul_le_mul_of_nonneg_left (ih hl') (weightedCoeffNorm_nonneg hw x))

theorem weightedCoeffNorm_list_prod_le [NormOneClass R] (hw : 0 ≤ w)
    (l : List (ExteriorAlgebra R M)) :
    weightedCoeffNorm b w l.prod ≤ (l.map (weightedCoeffNorm b w)).prod := by
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · exact weightedCoeffNorm_list_prod_le' hw hl

/-! ### The exponential -/

section Exp

variable [NormedSpace ℝ R]

theorem weightedCoeffNorm_nsmul (n : ℕ) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (n • x) = n * weightedCoeffNorm b w x := by
  simp only [weightedCoeffNorm, mul_sum, map_nsmul, Finsupp.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, mul_assoc]

theorem weightedCoeffNorm_inv_natCast_smul [Module ℚ (ExteriorAlgebra R M)] (n : ℕ)
    (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w ((n : ℚ)⁻¹ • x) = (n : ℝ)⁻¹ * weightedCoeffNorm b w x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hx : n • ((n : ℚ)⁻¹ • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn),
        one_smul]
    conv_rhs => rw [← hx, weightedCoeffNorm_nsmul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn), one_mul]

/-- **Exponential bound**: for every nilpotent `x`, `‖exp x - 1‖ ≤ exp ‖x‖ - 1`. -/
theorem weightedCoeffNorm_exp_sub_one_le [Module ℚ (ExteriorAlgebra R M)] (hw : 0 ≤ w)
    {x : ExteriorAlgebra R M} (hx : IsNilpotent x) :
    weightedCoeffNorm b w (IsNilpotent.exp x - 1) ≤ Real.exp (weightedCoeffNorm b w x) - 1 := by
  obtain ⟨n, hn⟩ := hx
  have hn' : x ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  rw [IsNilpotent.exp_eq_sum hn', sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, add_sub_cancel_right]
  set a := weightedCoeffNorm b w x
  calc _ ≤ ∑ i ∈ range n, weightedCoeffNorm b w (((i + 1).factorial : ℚ)⁻¹ • x ^ (i + 1)) :=
        weightedCoeffNorm_sum_le hw _ _
    _ ≤ ∑ i ∈ range n, a ^ (i + 1) / (i + 1).factorial := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [weightedCoeffNorm_inv_natCast_smul, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (weightedCoeffNorm_pow_le' hw x i.succ_pos)
          (Nat.cast_nonneg _)
    _ = ∑ i ∈ range (n + 1), a ^ i / i.factorial - 1 := by
        rw [sum_range_succ']
        simp
    _ ≤ Real.exp a - 1 :=
        sub_le_sub_right (Real.sum_le_exp_of_nonneg (weightedCoeffNorm_nonneg hw x) _) 1

end Exp

/-! ### Linear substitutions of the generators -/

section Substitution

variable {N J : Type*} [AddCommGroup N] [Module R N] [Fintype J] [LinearOrder J]
  {b' : Basis J R N} {w' : J → ℝ}

omit [Fintype I] in
theorem weightedCoeffNorm_smul_map_basis_le (hw' : 0 ≤ w') {f : M →ₗ[R] N}
    (hf : ∀ i, weightedCoeffNorm b' w' (ι R (f (b i))) ≤ w i) (r : R) (s : Finset I) :
    weightedCoeffNorm b' w' (r • map f (b.ExteriorAlgebra s)) ≤ ‖r‖ * ∏ i ∈ s, w i := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [basis_empty, map_one, prod_empty, mul_one, ← Algebra.algebraMap_eq_smul_one,
      weightedCoeffNorm_algebraMap]
  | insert j s hj ih =>
    have hjs : j ∉ s := fun h ↦ lt_irrefl _ (hj j h)
    rw [← ι_mul_basis_of_forall_lt b hj, map_mul, map_apply_ι, ← mul_smul_comm,
      prod_insert hjs]
    calc _ ≤ weightedCoeffNorm b' w' (ι R (f (b j))) *
          weightedCoeffNorm b' w' (r • map f (b.ExteriorAlgebra s)) :=
          weightedCoeffNorm_mul_le hw' _ _
      _ ≤ w j * (‖r‖ * ∏ i ∈ s, w i) :=
          mul_le_mul (hf j) ih (weightedCoeffNorm_nonneg hw' _)
            ((weightedCoeffNorm_nonneg hw' _).trans (hf j))
      _ = _ := by ring

/-- **Substitution bound**: a linear substitution of the generators which does not increase the
norm of any generator does not increase the weighted coefficient norm. -/
theorem weightedCoeffNorm_map_le (hw' : 0 ≤ w') {f : M →ₗ[R] N}
    (hf : ∀ i, weightedCoeffNorm b' w' (ι R (f (b i))) ≤ w i) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b' w' (map f x) ≤ weightedCoeffNorm b w x := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x, map_sum]
  simp only [map_smul]
  exact (weightedCoeffNorm_sum_le hw' _ _).trans
    (sum_le_sum fun s _ ↦ weightedCoeffNorm_smul_map_basis_le hw' hf _ s)

/-- **Substitution bound, row-sum form**: if `∑ⱼ ‖(f (b i))ⱼ‖ w' j ≤ w i` for every `i`, then
`‖map f x‖' ≤ ‖x‖`. -/
theorem weightedCoeffNorm_map_le_of_sum_le (hw' : 0 ≤ w') {f : M →ₗ[R] N}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * w' j ≤ w i) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b' w' (map f x) ≤ weightedCoeffNorm b w x :=
  weightedCoeffNorm_map_le hw' (fun i ↦ (weightedCoeffNorm_ι _).trans_le (hf i)) x

end Substitution

end ExteriorAlgebra
