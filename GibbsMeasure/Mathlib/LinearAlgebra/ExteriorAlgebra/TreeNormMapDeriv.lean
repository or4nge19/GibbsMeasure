/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDeriv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The rooted sums of the derivative of a substitution

For linear maps `f g : M →ₗ[R] N`, `mapDeriv f g` (`MapDeriv`) differentiates one generator of a
monomial at a time. This file bounds the sums of its coefficients with one fixed argument, the
rooted sums of `TreeNorm`, by the legs `f (b i)` and the differentiated legs `g (b i)`.

* `contractLeft_mapDeriv`: `d⌋(mapDeriv f g x) = map f ((d ∘ g)⌋x) + mapDeriv f g ((d ∘ f)⌋x)`;
  the contracted generator is the differentiated one or one of the others.
* `mapDeriv_basis_mem_exteriorPower`, `repr_mapDeriv_coeffRestrict_card`: `mapDeriv f g` preserves
  the degree.
* `setWeightedCoeffNorm_contractLeft_coord`, `sum_mul_setWeightedCoeffNorm_contractLeft_coord`: for
  a weight `V` on the sets of generators, `∑ₜ ‖(∂ⱼ x)ₜ‖ V(t) = ∑_{s ∋ j} ‖xₛ‖ V(s \ {j})` and
  `∑ᵢ δᵢ ∑ₜ ‖(∂ᵢ x)ₜ‖ V(t) = ∑ₛ ‖xₛ‖ ∑_{i ∈ s} δᵢ V(s \ {i})`, `∂ⱼ = contractLeft (b.coord j)`.
* `rootSum_mapDeriv_le`, `rootSumDeg_mapDeriv_le`: with the summed legs `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ`,
  `∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ` and the fixed legs `‖f(bᵢ)ⱼ‖ ωⱼ ≤ F j · wᵢ`, `‖g(bᵢ)ⱼ‖ ωⱼ ≤ G j · δᵢ`, the
  sum of the coefficients of `mapDeriv f g x` with the fixed argument `j` is at most
  `∑ₛ (G j + F j (#s - 1)) ‖xₛ‖ Δ(s)`, `Δ(s) = ∑_{i ∈ s} δᵢ ∏_{k ∈ s \ {i}} w k`: the fixed
  argument lies on the differentiated leg (`G j`) or on one of the `#s - 1` others (`F j`); and
  at one degree `p` with a weight `W(s') ≤ c ∏_{k ∈ s'} ω k`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

section Algebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **The contraction of the derivative of a substitution**: for `d : Module.Dual R N`,
`d⌋(mapDeriv f g x) = map f ((d ∘ g)⌋x) + mapDeriv f g ((d ∘ f)⌋x)`; the contracted generator is
either the differentiated one or one of the others. -/
theorem contractLeft_mapDeriv (f g : M →ₗ[R] N) (d : Module.Dual R N) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (mapDeriv f g x) =
      map f (CliffordAlgebra.contractLeft (d ∘ₗ g) x) +
        mapDeriv f g (CliffordAlgebra.contractLeft (d ∘ₗ f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [mapDeriv_algebraMap, map_zero, CliffordAlgebra.contractLeft_algebraMap, add_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul y m hy =>
    have hD : ∀ z : ExteriorAlgebra R M, mapDeriv f g (ι R m * z) =
        ι R (f m) * mapDeriv f g z + ι R (g m) * map f z := fun z ↦ by
      rw [mapDeriv_mul, mapDeriv_ι, map_apply_ι]
    change CliffordAlgebra.contractLeft d (mapDeriv f g (ι R m * y)) =
      map f (CliffordAlgebra.contractLeft (d ∘ₗ g) (ι R m * y)) +
        mapDeriv f g (CliffordAlgebra.contractLeft (d ∘ₗ f) (ι R m * y))
    simp only [hD, map_add, map_sub, map_smul, map_mul, map_apply_ι,
      CliffordAlgebra.contractLeft_ι_mul, hy, contractLeft_map, LinearMap.comp_apply, mul_add]
    abel

end Algebra

section Basis

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Finite I] [LinearOrder I] [LinearOrder J]

/-- **The derivative of a substitution preserves the degree**: `mapDeriv f g` sends the basis
monomial `b_s` into the exterior power of degree `#s` (`mapDeriv_eq_sum`, `contractLeft_basis`). -/
theorem mapDeriv_basis_mem_exteriorPower (b : Basis I R M) (f g : M →ₗ[R] N) (s : Finset I) :
    mapDeriv f g (b.ExteriorAlgebra s) ∈ ⋀[R]^s.card N := by
  have := Fintype.ofFinite I
  rw [mapDeriv_eq_sum b]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [contractLeft_basis b i s]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, map_smul, mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    have h1 : ι R (g (b i)) ∈ ⋀[R]^1 N := by
      change ι R (g (b i)) ∈ LinearMap.range (ι R : N →ₗ[R] ExteriorAlgebra R N) ^ 1
      rw [pow_one]
      exact LinearMap.mem_range_self _ _
    have h2 : ι R (g (b i)) * map f (b.ExteriorAlgebra (s.erase i)) ∈
        ⋀[R]^(1 + (s.erase i).card) N :=
      SetLike.mul_mem_graded (A := fun n : ℕ ↦ ⋀[R]^n N) h1
        (map_basis_mem_exteriorPower b f (s.erase i))
    rwa [add_comm, card_erase_add_one hi] at h2
  · rw [ite_eq_right hi, map_zero, mul_zero]
    exact zero_mem _

/-- **The derivative of a substitution preserves the degree, in coordinates**: the coefficient of
`mapDeriv f g (x|_{|t| = p})` at `s` is that of `mapDeriv f g x` when `#s = p` and `0` otherwise
(`mapDeriv_basis_mem_exteriorPower`, `basis_repr_eq_zero_of_mem_exteriorPower`). -/
theorem repr_mapDeriv_coeffRestrict_card (b : Basis I R M) (b' : Basis J R N) (f g : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) (p : ℕ) (s : Finset J) :
    b'.ExteriorAlgebra.repr (mapDeriv f g (coeffRestrict b (fun t ↦ t.card = p) x)) s =
      if s.card = p then b'.ExteriorAlgebra.repr (mapDeriv f g x) s else 0 := by
  have := Fintype.ofFinite I
  have hm : ∀ t : Finset I, t.card ≠ s.card →
      b'.ExteriorAlgebra.repr (mapDeriv f g (b.ExteriorAlgebra t)) s = 0 := fun t ht ↦
    basis_repr_eq_zero_of_mem_exteriorPower b' (mapDeriv_basis_mem_exteriorPower b f g t)
      (Ne.symm ht)
  have hx : ∀ y : ExteriorAlgebra R M, b'.ExteriorAlgebra.repr (mapDeriv f g y) s =
      ∑ t, b.ExteriorAlgebra.repr y t *
        b'.ExteriorAlgebra.repr (mapDeriv f g (b.ExteriorAlgebra t)) s := by
    intro y
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr y]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hx (coeffRestrict b (fun t ↦ t.card = p) x), hx x]
  by_cases hsp : s.card = p
  · rw [ite_eq_left hsp]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [repr_coeffRestrict]
    by_cases htp : t.card = p
    · rw [ite_eq_left htp]
    · rw [ite_eq_right htp, hm t (by omega), zero_mul, mul_zero]
  · rw [ite_eq_right hsp]
    refine sum_eq_zero fun t _ ↦ ?_
    rw [repr_coeffRestrict]
    by_cases htp : t.card = p
    · rw [ite_eq_left htp, hm t (by omega), mul_zero]
    · rw [ite_eq_right htp, zero_mul]

end Basis

section Norm

variable {R M N I J : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- **The set-weighted norm of the left derivative is a rooted sum**: for the left Grassmann
derivative `∂ⱼ = contractLeft (b.coord j)` and any weight `V` on the sets of generators,
`∑ₜ ‖(∂ⱼ x)ₜ‖ V(t) = ∑_{s ∋ j} ‖xₛ‖ V(s \ {j})` (`repr_contractLeft_coord`; the signs have norm
one). -/
theorem setWeightedCoeffNorm_contractLeft_coord (b : Basis I R M) (V : Finset I → ℝ) (j : I)
    (x : ExteriorAlgebra R M) :
    setWeightedCoeffNorm b V (CliffordAlgebra.contractLeft (b.coord j) x) =
      ∑ s ∈ univ.filter (fun s : Finset I ↦ j ∈ s),
        ‖b.ExteriorAlgebra.repr x s‖ * V (s.erase j) := by
  have hterm : ∀ t : Finset I,
      ‖b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord j) x) t‖ * V t =
        if j ∉ t then ‖b.ExteriorAlgebra.repr x (insert j t)‖ * V t else 0 := by
    intro t
    rw [repr_contractLeft_coord]
    by_cases hjt : j ∈ t
    · rw [ite_eq_left hjt, ite_eq_right (not_not.2 hjt), norm_zero, zero_mul]
    · rw [ite_eq_right hjt, ite_eq_left hjt]
      rcases neg_one_pow_eq_or R #{i ∈ insert j t | i < j} with h | h <;> rw [h] <;> simp
  rw [setWeightedCoeffNorm, sum_congr rfl fun t _ ↦ hterm t, ← sum_filter]
  refine sum_nbij' (fun t ↦ insert j t) (fun s ↦ s.erase j) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro s _
    simp
  · intro t ht
    exact erase_insert (mem_filter.1 ht).2
  · intro s hs
    exact insert_erase (mem_filter.1 hs).2
  · intro t ht
    rw [erase_insert (mem_filter.1 ht).2]

/-- **The weighted sum of the left derivatives**: for weights `δ` on the generators and `V` on the
sets of generators, `∑ᵢ δᵢ ∑ₜ ‖(∂ᵢ x)ₜ‖ V(t) = ∑ₛ ‖xₛ‖ ∑_{i ∈ s} δᵢ V(s \ {i})`
(`setWeightedCoeffNorm_contractLeft_coord`). -/
theorem sum_mul_setWeightedCoeffNorm_contractLeft_coord (b : Basis I R M) (V : Finset I → ℝ)
    (δ : I → ℝ) (x : ExteriorAlgebra R M) :
    ∑ i, δ i * setWeightedCoeffNorm b V (CliffordAlgebra.contractLeft (b.coord i) x) =
      ∑ s, ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * V (s.erase i) := by
  have h : ∀ i, δ i * setWeightedCoeffNorm b V (CliffordAlgebra.contractLeft (b.coord i) x) =
      ∑ s, if i ∈ s then ‖b.ExteriorAlgebra.repr x s‖ * (δ i * V (s.erase i)) else 0 := by
    intro i
    rw [setWeightedCoeffNorm_contractLeft_coord, mul_sum, sum_filter]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · ring
    · rfl
  rw [sum_congr rfl fun i _ ↦ h i, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

/-- **The sum of the derivative of a substitution with one fixed argument** (a rooted sum of
`TreeNorm`). With the summed legs `∑ⱼ ‖f(bᵢ)ⱼ‖ ωⱼ ≤ wᵢ`, the summed differentiated legs
`∑ⱼ ‖g(bᵢ)ⱼ‖ ωⱼ ≤ δᵢ`, the fixed legs `‖f(bᵢ)ⱼ‖ ωⱼ ≤ F j · wᵢ` and the fixed differentiated legs
`‖g(bᵢ)ⱼ‖ ωⱼ ≤ G j · δᵢ`,
`∑_{s' ∋ j} ‖(mapDeriv f g x)_{s'}‖ ∏_{k ∈ s'} ω k ≤ ∑ₛ (G j + F j (#s - 1)) ‖xₛ‖ Δ(s)` with
`Δ(s) = ∑_{i ∈ s} δᵢ ∏_{k ∈ s \ {i}} w k`. The fixed argument lies on the differentiated leg
(`G j`) or on one of the `#s - 1` other legs (`F j`) (`contractLeft_mapDeriv`). -/
theorem rootSum_mapDeriv_le (b : Basis I R M) (b' : Basis J R N) {f g : M →ₗ[R] N} {ω : J → ℝ}
    (hω : 0 ≤ ω) {w δ : I → ℝ} (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * ω j ≤ δ i) {F G : J → ℝ}
    (hF : ∀ i j, ‖b'.repr (f (b i)) j‖ * ω j ≤ F j * w i)
    (hG : ∀ i j, ‖b'.repr (g (b i)) j‖ * ω j ≤ G j * δ i) (x : ExteriorAlgebra R M) (j : J) :
    ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * ∏ k ∈ s, ω k ≤
      ∑ s, (G j + F j * ((s.card - 1 : ℕ) : ℝ)) *
        (‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k) := by
  have hw : 0 ≤ w := fun i ↦
    (sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hω j)).trans (hf i)
  have hδ : 0 ≤ δ := fun i ↦
    (sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hω j)).trans (hg i)
  have hcon : ∀ (φ : M →ₗ[R] N) (z : ExteriorAlgebra R M),
      CliffordAlgebra.contractLeft (b'.coord j ∘ₗ φ) z =
        ∑ i, b'.repr (φ (b i)) j • CliffordAlgebra.contractLeft (b.coord i) z := by
    intro φ z
    have hdual : b'.coord j ∘ₗ φ = ∑ i, b'.repr (φ (b i)) j • b.coord i := by
      refine b.ext fun k ↦ ?_
      simp [Finsupp.single_apply]
    rw [hdual]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have hL2 : ∀ (u : I → ℝ) (z : ExteriorAlgebra R M),
      ∑ i, u i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) z) =
        ∑ s, ‖b.ExteriorAlgebra.repr z s‖ * ∑ i ∈ s, u i * ∏ k ∈ s.erase i, w k := fun u z ↦
    sum_mul_setWeightedCoeffNorm_contractLeft_coord b (fun t ↦ ∏ k ∈ t, w k) u z
  have hcnt : ∀ y : ExteriorAlgebra R M,
      ∑ i, w i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) y) =
        setWeightedCoeffNorm b (fun t ↦ (t.card : ℝ) * ∏ k ∈ t, w k) y := by
    intro y
    rw [hL2 w y, setWeightedCoeffNorm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_congr rfl fun i hi ↦ mul_prod_erase t w hi, sum_const, nsmul_eq_mul]
  have e3 : ∑ k, δ k * setWeightedCoeffNorm b (fun t ↦ (t.card : ℝ) * ∏ i ∈ t, w i)
      (CliffordAlgebra.contractLeft (b.coord k) x) =
      ∑ s, ‖b.ExteriorAlgebra.repr x s‖ *
        ∑ k ∈ s, δ k * (((s.erase k).card : ℝ) * ∏ i ∈ s.erase k, w i) :=
    sum_mul_setWeightedCoeffNorm_contractLeft_coord b (fun t ↦ (t.card : ℝ) * ∏ i ∈ t, w i) δ x
  have hA : weightedCoeffNorm b' ω (map f (CliffordAlgebra.contractLeft (b'.coord j ∘ₗ g) x)) ≤
      ∑ i, ‖b'.repr (g (b i)) j‖ *
        weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) := by
    rw [hcon g x]
    refine (weightedCoeffNorm_map_le_of_sum_le hω hf _).trans
      ((weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun i _ ↦ ?_))
    exact weightedCoeffNorm_smul_le hw _ _
  have hB : weightedCoeffNorm b' ω
      (mapDeriv f g (CliffordAlgebra.contractLeft (b'.coord j ∘ₗ f) x)) ≤
      ∑ k, δ k * ∑ i, ‖b'.repr (f (b i)) j‖ * weightedCoeffNorm b w
        (CliffordAlgebra.contractLeft (b.coord i)
          (CliffordAlgebra.contractLeft (b.coord k) x)) := by
    refine (weightedCoeffNorm_mapDeriv_le b b' hω hf hg _).trans (sum_le_sum fun k _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hδ k)
    rw [hcon f x, map_sum]
    refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [map_smul, CliffordAlgebra.contractLeft_comm]
    refine (weightedCoeffNorm_smul_le hw _ _).trans (le_of_eq ?_)
    rw [weightedCoeffNorm_neg]
  have h2 : ω j * ∑ i, ‖b'.repr (g (b i)) j‖ *
      weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) ≤
      G j * ∑ s, ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k := by
    rw [← hL2 δ x]
    simp only [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h0 := weightedCoeffNorm_nonneg (b := b) hw
      (CliffordAlgebra.contractLeft (b.coord i) x)
    have h1 := mul_le_mul_of_nonneg_right (hG i j) h0
    calc ω j * (‖b'.repr (g (b i)) j‖ *
          weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x))
        = ‖b'.repr (g (b i)) j‖ * ω j *
          weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) := by ring
      _ ≤ G j * δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) := h1
      _ = G j * (δ i * weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x)) := by
        ring
  have h3 : ω j * ∑ k, δ k * ∑ i, ‖b'.repr (f (b i)) j‖ * weightedCoeffNorm b w
      (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x)) ≤
      F j * ∑ s, ‖b.ExteriorAlgebra.repr x s‖ *
        ∑ k ∈ s, δ k * (((s.erase k).card : ℝ) * ∏ i ∈ s.erase k, w i) := by
    rw [← e3]
    simp only [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← hcnt]
    simp only [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h0 := weightedCoeffNorm_nonneg (b := b) hw
      (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x))
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF i j) h0) (hδ k)
    calc ω j * (δ k * (‖b'.repr (f (b i)) j‖ * weightedCoeffNorm b w
          (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x))))
        = δ k * (‖b'.repr (f (b i)) j‖ * ω j * weightedCoeffNorm b w
          (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x)))
          := by ring
      _ ≤ δ k * (F j * w i * weightedCoeffNorm b w
          (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x)))
          := h1
      _ = F j * (δ k * (w i * weightedCoeffNorm b w
          (CliffordAlgebra.contractLeft (b.coord i) (CliffordAlgebra.contractLeft (b.coord k) x))))
          := by ring
  have h4 : ∀ s : Finset I, ‖b.ExteriorAlgebra.repr x s‖ *
      ∑ k ∈ s, δ k * (((s.erase k).card : ℝ) * ∏ i ∈ s.erase k, w i) =
      ((s.card - 1 : ℕ) : ℝ) * (‖b.ExteriorAlgebra.repr x s‖ *
        ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k) := by
    intro s
    have hk : ∀ k ∈ s, δ k * (((s.erase k).card : ℝ) * ∏ i ∈ s.erase k, w i) =
        ((s.card - 1 : ℕ) : ℝ) * (δ k * ∏ i ∈ s.erase k, w i) := fun k hk ↦ by
      rw [card_erase_of_mem hk]
      ring
    rw [sum_congr rfl hk, ← mul_sum]
    ring
  have hroot : ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
      ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * ∏ k ∈ s, ω k =
      ω j * weightedCoeffNorm b' ω
        (CliffordAlgebra.contractLeft (b'.coord j) (mapDeriv f g x)) := by
    rw [weightedCoeffNorm_contractLeft_coord, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [← mul_prod_erase s ω (mem_filter.1 hs).2]
    ring
  have hsplit : weightedCoeffNorm b' ω
      (CliffordAlgebra.contractLeft (b'.coord j) (mapDeriv f g x)) ≤
      ∑ i, ‖b'.repr (g (b i)) j‖ *
        weightedCoeffNorm b w (CliffordAlgebra.contractLeft (b.coord i) x) +
      ∑ k, δ k * ∑ i, ‖b'.repr (f (b i)) j‖ * weightedCoeffNorm b w
        (CliffordAlgebra.contractLeft (b.coord i)
          (CliffordAlgebra.contractLeft (b.coord k) x)) := by
    rw [contractLeft_mapDeriv]
    exact (weightedCoeffNorm_add_le hω _ _).trans (add_le_add hA hB)
  rw [hroot]
  refine (mul_le_mul_of_nonneg_left hsplit (hω j)).trans ?_
  rw [mul_add]
  refine (add_le_add h2 h3).trans (le_of_eq ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [h4 s]
  ring

/-- **The sum of the derivative of a substitution with one fixed argument at one degree** (the
supremum of `treeRootNorm` is taken at each degree): if `W(s') ≤ c ∏_{k ∈ s'} ω k` and the legs are
as in `rootSum_mapDeriv_le`, then at degree `p`
`∑_{#s' = p, j ∈ s'} ‖(mapDeriv f g x)_{s'}‖ W(s') ≤ c (G j + F j (p - 1)) ∑_{#s = p} ‖xₛ‖ Δ(s)`
(`repr_mapDeriv_coeffRestrict_card`). -/
theorem rootSumDeg_mapDeriv_le (b : Basis I R M) (b' : Basis J R N) {f g : M →ₗ[R] N} {c : ℝ}
    (hc : 0 ≤ c) {W : Finset J → ℝ} {ω : J → ℝ} (hω : 0 ≤ ω)
    (hW : ∀ s, W s ≤ c * ∏ j ∈ s, ω j) {w δ : I → ℝ}
    (hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * ω j ≤ w i)
    (hg : ∀ i, ∑ j, ‖b'.repr (g (b i)) j‖ * ω j ≤ δ i) {F G : J → ℝ}
    (hF : ∀ i j, ‖b'.repr (f (b i)) j‖ * ω j ≤ F j * w i)
    (hG : ∀ i j, ‖b'.repr (g (b i)) j‖ * ω j ≤ G j * δ i) (x : ExteriorAlgebra R M) (p : ℕ)
    (j : J) :
    ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * W s ≤
      c * ((G j + F j * ((p - 1 : ℕ) : ℝ)) *
        ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
          ‖b.ExteriorAlgebra.repr x s‖ * ∑ i ∈ s, δ i * ∏ k ∈ s.erase i, w k) := by
  have h1 : ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
      ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * W s ≤
      c * ∑ s ∈ univ.filter (fun s : Finset J ↦ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (mapDeriv f g (coeffRestrict b (fun t ↦ t.card = p) x)) s‖ *
          ∏ k ∈ s, ω k := by
    rw [mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun s _ ↦ ?_
    rw [repr_mapDeriv_coeffRestrict_card]
    by_cases hj : j ∈ s
    · by_cases hp : s.card = p
      · rw [ite_eq_left (And.intro hp hj), ite_eq_left hj, ite_eq_left hp]
        calc ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * W s
            ≤ ‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * (c * ∏ k ∈ s, ω k) :=
              mul_le_mul_of_nonneg_left (hW s) (norm_nonneg _)
          _ = c * (‖b'.ExteriorAlgebra.repr (mapDeriv f g x) s‖ * ∏ k ∈ s, ω k) := by ring
      · simp [hj, hp]
    · simp [hj]
  refine h1.trans ((mul_le_mul_of_nonneg_left
    (rootSum_mapDeriv_le b b' hω hf hg hF hG (coeffRestrict b (fun t ↦ t.card = p) x) j)
      hc).trans (le_of_eq ?_))
  congr 1
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [repr_coeffRestrict]
  split_ifs with hs
  · rw [hs]
  · simp

end Norm

end ExteriorAlgebra
