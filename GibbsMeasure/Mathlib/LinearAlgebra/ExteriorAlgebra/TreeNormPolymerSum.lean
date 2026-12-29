/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormInteraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormAdd
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The tree norms of a sum of substituted polymer activities

Let `E X`, `X ∈ 𝒳`, be elements of the Grassmann algebra of `M` (the activities of the polymers
`X`), each with its monomials in a set `supp X` of generators, and let `f` be a linear
substitution of the generators into `N`. Suppose that the weight `W` on the sets of generators
of `N` is dominated, for every polymer, by `e^{ϑ D_X} ∏_{j ∈ s} e^{ϑ e_X(j)}`, that the legs
`f (b i)`, `i ∈ supp X`, have the row sums `∑ⱼ ‖f(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ h_L`, and that the
activities satisfy `‖E X‖_{a h_L h_G} ≤ B e^{-κ d_X}` with `ϑ D_X ≤ d_X + r`.

* `treeRootNorm_neg_add_sum_map_sub_algebraMap_le_of_weight`: if moreover every fixed leg has
  `‖f(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ e^{-μ e_X(j)} h_L` and `∑_X e^{-μ e_X(j)} e^{-(κ - 1) d_X} ≤ K` for every
  `j`, then the rooted tree norm of `-Q + ∑_X map f (E X)` without its constant term is at most
  `q + C B` when `treeRootNorm Q ≤ q`, `a > 1` and `e^r K a⁻¹ / (1 - a⁻¹)² ≤ C`
  (`∑_p p a^{-p} = a⁻¹ / (1 - a⁻¹)²`).
* `treeSumNorm_sum_map_sub_algebraMap_le`: if `n ≤ aⁿ` for every `n`, the tree sum norm of
  `∑_X map f (E X)` without its constant term is at most `e^r B ∑_X e^{-(κ - 1) d_X}`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R N J : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J]

variable {M I : Type*} [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- **The rooted tree norm of a sum of substituted polymer activities.** With the weight
`W(s) ≤ e^{ϑ D_X} ∏_{j ∈ s} e^{ϑ e_X(j)}` for every polymer, `ϑ D_X ≤ d_X + r`, the activities
`‖E X‖_{a h_L h_G} ≤ B e^{-κ d_X}` with their monomials in `supp X`, the summed legs
`∑ⱼ ‖f(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ h_L` and the fixed legs `‖f(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ e^{-μ e_X(j)} h_L`
(`i ∈ supp X`), the rooted polymer sum `∑_X e^{-μ e_X(j)} e^{-(κ - 1) d_X} ≤ K`, `a > 1` and
`e^r K a⁻¹ / (1 - a⁻¹)² ≤ C`: `treeRootNorm b' h_G W (-Q + ∑_X map f (E X) - c) ≤ q + C B`, where
`c` is the constant term of `∑_X E X` and `treeRootNorm b' h_G W Q ≤ q`. The degree sum is
`∑_p p a^{-p} ≤ a⁻¹ / (1 - a⁻¹)²`. -/
theorem treeRootNorm_neg_add_sum_map_sub_algebraMap_le_of_weight {P : Type*} (b : Basis I R M)
    (b' : Basis J R N) (f : M →ₗ[R] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra R M)
    (Q : ExteriorAlgebra R N) (supp : P → Finset I) (W : Finset J → ℝ) (eX : P → J → ℕ)
    (DX dM : P → ℝ) {hL hG ϑ μ κ a r K B C q : ℝ} (hhL : 0 ≤ hL) (hhG : 0 ≤ hG) (hμ : 0 ≤ μ)
    (ha : 1 < a) (hK : 0 ≤ K) (hB : 0 ≤ B) (hW0 : 0 ≤ W)
    (hE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ a * hL * hG) (E X) ≤
      B * Real.exp (-(κ * dM X)))
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hfix : ∀ X ∈ 𝒳, ∀ i ∈ supp X, ∀ j,
      ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ Real.exp (-(μ * eX X j)) * hL)
    (hW : ∀ X ∈ 𝒳, ∀ s, W s ≤ Real.exp (ϑ * DX X) * ∏ j ∈ s, Real.exp (ϑ * eX X j))
    (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + r)
    (hpol : ∀ j, ∑ X ∈ 𝒳, Real.exp (-(μ * eX X j)) * Real.exp (-((κ - 1) * dM X)) ≤ K)
    (hQ : treeRootNorm b' hG W Q ≤ q) (hC : Real.exp r * K * (a⁻¹ / (1 - a⁻¹) ^ 2) ≤ C) :
    treeRootNorm b' hG W
        (-Q + ∑ X ∈ 𝒳, map f (E X) -
          algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) ≤ q + C * B := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hai : 0 ≤ a⁻¹ := (inv_pos.2 ha0).le
  have hconst : ∀ (r' : R) (s : Finset J), s.Nonempty →
      b'.ExteriorAlgebra.repr (algebraMap R (ExteriorAlgebra R N) r') s = 0 := by
    intro r' s hs
    rw [Algebra.algebraMap_eq_smul_one, ← basis_empty b', map_smul, Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right hs.ne_empty.symm, smul_zero]
  have hyz : ∀ s : Finset J, s.Nonempty → ‖b'.ExteriorAlgebra.repr
      (-Q + ∑ X ∈ 𝒳, map f (E X) -
        algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) s‖ ≤
      ‖b'.ExteriorAlgebra.repr (-Q) s‖ +
        ∑ X ∈ 𝒳, ‖b'.ExteriorAlgebra.repr ((fun X ↦ map f (E X)) X) s‖ := by
    intro s hs
    rw [map_sub, Finsupp.sub_apply, hconst _ s hs, sub_zero, map_add, Finsupp.add_apply, map_sum,
      Finsupp.finsetSum_apply]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hXb : ∀ X ∈ 𝒳, ∀ (p : ℕ) (j : J), hG ^ p *
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (map f (E X)) s‖ * W s ≤
      Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B *
        (Real.exp (-(μ * eX X j)) * Real.exp (-((κ - 1) * dM X))) := by
    intro X hX p j
    have hg0 : ∀ j, 0 < Real.exp (-(μ * eX X j)) := fun j ↦ Real.exp_pos _
    have hg1 : ∀ j, Real.exp (-(μ * eX X j)) ≤ 1 := fun j ↦
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ (Nat.cast_nonneg _)))
    obtain ⟨wX, hwX_in, hwX_out⟩ : ∃ wX : I → ℝ, (∀ i ∈ supp X, wX i = hL) ∧
        (∀ i ∉ supp X, wX i = ∑ k, ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) /
          Real.exp (-(μ * eX X k))) :=
      ⟨fun i ↦ if i ∈ supp X then hL else ∑ k, ‖b'.repr (f (b i)) k‖ *
          Real.exp (ϑ * eX X k) / Real.exp (-(μ * eX X k)),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    have hterm0 : ∀ i k, 0 ≤ ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) /
        Real.exp (-(μ * eX X k)) := fun i k ↦
      div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hg0 k).le
    have hw : 0 ≤ wX := fun i ↦ by
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        exact hhL
      · rw [hwX_out i hi]
        exact sum_nonneg fun k _ ↦ hterm0 i k
    have hω : (0 : J → ℝ) ≤ fun j ↦ Real.exp (ϑ * eX X j) := fun j ↦ (Real.exp_pos _).le
    have hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ wX i := fun i ↦ by
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        exact hleg X hX i hi
      · rw [hwX_out i hi]
        exact sum_le_sum fun k _ ↦ le_div_self (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          (hg0 k) (hg1 k)
    have hg : ∀ i j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤
        Real.exp (-(μ * eX X j)) * wX i := fun i j ↦ by
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        exact hfix X hX i hi j
      · rw [hwX_out i hi]
        have h1 : ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) / Real.exp (-(μ * eX X j)) ≤
            ∑ k, ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) / Real.exp (-(μ * eX X k)) :=
          single_le_sum (f := fun k ↦ ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) /
            Real.exp (-(μ * eX X k))) (fun k _ ↦ hterm0 i k) (mem_univ j)
        calc ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j)
            = ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) / Real.exp (-(μ * eX X j)) *
                Real.exp (-(μ * eX X j)) := (div_mul_cancel₀ _ (hg0 j).ne').symm
          _ ≤ (∑ k, ‖b'.repr (f (b i)) k‖ * Real.exp (ϑ * eX X k) /
                Real.exp (-(μ * eX X k))) * Real.exp (-(μ * eX X j)) :=
              mul_le_mul_of_nonneg_right h1 (hg0 j).le
          _ = _ := mul_comm _ _
    have hc : 0 ≤ Real.exp (ϑ * DX X) := (Real.exp_pos _).le
    have hroot := rootSumDeg_map_le b b' hc hω (hW X hX) hw hf hg (E X) p j
    have hpow : hG ^ p * hL ^ p = a⁻¹ ^ p * (a * hL * hG) ^ p := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul, mul_comm]
    have hterm : ∀ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        hG ^ p * (‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ i ∈ s, wX i) =
        a⁻¹ ^ p * (‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ _i ∈ s, (a * hL * hG)) := by
      intro s hs
      have hcard : s.card = p := (mem_filter.1 hs).2
      by_cases h0 : b.ExteriorAlgebra.repr (E X) s = 0
      · simp [h0]
      · rw [prod_congr rfl fun i hi ↦ hwX_in i (hsupp X hX s h0 hi), prod_const, prod_const,
          hcard]
        calc hG ^ p * (‖b.ExteriorAlgebra.repr (E X) s‖ * hL ^ p)
            = ‖b.ExteriorAlgebra.repr (E X) s‖ * (hG ^ p * hL ^ p) := by ring
          _ = a⁻¹ ^ p * (‖b.ExteriorAlgebra.repr (E X) s‖ * (a * hL * hG) ^ p) := by
            rw [hpow]
            ring
    have hsub : ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ _i ∈ s, (a * hL * hG) ≤
        weightedCoeffNorm b (fun _ ↦ a * hL * hG) (E X) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ ↦
        mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ ↦
          mul_nonneg (mul_nonneg ha0.le hhL) hhG)
    have hS : hG ^ p * ((p : ℝ) * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
        ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ i ∈ s, wX i) ≤
        ((p : ℝ) * a⁻¹ ^ p) * (B * Real.exp (-(κ * dM X))) := by
      rw [mul_left_comm, mul_sum, sum_congr rfl hterm, ← mul_sum]
      have h5 : (0 : ℝ) ≤ a⁻¹ ^ p := pow_nonneg hai p
      calc (p : ℝ) * (a⁻¹ ^ p * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
            ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ _i ∈ s, (a * hL * hG))
          ≤ (p : ℝ) * (a⁻¹ ^ p * (B * Real.exp (-(κ * dM X)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub.trans (hE X hX)) h5)
              (Nat.cast_nonneg _)
        _ = _ := by ring
    have hdecay : Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) ≤
        Real.exp r * Real.exp (-((κ - 1) * dM X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hk : (κ - 1) * dM X = κ * dM X - dM X := by ring
      exact Real.exp_le_exp.2 (by linarith [hdiam X hX])
    have hq : (0 : ℝ) ≤ (p : ℝ) * a⁻¹ ^ p * B * Real.exp (-(μ * eX X j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hai p)) hB)
        (Real.exp_pos _).le
    calc hG ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr (map f (E X)) s‖ * W s
        ≤ hG ^ p * (Real.exp (ϑ * DX X) * Real.exp (-(μ * eX X j)) *
            ((p : ℝ) * ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
              ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ i ∈ s, wX i)) :=
          mul_le_mul_of_nonneg_left hroot (pow_nonneg hhG p)
      _ = Real.exp (ϑ * DX X) * Real.exp (-(μ * eX X j)) * (hG ^ p * ((p : ℝ) *
            ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p),
              ‖b.ExteriorAlgebra.repr (E X) s‖ * ∏ i ∈ s, wX i)) := by
          ring
      _ ≤ Real.exp (ϑ * DX X) * Real.exp (-(μ * eX X j)) *
            (((p : ℝ) * a⁻¹ ^ p) * (B * Real.exp (-(κ * dM X)))) :=
          mul_le_mul_of_nonneg_left hS (mul_nonneg hc (hg0 j).le)
      _ = (Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X))) *
            ((p : ℝ) * a⁻¹ ^ p * B * Real.exp (-(μ * eX X j))) := by
          ring
      _ ≤ (Real.exp r * Real.exp (-((κ - 1) * dM X))) *
            ((p : ℝ) * a⁻¹ ^ p * B * Real.exp (-(μ * eX X j))) :=
          mul_le_mul_of_nonneg_right hdecay hq
      _ = _ := by ring
  have hBp : ∀ (p : ℕ) (j : J), hG ^ p * ∑ X ∈ 𝒳,
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr ((fun X ↦ map f (E X)) X) s‖ * W s ≤
      (fun p : ℕ ↦ Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B * K) p := by
    intro p j
    have hC0 : 0 ≤ Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hai p))) hB
    dsimp only
    rw [mul_sum]
    calc ∑ X ∈ 𝒳, hG ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr (map f (E X)) s‖ * W s
        ≤ ∑ X ∈ 𝒳, Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B *
            (Real.exp (-(μ * eX X j)) * Real.exp (-((κ - 1) * dM X))) :=
          sum_le_sum fun X hX ↦ hXb X hX p j
      _ = Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B *
            ∑ X ∈ 𝒳, Real.exp (-(μ * eX X j)) * Real.exp (-((κ - 1) * dM X)) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpol j) hC0
  have hB0 : 0 ≤ fun p : ℕ ↦ Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B * K :=
    fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hai p))) hB) hK
  have hmain := treeRootNorm_le_add_of_norm_repr_le b' hhG hW0 𝒳 _ (-Q)
    (fun X ↦ map f (E X)) hyz hB0 hBp
  have hnegQ : treeRootNorm b' hG W (-Q) = treeRootNorm b' hG W Q := by
    simp only [treeRootNorm, map_neg, Finsupp.neg_apply, norm_neg]
  have hgeo : ∑ p ∈ range (Fintype.card J + 1), (p : ℝ) * a⁻¹ ^ p ≤ a⁻¹ / (1 - a⁻¹) ^ 2 := by
    have hr1 : ‖a⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hai]
      exact inv_lt_one_of_one_lt₀ ha
    exact sum_le_hasSum _ (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hai _))
      (hasSum_coe_mul_geometric_of_norm_lt_one hr1)
  have hKB : 0 ≤ Real.exp r * K * B := mul_nonneg (mul_nonneg (Real.exp_pos _).le hK) hB
  calc _ ≤ treeRootNorm b' hG W (-Q) + ∑ p ∈ range (Fintype.card J + 1),
        Real.exp r * ((p : ℝ) * a⁻¹ ^ p) * B * K := hmain
    _ = treeRootNorm b' hG W Q + Real.exp r * K * B *
        ∑ p ∈ range (Fintype.card J + 1), (p : ℝ) * a⁻¹ ^ p := by
      rw [hnegQ, mul_sum]
      congr 1
      exact sum_congr rfl fun p _ ↦ by ring
    _ ≤ q + Real.exp r * K * B * (a⁻¹ / (1 - a⁻¹) ^ 2) :=
      add_le_add hQ (mul_le_mul_of_nonneg_left hgeo hKB)
    _ ≤ q + C * B := by
      have h := mul_le_mul_of_nonneg_right hC hB
      linarith

/-- **The tree sum norm of a sum of substituted polymer activities.** With the weight
`W(s) ≤ e^{ϑ D_X} ∏_{j ∈ s} e^{ϑ e_X(j)}` for every polymer, `ϑ D_X ≤ d_X + r`, the activities
`‖E X‖_{a h_L h_G} ≤ B e^{-κ d_X}` with their monomials in `supp X`, the summed legs
`∑ⱼ ‖f(bᵢ)ⱼ‖ e^{ϑ e_X(j)} ≤ h_L` (`i ∈ supp X`) and `n ≤ aⁿ` for every `n`:
`treeSumNorm b' h_G W (∑_X map f (E X) - c) ≤ e^r B ∑_X e^{-(κ - 1) d_X}`, where `c` is the
constant term of `∑_X E X` (the tree sum norm does not see constants). -/
theorem treeSumNorm_sum_map_sub_algebraMap_le {P : Type*} (b : Basis I R M) (b' : Basis J R N)
    (f : M →ₗ[R] N) (𝒳 : Finset P) (E : P → ExteriorAlgebra R M) (supp : P → Finset I)
    (W : Finset J → ℝ) (eX : P → J → ℕ) (DX dM : P → ℝ) {hL hG ϑ κ a r B : ℝ} (hhG : 0 ≤ hG)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ a ^ n) (hB : 0 ≤ B) (hW0 : 0 ≤ W)
    (hE : ∀ X ∈ 𝒳, weightedCoeffNorm b (fun _ ↦ a * hL * hG) (E X) ≤
      B * Real.exp (-(κ * dM X)))
    (hsupp : ∀ X ∈ 𝒳, ∀ s, b.ExteriorAlgebra.repr (E X) s ≠ 0 → s ⊆ supp X)
    (hleg : ∀ X ∈ 𝒳, ∀ i ∈ supp X,
      ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) ≤ hL)
    (hW : ∀ X ∈ 𝒳, ∀ s, W s ≤ Real.exp (ϑ * DX X) * ∏ j ∈ s, Real.exp (ϑ * eX X j))
    (hdiam : ∀ X ∈ 𝒳, ϑ * DX X ≤ dM X + r) :
    treeSumNorm b' hG W (∑ X ∈ 𝒳, map f (E X) -
        algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) ≤
      Real.exp r * B * ∑ X ∈ 𝒳, Real.exp (-((κ - 1) * dM X)) := by
  have ha1 : (1 : ℝ) ≤ a := by simpa using ha 1
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have hconst : treeSumNorm b' hG W (∑ X ∈ 𝒳, map f (E X) -
      algebraMap R (ExteriorAlgebra R N) (∑ X ∈ 𝒳, algebraMapInv (E X))) =
      treeSumNorm b' hG W (∑ X ∈ 𝒳, map f (E X)) := by
    rw [treeSumNorm, treeSumNorm, setWeightedCoeffNorm, setWeightedCoeffNorm]
    refine sum_congr rfl fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [map_sub, Finsupp.sub_apply, Algebra.algebraMap_eq_smul_one, ← basis_empty b',
        map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right hs.ne_empty.symm, smul_zero, sub_zero]
  have hsum : treeSumNorm b' hG W (∑ X ∈ 𝒳, map f (E X)) ≤
      ∑ X ∈ 𝒳, treeSumNorm b' hG W (map f (E X)) :=
    le_sum_of_subadditive _ (by simp [treeSumNorm, setWeightedCoeffNorm])
      (treeSumNorm_add_le b' hhG hW0) 𝒳 _
  have hX : ∀ X ∈ 𝒳, treeSumNorm b' hG W (map f (E X)) ≤
      Real.exp r * B * Real.exp (-((κ - 1) * dM X)) := by
    intro X hX
    have hω : (0 : J → ℝ) ≤ fun j ↦ Real.exp (ϑ * eX X j) := fun j ↦ (Real.exp_pos _).le
    obtain ⟨wX, hwX_in, hwX_out⟩ : ∃ wX : I → ℝ, (∀ i ∈ supp X, wX i = a * hL * hG) ∧
        (∀ i ∉ supp X, wX i = ∑ j, ‖b'.repr (f (b i)) j‖ * (a * hG * Real.exp (ϑ * eX X j))) :=
      ⟨fun i ↦ if i ∈ supp X then a * hL * hG else
          ∑ j, ‖b'.repr (f (b i)) j‖ * (a * hG * Real.exp (ϑ * eX X j)),
        fun i hi ↦ ite_eq_left hi, fun i hi ↦ ite_eq_right hi⟩
    have hf : ∀ i, ∑ j, ‖b'.repr (f (b i)) j‖ * (a * hG * Real.exp (ϑ * eX X j)) ≤ wX i := by
      intro i
      by_cases hi : i ∈ supp X
      · rw [hwX_in i hi]
        have h := mul_le_mul_of_nonneg_left (hleg X hX i hi) (mul_nonneg ha0 hhG)
        calc ∑ j, ‖b'.repr (f (b i)) j‖ * (a * hG * Real.exp (ϑ * eX X j))
            = a * hG * ∑ j, ‖b'.repr (f (b i)) j‖ * Real.exp (ϑ * eX X j) := by
              rw [mul_sum]
              exact sum_congr rfl fun j _ ↦ by ring
          _ ≤ a * hG * hL := h
          _ = a * hL * hG := by ring
      · rw [hwX_out i hi]
    have hnorm : weightedCoeffNorm b wX (E X) =
        weightedCoeffNorm b (fun _ ↦ a * hL * hG) (E X) := by
      rw [weightedCoeffNorm, weightedCoeffNorm]
      refine sum_congr rfl fun s _ ↦ ?_
      by_cases h0 : b.ExteriorAlgebra.repr (E X) s = 0
      · rw [h0, norm_zero, zero_mul, zero_mul]
      · rw [prod_congr rfl fun i hi ↦ hwX_in i (hsupp X hX s h0 hi)]
    have hdecay : Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X)) ≤
        Real.exp r * Real.exp (-((κ - 1) * dM X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hk : (κ - 1) * dM X = κ * dM X - dM X := by ring
      exact Real.exp_le_exp.2 (by linarith [hdiam X hX])
    have hc : 0 ≤ Real.exp (ϑ * DX X) := (Real.exp_pos _).le
    calc treeSumNorm b' hG W (map f (E X))
        ≤ Real.exp (ϑ * DX X) * weightedCoeffNorm b wX (E X) :=
          treeSumNorm_map_le b b' hhG hc hω (hW X hX) ha hf (E X)
      _ ≤ Real.exp (ϑ * DX X) * (B * Real.exp (-(κ * dM X))) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left (hE X hX) hc
      _ = B * (Real.exp (ϑ * DX X) * Real.exp (-(κ * dM X))) := by ring
      _ ≤ B * (Real.exp r * Real.exp (-((κ - 1) * dM X))) :=
          mul_le_mul_of_nonneg_left hdecay hB
      _ = _ := by ring
  rw [hconst, mul_sum]
  exact hsum.trans (sum_le_sum hX)

end ExteriorAlgebra
