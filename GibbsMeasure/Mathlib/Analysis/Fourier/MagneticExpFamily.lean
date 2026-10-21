/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticHeatTrace

/-!
# Exponential families of reduced kernels

A family `h(s) = ∑_k e^{iα_k s} δ_{v_k} M_k` of finitely supported reduced kernels
(`IsExpFamily`) has the kernel jet `∑ δ_{v_k} M_k + s ∑ δ_{v_k} (iα_k) M_k +
s² ∑ δ_{v_k} (iα_k)²/2 M_k` with an `ℓ¹` remainder `≤ 4 ∑ |α_k|³ ‖M_k‖ |s|³`, supports in a
fixed ball, and symbols whose `s`-derivatives at `0` are the symbols of the jet. Exponential
families are closed under sums, products with exponential polynomials (`IsExpPoly`) and the
adjoint `k ↦ k*`, `k*(v) = k(-v)ᴴ`.

* `IsExpFamily.exists_heatTrace`: **the heat trace per cell of the operator of an exponential
  family, for the phase `s θ`, to second order in `s`, and its proper-time transform**: the
  coefficient of `s²` is `heatCoeff Θ J σ 2` for a kernel jet `J` whose symbols are the value and
  the derivatives at `s = 0` of the symbols of the family, and
  `logDetCoeff Θ (symb J.k₁) (symb J.k₂) m = -∫_0^∞ σ⁻¹ e^{-mσ} Re heatCoeff Θ J σ 2 dσ` when
  the symbol at `s = 0` is that of the lattice Laplacian.
-/

@[expose] public section

open Complex Finset MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace MagneticKernel

/-! ### Exponential polynomials -/

/-- **An exponential polynomial** `s ↦ ∑_k β_k e^{iα_k s}`. -/
def IsExpPoly (g : ℝ → ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (α : K → ℝ) (β : K → ℂ),
    ∀ s, g s = ∑ k, β k * exp (I * ((α k * s : ℝ) : ℂ))

namespace IsExpPoly

theorem exp_mul (a : ℝ) : IsExpPoly fun s ↦ exp (I * ((a * s : ℝ) : ℂ)) :=
  ⟨Unit, inferInstance, fun _ ↦ a, fun _ ↦ 1, fun s ↦ by simp⟩

theorem const (z : ℂ) : IsExpPoly fun _ ↦ z :=
  ⟨Unit, inferInstance, fun _ ↦ 0, fun _ ↦ z, fun s ↦ by simp⟩

theorem add {g₁ g₂ : ℝ → ℂ} (h₁ : IsExpPoly g₁) (h₂ : IsExpPoly g₂) :
    IsExpPoly fun s ↦ g₁ s + g₂ s := by
  obtain ⟨K₁, _, α₁, β₁, e₁⟩ := h₁
  obtain ⟨K₂, _, α₂, β₂, e₂⟩ := h₂
  refine ⟨K₁ ⊕ K₂, inferInstance, Sum.elim α₁ α₂, Sum.elim β₁ β₂, fun s ↦ ?_⟩
  dsimp only
  rw [Fintype.sum_sum_type, e₁, e₂]
  simp

theorem mul {g₁ g₂ : ℝ → ℂ} (h₁ : IsExpPoly g₁) (h₂ : IsExpPoly g₂) :
    IsExpPoly fun s ↦ g₁ s * g₂ s := by
  obtain ⟨K₁, _, α₁, β₁, e₁⟩ := h₁
  obtain ⟨K₂, _, α₂, β₂, e₂⟩ := h₂
  refine ⟨K₁ × K₂, inferInstance, fun k ↦ α₁ k.1 + α₂ k.2, fun k ↦ β₁ k.1 * β₂ k.2,
    fun s ↦ ?_⟩
  dsimp only
  rw [e₁, e₂, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [show I * (((α₁ k₁ + α₂ k₂) * s : ℝ) : ℂ) = I * ((α₁ k₁ * s : ℝ) : ℂ) +
    I * ((α₂ k₂ * s : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]
  ring

theorem congr {g g' : ℝ → ℂ} (h : IsExpPoly g) (e : ∀ s, g s = g' s) : IsExpPoly g' := by
  obtain ⟨K, _, α, β, e'⟩ := h
  exact ⟨K, inferInstance, α, β, fun s ↦ (e s).symm.trans (e' s)⟩

theorem cos_mul (b : ℝ) : IsExpPoly fun s ↦ ((Real.cos (b * s) : ℝ) : ℂ) := by
  refine (((const (1 / 2)).mul (exp_mul b)).add ((const (1 / 2)).mul (exp_mul (-b)))).congr
    fun s ↦ ?_
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

theorem conjugate {g : ℝ → ℂ} (h : IsExpPoly g) : IsExpPoly fun s ↦ conj (g s) := by
  obtain ⟨K, _, α, β, e⟩ := h
  refine ⟨K, inferInstance, fun k ↦ -α k, fun k ↦ conj (β k), fun s ↦ ?_⟩
  dsimp only
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

theorem finset_sum {β : Type*} (S : Finset β) {g : β → ℝ → ℂ} (h : ∀ b ∈ S, IsExpPoly (g b)) :
    IsExpPoly fun s ↦ ∑ b ∈ S, g b s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const 0).congr fun s ↦ by simp
  | insert b S hb ih =>
    refine ((h b (Finset.mem_insert_self b S)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))).congr fun s ↦ ?_
    rw [Finset.sum_insert hb]

end IsExpPoly

/-! ### Exponential families of kernels -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **An exponential family of reduced kernels** `s ↦ ∑_k δ_{v_k} e^{iα_k s} M_k`. -/
def IsExpFamily (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (α : K → ℝ) (v : K → ι → ℤ) (M : K → Matrix n n ℂ),
    ∀ s, h s = ∑ k, Finsupp.single (v k) (exp (I * ((α k * s : ℝ) : ℂ)) • M k)

/-- The adjoint kernel `k*(v) = k(-v)ᴴ`: the kernel of the adjoint operator. -/
noncomputable def adjK (k : (ι → ℤ) →₀ Matrix n n ℂ) : (ι → ℤ) →₀ Matrix n n ℂ :=
  k.sum fun v A ↦ Finsupp.single (-v) Aᴴ

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem adjK_single (v : ι → ℤ) (A : Matrix n n ℂ) :
    adjK (Finsupp.single v A) = Finsupp.single (-v) Aᴴ := by
  rw [adjK, Finsupp.sum_single_index (by simp)]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem adjK_add (k l : (ι → ℤ) →₀ Matrix n n ℂ) : adjK (k + l) = adjK k + adjK l :=
  Finsupp.sum_add_index' (by simp) fun v A B ↦ by
    rw [Matrix.conjTranspose_add, Finsupp.single_add]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem adjK_finset_sum {β : Type*} (S : Finset β) (k : β → (ι → ℤ) →₀ Matrix n n ℂ) :
    adjK (∑ b ∈ S, k b) = ∑ b ∈ S, adjK (k b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [adjK]
  | insert b S hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, adjK_add, ih]

namespace IsExpFamily

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem congr {f g : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (h : IsExpFamily f) (e : ∀ s, f s = g s) :
    IsExpFamily g := by
  obtain ⟨K, _, α, v, M, e'⟩ := h
  exact ⟨K, inferInstance, α, v, M, fun s ↦ (e s).symm.trans (e' s)⟩

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem add {f g : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f) (hg : IsExpFamily g) :
    IsExpFamily fun s ↦ f s + g s := by
  obtain ⟨K₁, _, α₁, v₁, M₁, e₁⟩ := hf
  obtain ⟨K₂, _, α₂, v₂, M₂, e₂⟩ := hg
  refine ⟨K₁ ⊕ K₂, inferInstance, Sum.elim α₁ α₂, Sum.elim v₁ v₂, Sum.elim M₁ M₂,
    fun s ↦ ?_⟩
  dsimp only
  rw [Fintype.sum_sum_type, e₁, e₂]
  simp

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem zero : IsExpFamily fun _ ↦ (0 : (ι → ℤ) →₀ Matrix n n ℂ) :=
  ⟨Empty, inferInstance, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun s ↦ by simp⟩

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem finset_sum {β : Type*} (S : Finset β) {f : β → ℝ → (ι → ℤ) →₀ Matrix n n ℂ}
    (h : ∀ b ∈ S, IsExpFamily (f b)) : IsExpFamily fun s ↦ ∑ b ∈ S, f b s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero.congr fun s ↦ by simp
  | insert b S hb ih =>
    refine ((h b (Finset.mem_insert_self b S)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))).congr fun s ↦ ?_
    rw [Finset.sum_insert hb]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- A monomial with an exponential polynomial coefficient. -/
theorem single_smul {g : ℝ → ℂ} (hg : IsExpPoly g) (v : ι → ℤ) (M : Matrix n n ℂ) :
    IsExpFamily fun s ↦ Finsupp.single v (g s • M) := by
  obtain ⟨K, _, α, β, e⟩ := hg
  refine ⟨K, inferInstance, α, fun _ ↦ v, fun k ↦ β k • M, fun s ↦ ?_⟩
  dsimp only
  rw [e, Finset.sum_smul, ← Finsupp.single_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [smul_smul, mul_comm]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- **The adjoint of an exponential family is an exponential family.** -/
theorem adjoint {f : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f) :
    IsExpFamily fun s ↦ adjK (f s) := by
  obtain ⟨K, _, α, v, M, e⟩ := hf
  refine ⟨K, inferInstance, fun k ↦ -α k, fun k ↦ -v k, fun k ↦ (M k)ᴴ, fun s ↦ ?_⟩
  dsimp only
  rw [e, adjK_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjK_single, Matrix.conjTranspose_smul, star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal,
    show -I * ((α k * s : ℝ) : ℂ) = I * ((-α k * s : ℝ) : ℂ) by push_cast; ring]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem const_smul (z : ℂ) {f : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f) :
    IsExpFamily fun s ↦ z • f s := by
  obtain ⟨K, _, α, v, M, e⟩ := hf
  refine ⟨K, inferInstance, α, v, fun k ↦ z • M k, fun s ↦ ?_⟩
  dsimp only
  rw [e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.smul_single, smul_comm]

end IsExpFamily

end Family

/-! ### The jet of an exponential family -/

section Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem l1_single_le (u : ι → ℤ) (A : Matrix n n ℂ) : l1 (Finsupp.single u A) ≤ ‖A‖ := by
  classical
  rw [l1_eq_sum_of_subset Finsupp.support_single_subset, Finset.sum_singleton,
    Finsupp.single_eq_same]

omit [Fintype ι] [DecidableEq ι] in
theorem l1_finset_sum_le {β : Type*} (S : Finset β) (k : β → (ι → ℤ) →₀ Matrix n n ℂ) :
    l1 (∑ b ∈ S, k b) ≤ ∑ b ∈ S, l1 (k b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l1]
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (l1_add_le _ _).trans (add_le_add le_rfl ih)

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem exists_eq_of_mem_support_sum_single {K : Type} [Fintype K] (v : K → ι → ℤ)
    (X : K → Matrix n n ℂ) {u : ι → ℤ}
    (hu : u ∈ (∑ k, Finsupp.single (v k) (X k)).support) : ∃ k, v k = u := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hu)
  exact ⟨k, (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).symm⟩

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_sum_single {K : Type} [Fintype K] (v : K → ι → ℤ) (X : K → Matrix n n ℂ)
    (κ : ι → ℝ) : symb (∑ k, Finsupp.single (v k) (X k)) κ = ∑ k, monoSymbol (v k) (X k) κ := by
  rw [symb_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦ symb_single _ _ _

omit [DecidableEq ι] in
/-- **The jet of an exponential family**: kernel jet, radius, `ℓ¹` bounds, cubic remainder, and
the `s`-derivatives of the symbols at `0`. -/
theorem IsExpFamily.exists_jet {f : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f) :
    ∃ (J : KJet ι n) (r : ℕ) (M B : ℝ) (D : ℝ → (ι → ℝ) → Matrix n n ℂ),
      (∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) ∧ (∀ s, ∀ v ∈ (f s).support, rad v ≤ r) ∧
      (∀ s, l1 (f s) ≤ M) ∧ (∀ s, |s| ≤ 1 → l1 (f s - J.eval s) ≤ B * |s| ^ 3) ∧
      (∀ κ, symb J.k₀ κ = symb (f 0) κ) ∧
      (∀ s κ, HasDerivAt (fun t ↦ symb (f t) κ) (D s κ) s) ∧ (∀ κ, D 0 κ = symb J.k₁ κ) ∧
      (∀ κ, HasDerivAt (fun t ↦ D t κ) ((2 : ℂ) • symb J.k₂ κ) 0) := by
  classical
  obtain ⟨K, _, α, v, M, e⟩ := hf
  set E : K → ℝ → ℂ := fun k s ↦ exp (I * ((α k * s : ℝ) : ℂ))
  have hE (k : K) (s : ℝ) : ‖E k s‖ = 1 := by
    simp only [E]
    rw [show I * ((α k * s : ℝ) : ℂ) = ((α k * s : ℝ) : ℂ) * I by ring, norm_exp_ofReal_mul_I]
  refine ⟨⟨∑ k, Finsupp.single (v k) (M k), ∑ k, Finsupp.single (v k) ((I * α k) • M k),
      ∑ k, Finsupp.single (v k) (((I * α k) ^ 2 / 2) • M k)⟩, ∑ k, rad (v k), ∑ k, ‖M k‖,
      4 * ∑ k, |α k| ^ 3 * ‖M k‖,
      fun s κ ↦ ∑ k, ((I * α k) * E k s) • monoSymbol (v k) (M k) κ, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · intro i u hu
    have hrad (k : K) : rad (v k) ≤ ∑ j, rad (v j) :=
      Finset.single_le_sum (f := fun j ↦ rad (v j)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)
    fin_cases i <;>
    · obtain ⟨k, rfl⟩ := exists_eq_of_mem_support_sum_single v _ hu
      exact hrad k
  · intro s u hu
    rw [e] at hu
    obtain ⟨k, rfl⟩ := exists_eq_of_mem_support_sum_single v _ hu
    exact Finset.single_le_sum (f := fun j ↦ rad (v j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)
  · intro s
    rw [e]
    refine (l1_finset_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (l1_single_le _ _).trans ?_
    refine (norm_smul_le _ _).trans (le_of_eq ?_)
    rw [show exp (I * ((α k * s : ℝ) : ℂ)) = E k s from rfl, hE, one_mul]
  · intro s hs
    have hd : f s - KJet.eval ⟨∑ k, Finsupp.single (v k) (M k),
        ∑ k, Finsupp.single (v k) ((I * α k) • M k),
        ∑ k, Finsupp.single (v k) (((I * α k) ^ 2 / 2) • M k)⟩ s =
        ∑ k, Finsupp.single (v k) ((exp (I * ((α k * s : ℝ) : ℂ)) - 1 - I * ((α k * s : ℝ) : ℂ) -
          (I * ((α k * s : ℝ) : ℂ)) ^ 2 / 2) • M k) := by
      rw [e]
      simp only [KJet.eval, KJet.comp, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul, pow_one,
        Finset.smul_sum, Finsupp.smul_single, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finsupp.single_add, ← Finsupp.single_sub]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      push_cast
      module
    rw [hd]
    refine (l1_finset_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ (l1_single_le _ _).trans ?_
    refine (norm_smul_le _ _).trans ?_
    have := norm_exp_I_mul_sub_taylor_le (α k * s)
    calc ‖exp (I * ((α k * s : ℝ) : ℂ)) - 1 - I * ((α k * s : ℝ) : ℂ) -
          (I * ((α k * s : ℝ) : ℂ)) ^ 2 / 2‖ * ‖M k‖
        ≤ 4 * |α k * s| ^ 3 * ‖M k‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = 4 * (|α k| ^ 3 * ‖M k‖) * |s| ^ 3 := by rw [abs_mul, mul_pow]; ring
  · intro κ
    rw [e]
    simp [Complex.ofReal_zero]
  · intro s κ
    have hs : (fun t ↦ symb (f t) κ) = fun t ↦ ∑ k, E k t • monoSymbol (v k) (M k) κ := by
      funext t
      rw [e, symb_sum_single]
      exact Finset.sum_congr rfl fun k _ ↦ monoSymbol_smul _ _ _ _
    rw [hs]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ E k t) ((I * α k) * E k s) s := by
      have := ((((hasDerivAt_id s).const_mul (α k)).ofReal_comp).const_mul I).cexp
      simp only [E]
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      ring
    exact h1.smul_const _
  · intro κ
    simp only [E, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [symb_sum_single]
    exact Finset.sum_congr rfl fun k _ ↦ (monoSymbol_smul _ _ _ _).symm
  · intro κ
    rw [symb_sum_single, Finset.smul_sum]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ (I * α k) * E k t) ((I * α k) * ((I * α k) * E k 0)) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul (α k)).ofReal_comp).const_mul I).cexp
      refine HasDerivAt.const_mul _ ?_
      simp only [E]
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      ring
    convert h1.smul_const (monoSymbol (v k) (M k) κ) using 1
    rw [monoSymbol_smul, smul_smul]
    congr 1
    simp only [E, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem hasDerivAt_matrix_apply [Finite n] {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {s : ℝ}
    (h : HasDerivAt F F' s) (ρ σ : n) : HasDerivAt (fun t ↦ F t ρ σ) (F' ρ σ) s := by
  classical
  have := Fintype.ofFinite n
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℂ ℂ ρ σ).restrictScalars ℝ)
  exact L.hasFDerivAt.comp_hasDerivAt s h

/-- **The heat trace per cell of an exponential family to second order, and its proper-time
transform**: there is a kernel jet `J` whose symbols are the value and the `s`-derivatives at `0`
of the symbols of the family (entrywise: `D` is the `s`-derivative of the symbols), such that the
heat trace per cell of the operator of phase `s θ` is `∑_j s^j heatCoeff Θ J σ j + O(|s|³)`, and,
if the symbol at `0` is the lattice Laplacian,
`logDetCoeff Θ (symb J.k₁) (symb J.k₂) m = -∫_0^∞ σ⁻¹ e^{-mσ} Re heatCoeff Θ J σ 2 dσ`. -/
theorem IsExpFamily.exists_heatTrace (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b)
    {f : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hf : IsExpFamily f) :
    ∃ (J : KJet ι n) (D : ℝ → (ι → ℝ) → Matrix n n ℂ), (∀ κ, symb J.k₀ κ = symb (f 0) κ) ∧
      (∀ s κ ρ σ, HasDerivAt (fun t ↦ symb (f t) κ ρ σ) (D s κ ρ σ) s) ∧
      (∀ κ, D 0 κ = symb J.k₁ κ) ∧
      (∀ κ ρ σ, HasDerivAt (fun t ↦ D t κ ρ σ) (2 * symb J.k₂ κ ρ σ) 0) ∧
      (∀ σ, ∃ C, ∀ s, |s| ≤ 1 → ‖heatTrace (s • intPhase Θ) (f s) σ -
        ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j‖ ≤ C * |s| ^ 3) ∧
      ((∀ κ, symb (f 0) κ = (latticeLaplaceSymbol κ : ℂ) • 1) → ∀ m : ℝ, 0 < m →
        MagneticSymbol.logDetCoeff Θ (symb J.k₁) (symb J.k₂) m =
          -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (heatCoeff Θ J σ 2).re) := by
  obtain ⟨J, r, M, B, D₀, hJ, hsupp, hM, hB, h0, hD₀, hD₀0, hD₀2⟩ := hf.exists_jet
  refine ⟨J, D₀, h0, fun s κ ρ σ ↦ hasDerivAt_matrix_apply (hD₀ s κ) ρ σ, hD₀0,
    fun κ ρ σ ↦ ?_, fun σ ↦ ?_, fun hε m hm ↦ ?_⟩
  · have := hasDerivAt_matrix_apply (hD₀2 κ) ρ σ
    simpa [Matrix.smul_apply] using this
  · exact exists_norm_heatTrace_sub_le Θ f J hJ (fun s _ ↦ hsupp s) (fun s _ ↦ hM s) hB σ
  · exact logDetCoeff_eq_properTime_heatCoeff Θ hΘ J (fun κ ↦ (h0 κ).trans (hε κ)) hJ hm

end Jet

end MagneticKernel
