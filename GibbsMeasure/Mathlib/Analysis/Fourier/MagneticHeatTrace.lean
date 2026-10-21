/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticConvolution

/-!
# The heat trace per cell of a magnetic operator to second order

For a family `h(s)` of finitely supported reduced kernels with kernel jet
`h₀ + s h₁ + s² h₂` at `s = 0` (in `ℓ¹`, with a cubic remainder), the twisted powers
`h(s)^{⋆_{sθ} N}` have the kernel jets `KJet.pow θ (h₀, h₁, h₂) N`, with cubic remainders bounded
by `C(N) |s|³`, `C(N)` of polynomial times exponential growth.

* `norm_exp_mul_sub_jet_le`: the pointwise remainder of the jet of `e^{isθ} A(s) B(s)`.
* `l1_wconv_sub_jetEval_le`: the remainder of the jet of a twisted convolution.
-/

@[expose] public section

open Complex Finset
open scoped Matrix ComplexConjugate

namespace MagneticKernel

/-! ### The Taylor remainders of `e^{ix}` -/

/-- The Taylor coefficient of the jet of `e^{ix} a_i b_j`: `∑_{l < 3 - i - j} x^l / l!`. -/
noncomputable def jetCoeff (i j : ℕ) (x : ℂ) : ℂ :=
  ∑ l ∈ range (3 - (i + j)), x ^ l / l.factorial

theorem norm_exp_I_mul_sub_one_le' (t : ℝ) : ‖exp (I * t) - 1‖ ≤ |t| := by
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

theorem norm_exp_I_mul_sub_one_sub_le (t : ℝ) : ‖exp (I * t) - 1 - I * t‖ ≤ 3 * |t| ^ 2 := by
  by_cases ht : |t| ≤ 1
  · have h := Complex.exp_bound (x := I * t) (by simpa using ht) (n := 2) (by norm_num)
    have he : ∑ m ∈ range 2, (I * t) ^ m / (m.factorial : ℂ) = 1 + I * t := by
      simp [Finset.sum_range_succ]
    rw [he, ← sub_sub] at h
    refine h.trans ?_
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num [Nat.factorial]
    nlinarith [abs_nonneg t, sq_nonneg t]
  · push Not at ht
    calc ‖exp (I * t) - 1 - I * t‖ ≤ ‖exp (I * t)‖ + 1 + |t| := by
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          simpa using norm_sub_le (exp (I * t)) 1
      _ ≤ 3 * |t| ^ 2 := by
          rw [show I * (t : ℂ) = (t : ℂ) * I by ring, norm_exp_ofReal_mul_I]
          nlinarith

theorem norm_exp_I_mul_sub_taylor_le (t : ℝ) :
    ‖exp (I * t) - 1 - I * t - (I * t) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 := by
  by_cases ht : |t| ≤ 1
  · have h := Complex.exp_bound (x := I * t) (by simpa using ht) (n := 3) (by norm_num)
    have he : ∑ m ∈ range 3, (I * t) ^ m / (m.factorial : ℂ) = 1 + I * t + (I * t) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [he, ← sub_sub, ← sub_sub] at h
    refine h.trans ?_
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num [Nat.factorial]
    nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 3]
  · push Not at ht
    have h1 : ‖exp (I * t)‖ = 1 := by
      rw [show I * (t : ℂ) = (t : ℂ) * I by ring, norm_exp_ofReal_mul_I]
    calc ‖exp (I * t) - 1 - I * t - (I * t) ^ 2 / 2‖ ≤ ‖exp (I * t)‖ + 1 + |t| + |t| ^ 2 / 2 := by
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
          · simpa using norm_sub_le (exp (I * t)) 1
          · simp
          · simp [norm_pow]
      _ ≤ 4 * |t| ^ 3 := by
          rw [h1]
          nlinarith [pow_le_pow_left₀ zero_le_one ht.le 2, sq_nonneg (|t| - 1)]

/-- The Taylor remainders of `e^{ix}` of the jet: `|e^{ix} - ∑_{l < m} (ix)^l/l!| ≤ 4|x|^m`,
`m = 3 - (i + j) ∈ {1, 2, 3}`. -/
theorem norm_exp_sub_jetCoeff_le (i j : ℕ) (hij : i + j ≤ 2) (t : ℝ) :
    ‖exp (I * t) - jetCoeff i j (I * t)‖ ≤ 4 * |t| ^ (3 - (i + j)) := by
  rcases (show i + j = 0 ∨ i + j = 1 ∨ i + j = 2 by omega) with h | h | h <;>
    simp only [jetCoeff, h]
  · simp only [show 3 - 0 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pow_zero, Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, mul_one]
    have := norm_exp_I_mul_sub_taylor_le t
    rw [sub_sub, sub_sub] at this
    simpa only [add_assoc] using this
  · simp only [show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pow_zero, Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one,
      Nat.succ_eq_add_one, mul_one, Nat.cast_ofNat]
    have := norm_exp_I_mul_sub_one_sub_le t
    rw [sub_sub] at this
    linarith [pow_nonneg (abs_nonneg t) 2]
  · simp only [show 3 - 2 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pow_zero, Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one]
    linarith [norm_exp_I_mul_sub_one_le' t, abs_nonneg t]

/-- The value `∑_i s^i a_i` of a jet at `s`. -/
def jetPoly {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (s : ℝ) (a : Fin 3 → 𝔸) : 𝔸 :=
  ∑ i : Fin 3, (s : ℂ) ^ (i : ℕ) • a i

/-- The jet of `e^{ix} A B`: `∑_{i,j} s^{i+j} T_{2-i-j}(x) a_i b_j`, `T_m` the Taylor polynomial
of order `m` of the exponential. -/
noncomputable def jetProd {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (s : ℝ) (x : ℂ)
    (a b : Fin 3 → 𝔸) : 𝔸 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((s : ℂ) ^ ((i : ℕ) + (j : ℕ)) * jetCoeff i j x) • (a i * b j)

/-- **The pointwise remainder of the jet of `e^{ix} A B`**: for `|s| ≤ 1`,
`‖e^{ist} A(s) B(s) - jetProd‖ ≤ 4 (1+|t|)³ |s|³ ∑‖a_i‖ ∑‖b_j‖`. -/
theorem norm_exp_mul_sub_jet_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (t s : ℝ)
    (hs : |s| ≤ 1) (a b : Fin 3 → 𝔸) :
    ‖exp (I * ((s * t : ℝ) : ℂ)) • (jetPoly s a * jetPoly s b) -
        jetProd s (I * ((s * t : ℝ) : ℂ)) a b‖ ≤
      4 * (1 + |t|) ^ 3 * |s| ^ 3 * ((∑ i, ‖a i‖) * ∑ j, ‖b j‖) := by
  set x : ℂ := I * ((s * t : ℝ) : ℂ) with hx
  have hexp : exp x • (jetPoly s a * jetPoly s b) - jetProd s x a b =
      ∑ i : Fin 3, ∑ j : Fin 3, ((s : ℂ) ^ ((i : ℕ) + (j : ℕ)) *
        (exp x - jetCoeff i j x)) • (a i * b j) := by
    rw [jetPoly, jetPoly, jetProd, Finset.sum_mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, smul_smul, ← sub_smul, pow_add]
    congr 1
    ring
  rw [hexp, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_smul_le _ _).trans ?_
  have hab : ‖a i * b j‖ ≤ ‖a i‖ * ‖b j‖ := norm_mul_le _ _
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hc : ‖(s : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (exp x - jetCoeff i j x)‖ ≤
      4 * (1 + |t|) ^ 3 * |s| ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hij : (i : ℕ) + (j : ℕ) ≤ 2
    · refine (mul_le_mul_of_nonneg_left (norm_exp_sub_jetCoeff_le i j hij (s * t))
        (by positivity)).trans ?_
      have hpow : |s| ^ ((i : ℕ) + (j : ℕ)) * |s| ^ (3 - ((i : ℕ) + (j : ℕ))) = |s| ^ 3 := by
        rw [← pow_add]
        congr 1
        omega
      have : |t| ^ (3 - ((i : ℕ) + (j : ℕ))) ≤ (1 + |t|) ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans
          (pow_le_pow_right₀ ht1 (by omega))
      calc |s| ^ ((i : ℕ) + (j : ℕ)) * (4 * |s * t| ^ (3 - ((i : ℕ) + (j : ℕ))))
          = 4 * (|s| ^ ((i : ℕ) + (j : ℕ)) * |s| ^ (3 - ((i : ℕ) + (j : ℕ)))) *
              |t| ^ (3 - ((i : ℕ) + (j : ℕ))) := by
            rw [abs_mul, mul_pow]
            ring
        _ ≤ 4 * (1 + |t|) ^ 3 * |s| ^ 3 := by
            rw [hpow]
            nlinarith [pow_nonneg hs0 3]
    · have hz : jetCoeff i j x = 0 := by
        simp [jetCoeff, show 3 - ((i : ℕ) + (j : ℕ)) = 0 by omega]
      rw [hz, sub_zero, hx, show I * ((s * t : ℝ) : ℂ) = ((s * t : ℝ) : ℂ) * I by ring,
        norm_exp_ofReal_mul_I, mul_one]
      have h1 : |s| ^ ((i : ℕ) + (j : ℕ)) ≤ |s| ^ 3 := pow_le_pow_of_le_one hs0 hs (by omega)
      have h2 : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ ht1
      nlinarith [pow_nonneg hs0 3]
  calc ‖(s : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (exp x - jetCoeff i j x)‖ * ‖a i * b j‖
      ≤ (4 * (1 + |t|) ^ 3 * |s| ^ 3) * (‖a i‖ * ‖b j‖) :=
        mul_le_mul hc hab (norm_nonneg _) (by positivity)
    _ = _ := by ring

section L1

open scoped Matrix.Norms.L2Operator

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The `ℓ¹` norm** `∑_v ‖k v‖` of a finitely supported reduced kernel. -/
noncomputable def l1 (k : G →₀ Matrix n n ℂ) : ℝ :=
  ∑ v ∈ k.support, ‖k v‖

theorem l1_eq_sum_of_subset {k : G →₀ Matrix n n ℂ} {S : Finset G} (h : k.support ⊆ S) :
    l1 k = ∑ v ∈ S, ‖k v‖ := by
  refine Finset.sum_subset h fun v _ hv ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hv, norm_zero]

theorem l1_nonneg (k : G →₀ Matrix n n ℂ) : 0 ≤ l1 k :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem norm_apply_le_l1 (k : G →₀ Matrix n n ℂ) (v : G) : ‖k v‖ ≤ l1 k := by
  by_cases hv : v ∈ k.support
  · exact Finset.single_le_sum (f := fun v ↦ ‖k v‖) (fun _ _ ↦ norm_nonneg _) hv
  · rw [Finsupp.notMem_support_iff.1 hv, norm_zero]
    exact l1_nonneg k

theorem wconv_apply_of_subset [DecidableEq G] (g : G → G → ℂ) {k l : G →₀ Matrix n n ℂ}
    {S T : Finset G} (hS : k.support ⊆ S) (hT : l.support ⊆ T) (u : G) :
    wconv g k l u = ∑ v ∈ S, ∑ w ∈ T, if v + w = u then g v w • (k v * l w) else 0 := by
  rw [wconv_apply]
  rw [Finset.sum_subset hS fun v _ hv ↦ ?_]
  · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_subset hT fun w _ hw ↦ ?_
    simp [Finsupp.notMem_support_iff.1 hw]
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp [Finsupp.notMem_support_iff.1 hv]

/-- **An `ℓ¹` bound for a kernel given as a double sum.** -/
theorem l1_le_of_apply_eq [DecidableEq G] (K : G →₀ Matrix n n ℂ) (S T : Finset G)
    (X : G → G → Matrix n n ℂ)
    (hK : ∀ u, K u = ∑ v ∈ S, ∑ w ∈ T, if v + w = u then X v w else 0) :
    l1 K ≤ ∑ v ∈ S, ∑ w ∈ T, ‖X v w‖ := by
  set P := (S ×ˢ T).image fun p ↦ p.1 + p.2
  have hsupp : K.support ⊆ P := by
    intro u hu
    rw [Finsupp.mem_support_iff, hK] at hu
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨w, hw, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have : v + w = u := by
      by_contra h
      simp [h] at hne'
    exact Finset.mem_image.2 ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, this⟩
  rw [l1_eq_sum_of_subset hsupp]
  calc ∑ u ∈ P, ‖K u‖
      ≤ ∑ u ∈ P, ∑ v ∈ S, ∑ w ∈ T, if v + w = u then ‖X v w‖ else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [hK]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
        split_ifs <;> simp
    _ = ∑ v ∈ S, ∑ w ∈ T, ∑ u ∈ P, if v + w = u then ‖X v w‖ else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    _ = ∑ v ∈ S, ∑ w ∈ T, ‖X v w‖ := by
        refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ ?_
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_image.2 ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, rfl⟩)]

end L1

/-! ### Kernel jets evaluated at `s` -/

section JetEval

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

namespace KJet

/-- The three kernels of a kernel jet. -/
def comp (P : KJet ι n) : Fin 3 → (ι → ℤ) →₀ Matrix n n ℂ :=
  ![P.k₀, P.k₁, P.k₂]

/-- **A kernel jet evaluated at `s`**: `k₀ + s k₁ + s² k₂`. -/
noncomputable def eval (P : KJet ι n) (s : ℝ) : (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ i : Fin 3, (s : ℂ) ^ (i : ℕ) • P.comp i

omit [DecidableEq ι] in
theorem eval_apply (P : KJet ι n) (s : ℝ) (v : ι → ℤ) :
    P.eval s v = jetPoly s fun i ↦ P.comp i v := by
  simp only [eval, jetPoly, Finsupp.finsetSum_apply, Finsupp.smul_apply]

/-- **The jet of a product of kernel jets, pointwise**: `(A ⋆ B)(s)(u)` is the sum over
`v + w = u` of the jet of `e^{isθ(v,w)} A(s)(v) B(s)(w)`. -/
theorem mul_eval_apply (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (A B : KJet ι n) (s : ℝ)
    {S T : Finset (ι → ℤ)} (hS : ∀ i, (A.comp i).support ⊆ S)
    (hT : ∀ j, (B.comp j).support ⊆ T) (u : ι → ℤ) :
    (mul θ A B).eval s u = ∑ v ∈ S, ∑ w ∈ T, if v + w = u then
      jetProd s (I * ((s * θ v w : ℝ) : ℂ)) (fun i ↦ A.comp i v) (fun j ↦ B.comp j w)
      else 0 := by
  have h0 := hS 0
  have h1 := hS 1
  have h2 := hS 2
  have g0 := hT 0
  have g1 := hT 1
  have g2 := hT 2
  simp only [comp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 g0 g1 g2
  simp only [eval, Fin.sum_univ_three, comp, mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul, pow_one, Finsupp.add_apply,
    Finsupp.smul_apply, wconv_apply_of_subset _ h0 g0, wconv_apply_of_subset _ h0 g1,
    wconv_apply_of_subset _ h1 g0, wconv_apply_of_subset _ h0 g2,
    wconv_apply_of_subset _ h1 g1, wconv_apply_of_subset _ h2 g0, Finset.smul_sum,
    ← Finset.sum_add_distrib, smul_ite, smul_zero, ite_add_ite, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · simp only [jetProd, jetCoeff, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.val_zero, Fin.val_one, Fin.val_two, Finset.sum_range_succ, Finset.sum_range_zero,
      Pi.one_apply, Nat.factorial, Nat.cast_one, mul_pow, Complex.I_sq]
    norm_num
    push_cast
    module
  · rfl

end KJet

omit [DecidableEq ι] in
theorem support_eval_subset (P : KJet ι n) (s : ℝ) {S : Finset (ι → ℤ)}
    (hS : ∀ i, (P.comp i).support ⊆ S) : (P.eval s).support ⊆ S := by
  classical
  refine (Finsupp.support_finset_sum).trans ?_
  refine Finset.biUnion_subset.2 fun i _ ↦ (Finsupp.support_smul).trans (hS i)

omit [DecidableEq ι] in
theorem norm_jetPoly_le (s : ℝ) (hs : |s| ≤ 1) (a : Fin 3 → Matrix n n ℂ) :
    ‖jetPoly s a‖ ≤ ∑ i, ‖a i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_smul_le _ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)

omit [DecidableEq ι] in
/-- **The one-step remainder**: the jet of a twisted convolution of two families with jets is the
product of the jets, with remainder bounded by the remainders of the factors and a cubic term. -/
theorem l1_wconv_sub_eval_le (Θ : ι → ι → ℝ) (A B : KJet ι n)
    (a b : (ι → ℤ) →₀ Matrix n n ℂ) (s : ℝ) (hs : |s| ≤ 1) (S T : Finset (ι → ℤ))
    (haS : a.support ⊆ S) (hAS : ∀ i, (A.comp i).support ⊆ S) (hbT : b.support ⊆ T)
    (hBT : ∀ j, (B.comp j).support ⊆ T) (Θb : ℝ)
    (hΘ : ∀ v ∈ S, ∀ w ∈ T, |intPhase Θ v w| ≤ Θb) :
    l1 (wconv (phase (s • intPhase Θ)) a b - (KJet.mul (intPhase Θ) A B).eval s) ≤
      l1 (a - A.eval s) * l1 b + (∑ i, l1 (A.comp i)) * l1 (b - B.eval s) +
        4 * (1 + Θb) ^ 3 * |s| ^ 3 * ((∑ i, l1 (A.comp i)) * ∑ j, l1 (B.comp j)) := by
  classical
  set E : (ι → ℤ) → (ι → ℤ) → ℂ := fun v w ↦ exp (I * ((s * intPhase Θ v w : ℝ) : ℂ))
  have hph (v w : ι → ℤ) : phase (s • intPhase Θ) v w = E v w := by
    simp only [phase, AddMonoidHom.smul_apply, smul_eq_mul, E]
    rw [mul_comm]
  have hE (v w : ι → ℤ) : ‖E v w‖ = 1 := by
    simp only [E]
    rw [show I * ((s * intPhase Θ v w : ℝ) : ℂ) = ((s * intPhase Θ v w : ℝ) : ℂ) * I by ring,
      norm_exp_ofReal_mul_I]
  set X : (ι → ℤ) → (ι → ℤ) → Matrix n n ℂ := fun v w ↦ E v w • (a v * b w) -
    jetProd s (I * ((s * intPhase Θ v w : ℝ) : ℂ)) (fun i ↦ A.comp i v) (fun j ↦ B.comp j w)
  have hK : ∀ u, (wconv (phase (s • intPhase Θ)) a b - (KJet.mul (intPhase Θ) A B).eval s) u =
      ∑ v ∈ S, ∑ w ∈ T, if v + w = u then X v w else 0 := by
    intro u
    rw [Finsupp.sub_apply, wconv_apply_of_subset _ haS hbT, KJet.mul_eval_apply _ A B s hAS hBT,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs
    · simp only [X, hph]
    · rw [sub_zero]
  have hAeval : ∀ v, ‖(A.eval s) v‖ ≤ ∑ i, ‖A.comp i v‖ := fun v ↦ by
    rw [KJet.eval_apply]
    exact norm_jetPoly_le s hs _
  have hX (v : ι → ℤ) (hv : v ∈ S) (w : ι → ℤ) (hw : w ∈ T) : ‖X v w‖ ≤
      ‖(a - A.eval s) v‖ * ‖b w‖ + (∑ i, ‖A.comp i v‖) * ‖(b - B.eval s) w‖ +
        4 * (1 + Θb) ^ 3 * |s| ^ 3 * ((∑ i, ‖A.comp i v‖) * ∑ j, ‖B.comp j w‖) := by
    have hsplit : X v w = E v w • ((a - A.eval s) v * b w) +
        E v w • ((A.eval s) v * (b - B.eval s) w) +
        (E v w • (jetPoly s (fun i ↦ A.comp i v) * jetPoly s (fun j ↦ B.comp j w)) -
          jetProd s (I * ((s * intPhase Θ v w : ℝ) : ℂ)) (fun i ↦ A.comp i v)
            (fun j ↦ B.comp j w)) := by
      simp only [X, Finsupp.sub_apply, KJet.eval_apply, ← smul_add]
      rw [sub_mul, mul_sub]
      module
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (norm_smul_le _ _).trans ?_
      rw [hE, one_mul]
      exact norm_mul_le _ _
    · refine (norm_smul_le _ _).trans ?_
      rw [hE, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hAeval v) (norm_nonneg _))
    · refine (norm_exp_mul_sub_jet_le (intPhase Θ v w) s hs _ _).trans ?_
      have h1 : (1 + |intPhase Θ v w|) ^ 3 ≤ (1 + Θb) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hΘ v hv w hw]) 3
      have h2 : 0 ≤ (∑ i, ‖A.comp i v‖) * ∑ j, ‖B.comp j w‖ := by positivity
      have h3 : 0 ≤ |s| ^ 3 := by positivity
      nlinarith [mul_nonneg h3 h2]
  have hsubS : (a - A.eval s).support ⊆ S :=
    Finsupp.support_sub.trans (Finset.union_subset haS (support_eval_subset A s hAS))
  have hsubT : (b - B.eval s).support ⊆ T :=
    Finsupp.support_sub.trans (Finset.union_subset hbT (support_eval_subset B s hBT))
  refine (l1_le_of_apply_eq _ S T X hK).trans ?_
  refine (Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hX v hv w hw).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [l1_eq_sum_of_subset hsubS, l1_eq_sum_of_subset hbT, l1_eq_sum_of_subset hsubT]
  have hA : ∑ v ∈ S, ∑ i, ‖A.comp i v‖ = ∑ i, l1 (A.comp i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (l1_eq_sum_of_subset (hAS i)).symm
  have hB : ∑ w ∈ T, ∑ j, ‖B.comp j w‖ = ∑ j, l1 (B.comp j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (l1_eq_sum_of_subset (hBT j)).symm
  rw [hA, hB]

end JetEval

end MagneticKernel
