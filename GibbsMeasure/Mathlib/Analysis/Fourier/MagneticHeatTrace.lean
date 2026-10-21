/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticConvolution
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticDeterminant

/-!
# The heat trace per cell of a magnetic operator to second order

The **heat trace per cell** of the operator `op θ k` of a finitely supported reduced kernel is
`heatTrace θ k σ = ∑_N (-σ)^N/N! τ(k^{⋆N})`, `τ` the trace per cell (`cellTrace`): by
`op_twistPow` and `sum_op_apply_single_self` it is the trace of the diagonal block at any site of
`∑_N (-σ)^N/N! (op θ k)^N`.

For a family `h(s)` with a kernel jet `J` at `s = 0` (cubic remainder in `ℓ¹`, supports in a
ball) and the phase `s θ`, `θ = intPhase Θ`:

* `exists_l1_twistPow_sub_eval_le`: the twisted powers `h(s)^{⋆N}` have the kernel jets
  `KJet.pow θ J N` with remainders `≤ D L^N |s|³` (`l1_wconv_sub_eval_le`: one step;
  `exists_l1_pow_comp_le`: the jets of the powers grow at most exponentially).
* `exists_norm_heatTrace_sub_le`: **the heat trace per cell is
  `∑_{j ≤ 2} s^j heatCoeff Θ J σ j + O(|s|³)`**.
* `heatCoeff_eq_integral`: if the symbol of `J.k₀` is `ε · 1`, the heat coefficients are the
  Brillouin-zone averages of the traced functional calculus of `λ ↦ e^{-σλ}`
  (`MagneticSymbol.funCalc`).
* `logDetCoeff_eq_properTime_heatCoeff`: **for `ε` the lattice Laplacian,
  `logDetCoeff Θ (symb J.k₁) (symb J.k₂) m = -∫_0^∞ σ⁻¹ e^{-mσ} Re heatCoeff Θ J σ 2 dσ`**: the
  coefficient of the symbol calculus is the proper-time transform of the coefficient of `s²` of
  the heat trace per cell of the operator (`logDetCoeff_eq_properTime`).

The interchange of the `s`-expansion with the proper-time integral for the operator
`log det (H_s + m)` per cell (which needs the spectral bound of `H_s` from below, uniformly in
`σ`) is not formalised here; the statement above is the proper-time form.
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
      Nat.succ_eq_add_one, mul_one]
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

omit [AddCommGroup G] in
theorem l1_eq_sum_of_subset {k : G →₀ Matrix n n ℂ} {S : Finset G} (h : k.support ⊆ S) :
    l1 k = ∑ v ∈ S, ‖k v‖ := by
  refine Finset.sum_subset h fun v _ hv ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hv, norm_zero]

omit [AddCommGroup G] in
theorem l1_nonneg (k : G →₀ Matrix n n ℂ) : 0 ≤ l1 k :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

omit [AddCommGroup G] in
theorem norm_apply_le_l1 (k : G →₀ Matrix n n ℂ) (v : G) : ‖k v‖ ≤ l1 k := by
  by_cases hv : v ∈ k.support
  · exact Finset.single_le_sum (f := fun v ↦ ‖k v‖) (fun _ _ ↦ norm_nonneg _) hv
  · rw [Finsupp.notMem_support_iff.1 hv, norm_zero]
    exact l1_nonneg k

omit [DecidableEq n] in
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
        exact ite_eq_left_iff.2 fun h ↦
          absurd (Finset.mem_image.2 ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, rfl⟩) h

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

omit [Fintype ι] [DecidableEq ι] in
theorem eval_apply (P : KJet ι n) (s : ℝ) (v : ι → ℤ) :
    P.eval s v = jetPoly s fun i ↦ P.comp i v := by
  simp only [eval, jetPoly, Finsupp.finsetSum_apply, Finsupp.smul_apply]

omit [DecidableEq ι] in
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
    module
  · rfl

end KJet

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem support_eval_subset (P : KJet ι n) (s : ℝ) {S : Finset (ι → ℤ)}
    (hS : ∀ i, (P.comp i).support ⊆ S) : (P.eval s).support ⊆ S := by
  classical
  refine (Finsupp.support_finsetSum).trans ?_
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

/-! ### Support radii -/

section Radius

variable {ι : Type*} [Fintype ι]

/-- The `ℓ¹` length `∑_μ |v_μ|` of a lattice vector. -/
def rad (v : ι → ℤ) : ℕ :=
  ∑ μ, (v μ).natAbs

theorem rad_add_le (v w : ι → ℤ) : rad (v + w) ≤ rad v + rad w := by
  simp only [rad, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ ↦ Int.natAbs_add_le _ _

theorem abs_apply_le_rad (v : ι → ℤ) (μ : ι) : |(v μ : ℝ)| ≤ rad v := by
  have h : (v μ).natAbs ≤ rad v :=
    Finset.single_le_sum (f := fun μ ↦ (v μ).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ μ)
  have h' : ((v μ).natAbs : ℝ) ≤ rad v := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

/-- `|θ(v, w)| ≤ ‖Θ‖₁ |v|₁ |w|₁`. -/
theorem abs_intPhase_le (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    |intPhase Θ v w| ≤ (∑ a, ∑ b, |Θ a b|) * rad v * rad w := by
  rw [intPhase_apply]
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h₁ := abs_apply_le_rad v a
  have h₂ := abs_apply_le_rad w b
  have h₃ := abs_nonneg (Θ a b)
  have h₄ := abs_nonneg (v a : ℝ)
  have h₅ := abs_nonneg (w b : ℝ)
  calc |Θ a b| * |(v a : ℝ)| * |(w b : ℝ)| ≤ |Θ a b| * rad v * |(w b : ℝ)| := by gcongr
    _ ≤ |Θ a b| * rad v * rad w := by gcongr

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem rad_le_of_mem_support_add {k l : (ι → ℤ) →₀ Matrix n n ℂ} {R : ℕ}
    (hk : ∀ u ∈ k.support, rad u ≤ R) (hl : ∀ u ∈ l.support, rad u ≤ R) :
    ∀ u ∈ (k + l).support, rad u ≤ R := by
  classical
  intro u hu
  rcases Finset.mem_union.1 (Finsupp.support_add hu) with h | h
  · exact hk u h
  · exact hl u h

omit [DecidableEq n] in
theorem rad_le_of_mem_support_wconv (g : (ι → ℤ) → (ι → ℤ) → ℂ)
    {k l : (ι → ℤ) →₀ Matrix n n ℂ} {R₁ R₂ : ℕ} (hk : ∀ v ∈ k.support, rad v ≤ R₁)
    (hl : ∀ w ∈ l.support, rad w ≤ R₂) : ∀ u ∈ (wconv g k l).support, rad u ≤ R₁ + R₂ := by
  classical
  intro u hu
  rw [Finsupp.mem_support_iff, wconv_apply] at hu
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨w, hw, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h : v + w = u := by
    by_contra h
    simp [h] at hne'
  rw [← h]
  exact (rad_add_le v w).trans (add_le_add (hk v hv) (hl w hw))

end Radius

/-! ### `ℓ¹` bounds of powers -/

section Powers

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem l1_wconv_le (g : (ι → ℤ) → (ι → ℤ) → ℂ) (k l : (ι → ℤ) →₀ Matrix n n ℂ) (G : ℝ)
    (hG : ∀ v ∈ k.support, ∀ w ∈ l.support, ‖g v w‖ ≤ G) :
    l1 (wconv g k l) ≤ G * (l1 k * l1 l) := by
  classical
  refine (l1_le_of_apply_eq _ k.support l.support (fun v w ↦ g v w • (k v * l w))
    (wconv_apply g k l)).trans ?_
  rw [l1, l1, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG v hv w hw)
  exact (norm_smul_le _ _).trans
    (mul_le_mul (hG v hv w hw) (norm_mul_le _ _) (norm_nonneg _) hG0)

omit [Fintype ι] [DecidableEq ι] in
theorem l1_add_le (k l : (ι → ℤ) →₀ Matrix n n ℂ) : l1 (k + l) ≤ l1 k + l1 l := by
  classical
  rw [l1_eq_sum_of_subset (Finsupp.support_add (g₁ := k) (g₂ := l)),
    l1_eq_sum_of_subset (Finset.subset_union_left (s₂ := l.support)),
    l1_eq_sum_of_subset (Finset.subset_union_right (s₁ := k.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ norm_add_le _ _

omit [Fintype ι] [DecidableEq ι] in
/-- **The `ℓ¹` norm of a twisted power** is at most `l1(δ₀) l1(k)^N`. -/
theorem l1_twistPow_le (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ) (N : ℕ) :
    l1 (twistPow θ k N) ≤ l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * l1 k ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ N ih =>
    rw [twistPow]
    refine (l1_wconv_le _ _ _ 1 fun v _ w _ ↦ (norm_phase θ v w).le).trans ?_
    rw [one_mul, pow_succ]
    nlinarith [l1_nonneg k, l1_nonneg (twistPow θ k N)]

omit [DecidableEq ι] in
theorem rad_twistPow_le (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ) {r : ℕ}
    (hk : ∀ v ∈ k.support, rad v ≤ r) (N : ℕ) :
    ∀ u ∈ (twistPow θ k N).support, rad u ≤ N * r := by
  induction N with
  | zero =>
    intro u hu
    have : u = 0 := by
      by_contra h
      simp [twistPow, Ne.symm h] at hu
    simp [this, rad]
  | succ N ih =>
    intro u hu
    have := rad_le_of_mem_support_wconv _ hk ih u hu
    rw [Nat.succ_mul]
    omega

omit [DecidableEq ι] [DecidableEq n] in
/-- The radius of a product of kernel jets. -/
theorem rad_mul_comp (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (A B : KJet ι n) {R₁ R₂ : ℕ}
    (hA : ∀ i, ∀ v ∈ (A.comp i).support, rad v ≤ R₁)
    (hB : ∀ j, ∀ w ∈ (B.comp j).support, rad w ≤ R₂) :
    ∀ i, ∀ u ∈ ((KJet.mul θ A B).comp i).support, rad u ≤ R₁ + R₂ := by
  have a0 := hA 0
  have a1 := hA 1
  have a2 := hA 2
  have b0 := hB 0
  have b1 := hB 1
  have b2 := hB 2
  simp only [KJet.comp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at a0 a1 a2 b0 b1 b2
  have w := fun g {k l : (ι → ℤ) →₀ Matrix n n ℂ} (hk : ∀ v ∈ k.support, rad v ≤ R₁)
    (hl : ∀ w ∈ l.support, rad w ≤ R₂) ↦ rad_le_of_mem_support_wconv g hk hl
  intro i
  fin_cases i <;> simp only [KJet.comp, KJet.mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  · exact w _ a0 b0
  · exact rad_le_of_mem_support_add (rad_le_of_mem_support_add (w _ a0 b1) (w _ a1 b0))
      (w _ a0 b0)
  · exact rad_le_of_mem_support_add (rad_le_of_mem_support_add (rad_le_of_mem_support_add
      (rad_le_of_mem_support_add (rad_le_of_mem_support_add (w _ a0 b2) (w _ a1 b1))
        (w _ a2 b0)) (w _ a0 b1)) (w _ a1 b0)) (w _ a0 b0)

omit [DecidableEq ι] in
theorem rad_pow_comp_le (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) (N : ℕ) :
    ∀ i, ∀ u ∈ ((KJet.pow θ J N).comp i).support, rad u ≤ N * r := by
  induction N with
  | zero =>
    intro i u hu
    fin_cases i
    · have : u = 0 := by
        by_contra h
        simp [KJet.pow, KJet.one, KJet.comp, Ne.symm h] at hu
      simp [this, rad]
    · simp [KJet.pow, KJet.one, KJet.comp] at hu
    · simp [KJet.pow, KJet.one, KJet.comp] at hu
  | succ N ih =>
    intro i u hu
    have := rad_mul_comp θ J (KJet.pow θ J N) hJ ih i u hu
    rw [Nat.succ_mul]
    omega

omit [DecidableEq ι] in
theorem norm_le_of_rad (Θ : ι → ι → ℝ) {r R : ℕ} {v w : ι → ℤ} (hv : rad v ≤ r)
    (hw : rad w ≤ R) : |intPhase Θ v w| ≤ (∑ a, ∑ b, |Θ a b|) * r * R := by
  refine (abs_intPhase_le Θ v w).trans ?_
  have h0 : 0 ≤ ∑ a, ∑ b, |Θ a b| := by positivity
  have h1 : (rad v : ℝ) ≤ r := by exact_mod_cast hv
  have h2 : (rad w : ℝ) ≤ R := by exact_mod_cast hw
  gcongr

omit [Fintype ι] [DecidableEq ι] in
theorem l1_add₆_le (x₁ x₂ x₃ x₄ x₅ x₆ : (ι → ℤ) →₀ Matrix n n ℂ) :
    l1 (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) ≤
      l1 x₁ + l1 x₂ + l1 x₃ + l1 x₄ + l1 x₅ + l1 x₆ := by
  refine (l1_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (l1_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (l1_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (l1_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact l1_add_le _ _

omit [DecidableEq ι] in
/-- **The kernels of the powers of a kernel jet grow at most exponentially**. -/
theorem exists_l1_pow_comp_le (Θ : ι → ι → ℝ) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) :
    ∃ D L : ℝ, 0 ≤ D ∧ 1 ≤ L ∧ ∀ N i, l1 ((KJet.pow (intPhase Θ) J N).comp i) ≤ D * L ^ N := by
  classical
  obtain ⟨c, hc_def⟩ : ∃ c, c = l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, x = l1 J.k₀ := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x, x = l1 J.k₁ := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, x = l1 J.k₂ := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (∑ a, ∑ b, |Θ a b|) * r * r := ⟨_, rfl⟩
  have hc : 0 ≤ c := hc_def ▸ l1_nonneg _
  have ha0' : 0 ≤ a0 := ha0 ▸ l1_nonneg _
  have ha1' : 0 ≤ a1 := ha1 ▸ l1_nonneg _
  have ha2' : 0 ≤ a2 := ha2 ▸ l1_nonneg _
  have hT : 0 ≤ T := by rw [hT_def]; positivity
  obtain ⟨K, hK_def⟩ : ∃ K, K = a0 + a1 + a2 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ, Λ = 4 * (1 + T) * (K + 1) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hK_def]; positivity
  have hK0 : a0 ≤ K := by rw [hK_def]; linarith
  have hK1 : a1 ≤ K := by rw [hK_def]; linarith
  have hK2 : a2 ≤ K := by rw [hK_def]; linarith
  have hΛ0 : 0 ≤ Λ := by rw [hΛ_def]; positivity
  have hΛ1 : 1 ≤ Λ := by rw [hΛ_def]; nlinarith
  have hKΛ : K ≤ Λ := by rw [hΛ_def]; nlinarith
  have hTKΛ : (1 + T) * K ≤ Λ := by rw [hΛ_def]; nlinarith
  have h1TΛ : 1 + T ≤ Λ := by rw [hΛ_def]; nlinarith
  have hT2KΛ : (1 + T) ^ 2 * K ≤ Λ ^ 2 := by rw [hΛ_def]; nlinarith
  have h6K : 6 * K ≤ Λ ^ 2 := by rw [hΛ_def]; nlinarith
  have h3K : 3 * K ≤ Λ := by rw [hΛ_def]; nlinarith
  have hθ (N : ℕ) (i j : Fin 3) (v : ι → ℤ) (hv : v ∈ (J.comp i).support) (w : ι → ℤ)
      (hw : w ∈ ((KJet.pow (intPhase Θ) J N).comp j).support) :
      |intPhase Θ v w| ≤ T * N := by
    have := norm_le_of_rad Θ (hJ i v hv) (rad_pow_comp_le _ J hJ N j w hw)
    rw [hT_def]
    push_cast at this
    linarith
  have hBern (N : ℕ) : T * N ≤ (1 + T) ^ N := by
    have := one_add_le_pow_of_two_add_nonneg (a := T) (by linarith) N
    nlinarith
  have hw1 (k l : (ι → ℤ) →₀ Matrix n n ℂ) : l1 (wconv 1 k l) ≤ l1 k * l1 l := by
    have := l1_wconv_le 1 k l 1 fun _ _ _ _ ↦ by simp
    linarith
  have hwθ (N : ℕ) (i j : Fin 3) : l1 (wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp i)
      ((KJet.pow (intPhase Θ) J N).comp j)) ≤
        T * N * (l1 (J.comp i) * l1 ((KJet.pow (intPhase Θ) J N).comp j)) :=
    l1_wconv_le _ _ _ _ fun v hv w hw ↦ by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hθ N i j v hv w hw
  have hwθ2 (N : ℕ) : l1 (wconv (fun v w ↦ -(intPhase Θ v w : ℂ) ^ 2 / 2) (J.comp 0)
      ((KJet.pow (intPhase Θ) J N).comp 0)) ≤
        (T * N) ^ 2 * (l1 (J.comp 0) * l1 ((KJet.pow (intPhase Θ) J N).comp 0)) :=
    l1_wconv_le _ _ _ _ fun v hv w hw ↦ by
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
      have h := hθ N 0 0 v hv w hw
      have h' : |intPhase Θ v w| ^ 2 ≤ (T * N) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      have : (0 : ℝ) ≤ |intPhase Θ v w| ^ 2 := by positivity
      linarith
  have hclaim (N : ℕ) : l1 ((KJet.pow (intPhase Θ) J N).comp 0) ≤ c * K ^ N ∧
      l1 ((KJet.pow (intPhase Θ) J N).comp 1) ≤ c * Λ ^ N ∧
      l1 ((KJet.pow (intPhase Θ) J N).comp 2) ≤ c * (Λ ^ 2) ^ N := by
    induction N with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [KJet.pow, KJet.one, KJet.comp, hc_def]
      · simp [KJet.pow, KJet.one, KJet.comp, l1, hc]
      · simp [KJet.pow, KJet.one, KJet.comp, l1, hc]
    | succ N ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      obtain ⟨p0, hp0_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 0) := ⟨_, rfl⟩
      obtain ⟨p1, hp1_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 1) := ⟨_, rfl⟩
      obtain ⟨p2, hp2_def⟩ : ∃ x, x = l1 ((KJet.pow (intPhase Θ) J N).comp 2) := ⟨_, rfl⟩
      rw [← hp0_def] at i0
      rw [← hp1_def] at i1
      rw [← hp2_def] at i2
      have hp0 : 0 ≤ p0 := hp0_def ▸ l1_nonneg _
      have hp1 : 0 ≤ p1 := hp1_def ▸ l1_nonneg _
      have hp2 : 0 ≤ p2 := hp2_def ▸ l1_nonneg _
      have hKN0 : 0 ≤ K ^ N := pow_nonneg hK N
      have hΛN0 : 0 ≤ Λ ^ N := pow_nonneg hΛ0 N
      have hKN : K ^ N ≤ Λ ^ N := pow_le_pow_left₀ hK hKΛ N
      have hTK : (1 + T) ^ N * K ^ N ≤ Λ ^ N := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hTKΛ N
      have hTK2 : (1 + T) ^ N * (1 + T) ^ N * K ^ N ≤ (Λ ^ 2) ^ N := by
        rw [← mul_pow, ← mul_pow, ← sq]
        exact pow_le_pow_left₀ (by positivity) hT2KΛ N
      have hΛΛ : Λ ≤ Λ ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left hΛ0 hΛ1
      have hΛN : Λ ^ N ≤ (Λ ^ 2) ^ N := pow_le_pow_left₀ hΛ0 hΛΛ N
      have h1T : (1 + T) ^ N * Λ ^ N ≤ (Λ ^ 2) ^ N := by
        rw [← mul_pow, sq]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1TΛ hΛ0) N
      have hBN := hBern N
      have hTN0 : 0 ≤ T * N := by positivity
      have h1TN : 0 ≤ (1 + T) ^ N := by positivity
      have hJ0 : l1 (J.comp 0) = a0 := ha0.symm
      have hJ1 : l1 (J.comp 1) = a1 := ha1.symm
      have hJ2 : l1 (J.comp 2) = a2 := ha2.symm
      have hP0 : l1 ((KJet.pow (intPhase Θ) J N).comp 0) = p0 := hp0_def.symm
      have hP1 : l1 ((KJet.pow (intPhase Θ) J N).comp 1) = p1 := hp1_def.symm
      have hP2 : l1 ((KJet.pow (intPhase Θ) J N).comp 2) = p2 := hp2_def.symm
      have hc0 : (KJet.pow (intPhase Θ) J (N + 1)).comp 0 =
          wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
      have hc1 : (KJet.pow (intPhase Θ) J (N + 1)).comp 1 =
          wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 1) +
            wconv 1 (J.comp 1) ((KJet.pow (intPhase Θ) J N).comp 0) +
            wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 0)
              ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
      have hc2 : (KJet.pow (intPhase Θ) J (N + 1)).comp 2 =
          wconv 1 (J.comp 0) ((KJet.pow (intPhase Θ) J N).comp 2) +
            wconv 1 (J.comp 1) ((KJet.pow (intPhase Θ) J N).comp 1) +
            wconv 1 (J.comp 2) ((KJet.pow (intPhase Θ) J N).comp 0) +
            wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 0)
              ((KJet.pow (intPhase Θ) J N).comp 1) +
            wconv (fun v w ↦ I * (intPhase Θ v w : ℂ)) (J.comp 1)
              ((KJet.pow (intPhase Θ) J N).comp 0) +
            wconv (fun v w ↦ -(intPhase Θ v w : ℂ) ^ 2 / 2) (J.comp 0)
              ((KJet.pow (intPhase Θ) J N).comp 0) := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hc0]
        refine (hw1 _ _).trans ?_
        rw [hJ0, hP0, pow_succ]
        have := mul_le_mul hK0 i0 hp0 hK
        linarith [this, show K * (c * K ^ N) = c * (K ^ N * K) by ring]
      · rw [hc1]
        refine (l1_add_le _ _).trans ?_
        refine (add_le_add (l1_add_le _ _) (hwθ N 0 0)).trans ?_
        refine (add_le_add (add_le_add (hw1 _ _) (hw1 _ _)) le_rfl).trans ?_
        rw [hJ0, hJ1, hP0, hP1, pow_succ]
        have e1 : a0 * p1 ≤ K * (c * Λ ^ N) := mul_le_mul hK0 i1 hp1 hK
        have e2 : a1 * p0 ≤ K * (c * Λ ^ N) :=
          mul_le_mul hK1 (i0.trans (mul_le_mul_of_nonneg_left hKN hc)) hp0 hK
        have e3 : T * N * (a0 * p0) ≤ (1 + T) ^ N * (K * (c * K ^ N)) :=
          mul_le_mul hBN (mul_le_mul hK0 i0 hp0 hK) (by positivity) h1TN
        have e3' : (1 + T) ^ N * (K * (c * K ^ N)) ≤ K * (c * Λ ^ N) := by
          have := mul_le_mul_of_nonneg_left hTK (mul_nonneg hK hc)
          linarith [this, show (1 + T) ^ N * (K * (c * K ^ N)) =
            K * c * ((1 + T) ^ N * K ^ N) by ring, show K * (c * Λ ^ N) = K * c * Λ ^ N by ring]
        have e4 : 3 * K * (c * Λ ^ N) ≤ Λ * (c * Λ ^ N) :=
          mul_le_mul_of_nonneg_right h3K (by positivity)
        linarith [e1, e2, e3, e3', e4, show Λ * (c * Λ ^ N) = c * (Λ ^ N * Λ) by ring]
      · rw [hc2]
        refine (l1_add₆_le _ _ _ _ _ _).trans ?_
        refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hw1 _ _)
          (hw1 _ _)) (hw1 _ _)) (hwθ N 0 1)) (hwθ N 1 0)) (hwθ2 N)).trans ?_
        rw [hJ0, hJ1, hJ2, hP0, hP1, hP2,
          show (Λ ^ 2) ^ (N + 1) = (Λ ^ 2) ^ N * Λ ^ 2 from pow_succ _ _]
        obtain ⟨X, hX_def⟩ : ∃ X, X = c * (Λ ^ 2) ^ N := ⟨_, rfl⟩
        have hX : 0 ≤ X := by rw [hX_def]; positivity
        have f1 : a0 * p2 ≤ K * X := hX_def ▸ mul_le_mul hK0 i2 hp2 hK
        have f2 : a1 * p1 ≤ K * X :=
          hX_def ▸ mul_le_mul hK1 (i1.trans (mul_le_mul_of_nonneg_left hΛN hc)) hp1 hK
        have f3 : a2 * p0 ≤ K * X :=
          hX_def ▸ mul_le_mul hK2 (i0.trans (mul_le_mul_of_nonneg_left (hKN.trans hΛN) hc))
            hp0 hK
        have f4 : T * N * (a0 * p1) ≤ K * X := by
          have g : T * N * (a0 * p1) ≤ (1 + T) ^ N * (K * (c * Λ ^ N)) :=
            mul_le_mul hBN (mul_le_mul hK0 i1 hp1 hK) (by positivity) h1TN
          have g' := mul_le_mul_of_nonneg_left h1T (mul_nonneg hK hc)
          rw [hX_def]
          linarith [g, g', show (1 + T) ^ N * (K * (c * Λ ^ N)) =
            K * c * ((1 + T) ^ N * Λ ^ N) by ring,
            show K * (c * (Λ ^ 2) ^ N) = K * c * (Λ ^ 2) ^ N by ring]
        have f5 : T * N * (a1 * p0) ≤ K * X := by
          have g : T * N * (a1 * p0) ≤ (1 + T) ^ N * (K * (c * K ^ N)) :=
            mul_le_mul hBN (mul_le_mul hK1 i0 hp0 hK) (by positivity) h1TN
          have g' := mul_le_mul_of_nonneg_left (hTK.trans hΛN) (mul_nonneg hK hc)
          rw [hX_def]
          linarith [g, g', show (1 + T) ^ N * (K * (c * K ^ N)) =
            K * c * ((1 + T) ^ N * K ^ N) by ring,
            show K * (c * (Λ ^ 2) ^ N) = K * c * (Λ ^ 2) ^ N by ring]
        have f6 : (T * N) ^ 2 * (a0 * p0) ≤ K * X := by
          have hsq : (T * N) ^ 2 ≤ (1 + T) ^ N * (1 + T) ^ N := by
            rw [sq]
            exact mul_le_mul hBN hBN hTN0 h1TN
          have g : (T * N) ^ 2 * (a0 * p0) ≤ (1 + T) ^ N * (1 + T) ^ N * (K * (c * K ^ N)) :=
            mul_le_mul hsq (mul_le_mul hK0 i0 hp0 hK) (by positivity) (by positivity)
          have g' := mul_le_mul_of_nonneg_left hTK2 (mul_nonneg hK hc)
          rw [hX_def]
          linarith [g, g', show (1 + T) ^ N * (1 + T) ^ N * (K * (c * K ^ N)) =
            K * c * ((1 + T) ^ N * (1 + T) ^ N * K ^ N) by ring,
            show K * (c * (Λ ^ 2) ^ N) = K * c * (Λ ^ 2) ^ N by ring]
        have f7 : 6 * K * X ≤ Λ ^ 2 * X := mul_le_mul_of_nonneg_right h6K hX
        have f8 : Λ ^ 2 * X = c * ((Λ ^ 2) ^ N * Λ ^ 2) := by rw [hX_def]; ring
        linarith [f1, f2, f3, f4, f5, f6, f7, f8]
  have hΛΛ : Λ ≤ Λ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hΛ0 hΛ1
  refine ⟨c, Λ ^ 2, hc, one_le_pow₀ hΛ1, fun N i ↦ ?_⟩
  obtain ⟨i0, i1, i2⟩ := hclaim N
  have hKN : K ^ N ≤ (Λ ^ 2) ^ N := pow_le_pow_left₀ hK (hKΛ.trans hΛΛ) N
  have hΛN : Λ ^ N ≤ (Λ ^ 2) ^ N := pow_le_pow_left₀ hΛ0 hΛΛ N
  fin_cases i
  · exact i0.trans (mul_le_mul_of_nonneg_left hKN hc)
  · exact i1.trans (mul_le_mul_of_nonneg_left hΛN hc)
  · exact i2


omit [Fintype ι] [DecidableEq ι] [Fintype n] in
theorem one_eval (s : ℝ) : (KJet.one : KJet ι n).eval s = Finsupp.single 0 1 := by
  simp [KJet.eval, KJet.one, KJet.comp, Fin.sum_univ_three]

omit [DecidableEq ι] in
/-- **The cubic remainder of the twisted powers**: if `h(s)` has the kernel jet `J` with a cubic
remainder in `ℓ¹`, the twisted powers `h(s)^{⋆_{sθ} N}` have the kernel jets `J^N` with cubic
remainders `≤ D L^N |s|³`. -/
theorem exists_l1_twistPow_sub_eval_le (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {M B : ℝ}
    (hM : ∀ s, |s| ≤ 1 → l1 (h s) ≤ M) (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3) :
    ∃ D L : ℝ, 0 ≤ D ∧ 1 ≤ L ∧ ∀ N s, |s| ≤ 1 →
      l1 (twistPow (s • intPhase Θ) (h s) N - (KJet.pow (intPhase Θ) J N).eval s) ≤
        D * L ^ N * |s| ^ 3 := by
  classical
  obtain ⟨D', L', hD', hL', hpow⟩ := exists_l1_pow_comp_le Θ J hJ
  obtain ⟨c, hc_def⟩ : ∃ c, c = l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K, K = ∑ i, l1 (J.comp i) := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T, T = (∑ a, ∑ b, |Θ a b|) * r * r := ⟨_, rfl⟩
  have hc : 0 ≤ c := hc_def ▸ l1_nonneg _
  have hK : 0 ≤ K := hK_def ▸ Finset.sum_nonneg fun i _ ↦ l1_nonneg _
  have hT : 0 ≤ T := by rw [hT_def]; positivity
  have hM0 : 0 ≤ M := (l1_nonneg _).trans (hM 0 (by simp))
  have hB0 : 0 ≤ B := by
    have := (l1_nonneg _).trans (hB 1 (by simp))
    simpa using this
  obtain ⟨lam, hlam_def⟩ : ∃ x, x = (M + 1) * ((1 + T) ^ 3 * L') * (K + 1) := ⟨_, rfl⟩
  have hT3 : 1 ≤ (1 + T) ^ 3 := one_le_pow₀ (by linarith)
  have hTL : 1 ≤ (1 + T) ^ 3 * L' := one_le_mul_of_one_le_of_one_le hT3 hL'
  have hlam1 : 1 ≤ lam := by
    rw [hlam_def]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hTL)
      (by linarith)
  have hlam0 : 0 ≤ lam := by linarith
  have hMlam : M ≤ lam := by
    rw [hlam_def]
    nlinarith [mul_le_mul_of_nonneg_left hTL (by linarith : (0 : ℝ) ≤ M + 1)]
  have hTLlam : (1 + T) ^ 3 * L' ≤ lam := by
    rw [hlam_def]
    have h1 : (1 + T) ^ 3 * L' ≤ (M + 1) * ((1 + T) ^ 3 * L') :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hKlam : K ≤ lam := by
    rw [hlam_def]
    have h1 : 1 ≤ (M + 1) * ((1 + T) ^ 3 * L') :=
      one_le_mul_of_one_le_of_one_le (by linarith) hTL
    nlinarith
  obtain ⟨E, hE_def⟩ : ∃ E, E = B * c + 12 * K * D' := ⟨_, rfl⟩
  have hE : 0 ≤ E := by rw [hE_def]; positivity
  refine ⟨E, 2 * lam, hE, by linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    intro s hs
    simp only [twistPow, KJet.pow, one_eval, sub_self]
    simp only [l1, Finsupp.support_zero, Finset.sum_empty, pow_zero, mul_one]
    positivity
  | succ N ih =>
    intro s hs
    have hrT := rad_twistPow_le (s • intPhase Θ) (h s) (hsupp s hs) N
    have hrP := rad_pow_comp_le (intPhase Θ) J hJ N
    set S : Finset (ι → ℤ) :=
      (h s).support ∪ Finset.univ.biUnion fun i ↦ (J.comp i).support
    set U : Finset (ι → ℤ) := (twistPow (s • intPhase Θ) (h s) N).support ∪
      Finset.univ.biUnion fun j ↦ ((KJet.pow (intPhase Θ) J N).comp j).support
    have hS : ∀ v ∈ S, rad v ≤ r := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · exact hsupp s hs v hv
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hv
        exact hJ i v hi
    have hU : ∀ w ∈ U, rad w ≤ N * r := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw | hw
      · exact hrT w hw
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hw
        exact hrP j w hj
    have hSJ : ∀ i, (J.comp i).support ⊆ S := fun i ↦
      (Finset.subset_biUnion_of_mem (fun i ↦ (J.comp i).support) (Finset.mem_univ i)).trans
        Finset.subset_union_right
    have hUP : ∀ j, ((KJet.pow (intPhase Θ) J N).comp j).support ⊆ U := fun j ↦
      (Finset.subset_biUnion_of_mem (fun j ↦ ((KJet.pow (intPhase Θ) J N).comp j).support)
        (Finset.mem_univ j)).trans Finset.subset_union_right
    have hΘ : ∀ v ∈ S, ∀ w ∈ U, |intPhase Θ v w| ≤ T * N := by
      intro v hv w hw
      have := norm_le_of_rad Θ (hS v hv) (hU w hw)
      rw [hT_def]
      push_cast at this
      linarith
    have step := l1_wconv_sub_eval_le Θ J (KJet.pow (intPhase Θ) J N) (h s)
      (twistPow (s • intPhase Θ) (h s) N) s hs S U Finset.subset_union_left hSJ
      Finset.subset_union_left hUP (T * N) hΘ
    have hlhs : twistPow (s • intPhase Θ) (h s) (N + 1) -
        (KJet.pow (intPhase Θ) J (N + 1)).eval s =
        wconv (phase (s • intPhase Θ)) (h s) (twistPow (s • intPhase Θ) (h s) N) -
          (KJet.mul (intPhase Θ) J (KJet.pow (intPhase Θ) J N)).eval s := rfl
    rw [hlhs]
    refine step.trans ?_
    -- the bounds of the three terms
    obtain ⟨R, hR_def⟩ : ∃ R, R = l1 (twistPow (s • intPhase Θ) (h s) N -
        (KJet.pow (intPhase Θ) J N).eval s) := ⟨_, rfl⟩
    have hR := hR_def ▸ ih s hs
    have hs3 : 0 ≤ |s| ^ 3 := by positivity
    have hTw : l1 (twistPow (s • intPhase Θ) (h s) N) ≤ c * lam ^ N := by
      refine (l1_twistPow_le _ _ N).trans ?_
      rw [← hc_def]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l1_nonneg _)
        ((hM s hs).trans hMlam) N) hc
    have hPsum : ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤ 3 * (D' * L' ^ N) := by
      rw [Fin.sum_univ_three]
      linarith [hpow N 0, hpow N 1, hpow N 2]
    have hBern : 1 + T * N ≤ (1 + T) ^ N := by
      have := one_add_le_pow_of_two_add_nonneg (a := T) (by linarith) N
      linarith [show (N : ℝ) * T = T * N by ring]
    have hBern3 : (1 + T * N) ^ 3 ≤ ((1 + T) ^ 3) ^ N := by
      calc (1 + T * N) ^ 3 ≤ ((1 + T) ^ N) ^ 3 := pow_le_pow_left₀ (by positivity) hBern 3
        _ = ((1 + T) ^ 3) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hTLN : ((1 + T) ^ 3) ^ N * L' ^ N ≤ lam ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hTLlam N
    have t1 : l1 (h s - J.eval s) * l1 (twistPow (s • intPhase Θ) (h s) N) ≤
        B * c * lam ^ N * |s| ^ 3 := by
      have := mul_le_mul (hB s hs) hTw (l1_nonneg _) (by positivity)
      linarith [this, show B * |s| ^ 3 * (c * lam ^ N) = B * c * lam ^ N * |s| ^ 3 by ring]
    have t2 : (∑ i, l1 (J.comp i)) * l1 (twistPow (s • intPhase Θ) (h s) N -
        (KJet.pow (intPhase Θ) J N).eval s) ≤ K * (E * (2 * lam) ^ N * |s| ^ 3) := by
      rw [← hK_def, ← hR_def]
      exact mul_le_mul_of_nonneg_left hR hK
    have t3 : 4 * (1 + T * N) ^ 3 * |s| ^ 3 * ((∑ i, l1 (J.comp i)) *
        ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j)) ≤
        12 * K * D' * lam ^ N * |s| ^ 3 := by
      rw [← hK_def]
      have a1 : K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j) ≤ K * (3 * (D' * L' ^ N)) :=
        mul_le_mul_of_nonneg_left hPsum hK
      have a2 : (1 + T * N) ^ 3 * (K * (3 * (D' * L' ^ N))) ≤
          ((1 + T) ^ 3) ^ N * (K * (3 * (D' * L' ^ N))) :=
        mul_le_mul_of_nonneg_right hBern3 (by positivity)
      have a3 : ((1 + T) ^ 3) ^ N * (K * (3 * (D' * L' ^ N))) ≤ lam ^ N * (3 * K * D') := by
        have := mul_le_mul_of_nonneg_right hTLN (by positivity : (0 : ℝ) ≤ 3 * K * D')
        linarith [this, show ((1 + T) ^ 3) ^ N * (K * (3 * (D' * L' ^ N))) =
          ((1 + T) ^ 3) ^ N * L' ^ N * (3 * K * D') by ring]
      have a0 : (1 + T * N) ^ 3 * (K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j)) ≤
          (1 + T * N) ^ 3 * (K * (3 * (D' * L' ^ N))) :=
        mul_le_mul_of_nonneg_left a1 (by positivity)
      have := mul_le_mul_of_nonneg_left (a0.trans (a2.trans a3)) (by positivity :
        (0 : ℝ) ≤ 4 * |s| ^ 3)
      linarith [this, show 4 * |s| ^ 3 * ((1 + T * N) ^ 3 *
        (K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j))) =
        4 * (1 + T * N) ^ 3 * |s| ^ 3 * (K * ∑ j, l1 ((KJet.pow (intPhase Θ) J N).comp j)) by
          ring, show 4 * |s| ^ 3 * (lam ^ N * (3 * K * D')) =
            12 * K * D' * lam ^ N * |s| ^ 3 by ring]
    have hfin : B * c * lam ^ N * |s| ^ 3 + K * (E * (2 * lam) ^ N * |s| ^ 3) +
        12 * K * D' * lam ^ N * |s| ^ 3 ≤ E * (2 * lam) ^ (N + 1) * |s| ^ 3 := by
      have hE' : B * c + 12 * K * D' = E := hE_def.symm
      have h2N : lam ^ N ≤ (2 * lam) ^ N := pow_le_pow_left₀ hlam0 (by linarith) N
      have key : lam ^ N + K * (2 * lam) ^ N ≤ (2 * lam) ^ (N + 1) := by
        have hKl : K * (2 * lam) ^ N ≤ lam * (2 * lam) ^ N :=
          mul_le_mul_of_nonneg_right hKlam (by positivity)
        have h1 : lam ^ N ≤ lam * (2 * lam) ^ N :=
          h2N.trans (le_mul_of_one_le_left (by positivity) hlam1)
        rw [pow_succ]
        linarith [hKl, h1, show (2 * lam) ^ N * (2 * lam) = 2 * (lam * (2 * lam) ^ N) by ring]
      have := mul_le_mul_of_nonneg_left key (mul_nonneg hE hs3)
      have e1 : B * c * lam ^ N * |s| ^ 3 + 12 * K * D' * lam ^ N * |s| ^ 3 =
          E * |s| ^ 3 * lam ^ N := by rw [← hE']; ring
      linarith [this, e1, show E * |s| ^ 3 * (lam ^ N + K * (2 * lam) ^ N) =
        E * |s| ^ 3 * lam ^ N + K * (E * (2 * lam) ^ N * |s| ^ 3) by ring,
        show E * |s| ^ 3 * (2 * lam) ^ (N + 1) = E * (2 * lam) ^ (N + 1) * |s| ^ 3 by ring]
    linarith [t1, t2, t3, hfin]


end Powers

/-! ### The heat trace per cell -/

section HeatTrace

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_apply_le_l2_opNorm (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  set x : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ≤ ‖A‖ := by
    have := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm x
    rwa [PiLp.norm_single, norm_one, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at this
  refine le_trans ?_ (le_trans (PiLp.norm_apply_le _ i) h1)
  have h2 := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℂ) A x) i
  rw [h2]
  simp [x, Matrix.mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
/-- `|tr k(0)| ≤ n ‖k‖₁`. -/
theorem norm_cellTrace_le (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    ‖cellTrace k‖ ≤ Fintype.card n * l1 k := by
  rw [cellTrace, Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖Matrix.diag (k 0) i‖ ≤ ∑ _i : n, ‖k 0‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm (k 0) i i
    _ = Fintype.card n * ‖k 0‖ := by simp
    _ ≤ Fintype.card n * l1 k :=
        mul_le_mul_of_nonneg_left (norm_apply_le_l1 k 0) (Nat.cast_nonneg _)

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem cellTrace_sub (k l : (ι → ℤ) →₀ Matrix n n ℂ) :
    cellTrace (k - l) = cellTrace k - cellTrace l := by
  simp [cellTrace, Matrix.trace_sub]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem cellTrace_eval (P : KJet ι n) (s : ℝ) :
    cellTrace (P.eval s) = ∑ i : Fin 3, (s : ℂ) ^ (i : ℕ) * cellTrace (P.comp i) := by
  simp [cellTrace, KJet.eval, Finsupp.finsetSum_apply, Matrix.trace_sum, Matrix.trace_smul]

open Nat in
/-- **The heat trace per cell** `τ(e^{-σ H}) = ∑_N (-σ)^N/N! τ(H^N)` of the operator `H` of a
reduced kernel (`op_twistPow`, `sum_op_apply_single_self`). -/
noncomputable def heatTrace (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (σ : ℝ) : ℂ :=
  ∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * cellTrace (twistPow θ k N)

open Nat in
/-- **The heat coefficients of a kernel jet**: `∑_N (-σ)^N/N! τ((J^N)_j)`, `j = 0, 1, 2`. -/
noncomputable def heatCoeff (Θ : ι → ι → ℝ) (J : KJet ι n) (σ : ℝ) (j : Fin 3) : ℂ :=
  ∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * cellTrace ((KJet.pow (intPhase Θ) J N).comp j)

open Nat in
theorem summable_exp_mul (σ L : ℝ) :
    Summable fun N : ℕ ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ)‖ * L ^ N := by
  have := Real.summable_pow_div_factorial (|σ| * L)
  refine this.congr fun N ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, mul_pow]
  simp only [Nat.abs_cast]
  ring

omit [DecidableEq ι] in
open Nat in
/-- **The heat trace per cell to second order, with a cubic remainder**: for a family `h(s)`
with kernel jet `J` (cubic remainder in `ℓ¹`, supports in a ball), the heat trace per cell of
the operator of phase `s θ` is `a₀ + a₁ s + a₂ s² + O(|s|³)`, `a_j = heatCoeff Θ J σ j`. -/
theorem exists_norm_heatTrace_sub_le (Θ : ι → ι → ℝ) (h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (h s).support, rad v ≤ r) {M B : ℝ}
    (hM : ∀ s, |s| ≤ 1 → l1 (h s) ≤ M) (hB : ∀ s, |s| ≤ 1 → l1 (h s - J.eval s) ≤ B * |s| ^ 3)
    (σ : ℝ) :
    ∃ C, ∀ s, |s| ≤ 1 → ‖heatTrace (s • intPhase Θ) (h s) σ -
      ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j‖ ≤ C * |s| ^ 3 := by
  classical
  obtain ⟨D, L, hD, hL, hrem⟩ := exists_l1_twistPow_sub_eval_le Θ h J hJ hsupp hM hB
  obtain ⟨D', L', hD', hL', hpow⟩ := exists_l1_pow_comp_le Θ J hJ
  set c : ℕ → ℂ := fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ)
  set nn : ℝ := (Fintype.card n : ℝ)
  have hnn : 0 ≤ nn := Nat.cast_nonneg _
  refine ⟨nn * D * ∑' N, ‖c N‖ * L ^ N, fun s hs ↦ ?_⟩
  have hM0 : 0 ≤ M := (l1_nonneg _).trans (hM 0 (by simp))
  -- summability of the three series
  have hsT : Summable fun N ↦ c N * cellTrace (twistPow (s • intPhase Θ) (h s) N) := by
    refine Summable.of_norm_bounded
      (g := fun N ↦ nn * l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) *
        (‖c N‖ * M ^ N)) ((summable_exp_mul σ M).mul_left _) fun N ↦ ?_
    rw [norm_mul]
    have h1 := norm_cellTrace_le (twistPow (s • intPhase Θ) (h s) N)
    have h2 := (l1_twistPow_le (s • intPhase Θ) (h s) N).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (l1_nonneg _) (hM s hs) N) (l1_nonneg _))
    calc ‖c N‖ * ‖cellTrace (twistPow (s • intPhase Θ) (h s) N)‖
        ≤ ‖c N‖ * (nn * (l1 (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) * M ^ N)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hnn))
            (norm_nonneg _)
      _ = _ := by ring
  have hsJ (j : Fin 3) : Summable fun N ↦ c N * cellTrace ((KJet.pow (intPhase Θ) J N).comp j) := by
    refine Summable.of_norm_bounded (g := fun N ↦ nn * D' * (‖c N‖ * L' ^ N))
      ((summable_exp_mul σ L').mul_left _) fun N ↦ ?_
    rw [norm_mul]
    calc ‖c N‖ * ‖cellTrace ((KJet.pow (intPhase Θ) J N).comp j)‖
        ≤ ‖c N‖ * (nn * (D' * L' ^ N)) :=
          mul_le_mul_of_nonneg_left ((norm_cellTrace_le _).trans
            (mul_le_mul_of_nonneg_left (hpow N j) hnn)) (norm_nonneg _)
      _ = _ := by ring
  -- the difference as one series
  have hdiff : heatTrace (s • intPhase Θ) (h s) σ -
      ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * heatCoeff Θ J σ j =
      ∑' N, c N * cellTrace (twistPow (s • intPhase Θ) (h s) N -
        (KJet.pow (intPhase Θ) J N).eval s) := by
    simp only [heatTrace, heatCoeff]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ ↦ ((hsJ j).mul_left _), ← hsT.tsum_sub
      (summable_sum fun j _ ↦ (hsJ j).mul_left _)]
    refine tsum_congr fun N ↦ ?_
    rw [cellTrace_sub, cellTrace_eval, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  have hsum : Summable fun N ↦ ‖c N‖ * (nn * (D * L ^ N * |s| ^ 3)) := by
    have := ((summable_exp_mul σ L).mul_left (nn * D * |s| ^ 3))
    refine this.congr fun N ↦ ?_
    ring
  refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun N ↦ norm_nonneg _) fun N ↦ ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_cellTrace_le _).trans
      (mul_le_mul_of_nonneg_left (hrem N s hs) hnn)) (norm_nonneg _)
  · refine (Summable.tsum_le_tsum (fun N ↦ ?_) ?_ hsum).trans (le_of_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_cellTrace_le _).trans
        (mul_le_mul_of_nonneg_left (hrem N s hs) hnn)) (norm_nonneg _)
    · exact hsum.of_nonneg_of_le (fun N ↦ norm_nonneg _) fun N ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_cellTrace_le _).trans
          (mul_le_mul_of_nonneg_left (hrem N s hs) hnn)) (norm_nonneg _)
    · rw [← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun N ↦ by ring

end HeatTrace

/-! ### The heat coefficients are Brillouin-zone averages of the functional calculus -/

section Symbol

open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
theorem norm_symb_le (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) : ‖symb k κ‖ ≤ l1 k := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  refine (norm_smul_le _ _).trans (le_of_eq ?_)
  rw [neg_mul, ← neg_mul, ← Complex.ofReal_neg, norm_exp_ofReal_mul_I, one_mul]

omit [DecidableEq ι] in
theorem norm_trace_le (A : Matrix n n ℂ) : ‖A.trace‖ ≤ Fintype.card n * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖Matrix.diag A i‖ ≤ ∑ _i : n, ‖A‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm A i i
    _ = Fintype.card n * ‖A‖ := by simp

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem continuous_symb (k : (ι → ℤ) →₀ Matrix n n ℂ) : Continuous (symb k) := by
  unfold symb symbOn
  exact continuous_finsetSum _ fun v _ ↦ continuous_monoSymbol v (k v)

open Nat in
/-- **The heat coefficients of a kernel jet are Brillouin-zone averages of the traced
functional calculus of `λ ↦ e^{-σλ}`**, if the symbol of the kernel of order zero is scalar. -/
theorem heatCoeff_eq_integral (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b)
    (ε : (ι → ℝ) → ℝ) (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (MagneticSymbol.pderiv a ε) κ (Pi.single c 1))
    (J : KJet ι n) (h₀ : ∀ κ, symb J.k₀ κ = (ε κ : ℂ) • 1) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) (σ : ℝ) (j : Fin 3) :
    heatCoeff Θ J σ j = ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, (![(MagneticSymbol.funCalc Θ ε (symb J.k₁) (symb J.k₂)
        (MagneticSymbol.Jet3.expNeg σ)).c₀, (MagneticSymbol.funCalc Θ ε (symb J.k₁) (symb J.k₂)
          (MagneticSymbol.Jet3.expNeg σ)).c₁, (MagneticSymbol.funCalc Θ ε (symb J.k₁)
            (symb J.k₂) (MagneticSymbol.Jet3.expNeg σ)).c₂] j κ).trace := by
  obtain ⟨D', L', hD', hL', hpow⟩ := exists_l1_pow_comp_le Θ J hJ
  set c : ℕ → ℂ := fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ)
  set F := MagneticSymbol.funCalc Θ ε (symb J.k₁) (symb J.k₂) with hF
  -- the symbol of the kernels of the powers
  have hsymb (N : ℕ) (κ : ι → ℝ) : symb ((KJet.pow (intPhase Θ) J N).comp j) κ =
      ![(F (MagneticSymbol.Jet3.powJ N)).c₀, (F (MagneticSymbol.Jet3.powJ N)).c₁,
        (F (MagneticSymbol.Jet3.powJ N)).c₂] j κ := by
    have := KJet.symb_pow Θ hΘ ε hε hε' J h₀ N
    fin_cases j
    · exact congrFun (congrArg MagneticSymbol.Jet.c₀ this) κ
    · exact congrFun (congrArg MagneticSymbol.Jet.c₁ this) κ
    · exact congrFun (congrArg MagneticSymbol.Jet.c₂ this) κ
  -- pointwise sums
  have hlim (κ : ι → ℝ) : HasSum (fun N ↦ c N * (symb ((KJet.pow (intPhase Θ) J N).comp j) κ).trace)
      (![(F (MagneticSymbol.Jet3.expNeg σ)).c₀, (F (MagneticSymbol.Jet3.expNeg σ)).c₁,
        (F (MagneticSymbol.Jet3.expNeg σ)).c₂] j κ).trace := by
    obtain ⟨h0, h1, h2⟩ := MagneticSymbol.hasSum_funCalc_powJ Θ ε (symb J.k₁) (symb J.k₂) σ κ
    have htr := fun {f : ℕ → Matrix n n ℂ} {a : Matrix n n ℂ} (hf : HasSum f a) ↦
      hf.mapL (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
    simp_rw [hsymb]
    fin_cases j
    · refine (htr h0).congr_fun fun N ↦ ?_
      simp [c, hF]
    · refine (htr h1).congr_fun fun N ↦ ?_
      simp [c, hF]
    · refine (htr h2).congr_fun fun N ↦ ?_
      simp [c, hF]
  have : IsFiniteMeasure (volume.restrict (brillouinZone ι)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_brillouinZone.measure_lt_top⟩
  have hint := hasSum_integral_of_dominated_convergence (μ := volume.restrict (brillouinZone ι))
    (F := fun N κ ↦ c N * (symb ((KJet.pow (intPhase Θ) J N).comp j) κ).trace)
    (bound := fun N _ ↦ ‖c N‖ * (Fintype.card n * (D' * L' ^ N)))
    (fun N ↦ ((continuous_const.mul (continuous_symb _).matrix_trace)).aestronglyMeasurable)
    (fun N ↦ Filter.Eventually.of_forall fun κ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_trace_le _).trans (mul_le_mul_of_nonneg_left
        ((norm_symb_le _ κ).trans (hpow N j)) (Nat.cast_nonneg _))) (norm_nonneg _))
    (Filter.Eventually.of_forall fun κ ↦ ((summable_exp_mul σ L').mul_left
      (Fintype.card n * D')).congr fun N ↦ by ring)
    (integrable_const _)
    (Filter.Eventually.of_forall hlim)
  rw [← hint.tsum_eq, heatCoeff, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [integral_const_mul, ← integral_brillouinZone_symb]
  ring

end Symbol

/-! ### Proper time: the logarithmic determinant from the heat coefficients -/

section ProperTime

open MeasureTheory Set Filter MagneticSymbol
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

theorem re_trace_funCalc_expNeg_c₂ (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) (σ : ℝ)
    (κ : ι → ℝ) :
    (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ (Jet3.expNeg σ)).c₂ κ)).re =
      Real.exp (-(σ * latticeLaplaceSymbol κ)) * (-σ * (Matrix.trace (H₂ κ)).re +
        σ ^ 2 / 2 * (Matrix.trace (H₁ κ * H₁ κ)).re + Fintype.card n *
          (σ ^ 3 / 6 * curvS θ latticeLaplaceSymbol κ -
            σ ^ 2 / 4 * curvR θ latticeLaplaceSymbol κ)) := by
  simp only [funCalc, curvatureTerm, Jet3.expNeg, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Complex.sub_re, Complex.add_re, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.natCast_re, Complex.natCast_im, mul_zero]
  ring

omit [DecidableEq ι] in
theorem integrableOn_heat (P : (ι → ℝ) → ℝ) (hP : Continuous P) (k : ℕ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun σ ↦ σ ^ k * Real.exp (-(m * σ)) *
      ∫ κ in brillouinZone ι, Real.exp (-(σ * latticeLaplaceSymbol κ)) * P κ) (Ioi 0) := by
  have h := (integrable_brillouinZone_prod hP k hm).integral_prod_right
  refine h.congr (Eventually.of_forall fun σ ↦ ?_)
  simp only [Function.uncurry_apply_pair]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
  simp only
  rw [show -((latticeLaplaceSymbol κ + m) * σ) = -(m * σ) + -(σ * latticeLaplaceSymbol κ) by
    ring, Real.exp_add]
  ring

omit [DecidableEq ι] in
theorem integrableOn_div_pow (P : (ι → ℝ) → ℝ) (hP : Continuous P) (j : ℕ) {m : ℝ}
    (hm : 0 < m) : IntegrableOn (fun κ ↦ P κ / (latticeLaplaceSymbol κ + m) ^ j)
      (brillouinZone ι) := by
  refine ContinuousOn.integrableOn_compact isCompact_brillouinZone ?_
  refine (hP.div (continuous_latticeLaplaceSymbol.add continuous_const |>.pow j)
    fun κ ↦ ?_).continuousOn
  exact pow_ne_zero _ (add_pos_of_nonneg_of_pos (latticeLaplaceSymbol_nonneg κ) hm).ne'

omit [DecidableEq ι] in
theorem integrableOn_exp_mul (P : (ι → ℝ) → ℝ) (hP : Continuous P) (σ : ℝ) :
    IntegrableOn (fun κ ↦ Real.exp (-(σ * latticeLaplaceSymbol κ)) * P κ)
      (brillouinZone ι) :=
  ContinuousOn.integrableOn_compact isCompact_brillouinZone
    ((Real.continuous_exp.comp (continuous_const.mul
      continuous_latticeLaplaceSymbol).neg).mul hP).continuousOn

theorem integral_lin4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (c₁ c₂ c₃ c₄ : ℝ) :
    ∫ a, (c₁ * f₁ a + c₂ * f₂ a + c₃ * f₃ a + c₄ * f₄ a) ∂μ =
      c₁ * ∫ a, f₁ a ∂μ + c₂ * ∫ a, f₂ a ∂μ + c₃ * ∫ a, f₃ a ∂μ + c₄ * ∫ a, f₄ a ∂μ := by
  have hA : Integrable (fun a ↦ c₁ * f₁ a + c₂ * f₂ a + c₃ * f₃ a) μ :=
    ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)
  have hB : Integrable (fun a ↦ c₁ * f₁ a + c₂ * f₂ a) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add hA (h₄.const_mul c₄), integral_add hB (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **The proper-time representation of the logarithmic determinant coefficient**: `logDetCoeff`
is `-∫_0^∞ σ⁻¹ e^{-mσ} a₂(σ) dσ`, `a₂(σ)` the Brillouin-zone average of the traced coefficient
of degree two of `e^{-σλ}(H)_⋆`. -/
theorem logDetCoeff_eq_properTime (θ : ι → ι → ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ) {m : ℝ}
    (hm : 0 < m) (h₂ : Continuous fun κ ↦ (Matrix.trace (H₂ κ)).re)
    (h₁ : Continuous fun κ ↦ (Matrix.trace (H₁ κ * H₁ κ)).re)
    (hS : Continuous (curvS θ latticeLaplaceSymbol))
    (hR : Continuous (curvR θ latticeLaplaceSymbol)) :
    logDetCoeff θ H₁ H₂ m = -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
      (((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
        (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ (Jet3.expNeg σ)).c₂ κ)).re) := by
  set P₁ := fun κ ↦ (Matrix.trace (H₂ κ)).re
  set P₂ := fun κ ↦ (Matrix.trace (H₁ κ * H₁ κ)).re
  set P₃ := curvS θ latticeLaplaceSymbol
  set P₄ := curvR θ latticeLaplaceSymbol
  set nn : ℝ := (Fintype.card n : ℝ)
  set A : ((ι → ℝ) → ℝ) → ℝ → ℝ := fun P σ ↦
    ∫ κ in brillouinZone ι, Real.exp (-(σ * latticeLaplaceSymbol κ)) * P κ
  have e1 := integral_brillouinZone_div_pow_eq h₂ (le_refl 1) hm
  have e2 := integral_brillouinZone_div_pow_eq h₁ (by norm_num : 1 ≤ 2) hm
  have e3 := integral_brillouinZone_div_pow_eq hS (by norm_num : 1 ≤ 3) hm
  have e4 := integral_brillouinZone_div_pow_eq hR (by norm_num : 1 ≤ 2) hm
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one,
    show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at e1 e2 e3 e4
  -- the left side
  have hL : logDetCoeff θ H₁ H₂ m = ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ((∫ σ in Ioi (0 : ℝ), Real.exp (-(m * σ)) * A P₁ σ) +
        (-(1 / 2)) * (∫ σ in Ioi (0 : ℝ), σ * Real.exp (-(m * σ)) * A P₂ σ) +
          (-(nn / 6)) * (∫ σ in Ioi (0 : ℝ), σ ^ 2 * Real.exp (-(m * σ)) * A P₃ σ) +
            (nn / 4) * (∫ σ in Ioi (0 : ℝ), σ * Real.exp (-(m * σ)) * A P₄ σ)) := by
    rw [logDetCoeff]
    simp_rw [re_trace_funCalc_log_c₂]
    congr 1
    have i1 := integrableOn_div_pow P₁ h₂ 1 hm
    have i2 := integrableOn_div_pow P₂ h₁ 2 hm
    have i3 := integrableOn_div_pow P₃ hS 3 hm
    have i4 := integrableOn_div_pow P₄ hR 2 hm
    simp only [pow_one] at i1
    rw [integral_congr_ae (g := fun κ ↦ 1 * (P₁ κ / (latticeLaplaceSymbol κ + m)) +
        (-(1 / 2)) * (P₂ κ / (latticeLaplaceSymbol κ + m) ^ 2) +
          (-(nn / 3)) * (P₃ κ / (latticeLaplaceSymbol κ + m) ^ 3) +
            (nn / 4) * (P₄ κ / (latticeLaplaceSymbol κ + m) ^ 2))
      (Eventually.of_forall fun κ ↦ by simp only [P₁, P₂, P₃, P₄]; field_simp; ring),
      integral_lin4 i1 i2 i3 i4, e1, e2, e3, e4]
    simp only [A]
    ring
  rw [hL]
  -- the right side
  have hpt : ∀ σ ∈ Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) *
      (((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι,
        (Matrix.trace ((funCalc θ latticeLaplaceSymbol H₁ H₂ (Jet3.expNeg σ)).c₂ κ)).re) =
      -(((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (1 * (Real.exp (-(m * σ)) * A P₁ σ) +
        (-(1 / 2)) * (σ * Real.exp (-(m * σ)) * A P₂ σ) +
          (-(nn / 6)) * (σ ^ 2 * Real.exp (-(m * σ)) * A P₃ σ) +
            (nn / 4) * (σ * Real.exp (-(m * σ)) * A P₄ σ))) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := (mem_Ioi.1 hσ).ne'
    simp_rw [re_trace_funCalc_expNeg_c₂]
    have j1 := integrableOn_exp_mul P₁ h₂ σ
    have j2 := integrableOn_exp_mul P₂ h₁ σ
    have j3 := integrableOn_exp_mul P₃ hS σ
    have j4 := integrableOn_exp_mul P₄ hR σ
    rw [integral_congr_ae (g := fun κ ↦ (-σ) * (Real.exp (-(σ * latticeLaplaceSymbol κ)) * P₁ κ) +
        (σ ^ 2 / 2) * (Real.exp (-(σ * latticeLaplaceSymbol κ)) * P₂ κ) +
          (nn * σ ^ 3 / 6) * (Real.exp (-(σ * latticeLaplaceSymbol κ)) * P₃ κ) +
            (-(nn * σ ^ 2 / 4)) * (Real.exp (-(σ * latticeLaplaceSymbol κ)) * P₄ κ))
      (Eventually.of_forall fun κ ↦ by simp only [P₁, P₂, P₃, P₄]; ring),
      integral_lin4 j1 j2 j3 j4]
    simp only [A]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg, neg_neg, integral_const_mul]
  congr 1
  have k1 := integrableOn_heat P₁ h₂ 0 hm
  have k2 := integrableOn_heat P₂ h₁ 1 hm
  have k3 := integrableOn_heat P₃ hS 2 hm
  have k4 := integrableOn_heat P₄ hR 1 hm
  simp only [pow_zero, one_mul, pow_one] at k1 k2 k4
  rw [integral_lin4 k1 k2 k3 k4]
  simp only [A, one_mul]

theorem continuous_curvS_latticeLaplaceSymbol (θ : ι → ι → ℝ) :
    Continuous (curvS θ (latticeLaplaceSymbol (ι := ι))) := by
  have : curvS θ (latticeLaplaceSymbol (ι := ι)) = fun κ ↦ 8 * ∑ a, ∑ b, ∑ d, θ a b * θ a d *
      (Real.cos (κ a) * Real.sin (κ b) * Real.sin (κ d)) :=
    funext (curvS_latticeLaplaceSymbol θ)
  rw [this]
  fun_prop

theorem continuous_curvR_latticeLaplaceSymbol (θ : ι → ι → ℝ) :
    Continuous (curvR θ (latticeLaplaceSymbol (ι := ι))) := by
  have : curvR θ (latticeLaplaceSymbol (ι := ι)) = fun κ ↦ 4 * ∑ a, ∑ b, θ a b * θ a b *
      (Real.cos (κ a) * Real.cos (κ b)) :=
    funext (curvR_latticeLaplaceSymbol θ)
  rw [this]
  fun_prop

/-- **The logarithmic determinant coefficient of a kernel jet is the proper-time transform of
the heat coefficient of degree two of the heat trace per cell**: for a kernel jet `J` whose
kernel of order zero has the symbol `ε · 1` of the lattice Laplacian,
`logDetCoeff Θ (symb J.k₁) (symb J.k₂) m = -∫_0^∞ σ⁻¹ e^{-mσ} Re a₂(σ) dσ`, `a₂ = heatCoeff Θ J ·
2` the coefficient of `s²` of the heat trace per cell (`exists_norm_heatTrace_sub_le`). -/
theorem logDetCoeff_eq_properTime_heatCoeff (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b)
    (J : KJet ι n) (h₀ : ∀ κ, symb J.k₀ κ = (latticeLaplaceSymbol κ : ℂ) • 1) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) {m : ℝ} (hm : 0 < m) :
    logDetCoeff Θ (symb J.k₁) (symb J.k₂) m =
      -∫ σ in Ioi (0 : ℝ), σ⁻¹ * Real.exp (-(m * σ)) * (heatCoeff Θ J σ 2).re := by
  have hε : ∀ κ (a : ι), LineDifferentiableAt ℝ latticeLaplaceSymbol κ (Pi.single a 1) :=
    fun κ a ↦ (hasLineDerivAt_latticeLaplaceSymbol κ a).lineDifferentiableAt
  have hε' : ∀ κ (a c : ι), LineDifferentiableAt ℝ (pderiv a latticeLaplaceSymbol) κ
      (Pi.single c 1) :=
    fun κ a c ↦ (hasLineDerivAt_pderiv_latticeLaplaceSymbol κ a c).lineDifferentiableAt
  have h₂ : Continuous fun κ ↦ (Matrix.trace (symb J.k₂ κ)).re :=
    Complex.continuous_re.comp (continuous_symb _).matrix_trace
  have h₁ : Continuous fun κ ↦ (Matrix.trace (symb J.k₁ κ * symb J.k₁ κ)).re :=
    Complex.continuous_re.comp ((continuous_symb _).mul (continuous_symb _)).matrix_trace
  rw [logDetCoeff_eq_properTime Θ _ _ hm h₂ h₁ (continuous_curvS_latticeLaplaceSymbol Θ)
    (continuous_curvR_latticeLaplaceSymbol Θ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  congr 1
  rw [heatCoeff_eq_integral Θ hΘ latticeLaplaceSymbol hε hε' J h₀ hJ σ 2]
  simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hcont : Continuous fun κ ↦ ((funCalc Θ latticeLaplaceSymbol (symb J.k₁) (symb J.k₂)
      (Jet3.expNeg σ)).c₂ κ).trace := by
    have : (fun κ ↦ ((funCalc Θ latticeLaplaceSymbol (symb J.k₁) (symb J.k₂)
        (Jet3.expNeg σ)).c₂ κ).trace) = fun κ ↦ ((((Jet3.expNeg σ).f₁ (latticeLaplaceSymbol κ) :
          ℂ) • symb J.k₂ κ + ((Jet3.expNeg σ).f₂ (latticeLaplaceSymbol κ) : ℂ) •
            ((1 / 2 : ℂ) • (symb J.k₁ κ * symb J.k₁ κ) -
              ((curvR Θ latticeLaplaceSymbol κ / 4 : ℝ) : ℂ) • 1) +
          ((Jet3.expNeg σ).f₃ (latticeLaplaceSymbol κ) : ℂ) •
            (-(((curvS Θ latticeLaplaceSymbol κ / 6 : ℝ) : ℂ) • 1))).trace) :=
      funext fun κ ↦ by rw [funCalc_c₂_eq]
    rw [this]
    have hS := continuous_curvS_latticeLaplaceSymbol Θ
    have hR := continuous_curvR_latticeLaplaceSymbol Θ
    have hl := continuous_latticeLaplaceSymbol (ι := ι)
    have hs1 := continuous_symb J.k₁
    have hs2 := continuous_symb J.k₂
    simp only [Jet3.expNeg]
    fun_prop
  have hint : MeasureTheory.Integrable (fun κ ↦ ((funCalc Θ latticeLaplaceSymbol (symb J.k₁)
      (symb J.k₂) (Jet3.expNeg σ)).c₂ κ).trace) (volume.restrict (brillouinZone ι)) :=
    hcont.continuousOn.integrableOn_compact isCompact_brillouinZone
  rw [show ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ =
      (((2 * Real.pi) ^ Fintype.card ι)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul]
  congr 1
  exact integral_re hint

end ProperTime

end MagneticKernel
