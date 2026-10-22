/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticLogDet

/-!
# Twisted powers of a sum of monomials as sums over words

For a reduced kernel `k = ∑_m δ_{v_m} A_m` (a finite family of monomials), the twisted powers are
sums over the words `w : Fin N → K` (`twistPow_sum_single`):

`k^{⋆N} = ∑_w δ_{v_{w₀} + ⋯ + v_{w_{N-1}}} (∏_k e^{iθ(v_{w_k}, v_{w_{k+1}} + ⋯ + v_{w_{N-1}})})
  A_{w₀} ⋯ A_{w_{N-1}}`,

so the trace per cell of `k^{⋆N}` is the sum over the closed words
(`cellTrace_twistPow_sum_single`).
The phase of a word is `e^{i ∑_{k < l} θ(v_{w_k}, v_{w_l})}` (`wordPhase_eq_exp`).
-/

@[expose] public section

open Complex Finset
open scoped Matrix

namespace MagneticKernel

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}

/-- The total displacement `v_{w₀} + ⋯ + v_{w_{N-1}}` of a word. -/
def wordSum (v : K → G) {N : ℕ} (w : Fin N → K) : G :=
  ∑ i, v (w i)

/-- **The phase of a word**: `∏_k e^{iθ(v_{w_k}, v_{w_{k+1}} + ⋯ + v_{w_{N-1}})}`. -/
noncomputable def wordPhase (θ : G →+ G →+ ℝ) (v : K → G) : {N : ℕ} → (Fin N → K) → ℂ
  | 0, _ => 1
  | _ + 1, w => phase θ (v (w 0)) (wordSum v (Fin.tail w)) * wordPhase θ v (Fin.tail w)

/-- The matrix product `A_{w₀} ⋯ A_{w_{N-1}}` of a word. -/
def wordProd (A : K → Matrix n n ℂ) : {N : ℕ} → (Fin N → K) → Matrix n n ℂ
  | 0, _ => 1
  | _ + 1, w => A (w 0) * wordProd A (Fin.tail w)

omit [DecidableEq n] in
theorem wconv_single_single (g : G → G → ℂ) (v w : G) (A B : Matrix n n ℂ) :
    wconv g (Finsupp.single v A) (Finsupp.single w B) =
      Finsupp.single (v + w) (g v w • (A * B)) := by
  unfold wconv
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

omit [DecidableEq n] in
theorem wconv_finset_sum_left {β : Type*} (g : G → G → ℂ) (s : Finset β)
    (k : β → G →₀ Matrix n n ℂ) (l : G →₀ Matrix n n ℂ) :
    wconv g (∑ b ∈ s, k b) l = ∑ b ∈ s, wconv g (k b) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [wconv]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, wconv_add_left, ih]

omit [DecidableEq n] in
theorem wconv_finset_sum_right {β : Type*} (g : G → G → ℂ) (s : Finset β)
    (k : G →₀ Matrix n n ℂ) (l : β → G →₀ Matrix n n ℂ) :
    wconv g k (∑ b ∈ s, l b) = ∑ b ∈ s, wconv g k (l b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold wconv
    simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, wconv_add_right, ih]

variable [Fintype K]

omit [Fintype K] in
theorem wordSum_cons (v : K → G) {N : ℕ} (m : K) (w : Fin N → K) :
    wordSum v (Fin.cons m w : Fin (N + 1) → K) = v m + wordSum v w := by
  simp [wordSum, Fin.sum_univ_succ]

/-- **The twisted powers of a sum of monomials are sums over words.** -/
theorem twistPow_sum_single (θ : G →+ G →+ ℝ) (v : K → G) (A : K → Matrix n n ℂ) (N : ℕ) :
    twistPow θ (∑ m, Finsupp.single (v m) (A m)) N =
      ∑ w : Fin N → K, Finsupp.single (wordSum v w) (wordPhase θ v w • wordProd A w) := by
  induction N with
  | zero =>
    rw [Fintype.sum_eq_single (fun i ↦ i.elim0) (fun w hw ↦ absurd (funext fun i ↦ i.elim0) hw)]
    simp [twistPow, wordSum, wordPhase, wordProd]
  | succ N ih =>
    rw [twistPow, ih, wconv_finset_sum_left]
    simp_rw [wconv_finset_sum_right, wconv_single_single]
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    change _ = Finsupp.single (wordSum v (Fin.cons m w : Fin (N + 1) → K))
      (wordPhase θ v (Fin.cons m w : Fin (N + 1) → K) • wordProd A (Fin.cons m w : Fin (N + 1) → K))
    rw [wordSum_cons]
    congr 1
    simp only [wordPhase, wordProd, Fin.cons_zero, Fin.tail_cons, mul_smul_comm, smul_smul]

omit [DecidableEq n] in
theorem cellTrace_finset_sum_single {β : Type*} (s : Finset β) (u : β → G)
    (X : β → Matrix n n ℂ) [DecidableEq G] :
    cellTrace (∑ b ∈ s, Finsupp.single (u b) (X b)) =
      ∑ b ∈ s, if u b = 0 then (X b).trace else 0 := by
  simp only [cellTrace, Finsupp.finsetSum_apply, Finsupp.single_apply, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp

/-- **The trace per cell of a twisted power of a sum of monomials** is the sum over the closed
words of the phase times the trace of the product. -/
theorem cellTrace_twistPow_sum_single [DecidableEq G] (θ : G →+ G →+ ℝ) (v : K → G)
    (A : K → Matrix n n ℂ) (N : ℕ) :
    cellTrace (twistPow θ (∑ m, Finsupp.single (v m) (A m)) N) =
      ∑ w : Fin N → K, if wordSum v w = 0 then wordPhase θ v w * (wordProd A w).trace else 0 := by
  rw [twistPow_sum_single, cellTrace_finset_sum_single]
  simp only [Matrix.trace_smul, smul_eq_mul]

/-- The double sum `∑_{k < l} θ(v_{w_k}, v_{w_l})` of a word. -/
def wordArea (θ : G →+ G →+ ℝ) (v : K → G) : {N : ℕ} → (Fin N → K) → ℝ
  | 0, _ => 0
  | _ + 1, w => θ (v (w 0)) (wordSum v (Fin.tail w)) + wordArea θ v (Fin.tail w)

omit [Fintype K] in
/-- **The phase of a word is `e^{i ∑_{k < l} θ(v_{w_k}, v_{w_l})}`.** -/
theorem wordPhase_eq_exp (θ : G →+ G →+ ℝ) (v : K → G) {N : ℕ} (w : Fin N → K) :
    wordPhase θ v w = exp ((wordArea θ v w : ℂ) * I) := by
  induction N with
  | zero => simp [wordPhase, wordArea]
  | succ N ih =>
    rw [wordPhase, wordArea, ih, phase, ← Complex.exp_add]
    push_cast
    ring_nf

end MagneticKernel
