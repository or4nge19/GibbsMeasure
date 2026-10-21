/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticKernel
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeResolvent

/-!
# The twisted convolution of finitely supported reduced kernels

A finitely supported reduced kernel `k : G →₀ Matrix n n ℂ` defines the covariant operator
`op θ k = ∑_v mono θ v (k v)`. By `mono_mono` the composition of two such operators is the
operator of the **twisted convolution** `(k ⋆_θ l)(u) = ∑_{v + w = u} e^{iθ(v,w)} k(v) l(w)`
(`wconv (phase θ)`), and the diagonal block of `op θ k` at every site is `k 0`: the **trace per
cell** of `op θ k` is `tr k(0)` (`cellTrace`).

* `op_wconv_phase`: `op θ (k ⋆_θ l) = op θ k ∘ op θ l`; `op_twistPow`: the operator of the
  twisted power `k^{⋆N}` (`twistPow`) is `(op θ k)^N`.
* `op_apply_single_self`, `sum_op_apply_single_self`: the diagonal block of `op θ k` at every
  site is `k 0`, of trace `cellTrace k`.
* `integral_brillouinZone_symb`: **the trace per cell is the Brillouin-zone average of the
  traced symbol** `symb k κ = ∑_v e^{-iκ·v} k(v)`.

On `ℤ^ι`, for the phase `s θ`, `θ = intPhase Θ`, a reduced kernel depending on `s` has a
**kernel jet** `k₀ + s k₁ + s² k₂` (`KJet`); the twisted convolution of kernels induces a product
of kernel jets truncated at `s³` (`KJet.mul`):

* `KJet.symb_mul`: **the symbol of the product of kernel jets is the truncated star product of
  the symbols** (`MagneticSymbol.star`).
* `KJet.symb_pow`: if the symbol of `h` is `ε + H₁ + H₂` with `ε` scalar, the symbol of the
  `N`-th power is the functional calculus of `λ ↦ λ^N` (`MagneticSymbol.funCalc`,
  `MagneticSymbol.Jet3.powJ`).
* `MagneticSymbol.hasSum_funCalc_powJ`: **`∑_N (-σ)^N/N! (λ^N)(H)_⋆ = e^{-σλ}(H)_⋆`**,
  coefficient by coefficient.

Searched: Mathlib at the pin (`AddMonoidAlgebra` is the untwisted convolution; no twisted group
algebras of `ℤ^d`, no magnetic translations or noncommutative tori).
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped Matrix ComplexConjugate

namespace MagneticSymbol.Jet3

/-- The function `λ ↦ λ^N` with its first three derivatives. -/
noncomputable def powJ (N : ℕ) : Jet3 :=
  ⟨fun x ↦ x ^ N, fun x ↦ N * x ^ (N - 1), fun x ↦ ((N * (N - 1) : ℕ) : ℝ) * x ^ (N - 2),
    fun x ↦ ((N * (N - 1) * (N - 2) : ℕ) : ℝ) * x ^ (N - 3)⟩

theorem hasDerivs_powJ (N : ℕ) (s : Set ℝ) : (powJ N).HasDerivs s := by
  intro x _
  simp only [powJ]
  refine ⟨hasDerivAt_pow N x, ?_, ?_⟩
  · rcases N with _ | N
    · simpa using hasDerivAt_const x (0 : ℝ)
    · convert (hasDerivAt_pow N x).const_mul ((N + 1 : ℕ) : ℝ) using 1
      · simp
      · rcases N with _ | N
        · simp
        · simp only [Nat.add_sub_cancel, show N + 1 + 1 - 2 = N by omega]
          push_cast
          ring
  · rcases N with _ | _ | N
    · simpa using hasDerivAt_const x (0 : ℝ)
    · simpa using hasDerivAt_const x (0 : ℝ)
    · convert (hasDerivAt_pow N x).const_mul (((N + 2) * (N + 1) : ℕ) : ℝ) using 1
      · funext y
        simp only [show N + 1 + 1 - 1 = N + 1 by omega, show N + 1 + 1 - 2 = N by omega]
      · rcases N with _ | N
        · simp
        · simp only [show N + 1 + 1 + 1 - 1 = N + 2 by omega,
            show N + 1 + 1 + 1 - 2 = N + 1 by omega, show N + 1 + 1 + 1 - 3 = N by omega,
            Nat.add_sub_cancel]
          push_cast
          ring

/-- `λ · λ^N = λ^{N+1}`, with the derivatives. -/
theorem mul_addConst_powJ (N : ℕ) (x : ℝ) :
    ((addConst 0).mul (powJ N)).f₀ x = (powJ (N + 1)).f₀ x ∧
      ((addConst 0).mul (powJ N)).f₁ x = (powJ (N + 1)).f₁ x ∧
      ((addConst 0).mul (powJ N)).f₂ x = (powJ (N + 1)).f₂ x ∧
      ((addConst 0).mul (powJ N)).f₃ x = (powJ (N + 1)).f₃ x := by
  simp only [mul, addConst, powJ, add_zero, zero_mul, one_mul]
  rcases N with _ | _ | _ | N
  · norm_num
  · refine ⟨by ring, by norm_num; ring, by norm_num, by norm_num⟩
  · refine ⟨by ring, by norm_num; ring, by norm_num; ring, by norm_num⟩
  · refine ⟨by ring, ?_, ?_, ?_⟩
    · simp only [show N + 1 + 1 + 1 - 1 = N + 2 by omega,
        show N + 1 + 1 + 1 + 1 - 1 = N + 3 by omega]
      push_cast
      ring
    · simp only [show N + 1 + 1 + 1 - 1 = N + 2 by omega, show N + 1 + 1 + 1 - 2 = N + 1 by omega,
        show N + 1 + 1 + 1 + 1 - 2 = N + 2 by omega, show N + 1 + 1 + 1 + 1 - 1 = N + 3 by omega]
      push_cast
      ring
    · simp only [show N + 1 + 1 + 1 - 2 = N + 1 by omega, show N + 1 + 1 + 1 - 3 = N by omega,
        show N + 1 + 1 + 1 + 1 - 3 = N + 1 by omega, show N + 1 + 1 + 1 + 1 - 1 = N + 3 by omega,
        show N + 1 + 1 + 1 + 1 - 2 = N + 2 by omega, show N + 1 + 1 + 1 - 1 = N + 2 by omega]
      push_cast
      ring

open Nat in
theorem hasSum_of_nat_add {f : ℕ → ℝ} {g : ℝ} (k : ℕ) (h₀ : ∀ i < k, f i = 0)
    (h : HasSum (fun N ↦ f (N + k)) g) : HasSum f g := by
  have := (hasSum_nat_add_iff k).mp h
  rwa [Finset.sum_eq_zero (fun i hi ↦ h₀ i (Finset.mem_range.1 hi)), add_zero] at this

open Nat in
theorem hasSum_exp_neg_mul (σ x : ℝ) :
    HasSum (fun N ↦ (-σ) ^ N / N ! * x ^ N) (Real.exp (-(σ * x))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(σ * x))
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun N ↦ ?_
  rw [neg_mul_eq_neg_mul, mul_pow]
  ring

open Nat in
/-- **The exponential series of the power jets**: `∑_N (-σ)^N/N! (λ^N)^{(j)} = (e^{-σλ})^{(j)}`,
`j = 0, 1, 2, 3`. -/
theorem hasSum_powJ (σ x : ℝ) :
    HasSum (fun N ↦ (-σ) ^ N / N ! * (powJ N).f₀ x) ((expNeg σ).f₀ x) ∧
      HasSum (fun N ↦ (-σ) ^ N / N ! * (powJ N).f₁ x) ((expNeg σ).f₁ x) ∧
      HasSum (fun N ↦ (-σ) ^ N / N ! * (powJ N).f₂ x) ((expNeg σ).f₂ x) ∧
      HasSum (fun N ↦ (-σ) ^ N / N ! * (powJ N).f₃ x) ((expNeg σ).f₃ x) := by
  have h := hasSum_exp_neg_mul σ x
  refine ⟨h, ?_, ?_, ?_⟩
  · refine hasSum_of_nat_add 1 (fun i hi ↦ by
      rw [show i = 0 by omega]; simp [powJ]) ?_
    refine (h.mul_left (-σ)).congr_fun fun N ↦ ?_
    simp only [powJ, Nat.add_sub_cancel, factorial_succ]
    push_cast
    field_simp
    ring
  · refine hasSum_of_nat_add 2 (fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [powJ]) ?_
    refine (h.mul_left (σ ^ 2)).congr_fun fun N ↦ ?_
    simp only [powJ, Nat.add_sub_cancel, factorial_succ, show N + 2 - 1 = N + 1 by omega]
    push_cast
    field_simp
    ring
  · refine hasSum_of_nat_add 3 (fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [powJ]) ?_
    refine (h.mul_left (-σ ^ 3)).congr_fun fun N ↦ ?_
    simp only [powJ, Nat.add_sub_cancel, factorial_succ, show N + 3 - 1 = N + 2 by omega,
      show N + 3 - 2 = N + 1 by omega]
    push_cast
    field_simp
    ring

end MagneticSymbol.Jet3

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → A)

/-- The coefficient of degree two of the functional calculus is linear in the derivatives
`φ', φ'', φ'''` at `ε`. -/
theorem funCalc_c₂_eq (φ : Jet3) (κ : ι → ℝ) :
    (funCalc θ ε H₁ H₂ φ).c₂ κ = (φ.f₁ (ε κ) : ℂ) • H₂ κ +
      (φ.f₂ (ε κ) : ℂ) • ((1 / 2 : ℂ) • (H₁ κ * H₁ κ) - ((curvR θ ε κ / 4 : ℝ) : ℂ) • 1) +
        (φ.f₃ (ε κ) : ℂ) • (-(((curvS θ ε κ / 6 : ℝ) : ℂ) • 1)) := by
  simp only [funCalc, curvatureTerm]
  push_cast
  module

open Nat in
/-- **The exponential series of the functional calculus**:
`∑_N (-σ)^N/N! (λ^N)(H)_⋆ = e^{-σλ}(H)_⋆`, coefficient by coefficient. -/
theorem hasSum_funCalc_powJ (σ : ℝ) (κ : ι → ℝ) :
    HasSum (fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) • (funCalc θ ε H₁ H₂ (Jet3.powJ N)).c₀ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₀ κ) ∧
      HasSum (fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) • (funCalc θ ε H₁ H₂ (Jet3.powJ N)).c₁ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₁ κ) ∧
      HasSum (fun N ↦ (((-σ) ^ N / N ! : ℝ) : ℂ) • (funCalc θ ε H₁ H₂ (Jet3.powJ N)).c₂ κ)
        ((funCalc θ ε H₁ H₂ (Jet3.expNeg σ)).c₂ κ) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Jet3.hasSum_powJ σ (ε κ)
  have c (f : ℕ → ℝ) (a : ℝ) (hf : HasSum f a) (M : A) :
      HasSum (fun N ↦ ((f N : ℝ) : ℂ) • M) ((a : ℂ) • M) :=
    (Complex.hasSum_ofReal.mpr hf).smul_const M
  refine ⟨?_, ?_, ?_⟩
  · refine (c _ _ h₀ 1).congr_fun fun N ↦ ?_
    simp only [funCalc, smul_smul, Complex.ofReal_mul]
  · refine (c _ _ h₁ (H₁ κ)).congr_fun fun N ↦ ?_
    simp only [funCalc, smul_smul, Complex.ofReal_mul]
  · simp only [funCalc_c₂_eq]
    refine (((c _ _ h₁ (H₂ κ)).add (c _ _ h₂ _)).add (c _ _ h₃ _)).congr_fun fun N ↦ ?_
    simp only [smul_add, smul_smul, Complex.ofReal_mul]

end MagneticSymbol

namespace MagneticKernel

/-! ### The weighted convolution -/

section Convolution

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n]

/-- **The weighted convolution** `(k ⋆_g l)(u) = ∑_{v + w = u} g(v, w) k(v) l(w)` of two
finitely supported reduced kernels. -/
noncomputable def wconv (g : G → G → ℂ) (k l : G →₀ Matrix n n ℂ) : G →₀ Matrix n n ℂ :=
  k.sum fun v A ↦ l.sum fun w B ↦ Finsupp.single (v + w) (g v w • (A * B))

theorem wconv_apply [DecidableEq G] (g : G → G → ℂ) (k l : G →₀ Matrix n n ℂ) (u : G) :
    wconv g k l u = ∑ v ∈ k.support, ∑ w ∈ l.support,
      if v + w = u then g v w • (k v * l w) else 0 := by
  simp only [wconv, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The diagonal reduced kernel `A δ_0`. -/
noncomputable def diagKernel (A : Matrix n n ℂ) : G →₀ Matrix n n ℂ :=
  Finsupp.single 0 A

/-- **The trace per cell** `tr k(0)` of the operator of a reduced kernel. -/
def cellTrace (k : G →₀ Matrix n n ℂ) : ℂ :=
  (k 0).trace

variable (θ : G →+ G →+ ℝ)

/-- **The operator of a finitely supported reduced kernel**: `op θ k = ∑_v mono θ v (k v)`. -/
noncomputable def op (k : G →₀ Matrix n n ℂ) (c : G → n → ℂ) : G → n → ℂ :=
  k.sum fun v A ↦ mono θ v A c

theorem mono_zero_left (v : G) (c : G → n → ℂ) : mono θ v (0 : Matrix n n ℂ) c = 0 := by
  funext x
  simp [mono]

theorem mono_add_right (v : G) (A : Matrix n n ℂ) (c d : G → n → ℂ) :
    mono θ v A (c + d) = mono θ v A c + mono θ v A d := by
  funext x
  simp [mono, Matrix.mulVec_add, smul_add]

theorem mono_sum_right {β : Type*} (s : Finset β) (v : G) (A : Matrix n n ℂ)
    (c : β → G → n → ℂ) : mono θ v A (∑ i ∈ s, c i) = ∑ i ∈ s, mono θ v A (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; funext x; simp [mono]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mono_add_right, ih]

theorem op_single (v : G) (A : Matrix n n ℂ) (c : G → n → ℂ) :
    op θ (Finsupp.single v A) c = mono θ v A c :=
  Finsupp.sum_single_index (mono_zero_left θ v c)

theorem op_add (k l : G →₀ Matrix n n ℂ) (c : G → n → ℂ) :
    op θ (k + l) c = op θ k c + op θ l c :=
  Finsupp.sum_add_index' (fun v ↦ mono_zero_left θ v c) fun v A B ↦ mono_add (θ := θ) v A B c

theorem op_finset_sum {β : Type*} (s : Finset β) (k : β → G →₀ Matrix n n ℂ)
    (c : G → n → ℂ) : op θ (∑ i ∈ s, k i) c = ∑ i ∈ s, op θ (k i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, op_add, ih]

/-- **The operator of a twisted convolution is the composition of the operators**:
`op θ (k ⋆_θ l) = op θ k ∘ op θ l`, for alternating `θ`. -/
theorem op_wconv_phase (hθ : ∀ x, θ x x = 0) (k l : G →₀ Matrix n n ℂ) (c : G → n → ℂ) :
    op θ (wconv (phase θ) k l) c = op θ k (op θ l c) := by
  rw [wconv, Finsupp.sum, op_finset_sum]
  conv_rhs => rw [op, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.sum, op_finset_sum, op, Finsupp.sum, mono_sum_right]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [op_single, mono_mono hθ]

/-- **The diagonal block of the operator of a reduced kernel is `k 0`** at every site. -/
theorem op_apply_single_self [DecidableEq G] [DecidableEq n] (hθ : ∀ x, θ x x = 0)
    (k : G →₀ Matrix n n ℂ) (x : G) (i j : n) :
    op θ k (fun y ↦ if y = x then Pi.single j 1 else 0) x i = k 0 i j := by
  simp only [op, Finsupp.sum, Finset.sum_apply, mono, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · simp [phase, hθ, Matrix.mulVec, dotProduct, Pi.single_apply]
  · intro v _ hv
    simp [hv]
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- **The trace of the diagonal block of the operator is the trace per cell.** -/
theorem sum_op_apply_single_self [DecidableEq G] [DecidableEq n] (hθ : ∀ x, θ x x = 0)
    (k : G →₀ Matrix n n ℂ) (x : G) :
    ∑ j, op θ k (fun y ↦ if y = x then Pi.single j 1 else 0) x j = cellTrace k := by
  simp only [op_apply_single_self θ hθ, cellTrace, Matrix.trace, Matrix.diag]

/-- **The twisted powers** `k^{⋆N}` of a reduced kernel. -/
noncomputable def twistPow [DecidableEq n] (k : G →₀ Matrix n n ℂ) : ℕ → G →₀ Matrix n n ℂ
  | 0 => Finsupp.single 0 1
  | N + 1 => wconv (phase θ) k (twistPow k N)

theorem op_single_zero_one [DecidableEq n] (hθ : ∀ x, θ x x = 0) (c : G → n → ℂ) :
    op θ (Finsupp.single 0 (1 : Matrix n n ℂ)) c = c := by
  rw [op_single]
  funext x
  simp [mono, phase, hθ]

/-- **The operator of the `N`-th twisted power is the `N`-th power of the operator.** -/
theorem op_twistPow [DecidableEq n] (hθ : ∀ x, θ x x = 0) (k : G →₀ Matrix n n ℂ) (N : ℕ)
    (c : G → n → ℂ) : op θ (twistPow θ k N) c = (op θ k)^[N] c := by
  induction N generalizing c with
  | zero => exact op_single_zero_one θ hθ c
  | succ N ih =>
    rw [twistPow, op_wconv_phase θ hθ, ih, Function.iterate_succ_apply']

end Convolution

/-! ### Symbols -/

section Symbol

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The symbol `∑_{v ∈ S} e^{-iκ·v} k(v)` of a finite family of monomials. -/
noncomputable def symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) :
    Matrix n n ℂ :=
  ∑ v ∈ S, monoSymbol v (k v) κ

/-- **The symbol of a finitely supported reduced kernel** `∑_v e^{-iκ·v} k(v)`. -/
noncomputable def symb (k : (ι → ℤ) →₀ Matrix n n ℂ) : (ι → ℝ) → Matrix n n ℂ :=
  symbOn k.support k

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem monoSymbol_smul (v : ι → ℤ) (z : ℂ) (A : Matrix n n ℂ) (κ : ι → ℝ) :
    monoSymbol v (z • A) κ = z • monoSymbol v A κ := by
  simp only [monoSymbol, smul_comm z]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem monoSymbol_zero_right (v : ι → ℤ) (κ : ι → ℝ) :
    monoSymbol v (0 : Matrix n n ℂ) κ = 0 := by
  simp [monoSymbol]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem monoSymbol_add_right (v : ι → ℤ) (A B : Matrix n n ℂ) (κ : ι → ℝ) :
    monoSymbol v (A + B) κ = monoSymbol v A κ + monoSymbol v B κ := by
  simp [monoSymbol, smul_add]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_eq_sum (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb k κ = k.sum fun v A ↦ monoSymbol v A κ :=
  rfl

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_single (v : ι → ℤ) (A : Matrix n n ℂ) (κ : ι → ℝ) :
    symb (Finsupp.single v A) κ = monoSymbol v A κ := by
  rw [symb_eq_sum, Finsupp.sum_single_index (h := fun v A ↦ monoSymbol v A κ)
    (monoSymbol_zero_right v κ)]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_add (k l : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb (k + l) κ = symb k κ + symb l κ := by
  simp only [symb_eq_sum]
  exact Finsupp.sum_add_index' (fun v ↦ monoSymbol_zero_right v κ)
    fun v A B ↦ monoSymbol_add_right v A B κ

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symb_finset_sum {β : Type*} (s : Finset β) (k : β → (ι → ℤ) →₀ Matrix n n ℂ)
    (κ : ι → ℝ) : symb (∑ i ∈ s, k i) κ = ∑ i ∈ s, symb (k i) κ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symb, symbOn]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, symb_add, ih]

omit [DecidableEq ι] [DecidableEq n] in
/-- **The symbol of a weighted convolution.** -/
theorem symb_wconv (g : (ι → ℤ) → (ι → ℤ) → ℂ) (k l : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ) :
    symb (wconv g k l) κ = ∑ v ∈ k.support, ∑ w ∈ l.support,
      g v w • (monoSymbol v (k v) κ * monoSymbol w (l w) κ) := by
  rw [wconv, Finsupp.sum, symb_finset_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.sum, symb_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [symb_single, monoSymbol_smul, monoSymbol_mul]

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem continuous_monoSymbol (v : ι → ℤ) (A : Matrix n n ℂ) : Continuous (monoSymbol v A) := by
  unfold monoSymbol dotInt
  fun_prop

omit [DecidableEq ι] [DecidableEq n] in
/-- **The trace per cell is the Brillouin-zone average of the traced symbol.** -/
theorem integral_brillouinZone_symb (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, (symb k κ).trace =
      cellTrace k := by
  classical
  have hint (v : ι → ℤ) : Integrable (fun κ ↦ (monoSymbol v (k v) κ).trace)
      (volume.restrict (brillouinZone ι)) :=
    (continuous_monoSymbol v (k v)).matrix_trace.continuousOn.integrableOn_compact
      isCompact_brillouinZone
  simp only [symb, symbOn, Matrix.trace_sum]
  rw [integral_finsetSum _ fun v _ ↦ hint v, Finset.mul_sum]
  simp_rw [integral_brillouinZone_monoSymbol]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [cellTrace, Finsupp.notMem_support_iff.1 h, Matrix.trace_zero]

/-- The line derivative of a symbol: `∂_a ∑_v e^{-iκ·v} k(v) = ∑_v (-i v_a) e^{-iκ·v} k(v)`. -/
theorem hasLineDerivAt_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ)
    (a : ι) : HasLineDerivAt ℝ (symbOn S k)
      (symbOn S (fun v ↦ (-(v a : ℂ) * I) • k v) κ) κ (Pi.single a 1) := by
  unfold HasLineDerivAt symbOn
  simp_rw [monoSymbol_smul]
  exact HasDerivAt.fun_sum fun v _ ↦ hasLineDerivAt_monoSymbol v (k v) κ a

theorem pderiv_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (a : ι) :
    MagneticSymbol.pderiv a (symbOn S k) = symbOn S (fun v ↦ (-(v a : ℂ) * I) • k v) :=
  funext fun κ ↦ MagneticSymbol.pderiv_eq (hasLineDerivAt_symbOn S k κ a)

theorem lineDifferentiableAt_symbOn (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ)
    (κ : ι → ℝ) (a : ι) : LineDifferentiableAt ℝ (symbOn S k) κ (Pi.single a 1) :=
  (hasLineDerivAt_symbOn S k κ a).lineDifferentiableAt

omit [DecidableEq ι] [DecidableEq n] in
theorem symbOn_mul_symbOn (S T : Finset (ι → ℤ)) (k l : (ι → ℤ) → Matrix n n ℂ)
    (κ : ι → ℝ) : symbOn S k κ * symbOn T l κ =
      ∑ v ∈ S, ∑ w ∈ T, monoSymbol v (k v) κ * monoSymbol w (l w) κ := by
  rw [symbOn, symbOn, Finset.sum_mul_sum]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem sum_sum_sum_sum_smul_comm {α β γ δ M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s : Finset α) (t : Finset β) (S : Finset γ) (T : Finset δ) (g : α → β → γ → δ → ℂ)
    (Z : γ → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ v ∈ S, ∑ w ∈ T, g a b v w • Z v w =
      ∑ v ∈ S, ∑ w ∈ T, (∑ a ∈ s, ∑ b ∈ t, g a b v w) • Z v w := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ v ∈ S, ∑ w ∈ T, g a b v w • Z v w
      = ∑ a ∈ s, ∑ v ∈ S, ∑ b ∈ t, ∑ w ∈ T, g a b v w • Z v w :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s, ∑ v ∈ S, ∑ w ∈ T, ∑ b ∈ t, g a b v w • Z v w :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ v ∈ S, ∑ a ∈ s, ∑ w ∈ T, ∑ b ∈ t, g a b v w • Z v w := Finset.sum_comm
    _ = ∑ v ∈ S, ∑ w ∈ T, ∑ a ∈ s, ∑ b ∈ t, g a b v w • Z v w :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

theorem pderiv_symbOn_apply (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ) (a : ι)
    (κ : ι → ℝ) : MagneticSymbol.pderiv a (symbOn S k) κ =
      ∑ v ∈ S, (-(v a : ℂ) * I) • monoSymbol v (k v) κ := by
  rw [pderiv_symbOn, symbOn]
  simp_rw [monoSymbol_smul]

theorem pderiv_pderiv_symbOn_apply (S : Finset (ι → ℤ)) (k : (ι → ℤ) → Matrix n n ℂ)
    (a c : ι) (κ : ι → ℝ) :
    MagneticSymbol.pderiv c (MagneticSymbol.pderiv a (symbOn S k)) κ =
      ∑ v ∈ S, ((-(v a : ℂ) * I) * (-(v c : ℂ) * I)) • monoSymbol v (k v) κ := by
  rw [pderiv_symbOn, pderiv_symbOn, symbOn]
  simp_rw [monoSymbol_smul, smul_smul]
  exact Finset.sum_congr rfl fun v _ ↦ by ring_nf

/-- **The first-order term of the star product of two symbols** is the symbol of the
convolution weighted by `-θ(v, w)`. -/
theorem sum_pderiv_mul_pderiv_symbOn (Θ : ι → ι → ℝ) (S T : Finset (ι → ℤ))
    (k l : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) :
    ∑ a, ∑ b, (Θ a b : ℂ) • (MagneticSymbol.pderiv a (symbOn S k) κ *
      MagneticSymbol.pderiv b (symbOn T l) κ) =
    ∑ v ∈ S, ∑ w ∈ T, (-(intPhase Θ v w : ℂ)) •
      (monoSymbol v (k v) κ * monoSymbol w (l w) κ) := by
  simp_rw [pderiv_symbOn_apply, Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum,
    smul_smul]
  rw [sum_sum_sum_sum_smul_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [intPhase_apply]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The second-order term of the star product of two symbols** is the symbol of the
convolution weighted by `θ(v, w)²`. -/
theorem sum_pderiv₂_mul_pderiv₂_symbOn (Θ : ι → ι → ℝ) (S T : Finset (ι → ℤ))
    (k l : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ((Θ a b * Θ c d : ℝ) : ℂ) •
      (MagneticSymbol.pderiv c (MagneticSymbol.pderiv a (symbOn S k)) κ *
        MagneticSymbol.pderiv d (MagneticSymbol.pderiv b (symbOn T l)) κ) =
    ∑ v ∈ S, ∑ w ∈ T, ((intPhase Θ v w : ℂ) ^ 2) •
      (monoSymbol v (k v) κ * monoSymbol w (l w) κ) := by
  simp_rw [pderiv_pderiv_symbOn_apply, Finset.sum_mul_sum, smul_mul_smul_comm,
    Finset.smul_sum, smul_smul]
  have hin (a b : ι) : ∑ c, ∑ d, ∑ v ∈ S, ∑ w ∈ T, (((Θ a b * Θ c d : ℝ) : ℂ) *
      ((-(v a : ℂ) * I) * (-(v c : ℂ) * I) * ((-(w b : ℂ) * I) * (-(w d : ℂ) * I)))) •
        (monoSymbol v (k v) κ * monoSymbol w (l w) κ) =
      ∑ v ∈ S, ∑ w ∈ T, (∑ c, ∑ d, ((Θ a b * Θ c d : ℝ) : ℂ) *
        ((-(v a : ℂ) * I) * (-(v c : ℂ) * I) * ((-(w b : ℂ) * I) * (-(w d : ℂ) * I)))) •
          (monoSymbol v (k v) κ * monoSymbol w (l w) κ) :=
    sum_sum_sum_sum_smul_comm _ _ _ _ _ _
  simp_rw [hin]
  rw [sum_sum_sum_sum_smul_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [intPhase_apply, sq]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  ring_nf
  rw [Complex.I_pow_four]
  ring

/-! ### Kernel jets -/

/-- **A kernel jet** `k₀ + s k₁ + s² k₂`: reduced kernels of the orders `0, 1, 2` in `s`. -/
structure KJet (ι n : Type*) where
  /-- The kernel of order zero. -/
  k₀ : (ι → ℤ) →₀ Matrix n n ℂ
  /-- The kernel of order one. -/
  k₁ : (ι → ℤ) →₀ Matrix n n ℂ
  /-- The kernel of order two. -/
  k₂ : (ι → ℤ) →₀ Matrix n n ℂ

namespace KJet

/-- **The product of kernel jets** induced by the twisted convolution of phase `s θ`,
truncated at `s³`: `e^{isθ} = 1 + isθ - s²θ²/2 + O(s³)`. -/
noncomputable def mul (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k l : KJet ι n) : KJet ι n where
  k₀ := wconv 1 k.k₀ l.k₀
  k₁ := wconv 1 k.k₀ l.k₁ + wconv 1 k.k₁ l.k₀ + wconv (fun v w ↦ I * θ v w) k.k₀ l.k₀
  k₂ := wconv 1 k.k₀ l.k₂ + wconv 1 k.k₁ l.k₁ + wconv 1 k.k₂ l.k₀ +
    wconv (fun v w ↦ I * θ v w) k.k₀ l.k₁ + wconv (fun v w ↦ I * θ v w) k.k₁ l.k₀ +
    wconv (fun v w ↦ -(θ v w : ℂ) ^ 2 / 2) k.k₀ l.k₀

/-- The symbol of a kernel jet. -/
noncomputable def symb (k : KJet ι n) : MagneticSymbol.Jet ι (Matrix n n ℂ) :=
  ⟨MagneticKernel.symb k.k₀, MagneticKernel.symb k.k₁, MagneticKernel.symb k.k₂⟩

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem neg_I_smul_sum (S T : Finset (ι → ℤ)) (g : (ι → ℤ) → (ι → ℤ) → ℂ)
    (Z : (ι → ℤ) → (ι → ℤ) → Matrix n n ℂ) :
    -(I • ∑ v ∈ S, ∑ w ∈ T, (-g v w) • Z v w) = ∑ v ∈ S, ∑ w ∈ T, (I * g v w) • Z v w := by
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

/-- **The symbol of the product of kernel jets is the truncated star product of the
symbols.** -/
theorem symb_mul (Θ : ι → ι → ℝ) (k l : KJet ι n) :
    (mul (intPhase Θ) k l).symb = MagneticSymbol.star Θ k.symb l.symb := by
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · simp only [symb, mul, MagneticSymbol.star, symb_wconv, Pi.one_apply, one_smul]
    rw [MagneticKernel.symb, MagneticKernel.symb, symbOn_mul_symbOn]
  · simp only [symb, mul, MagneticSymbol.star, symb_add, symb_wconv, Pi.one_apply, one_smul]
    simp only [MagneticKernel.symb]
    rw [sum_pderiv_mul_pderiv_symbOn, symbOn_mul_symbOn, symbOn_mul_symbOn, sub_eq_add_neg,
      neg_I_smul_sum]
  · simp only [symb, mul, MagneticSymbol.star, symb_add, symb_wconv, Pi.one_apply, one_smul]
    simp only [MagneticKernel.symb]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [sum_pderiv_mul_pderiv_symbOn, sum_pderiv_mul_pderiv_symbOn,
      sum_pderiv₂_mul_pderiv₂_symbOn, symbOn_mul_symbOn, symbOn_mul_symbOn, symbOn_mul_symbOn]
    have h₂ : ∑ v ∈ k.k₀.support, ∑ w ∈ l.k₀.support, (-(intPhase Θ v w : ℂ) ^ 2 / 2) •
        (monoSymbol v (k.k₀ v) κ * monoSymbol w (l.k₀ w) κ) =
        -((1 / 2 : ℂ) • ∑ v ∈ k.k₀.support, ∑ w ∈ l.k₀.support, ((intPhase Θ v w : ℂ) ^ 2) •
          (monoSymbol v (k.k₀ v) κ * monoSymbol w (l.k₀ w) κ)) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [smul_smul, ← neg_smul]
      congr 1
      ring
    rw [h₂, ← neg_I_smul_sum, ← neg_I_smul_sum]
    abel

/-- The unit kernel jet `δ_0`. -/
noncomputable def one : KJet ι n :=
  ⟨Finsupp.single 0 1, 0, 0⟩

/-- **The powers of a kernel jet** under the product of phase `θ`. -/
noncomputable def pow (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (h : KJet ι n) : ℕ → KJet ι n
  | 0 => one
  | N + 1 => mul θ h (pow θ h N)

omit [DecidableEq ι] [Fintype n] in
theorem symb_one : (one : KJet ι n).symb = ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩ := by
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · simp [symb, one, symb_single, monoSymbol, dotInt]
  · simp [symb, one, MagneticKernel.symb, symbOn]
  · simp [symb, one, MagneticKernel.symb, symbOn]

/-- **The symbol of the `N`-th power of a kernel jet is the functional calculus of `λ ↦ λ^N`**,
if the symbol of the kernel of order zero is scalar, `ε · 1`. -/
theorem symb_pow (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b) (ε : (ι → ℝ) → ℝ)
    (hε : ∀ κ a, LineDifferentiableAt ℝ ε κ (Pi.single a 1))
    (hε' : ∀ κ a c, LineDifferentiableAt ℝ (MagneticSymbol.pderiv a ε) κ (Pi.single c 1))
    (h : KJet ι n) (h₀ : ∀ κ, MagneticKernel.symb h.k₀ κ = (ε κ : ℂ) • 1) (N : ℕ) :
    (pow (intPhase Θ) h N).symb = MagneticSymbol.funCalc Θ ε (MagneticKernel.symb h.k₁)
      (MagneticKernel.symb h.k₂) (MagneticSymbol.Jet3.powJ N) := by
  induction N with
  | zero =>
    rw [pow, symb_one]
    refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ <;>
      simp [MagneticSymbol.funCalc, MagneticSymbol.Jet3.powJ, MagneticSymbol.curvatureTerm]
  | succ N ih =>
    have hs : h.symb = MagneticSymbol.funCalc Θ ε (MagneticKernel.symb h.k₁)
        (MagneticKernel.symb h.k₂) (MagneticSymbol.Jet3.addConst 0) := by
      rw [MagneticSymbol.funCalc_addConst_zero]
      refine MagneticSymbol.Jet.ext ?_ rfl rfl
      exact funext h₀
    have hH : ∀ κ a, LineDifferentiableAt ℝ (MagneticKernel.symb h.k₁) κ (Pi.single a 1) :=
      fun κ a ↦ lineDifferentiableAt_symbOn _ _ κ a
    rw [pow, symb_mul, ih, hs, MagneticSymbol.star_funCalc hΘ hε hε' hH
      (MagneticSymbol.Jet3.hasDerivs_addConst 0 _) (MagneticSymbol.Jet3.hasDerivs_powJ N _)]
    exact MagneticSymbol.funCalc_congr Θ ε _ _ fun κ ↦
      MagneticSymbol.Jet3.mul_addConst_powJ N (ε κ)

end KJet


end Symbol

end MagneticKernel
