/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The Hessian of `log det` as a power series in the traces

For a two-parameter family of matrices `X(z, z')` with `‖X(0, 0)‖ < |c|` (in the `ℓ^∞` operator
norm, the maximal row sum), the mixed second derivative of `log det (c + X)` at `0` is the
resolvent expression `tr (A⁻¹ X₂) - tr (A⁻¹ X₁' A⁻¹ X₁)`, `A = c + X(0, 0)`, and it is also the
sum of the mixed second derivatives of the traces of the powers,
`∑_N (-1)^{N+1} / (N c^N) ∂_{z'} ∂_z tr X^N`: the logarithmic series
`log det (c + X) = n log c + ∑_N (-1)^{N+1} tr X^N / (N c^N)` differentiated term by term at the
point, without any bound away from it.

* `HasDerivAt.matrix_trace`, `HasDerivAt.matrix_mul`, `HasDerivAt.matrix_inv`,
  `HasDerivAt.matrix_pow`, `HasDerivAt.matrix_trace_pow`: derivatives of traces, (rectangular)
  products, inverses and powers of matrix curves (`(T⁻¹)' = -T⁻¹ T' T⁻¹`,
  `(T^N)' = ∑_i T^i T' T^{N-1-i}`, `(tr T^N)' = N tr (T^{N-1} T')`).
* `hasDerivAt_deriv_matrix_trace_pow`: the mixed second derivative of `tr X^N`.
* `Matrix.hasSum_logDet_hessian`: **the series of these second derivatives sums to the
  resolvent expression** (Neumann series and their Cauchy product).
* `hasDerivAt_deriv_log_det`: **the mixed second derivative of `log (u det (c + X))` is the
  resolvent expression**, for any unit `u` putting `u det A` in the slit plane (so that only
  `det A ≠ 0` matters for `log |det|`).
* `hasDerivAt_deriv_re_of_complex`: the real mixed second derivative of the real part of a
  function holomorphic in each variable.

## Searches

Mathlib `d13f23b7`: `HasDerivAt.mul` (normed algebras; matrices through the `ℓ^∞` operator norm,
whose topology is the product topology), `summable_geometric_of_norm_lt_one`,
`mul_neg_geom_series`, `summable_norm_sum_mul_antidiagonal_of_summable_norm`,
`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`, `HasDerivAt.real_of_complex`,
`HasDerivAt.clog`; `HasDerivAt.matrix_det_of_isUnit` and `HasDerivAt.ringInverse`
(`GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDeriv`). There is no derivative of matrix products,
powers or traces of matrix curves in Mathlib (`Analysis/Calculus`: none).
-/

@[expose] public section

open Filter Topology Finset

section Deriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {T A B : 𝕜 → Matrix n n 𝕜} {T' A' B' : Matrix n n 𝕜} {z : 𝕜}

omit [DecidableEq n] in
/-- The derivative of the trace of a matrix curve is the trace of the derivative. -/
theorem HasDerivAt.matrix_trace (hT : HasDerivAt T T' z) :
    HasDerivAt (fun w ↦ (T w).trace) T'.trace z := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pi.1 (hasDerivAt_pi.1 hT i) i

omit [Fintype n] [DecidableEq n] in
/-- **The product rule for matrix curves**: `(A B)' = A' B + A B'`, for rectangular matrices. -/
theorem HasDerivAt.matrix_mul {l m p : Type*} [Finite l] [Fintype m] [Finite p]
    {A : 𝕜 → Matrix l m 𝕜} {B : 𝕜 → Matrix m p 𝕜} {A' : Matrix l m 𝕜} {B' : Matrix m p 𝕜}
    (hA : HasDerivAt A A' z) (hB : HasDerivAt B B' z) :
    HasDerivAt (fun w ↦ A w * B w) (A' * B z + A z * B') z := by
  have := Fintype.ofFinite l
  have := Fintype.ofFinite p
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun k ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) k)

/-- **The derivative of the inverse of a matrix curve**: `(T⁻¹)' = -T⁻¹ T' T⁻¹` where `det T`
is a unit. -/
theorem HasDerivAt.matrix_inv [CompleteSpace 𝕜] (hT : HasDerivAt T T' z)
    (hz : IsUnit (T z).det) :
    HasDerivAt (fun w ↦ (T w)⁻¹) (-((T z)⁻¹ * T' * (T z)⁻¹)) z := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := 𝕜)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (α := 𝕜) (R := 𝕜)
  have _ : CompleteSpace (Matrix n n 𝕜) := inferInstanceAs (CompleteSpace (n → n → 𝕜))
  have h := hT.ringInverse ((Matrix.isUnit_iff_isUnit_det _).2 hz)
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at h
  exact h

omit [DecidableEq n] in
/-- A constant matrix added to a matrix curve. -/
theorem HasDerivAt.matrix_const_add (A₀ : Matrix n n 𝕜) (hT : HasDerivAt T T' z) :
    HasDerivAt (fun w ↦ A₀ + T w) T' z :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hT i) j).const_add (A₀ i j)

/-- **The derivative of the powers of a matrix curve**: `(T^N)' = ∑_{i < N} T^i T' T^{N-1-i}`. -/
theorem HasDerivAt.matrix_pow (hT : HasDerivAt T T' z) (N : ℕ) :
    HasDerivAt (fun w ↦ T w ^ N) (∑ i ∈ range N, T z ^ i * T' * T z ^ (N - 1 - i)) z := by
  induction N with
  | zero =>
    simp only [pow_zero, Finset.sum_range_zero]
    exact hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hasDerivAt_const z _
  | succ N ih =>
    have h := ih.matrix_mul hT
    simp only [← pow_succ] at h
    convert h using 1
    rw [Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi := Finset.mem_range.1 hi
      rw [mul_assoc (T z ^ i * T'), ← pow_succ]
      congr 2
      omega
    · simp

/-- **The derivative of the trace of the powers**: `(tr T^N)' = N tr (T^{N-1} T')`. -/
theorem HasDerivAt.matrix_trace_pow (hT : HasDerivAt T T' z) (N : ℕ) :
    HasDerivAt (fun w ↦ (T w ^ N).trace) (N * (T z ^ (N - 1) * T').trace) z := by
  convert (hT.matrix_pow N).matrix_trace using 1
  rw [Matrix.trace_sum]
  have h : ∀ i ∈ range N, (T z ^ i * T' * T z ^ (N - 1 - i)).trace =
      (T z ^ (N - 1) * T').trace := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add]
    congr 3
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The mixed second derivative of the trace of the powers** of a two-parameter matrix
family: `∂_{z'} ∂_z tr X^N |_{0} = N tr ((∑_i X^i X₁' X^{N-2-i}) X₁ + X^{N-1} X₂)`. -/
theorem hasDerivAt_deriv_matrix_trace_pow {X : 𝕜 → 𝕜 → Matrix n n 𝕜} {X₁ : 𝕜 → Matrix n n 𝕜}
    {X₁' X₂ : Matrix n n 𝕜} (h1 : ∀ z', HasDerivAt (fun z ↦ X z z') (X₁ z') 0)
    (h2 : HasDerivAt (fun z' ↦ X 0 z') X₁' 0) (h3 : HasDerivAt X₁ X₂ 0) (N : ℕ) :
    HasDerivAt (fun z' ↦ deriv (fun z ↦ (X z z' ^ N).trace) 0)
      (N * ((∑ i ∈ range (N - 1), X 0 0 ^ i * X₁' * X 0 0 ^ (N - 1 - 1 - i)) * X₁ 0 +
        X 0 0 ^ (N - 1) * X₂).trace) 0 := by
  have e : (fun z' ↦ deriv (fun z ↦ (X z z' ^ N).trace) 0) =
      fun z' ↦ (N : 𝕜) * (X 0 z' ^ (N - 1) * X₁ z').trace :=
    funext fun z' ↦ ((h1 z').matrix_trace_pow N).deriv
  rw [e]
  exact (((h2.matrix_pow (N - 1)).matrix_mul h3).matrix_trace).const_mul (N : 𝕜)

end Deriv

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Sums of matrices pass to the traces. -/
theorem hasSum_trace {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : ℕ → Matrix n n 𝕜}
    {a : Matrix n n 𝕜} (h : HasSum f a) : HasSum (fun k ↦ (f k).trace) a.trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact hasSum_sum fun i _ ↦ Pi.hasSum.1 (Pi.hasSum.1 h i) i

open scoped Matrix.Norms.Operator in
/-- A bound of the row sums bounds the `ℓ^∞` operator norm. -/
theorem linfty_opNorm_le_of_row {A : Matrix n n ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ r) : ‖A‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊) ≤ ⟨r, hr⟩ := Finset.sup_le fun i _ ↦ by
    have h' : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ r := by
      push_cast
      exact h i
    exact h'
  exact this

open scoped Matrix.Norms.Operator in
/-- **The logarithmic series of the Hessian of `log det`**: if the row sums of `X₀` are at most
`r < |c|`, then with `A = c + X₀`
`∑_N (-1)^{N+1}/(N c^N) · N tr ((∑_{i < N-1} X₀^i X₁' X₀^{N-2-i}) X₁ + X₀^{N-1} X₂)
  = tr (A⁻¹ X₂) - tr (A⁻¹ X₁' A⁻¹ X₁)`. -/
theorem hasSum_logDet_hessian {X₀ X₁ X₁' X₂ : Matrix n n ℂ} {c : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hX : ∀ i, ∑ j, ‖X₀ i j‖ ≤ r) (hr : r < ‖c‖) :
    HasSum (fun N : ℕ ↦ (-1) ^ (N + 1) / (N * c ^ N) *
      (N * ((∑ i ∈ range (N - 1), X₀ ^ i * X₁' * X₀ ^ (N - 1 - 1 - i)) * X₁ +
        X₀ ^ (N - 1) * X₂).trace))
      (((c • 1 + X₀)⁻¹ * X₂).trace - ((c • 1 + X₀)⁻¹ * X₁' * (c • 1 + X₀)⁻¹ * X₁).trace) := by
  have hc0 : 0 < ‖c‖ := hr0.trans_lt hr
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  set Y : Matrix n n ℂ := (-c⁻¹) • X₀ with hYdef
  have hX₀ : ‖X₀‖ ≤ r := linfty_opNorm_le_of_row hr0 hX
  have hY : ‖Y‖ < 1 := by
    calc ‖Y‖ ≤ ‖-c⁻¹‖ * ‖X₀‖ := norm_smul_le _ _
      _ ≤ ‖c‖⁻¹ * r := by
          rw [norm_neg, norm_inv]
          exact mul_le_mul_of_nonneg_left hX₀ (inv_nonneg.2 hc0.le)
      _ < 1 := by rw [inv_mul_lt_iff₀ hc0, mul_one]; exact hr
  have hsum : Summable fun k ↦ Y ^ k := summable_geometric_of_norm_lt_one hY
  set S := ∑' k, Y ^ k with hSdef
  have hAinv : (c • 1 + X₀)⁻¹ = c⁻¹ • S := by
    apply Matrix.inv_eq_right_inv
    have e : c • (1 : Matrix n n ℂ) + X₀ = c • (1 - Y) := by
      rw [hYdef, neg_smul, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hgeom : (1 - Y) * S = 1 := mul_neg_geom_series Y hY
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hgeom]
  have hYpow (k : ℕ) : Y ^ k = (-c⁻¹) ^ k • X₀ ^ k := smul_pow _ _ _
  have hpowle (B : Matrix n n ℂ) (k : ℕ) : ‖Y ^ k * B‖ ≤ ‖Y‖ ^ k * ‖B‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have hnorm {B : Matrix n n ℂ} : Summable fun k ↦ ‖Y ^ k * B‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpowle B)
      ((summable_geometric_of_lt_one (norm_nonneg _) hY).mul_right ‖B‖)
  have hS : HasSum (fun k ↦ Y ^ k) S := hsum.hasSum
  -- the part `X₀^{N-1} X₂`
  have hA : HasSum (fun N : ℕ ↦ (-1) ^ (N + 1) / (N * c ^ N) *
      (N * (X₀ ^ (N - 1) * X₂).trace)) (((c • 1 + X₀)⁻¹ * X₂).trace) := by
    have h := (hasSum_trace (hS.mul_right X₂)).mul_left c⁻¹
    rw [← add_zero (((c • 1 + X₀)⁻¹ * X₂).trace)]
    have e0 : (0 : ℂ) = ∑ i ∈ range 1, (-1) ^ (i + 1) / (i * c ^ i) *
        (i * (X₀ ^ (i - 1) * X₂).trace) := by simp
    rw [e0, ← hasSum_nat_add_iff 1, hAinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    convert h using 1
    funext k
    rw [hYpow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Nat.add_sub_cancel, neg_pow c⁻¹ k,
      inv_pow]
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring
  -- the part `(∑ X₀^i X₁' X₀^{N-2-i}) X₁`
  have hB : HasSum (fun N : ℕ ↦ (-1) ^ (N + 1) / (N * c ^ N) *
      (N * ((∑ i ∈ range (N - 1), X₀ ^ i * X₁' * X₀ ^ (N - 1 - 1 - i)) * X₁).trace))
      (-((c • 1 + X₀)⁻¹ * X₁' * (c • 1 + X₀)⁻¹ * X₁).trace) := by
    have hfg : HasSum (fun p ↦ ∑ kl ∈ antidiagonal p, Y ^ kl.1 * X₁' * (Y ^ kl.2 * X₁))
        (S * X₁' * (S * X₁)) := by
      have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hnorm (B := X₁'))
        (hnorm (B := X₁))).of_norm.hasSum
      have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm (B := X₁'))
        (hnorm (B := X₁))
      have e1 : ∑' k, Y ^ k * X₁' = S * X₁' := (hS.mul_right X₁').tsum_eq
      have e2 : ∑' k, Y ^ k * X₁ = S * X₁ := (hS.mul_right X₁).tsum_eq
      have e' : S * X₁' * (S * X₁) =
          ∑' p, ∑ kl ∈ antidiagonal p, Y ^ kl.1 * X₁' * (Y ^ kl.2 * X₁) :=
        (congrArg₂ (· * ·) e1.symm e2.symm).trans e
      rw [e']
      exact h
    have h := (hasSum_trace hfg).mul_left (-c⁻¹ ^ 2)
    rw [← add_zero (-((c • 1 + X₀)⁻¹ * X₁' * (c • 1 + X₀)⁻¹ * X₁).trace)]
    have e0 : (0 : ℂ) = ∑ i ∈ range 2, (-1) ^ (i + 1) / (i * c ^ i) *
        (i * ((∑ j ∈ range (i - 1), X₀ ^ j * X₁' * X₀ ^ (i - 1 - 1 - j)) * X₁).trace) := by
      simp [Finset.sum_range_succ]
    rw [e0, ← hasSum_nat_add_iff 2]
    have hval : -((c • 1 + X₀)⁻¹ * X₁' * (c • 1 + X₀)⁻¹ * X₁).trace =
        -c⁻¹ ^ 2 * (S * X₁' * (S * X₁)).trace := by
      rw [hAinv]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      ring
    rw [hval]
    convert h using 1
    funext p
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Matrix.trace_sum, Finset.mul_sum,
      show p + 2 - 1 = p + 1 by omega, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    rw [show p + 1 - 1 - k = p - k by omega]
    simp only [hYpow, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
    rw [← mul_assoc ((-c⁻¹) ^ (p - k)), ← pow_add, show p - k + k = p by omega, neg_pow c⁻¹ p]
    simp only [inv_pow]
    have hp : ((p + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p + 1)
    field_simp
    ring
  convert hB.add hA using 1
  · funext N
    rw [Matrix.trace_add, mul_add, mul_add]
  · ring

end Matrix

section LogDet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The logarithmic derivative of a rotated determinant**: if `u det T(z)` lies in the slit
plane, `(log (u det T))' = tr (T⁻¹ T')`. -/
theorem HasDerivAt.log_mul_matrix_det {T : ℂ → Matrix n n ℂ} {T' : Matrix n n ℂ} {z u : ℂ}
    (hT : HasDerivAt T T' z) (hz : u * (T z).det ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ Complex.log (u * (T w).det)) ((T z)⁻¹ * T').trace z := by
  have hne : u * (T z).det ≠ 0 := Complex.slitPlane_ne_zero hz
  have hdet : (T z).det ≠ 0 := right_ne_zero_of_mul hne
  have hu : u ≠ 0 := left_ne_zero_of_mul hne
  convert ((hT.matrix_det_of_isUnit (isUnit_iff_ne_zero.2 hdet)).const_mul u).clog hz using 1
  field_simp

/-- Near `0`, `z ↦ log (u det (c + X(z, z')))` is holomorphic at `0`. -/
theorem eventually_differentiableAt_log_det {X : ℂ → ℂ → Matrix n n ℂ} {X₁ : ℂ → Matrix n n ℂ}
    {X₁' : Matrix n n ℂ} {c u : ℂ} (h1 : ∀ z', HasDerivAt (fun z ↦ X z z') (X₁ z') 0)
    (h2 : HasDerivAt (fun z' ↦ X 0 z') X₁' 0)
    (hu : u * (c • 1 + X 0 0).det ∈ Complex.slitPlane) :
    ∀ᶠ z' in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun z ↦ Complex.log (u * (c • 1 + X z z').det)) 0 := by
  have hcont : ContinuousAt (fun z' ↦ u * (c • 1 + X 0 z').det) 0 :=
    ((h2.matrix_const_add (c • 1)).matrix_det.const_mul u).continuousAt
  filter_upwards [hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hu)] with z' hz'
  exact (((h1 z').matrix_const_add (c • 1)).log_mul_matrix_det hz').differentiableAt

/-- **The mixed second derivative of `log det`**: for a two-parameter family `X(z, z')` with
`A = c + X(0, 0)` and a unit `u` with `u det A` in the slit plane,
`∂_{z'} ∂_z log (u det (c + X)) |_{0} = tr (A⁻¹ X₂) - tr (A⁻¹ X₁' A⁻¹ X₁)`. -/
theorem hasDerivAt_deriv_log_det {X : ℂ → ℂ → Matrix n n ℂ} {X₁ : ℂ → Matrix n n ℂ}
    {X₁' X₂ : Matrix n n ℂ} {c u : ℂ} (h1 : ∀ z', HasDerivAt (fun z ↦ X z z') (X₁ z') 0)
    (h2 : HasDerivAt (fun z' ↦ X 0 z') X₁' 0) (h3 : HasDerivAt X₁ X₂ 0)
    (hu : u * (c • 1 + X 0 0).det ∈ Complex.slitPlane) :
    HasDerivAt (fun z' ↦ deriv (fun z ↦ Complex.log (u * (c • 1 + X z z').det)) 0)
      (((c • 1 + X 0 0)⁻¹ * X₂).trace -
        ((c • 1 + X 0 0)⁻¹ * X₁' * (c • 1 + X 0 0)⁻¹ * X₁ 0).trace) 0 := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (α := ℂ) (R := ℂ)
  have hA2 : HasDerivAt (fun z' ↦ c • (1 : Matrix n n ℂ) + X 0 z') X₁' 0 :=
    h2.const_add (c • (1 : Matrix n n ℂ))
  have hcont : ContinuousAt (fun z' ↦ u * (c • 1 + X 0 z').det) 0 :=
    (hA2.matrix_det.const_mul u).continuousAt
  have hev : ∀ᶠ z' in 𝓝 (0 : ℂ), u * (c • 1 + X 0 z').det ∈ Complex.slitPlane :=
    hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hu)
  have heq : (fun z' ↦ deriv (fun z ↦ Complex.log (u * (c • 1 + X z z').det)) 0) =ᶠ[𝓝 0]
      fun z' ↦ ((c • 1 + X 0 z')⁻¹ * X₁ z').trace := by
    filter_upwards [hev] with z' hz'
    have hA1 : HasDerivAt (fun z ↦ c • (1 : Matrix n n ℂ) + X z z') (X₁ z') 0 :=
      (h1 z').const_add (c • (1 : Matrix n n ℂ))
    exact (hA1.log_mul_matrix_det hz').deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hunit : IsUnit (c • 1 + X 0 0) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hu))
  have hG := hA2.ringInverse hunit
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at hG
  have h := (hG.mul h3).matrix_trace
  convert h using 1
  rw [Matrix.trace_add, Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- **Real mixed second derivatives of the real part**: if `L z z'` is holomorphic in `z` at `0`
for `z'` near `0` and `∂_{z'} ∂_z L |_{0} = H`, then the real function `(t, t') ↦ Re L(t, t')`
has mixed second derivative `Re H` at `0`. -/
theorem hasDerivAt_deriv_re_of_complex {L : ℂ → ℂ → ℂ} {H : ℂ}
    (hd : ∀ᶠ z' in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun z ↦ L z z') 0)
    (h : HasDerivAt (fun z' ↦ deriv (fun z ↦ L z z') 0) H 0) :
    HasDerivAt (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ (L t t').re) 0) H.re 0 := by
  have hd' : ∀ᶠ t' : ℝ in 𝓝 0, DifferentiableAt ℂ (fun z ↦ L z t') 0 := by
    have := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, Complex.ofReal_zero] at this
    exact this.eventually hd
  have heq : (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ (L t t').re) 0) =ᶠ[𝓝 0]
      fun t' : ℝ ↦ (deriv (fun z ↦ L z t') 0).re := by
    filter_upwards [hd'] with t' ht'
    have h0 : HasDerivAt (fun z ↦ L z t') (deriv (fun z ↦ L z t') 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact ht'.hasDerivAt
    exact h0.real_of_complex.deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h0 : HasDerivAt (fun z' ↦ deriv (fun z ↦ L z z') 0) H ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact h
  exact h0.real_of_complex

end LogDet

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Diagonal dominance by a scalar**: if the row sums of `X` are at most `r < |c|`, then
`c + X` is invertible (Gershgorin). -/
theorem det_smul_one_add_ne_zero {X : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hX : ∀ i, ∑ j, ‖X i j‖ ≤ r) (hr : r < ‖c‖) : (c • 1 + X).det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k ↦ ?_
  have hrow : ∑ j ∈ Finset.univ.erase k, ‖X k j‖ = ∑ j, ‖X k j‖ - ‖X k k‖ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    ring
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖(c • 1 + X) k j‖ = ∑ j ∈ Finset.univ.erase k, ‖X k j‖ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne' (Finset.ne_of_mem_erase hj),
        smul_zero, zero_add]
  have hdiag : ‖c‖ - ‖X k k‖ ≤ ‖(c • 1 + X) k k‖ := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have := norm_sub_norm_le c (-X k k)
    rwa [sub_neg_eq_add, norm_neg] at this
  rw [hoff, hrow]
  linarith [hX k]

end Matrix

/-- **A unit rotating a nonzero complex number onto the positive axis**: `(d̄/|d|) d = |d|`. -/
theorem Complex.star_div_norm_mul_mem_slitPlane {d : ℂ} (hd : d ≠ 0) :
    star d / (‖d‖ : ℂ) * d ∈ Complex.slitPlane ∧ ‖star d / (‖d‖ : ℂ)‖ = 1 := by
  have hn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  refine ⟨?_, ?_⟩
  · have e : star d / (‖d‖ : ℂ) * d = ((‖d‖ : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
    rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hd)
  · rw [norm_div, Complex.norm_real, norm_star, Real.norm_eq_abs, abs_norm, div_self]
    exact norm_ne_zero_iff.2 hd
