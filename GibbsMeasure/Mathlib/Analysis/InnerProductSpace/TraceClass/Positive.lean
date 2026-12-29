/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The trace of a positive operator: operator norm and powers

Let `b` be a Hilbert basis of a complex Hilbert space `E` and `T` a positive operator on `E`.
The sum `∑ᵢ ⟪bᵢ, T bᵢ⟫ ∈ [0, ∞]` is the trace of `T`; it is written here `∑ᵢ ‖⟪bᵢ, T bᵢ⟫‖ₑ`,
the same number since every `⟪bᵢ, T bᵢ⟫` is a nonnegative real. With `S = √T`,
`⟪x, T^k x⟫ = ‖S^k x‖²` (`ContinuousLinearMap.enorm_inner_pow_apply_eq`), so
`Tr T^k = ∑ᵢ ‖S^k bᵢ‖²` is a squared Hilbert–Schmidt norm. No trace-class hypothesis is made:
the statements hold in `[0, ∞]`.

* `ContinuousLinearMap.enorm_sq_le_tsum_enorm_apply_sq`: for every bounded `S`,
  `‖S‖² ≤ ∑ᵢ ‖S bᵢ‖²`: the operator norm is at most the Hilbert–Schmidt norm.
* `ContinuousLinearMap.enorm_le_tsum_enorm_inner_apply`: `‖T‖ ≤ Tr T`.
* `ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le`: `(Tr T^q)^p ≤ (Tr T^p)^q` for
  `1 ≤ p ≤ q`: `p ↦ (Tr T^p)^{1/p}`, the Schatten `p`-norm of `T`, is non-increasing on the
  positive integers. The proof: `Tr T^q ≤ ‖S‖^{2(q - p)} Tr T^p` and `‖S‖^{2p} = ‖S^p‖² ≤ Tr T^p`.
* `ContinuousLinearMap.tsum_enorm_inner_pow_apply_le`: `Tr T^k ≤ (Tr T)^k`, and
  `ContinuousLinearMap.tsum_enorm_inner_pow_mul_apply_le`: `Tr T^{mk} ≤ (Tr T^m)^k`.
* `ContinuousLinearMap.sq_tsum_enorm_inner_pow_succ_apply_le`: `(Tr T^{n+1})² ≤ Tr T^n Tr T^{n+2}`
  (Cauchy–Schwarz for `∑ᵢ ⟪S^n bᵢ, S^{n+2} bᵢ⟫`), and its three-point form
  `ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le_mul`:
  `(Tr T^n)^{q-p} ≤ (Tr T^p)^{q-n} (Tr T^q)^{n-p}` for `1 ≤ p ≤ n ≤ q`: `n ↦ log Tr T^n` is
  convex.
* `ContinuousLinearMap.hasSum_inner_apply_of_nonneg`: when `Tr T < ∞`, the complex series
  `∑ᵢ ⟪bᵢ, T bᵢ⟫` converges to the real number `(Tr T).toReal`.

For `T = A A†` with `A` any bounded operator these are the inequalities of transfer operators:
`Tr (A A†)^{mk} ≤ (Tr (A A†)^m)^k` (`ContinuousLinearMap.tsum_enorm_inner_mul_adjoint_pow_le`);
an alternating product `A A† A A† ⋯` of `2N` letters is `(A A†)^N` (`List.prod_ofFn_ite_even`).

Every trace is computed in one Hilbert basis `b`, the same on both sides of each inequality, and
every statement holds for every Hilbert basis. Independence of the basis is not used.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The operator norm is at most the Hilbert–Schmidt norm**: `‖S‖² ≤ ∑ᵢ ‖S bᵢ‖²` for every
bounded `S` and every Hilbert basis `b`, in `[0, ∞]`. -/
theorem enorm_sq_le_tsum_enorm_apply_sq (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ‖S‖ₑ ^ 2 ≤ ∑' i, ‖S (b i)‖ₑ ^ 2 := by
  set C := ∑' i, ‖S (b i)‖ₑ ^ 2 with hC
  rcases eq_or_ne C ⊤ with hCt | hCt
  · rw [hCt]
    exact le_top
  -- Parseval for `S† y` in the basis `b`, and `|⟪bᵢ, S† y⟫| = |⟪S bᵢ, y⟫| ≤ ‖S bᵢ‖ ‖y‖`
  have key : ∀ y : F, ‖adjoint S y‖ₑ ^ 2 ≤ C * ‖y‖ₑ ^ 2 := by
    intro y
    have hP := b.hasSum_inner_mul_inner (adjoint S y) (adjoint S y)
    have hre := hP.mapL (RCLike.reCLM (K := 𝕜))
    have h1 : (fun i => RCLike.reCLM (K := 𝕜)
        (⟪adjoint S y, b i⟫_𝕜 * ⟪b i, adjoint S y⟫_𝕜)) = fun i => ‖⟪b i, adjoint S y⟫_𝕜‖ ^ 2 := by
      funext i
      rw [RCLike.reCLM_apply, ← inner_conj_symm (adjoint S y) (b i), RCLike.conj_mul]
      norm_cast
    rw [h1, RCLike.reCLM_apply, inner_self_eq_norm_sq] at hre
    have hof := ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hre.summable
    rw [hre.tsum_eq] at hof
    calc ‖adjoint S y‖ₑ ^ 2 = ENNReal.ofReal (‖adjoint S y‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ∑' i, ENNReal.ofReal (‖⟪b i, adjoint S y⟫_𝕜‖ ^ 2) := hof
      _ ≤ ∑' i, ‖S (b i)‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [adjoint_inner_right, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← mul_pow]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = C * ‖y‖ₑ ^ 2 := ENNReal.tsum_mul_right
  -- hence `‖S†‖ ≤ √C`
  have hCr : C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCt).symm
  have hbound : ‖adjoint S‖ ≤ √C.toReal := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    have h := key y
    rw [hCr, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [← Real.sqrt_sq (norm_nonneg (adjoint S y)), ← Real.sqrt_sq (norm_nonneg y),
      ← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.sqrt_le_sqrt h
  have hS : ‖S‖ ^ 2 ≤ C.toReal := by
    rw [← LinearIsometryEquiv.norm_map adjoint S]
    calc ‖adjoint S‖ ^ 2 ≤ (√C.toReal) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = C.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  rw [hCr, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hS

omit [CompleteSpace E] in
/-- `‖S^n x‖ ≤ ‖S‖^n ‖x‖`. -/
theorem norm_pow_apply_le (S : E →L[𝕜] E) (n : ℕ) (x : E) : ‖(S ^ n) x‖ ≤ ‖S‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [CompleteSpace E] in
/-- `∑ᵢ ‖S^{n+k} bᵢ‖² ≤ ‖S‖^{2n} ∑ᵢ ‖S^k bᵢ‖²`. -/
theorem tsum_enorm_pow_add_apply_sq_le (S : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) (n k : ℕ) :
    ∑' i, ‖(S ^ (n + k)) (b i)‖ₑ ^ 2 ≤ ‖S‖ₑ ^ (2 * n) * ∑' i, ‖(S ^ k) (b i)‖ₑ ^ 2 := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [pow_add, mul_apply_eq_comp, pow_mul', ← mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_pow_apply_le S n _)

end RCLike

section Complex

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a positive operator `T` with square root `S = √T`, `⟪x, T^k x⟫ = ‖S^k x‖²`. -/
theorem inner_pow_apply_eq {T : E →L[ℂ] E} (hT : 0 ≤ T) (k : ℕ) (x : E) :
    ⟪x, (T ^ k) x⟫_ℂ = ((‖(CFC.sqrt T ^ k) x‖ ^ 2 : ℝ) : ℂ) := by
  set S := CFC.sqrt T
  have hS : IsSelfAdjoint (S ^ k) := (CFC.sqrt_nonneg T).isSelfAdjoint.pow k
  have hT' : T ^ k = S ^ k * S ^ k := by
    rw [← CFC.sqrt_mul_sqrt_self T hT, (Commute.refl S).mul_pow]
  rw [hT', mul_apply_eq_comp, ← hS.adjoint_eq, adjoint_inner_right, hS.adjoint_eq,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- For a positive operator `T` with square root `S = √T`, `‖⟪x, T^k x⟫‖ = ‖S^k x‖²`. -/
theorem enorm_inner_pow_apply_eq {T : E →L[ℂ] E} (hT : 0 ≤ T) (k : ℕ) (x : E) :
    ‖⟪x, (T ^ k) x⟫_ℂ‖ₑ = ‖(CFC.sqrt T ^ k) x‖ₑ ^ 2 := by
  rw [inner_pow_apply_eq hT, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}

/-- `Tr T^k = ∑ᵢ ‖S^k bᵢ‖²` with `S = √T`. -/
theorem tsum_enorm_inner_pow_apply_eq (hT : 0 ≤ T) (k : ℕ) :
    ∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ = ∑' i, ‖(CFC.sqrt T ^ k) (b i)‖ₑ ^ 2 :=
  tsum_congr fun i => enorm_inner_pow_apply_eq hT k (b i)

/-- `‖√T‖^{2p} ≤ Tr T^p` for `p ≠ 0`. -/
theorem enorm_sqrt_pow_le_tsum_enorm_inner_pow_apply (hT : 0 ≤ T) {p : ℕ} (hp : p ≠ 0) :
    ‖CFC.sqrt T‖ₑ ^ (2 * p) ≤ ∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ := by
  rw [tsum_enorm_inner_pow_apply_eq b hT p]
  have h := enorm_sq_le_tsum_enorm_apply_sq (CFC.sqrt T ^ p) b
  have hn : ‖CFC.sqrt T ^ p‖ = ‖CFC.sqrt T‖ ^ p :=
    CFC.norm_pow ℝ (CFC.sqrt T) p hp (CFC.sqrt_nonneg T).isSelfAdjoint
  rw [← ofReal_norm, hn, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← pow_mul,
    mul_comm] at h
  exact h

/-- **The operator norm of a positive operator is at most its trace**: `‖T‖ ≤ Tr T`. -/
theorem enorm_le_tsum_enorm_inner_apply (hT : 0 ≤ T) : ‖T‖ₑ ≤ ∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ := by
  have h := enorm_sqrt_pow_le_tsum_enorm_inner_pow_apply b hT one_ne_zero
  have hT2 : T = CFC.sqrt T ^ 2 := by rw [sq, CFC.sqrt_mul_sqrt_self T hT]
  have hn : ‖CFC.sqrt T ^ 2‖ = ‖CFC.sqrt T‖ ^ 2 :=
    CFC.norm_pow ℝ (CFC.sqrt T) 2 two_ne_zero (CFC.sqrt_nonneg T).isSelfAdjoint
  simp only [pow_one, mul_one] at h
  calc ‖T‖ₑ = ‖CFC.sqrt T‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hn, ← hT2]
    _ ≤ _ := h

/-- **Monotonicity of Schatten norms**: for a positive operator `T` and `1 ≤ p ≤ q`,
`(Tr T^q)^p ≤ (Tr T^p)^q`, that is `(Tr T^q)^{1/q} ≤ (Tr T^p)^{1/p}`. -/
theorem tsum_enorm_inner_pow_apply_pow_le (hT : 0 ≤ T) {p q : ℕ} (hp : p ≠ 0) (hpq : p ≤ q) :
    (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ) ^ p ≤ (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ) ^ q := by
  set S := CFC.sqrt T
  set τ : ℕ → ℝ≥0∞ := fun k => ∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ with hτ
  have h1 : τ q ≤ ‖S‖ₑ ^ (2 * (q - p)) * τ p := by
    simp only [hτ, tsum_enorm_inner_pow_apply_eq b hT]
    have h := tsum_enorm_pow_add_apply_sq_le S b (q - p) p
    rwa [Nat.sub_add_cancel hpq] at h
  have h2 : ‖S‖ₑ ^ (2 * p) ≤ τ p := enorm_sqrt_pow_le_tsum_enorm_inner_pow_apply b hT hp
  change τ q ^ p ≤ τ p ^ q
  calc τ q ^ p ≤ (‖S‖ₑ ^ (2 * (q - p)) * τ p) ^ p := ENNReal.pow_le_pow_left h1
    _ = (‖S‖ₑ ^ (2 * p)) ^ (q - p) * τ p ^ p := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring_nf
    _ ≤ τ p ^ (q - p) * τ p ^ p := by gcongr
    _ = τ p ^ q := by rw [← pow_add, Nat.sub_add_cancel hpq]

/-- **The trace inequality**: `Tr T^k ≤ (Tr T)^k` for a positive operator `T` and `k ≠ 0`. -/
theorem tsum_enorm_inner_pow_apply_le (hT : 0 ≤ T) {k : ℕ} (hk : k ≠ 0) :
    ∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ ≤ (∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ) ^ k := by
  simpa using tsum_enorm_inner_pow_apply_pow_le b hT one_ne_zero (Nat.one_le_iff_ne_zero.2 hk)

/-- **The trace inequality for multiples**: `Tr T^{mk} ≤ (Tr T^m)^k` for a positive operator `T`
and `m, k ≠ 0`. -/
theorem tsum_enorm_inner_pow_mul_apply_le (hT : 0 ≤ T) {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    ∑' i, ‖⟪b i, (T ^ (m * k)) (b i)⟫_ℂ‖ₑ ≤ (∑' i, ‖⟪b i, (T ^ m) (b i)⟫_ℂ‖ₑ) ^ k := by
  have h := tsum_enorm_inner_pow_apply_pow_le b hT hm
    (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk))
  rw [show (∑' i, ‖⟪b i, (T ^ m) (b i)⟫_ℂ‖ₑ) ^ (m * k) =
    ((∑' i, ‖⟪b i, (T ^ m) (b i)⟫_ℂ‖ₑ) ^ k) ^ m by rw [← pow_mul, mul_comm]] at h
  exact (ENNReal.pow_le_pow_left_iff hm).1 h

/-- **Log-convexity of the traces of powers**: `(Tr T^{n+1})² ≤ Tr T^n · Tr T^{n+2}` for a
positive operator `T`. With `S = √T`, `⟪bᵢ, T^{n+1} bᵢ⟫ = ⟪S^n bᵢ, S^{n+2} bᵢ⟫`, and this is the
Cauchy–Schwarz inequality for the sum over `i`. -/
theorem sq_tsum_enorm_inner_pow_succ_apply_le (hT : 0 ≤ T) (n : ℕ) :
    (∑' i, ‖⟪b i, (T ^ (n + 1)) (b i)⟫_ℂ‖ₑ) ^ 2 ≤
      (∑' i, ‖⟪b i, (T ^ n) (b i)⟫_ℂ‖ₑ) * ∑' i, ‖⟪b i, (T ^ (n + 2)) (b i)⟫_ℂ‖ₑ := by
  set S := CFC.sqrt T
  -- Cauchy–Schwarz for `ℝ≥0∞`-valued series of finite terms
  have hCS : ∀ a c : ι → NNReal, (∑' i, ((a i : ℝ≥0∞) * c i)) ^ 2 ≤
      (∑' i, (a i : ℝ≥0∞) ^ 2) * ∑' i, (c i : ℝ≥0∞) ^ 2 := by
    intro a c
    rw [ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    refine iSup_le fun s => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq s a c
    calc (∑ i ∈ s, (a i : ℝ≥0∞) * c i) ^ 2 = ((∑ i ∈ s, a i * c i : NNReal) : ℝ≥0∞) ^ 2 := by
          push_cast; rfl
      _ ≤ (((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, c i ^ 2 : NNReal) : ℝ≥0∞) := by
          rw [← ENNReal.coe_pow]
          exact ENNReal.coe_le_coe.2 h
      _ = (∑ i ∈ s, (a i : ℝ≥0∞) ^ 2) * ∑ i ∈ s, (c i : ℝ≥0∞) ^ 2 := by push_cast; rfl
      _ ≤ _ := mul_le_mul' (ENNReal.sum_le_tsum s) (ENNReal.sum_le_tsum s)
  have hterm : ∀ i, ‖⟪b i, (T ^ (n + 1)) (b i)⟫_ℂ‖ₑ ≤
      (‖(S ^ n) (b i)‖₊ : ℝ≥0∞) * ‖(S ^ (n + 2)) (b i)‖₊ := by
    intro i
    have hS : IsSelfAdjoint (S ^ n) := (CFC.sqrt_nonneg T).isSelfAdjoint.pow n
    have hT' : T ^ (n + 1) = S ^ n * S ^ (n + 2) := by
      rw [← CFC.sqrt_mul_sqrt_self T hT, (Commute.refl S).mul_pow, ← pow_add, ← pow_add]
      ring_nf
    rw [hT', mul_apply_eq_comp, ← hS.adjoint_eq, adjoint_inner_right, hS.adjoint_eq,
      enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact nnnorm_inner_le_nnnorm _ _
  calc (∑' i, ‖⟪b i, (T ^ (n + 1)) (b i)⟫_ℂ‖ₑ) ^ 2
      ≤ (∑' i, (‖(S ^ n) (b i)‖₊ : ℝ≥0∞) * ‖(S ^ (n + 2)) (b i)‖₊) ^ 2 :=
        ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum hterm)
    _ ≤ (∑' i, (‖(S ^ n) (b i)‖₊ : ℝ≥0∞) ^ 2) * ∑' i, (‖(S ^ (n + 2)) (b i)‖₊ : ℝ≥0∞) ^ 2 :=
        hCS _ _
    _ = _ := by
        rw [tsum_enorm_inner_pow_apply_eq b hT n, tsum_enorm_inner_pow_apply_eq b hT (n + 2)]
        simp only [enorm_eq_nnnorm]
        rfl

/-- **Log-convexity of the traces of powers**, three-point form: for a positive operator `T` and
`1 ≤ p ≤ n ≤ q`, `(Tr T^n)^{q-p} ≤ (Tr T^p)^{q-n} (Tr T^q)^{n-p}`, that is,
`log Tr T^n ≤ ((q - n) log Tr T^p + (n - p) log Tr T^q) / (q - p)`. The proof is an induction on
`q - p` from `sq_tsum_enorm_inner_pow_succ_apply_le`. -/
theorem tsum_enorm_inner_pow_apply_pow_le_mul (hT : 0 ≤ T) {p n q : ℕ} (hp : 1 ≤ p)
    (hpn : p ≤ n) (hnq : n ≤ q) :
    (∑' i, ‖⟪b i, (T ^ n) (b i)⟫_ℂ‖ₑ) ^ (q - p) ≤
      (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ) ^ (q - n) *
        (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ) ^ (n - p) := by
  set τ : ℕ → ℝ≥0∞ := fun k => ∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ with hτ
  change τ n ^ (q - p) ≤ τ p ^ (q - n) * τ q ^ (n - p)
  set S := CFC.sqrt T
  have hL : ∀ k, τ (k + 1) ^ 2 ≤ τ k * τ (k + 2) := sq_tsum_enorm_inner_pow_succ_apply_le b hT
  have hM : ∀ k l, 1 ≤ k → k ≤ l → τ l ^ k ≤ τ k ^ l := fun k l hk hkl =>
    tsum_enorm_inner_pow_apply_pow_le b hT (by omega) hkl
  have hlow : ∀ k, k ≠ 0 → ‖S‖ₑ ^ (2 * k) ≤ τ k := fun k hk =>
    enorm_sqrt_pow_le_tsum_enorm_inner_pow_apply b hT hk
  have hup : ∀ k, τ (k + 1) ≤ ‖S‖ₑ ^ (2 * k) * τ 1 := fun k => by
    simp only [hτ, tsum_enorm_inner_pow_apply_eq b hT]
    exact tsum_enorm_pow_add_apply_sq_le S b k 1
  have key : ∀ d p n q, q - p = d → 1 ≤ p → p ≤ n → n ≤ q →
      τ n ^ (q - p) ≤ τ p ^ (q - n) * τ q ^ (n - p) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro p n q hd hp hpn hnq
    rcases eq_or_lt_of_le hpn with rfl | hpn'
    · simp
    rcases eq_or_lt_of_le hnq with rfl | hnq'
    · simp
    obtain ⟨u, hu⟩ : ∃ u, n - p = u + 1 := ⟨n - p - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, q - n = v + 1 := ⟨q - n - 1, by omega⟩
    have hqp : q - p = (u + 1) + (v + 1) := by omega
    rw [hqp, hu, hv]
    by_cases h0 : τ n = 0
    · rw [h0, zero_pow (by omega)]
      exact zero_le
    by_cases htop : τ n = ⊤
    · -- `τ p = ⊤` by monotonicity, `τ q ≠ 0` since `S ≠ 0`
      have hpt : τ p = ⊤ := by
        have h := hM p n hp hpn
        rw [htop, ENNReal.top_pow (by omega), top_le_iff, ENNReal.pow_eq_top_iff] at h
        exact h.1
      have hS : ‖S‖ₑ ≠ 0 := by
        intro hS0
        have h := hup (n - 1)
        rw [Nat.sub_add_cancel (by omega), hS0, zero_pow (by omega), zero_mul,
          nonpos_iff_eq_zero] at h
        exact h0 h
      have hq0 : τ q ≠ 0 := by
        intro hq
        have h := hlow q (by omega)
        rw [hq, nonpos_iff_eq_zero, pow_eq_zero_iff (by omega)] at h
        exact hS h
      rw [hpt, ENNReal.top_pow (by omega), ENNReal.top_mul (pow_ne_zero _ hq0)]
      exact le_top
    -- the induction step
    have ih1 : τ (n - 1) ^ (u + 1) ≤ τ p * τ n ^ u := by
      have h := ih (n - p) (by omega) p (n - 1) n (by omega) hp (by omega) (by omega)
      rwa [hu, show n - (n - 1) = 1 by omega, pow_one, show n - 1 - p = u by omega] at h
    have ih2 : τ (n + 1) ^ (v + 1) ≤ τ n ^ v * τ q := by
      have h := ih (q - n) (by omega) n (n + 1) q (by omega) (by omega) (by omega) (by omega)
      rwa [hv, show q - (n + 1) = v by omega, show n + 1 - n = 1 by omega, pow_one] at h
    have hl : τ n ^ 2 ≤ τ (n - 1) * τ (n + 1) := by
      have h := hL (n - 1)
      rwa [Nat.sub_add_cancel (by omega), show n - 1 + 2 = n + 1 by omega] at h
    have hc0 : τ n ^ (u * (v + 1) + v * (u + 1)) ≠ 0 := pow_ne_zero _ h0
    have hct : τ n ^ (u * (v + 1) + v * (u + 1)) ≠ ⊤ := ENNReal.pow_ne_top htop
    rw [← ENNReal.mul_le_mul_iff_left hc0 hct, ← pow_add]
    calc τ n ^ ((u + 1) + (v + 1) + (u * (v + 1) + v * (u + 1)))
        = (τ n ^ 2) ^ ((u + 1) * (v + 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ (τ (n - 1) * τ (n + 1)) ^ ((u + 1) * (v + 1)) := ENNReal.pow_le_pow_left hl
      _ = (τ (n - 1) ^ (u + 1)) ^ (v + 1) * (τ (n + 1) ^ (v + 1)) ^ (u + 1) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (τ p * τ n ^ u) ^ (v + 1) * (τ n ^ v * τ q) ^ (u + 1) := by gcongr
      _ = τ p ^ (v + 1) * τ q ^ (u + 1) * τ n ^ (u * (v + 1) + v * (u + 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  exact key _ p n q rfl hp hpn hnq

/-- The trace of a positive operator as a complex series: if `Tr T < ∞`, then
`∑ᵢ ⟪bᵢ, T bᵢ⟫` converges to the nonnegative real number `(Tr T).toReal`. -/
theorem hasSum_inner_apply_of_nonneg (hT : 0 ≤ T) (h : ∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ ≠ ⊤) :
    HasSum (fun i => ⟪b i, T (b i)⟫_ℂ) ((∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ).toReal : ℂ) := by
  have hz : ∀ i, ⟪b i, T (b i)⟫_ℂ = ((‖⟪b i, T (b i)⟫_ℂ‖ₑ).toReal : ℂ) := fun i => by
    have h1 := inner_pow_apply_eq hT 1 (b i)
    rw [pow_one] at h1
    rw [h1, toReal_enorm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfin : ∀ i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ ≠ ⊤ := fun _ => enorm_ne_top
  rw [funext hz, ENNReal.tsum_toReal_eq hfin, Complex.hasSum_ofReal]
  exact ENNReal.hasSum_toReal h

/-- **The trace inequality for transfer operators**: for every bounded `A` and `m, k ≠ 0`,
`Tr (A A†)^{mk} ≤ (Tr (A A†)^m)^k`. -/
theorem tsum_enorm_inner_mul_adjoint_pow_le (A : E →L[ℂ] E) {m k : ℕ} (hm : m ≠ 0)
    (hk : k ≠ 0) :
    ∑' i, ‖⟪b i, ((A * adjoint A) ^ (m * k)) (b i)⟫_ℂ‖ₑ ≤
      (∑' i, ‖⟪b i, ((A * adjoint A) ^ m) (b i)⟫_ℂ‖ₑ) ^ k :=
  tsum_enorm_inner_pow_mul_apply_le b (mul_star_self_nonneg A) hm hk

end Complex


end ContinuousLinearMap
