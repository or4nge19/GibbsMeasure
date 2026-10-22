/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Traces of words through a Gram operator

Let `K = T T⋆` with `T : F → E` Hilbert–Schmidt. For a bounded `Y` on `E`, the word
`Y K Y⋆ K ⋯ Y K Y⋆ K` of `2N` letters has the trace of `(A A⋆)^N` on `F`, `A = T⋆ Y T`
(`ContinuousLinearMap.tsum_inner_pow_eq_of_eq_comp_adjoint`): cut the word after the first `T`
and use the cyclicity of the trace for the Hilbert–Schmidt operators `Y T ⋯` and `T⋆`. Hence over
`ℂ` these traces are nonnegative reals, and `Tr (Y K Y⋆ K)^{mk} ≤ (Tr (Y K Y⋆ K)^m)^k`
(`ContinuousLinearMap.re_tsum_inner_pow_mul_le`).

This is the step of [Y] Lemma 6.4 (3)–(4) from the transfer representation
`Z = Tr (Y₁ K⁰ Y₂ K⁰ ⋯)` with the source-free face operator `K⁰ = T T⋆` and the mirror relation
`Y_{a+1} = Y_a⋆` to `Z = Tr (A₁ A₁⋆)^{𝔫₀/2} ≥ 0` and `Z_{k𝔫₀} ≤ Z^k`. The square root of `K⁰`
of [Y] (Mercer's theorem) is replaced by the Hilbert–Schmidt factor `T`
(`MeasureTheory.HasL2Kernel.eq_comp_adjoint_of_gram`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, Lemma 6.4.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Cutting a power: `(X T⋆)^{N+1} = X (T⋆ X)^N T⋆`. -/
theorem comp_adjoint_pow_succ (X : F →L[𝕜] E) (T : F →L[𝕜] E) (N : ℕ) :
    (X ∘L adjoint T) ^ (N + 1) = X ∘L ((adjoint T ∘L X) ^ N) ∘L adjoint T := by
  induction N with
  | zero => simp only [zero_add, pow_one, pow_zero]; rfl
  | succ N ih =>
    rw [pow_succ', ih, pow_succ']
    rfl

/-- **The trace of a word through a Gram operator**: if `K = T T⋆` with `T : F → E`
Hilbert–Schmidt, then `Tr_E (Y K Y⋆ K)^{N+1} = Tr_F (A A⋆)^{N+1}` with `A = T⋆ Y T`, in any Hilbert
bases of `E` and `F`. -/
theorem tsum_inner_pow_eq_of_eq_comp_adjoint (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    {T : F →L[𝕜] E} (hT : ∑' k, ‖T (c k)‖ₑ ^ 2 ≠ ∞) {K : E →L[𝕜] E}
    (hK : K = T ∘L adjoint T) (Y : E →L[𝕜] E) (N : ℕ) :
    ∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ (N + 1)) (b i)⟫_𝕜 =
      ∑' k, ⟪c k, ((adjoint T ∘L Y ∘L T * adjoint (adjoint T ∘L Y ∘L T)) ^ (N + 1)) (c k)⟫_𝕜 := by
  set X : F →L[𝕜] E := Y ∘L T ∘L adjoint T ∘L adjoint Y ∘L T with hX
  have hword : Y * K * adjoint Y * K = X ∘L adjoint T := by
    rw [hK]
    rfl
  have hA : adjoint T ∘L Y ∘L T * adjoint (adjoint T ∘L Y ∘L T) = adjoint T ∘L X := by
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint]
    rfl
  have hTa : ∑' i, ‖adjoint T (b i)‖ₑ ^ 2 ≠ ∞ := by
    rwa [← tsum_enorm_apply_sq_eq_adjoint T c b]
  have hXs : ∑' k, ‖((X ∘L ((adjoint T ∘L X) ^ N)) (c k))‖ₑ ^ 2 ≠ ∞ := by
    have hXT : ∑' k, ‖X (c k)‖ₑ ^ 2 ≠ ∞ := by
      have h := tsum_enorm_comp_apply_sq_le (Y ∘L T ∘L adjoint T ∘L adjoint Y) T c
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT) h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hXT)
      (tsum_enorm_apply_comp_sq_le X ((adjoint T ∘L X) ^ N) c c)
  rw [hword, hA, comp_adjoint_pow_succ, ← comp_assoc,
    tsum_inner_comp_apply_comm b c hXs hTa, pow_succ']
  rfl

/-- The diagonal of `A A⋆`: `⟪x, A A⋆ x⟫ = ‖A⋆ x‖²`. -/
theorem inner_mul_adjoint_apply (A : F →L[𝕜] F) (x : F) :
    ⟪x, (A * adjoint A) x⟫_𝕜 = ((‖adjoint A x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [mul_apply_eq_comp, ← adjoint_inner_left A, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **Traces of words through a Gram operator are nonnegative and submultiplicative in the
length** ([Y] Lemma 6.4 (3)–(4)): over `ℂ`, with `K = T T⋆`, `T` Hilbert–Schmidt, the traces
`Z_m = Tr (Y K Y⋆ K)^m`, `m ≥ 1`, are nonnegative reals and `Z_{mk} ≤ Z_m^k`. -/
theorem re_tsum_inner_pow_mul_le {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) {T : F →L[ℂ] E}
    (hT : ∑' k, ‖T (c k)‖ₑ ^ 2 ≠ ∞) {K : E →L[ℂ] E} (hK : K = T ∘L adjoint T) (Y : E →L[ℂ] E)
    {m : ℕ} (hm : m ≠ 0) :
    (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ m) (b i)⟫_ℂ) =
        ((∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ m) (b i)⟫_ℂ).re : ℂ) ∧
      0 ≤ (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ m) (b i)⟫_ℂ).re ∧
      ∀ {k : ℕ}, k ≠ 0 → (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ (m * k)) (b i)⟫_ℂ).re ≤
        (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ m) (b i)⟫_ℂ).re ^ k := by
  set A : F →L[ℂ] F := adjoint T ∘L Y ∘L T with hAdef
  have hA0 : 0 ≤ A * adjoint A := mul_star_self_nonneg A
  -- `Tr (A A⋆) < ∞`: `A⋆ = T⋆ Y⋆ T` is Hilbert–Schmidt
  have hAs : ∑' k, ‖adjoint A (c k)‖ₑ ^ 2 ≠ ∞ := by
    have hAs' : adjoint A = adjoint T ∘L (adjoint Y ∘L T) := by
      rw [hAdef, adjoint_comp, adjoint_comp, adjoint_adjoint]
      rfl
    rw [hAs']
    have h1 := tsum_enorm_comp_apply_sq_le (adjoint Y) T c
    have h2 := tsum_enorm_comp_apply_sq_le (adjoint T) (adjoint Y ∘L T) c
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT) h1)) h2
  have htr1 : ∑' k, ‖⟪c k, (A * adjoint A) (c k)⟫_ℂ‖ₑ ≠ ∞ := by
    refine ne_of_eq_of_ne (tsum_congr fun k ↦ ?_) hAs
    rw [inner_mul_adjoint_apply, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- the traces of the powers
  have hpow : ∀ p : ℕ, p ≠ 0 → ∑' k, ‖⟪c k, ((A * adjoint A) ^ p) (c k)⟫_ℂ‖ₑ ≠ ∞ := fun p hp ↦
    ne_top_of_le_ne_top (ENNReal.pow_ne_top htr1) (tsum_enorm_inner_pow_apply_le c hA0 hp)
  have hZ : ∀ p : ℕ, p ≠ 0 → ∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ p) (b i)⟫_ℂ =
      ((∑' k, ‖⟪c k, ((A * adjoint A) ^ p) (c k)⟫_ℂ‖ₑ).toReal : ℂ) := by
    intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [tsum_inner_pow_eq_of_eq_comp_adjoint b c hT hK Y q]
    exact (hasSum_inner_apply_of_nonneg c (CStarAlgebra.pow_nonneg _ _ hA0) (hpow _ hp)).tsum_eq
  refine ⟨?_, ?_, fun {k} hk ↦ ?_⟩
  · rw [hZ m hm, Complex.ofReal_re]
  · rw [hZ m hm, Complex.ofReal_re]
    exact ENNReal.toReal_nonneg
  · rw [hZ (m * k) (mul_ne_zero hm hk), hZ m hm, Complex.ofReal_re, Complex.ofReal_re,
      ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (hpow m hm))
      (tsum_enorm_inner_mul_adjoint_pow_le c A hm hk)

section Complex

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) {T : F →L[ℂ] E}
  (hT : ∑' k, ‖T (c k)‖ₑ ^ 2 ≠ ∞) {K : E →L[ℂ] E} (hK : K = T ∘L adjoint T) (Y : E →L[ℂ] E)

include hT hK in
/-- **The traces of the powers of a word through a Gram operator are the traces of the powers of
a positive operator**: for `p ≠ 0`, `Tr (Y K Y⋆ K)^p = Tr (A A⋆)^p`, `A = T⋆ Y T`, finite. -/
theorem tsum_inner_pow_eq_toReal_of_eq_comp_adjoint {p : ℕ} (hp : p ≠ 0) :
    ∑' k, ‖⟪c k, (((adjoint T ∘L Y ∘L T) * adjoint (adjoint T ∘L Y ∘L T)) ^ p) (c k)⟫_ℂ‖ₑ ≠ ∞ ∧
      ∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ p) (b i)⟫_ℂ =
        ((∑' k, ‖⟪c k, (((adjoint T ∘L Y ∘L T) * adjoint (adjoint T ∘L Y ∘L T)) ^ p)
          (c k)⟫_ℂ‖ₑ).toReal : ℂ) := by
  set A : F →L[ℂ] F := adjoint T ∘L Y ∘L T with hAdef
  have hA0 : 0 ≤ A * adjoint A := mul_star_self_nonneg A
  have hAs : ∑' k, ‖adjoint A (c k)‖ₑ ^ 2 ≠ ∞ := by
    have hAs' : adjoint A = adjoint T ∘L (adjoint Y ∘L T) := by
      rw [hAdef, adjoint_comp, adjoint_comp, adjoint_adjoint]
      rfl
    rw [hAs']
    have h1 := tsum_enorm_comp_apply_sq_le (adjoint Y) T c
    have h2 := tsum_enorm_comp_apply_sq_le (adjoint T) (adjoint Y ∘L T) c
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT) h1)) h2
  have htr1 : ∑' k, ‖⟪c k, (A * adjoint A) (c k)⟫_ℂ‖ₑ ≠ ∞ := by
    refine ne_of_eq_of_ne (tsum_congr fun k ↦ ?_) hAs
    rw [inner_mul_adjoint_apply, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpow : ∑' k, ‖⟪c k, ((A * adjoint A) ^ p) (c k)⟫_ℂ‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top htr1) (tsum_enorm_inner_pow_apply_le c hA0 hp)
  refine ⟨hpow, ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [tsum_inner_pow_eq_of_eq_comp_adjoint b c hT hK Y q]
  exact (hasSum_inner_apply_of_nonneg c (CStarAlgebra.pow_nonneg _ _ hA0) hpow).tsum_eq

include hT hK in
/-- **Schatten monotonicity of the traces of a word through a Gram operator** ([Y] Remark 6.6):
`(Tr (Y K Y⋆ K)^q)^p ≤ (Tr (Y K Y⋆ K)^p)^q` for `1 ≤ p ≤ q`, i.e. `p ↦ (Tr ⋯^p)^{1/p}` is
non-increasing, with no divisibility between `p` and `q`. -/
theorem re_tsum_inner_pow_pow_le {p q : ℕ} (hp : p ≠ 0) (hpq : p ≤ q) :
    (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ q) (b i)⟫_ℂ).re ^ p ≤
      (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ p) (b i)⟫_ℂ).re ^ q := by
  have hq : q ≠ 0 := by omega
  obtain ⟨hp', ep⟩ := tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y hp
  obtain ⟨-, eq⟩ := tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y hq
  rw [ep, eq, Complex.ofReal_re, Complex.ofReal_re, ← ENNReal.toReal_pow, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hp')
    (tsum_enorm_inner_pow_apply_pow_le c (mul_star_self_nonneg _) hp hpq)

include hT hK in
/-- **Log-convexity of the traces of a word through a Gram operator** ([Y] Remark 6.6):
`(Tr W^n)^{q-p} ≤ (Tr W^p)^{q-n} (Tr W^q)^{n-p}` for `1 ≤ p ≤ n ≤ q`, `W = Y K Y⋆ K`. -/
theorem re_tsum_inner_pow_pow_le_mul {p n q : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (hnq : n ≤ q) :
    (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ n) (b i)⟫_ℂ).re ^ (q - p) ≤
      (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ p) (b i)⟫_ℂ).re ^ (q - n) *
        (∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ q) (b i)⟫_ℂ).re ^ (n - p) := by
  obtain ⟨hp', ep⟩ := tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y (by omega : p ≠ 0)
  obtain ⟨-, en⟩ := tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y (by omega : n ≠ 0)
  obtain ⟨hq', eq⟩ := tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y (by omega : q ≠ 0)
  rw [ep, en, eq, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, ← ENNReal.toReal_pow,
    ← ENNReal.toReal_pow, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top hp') (ENNReal.pow_ne_top hq'))
    (tsum_enorm_inner_pow_apply_pow_le_mul c (mul_star_self_nonneg _) hp hpn hnq)

end Complex

end ContinuousLinearMap
