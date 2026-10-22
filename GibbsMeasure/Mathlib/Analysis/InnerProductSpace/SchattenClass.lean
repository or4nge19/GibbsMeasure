/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.ApproximationNumbers
public import GibbsMeasure.Mathlib.Analysis.MeanInequalities.Majorization
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Positive
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Schatten classes of operators on Hilbert spaces

For a bounded operator `T : E →L[𝕜] F` between Hilbert spaces with singular values
`sₙ(T) = aₙ(T)` (`ContinuousLinearMap.approximationNumber`) and `p > 0`,

  `‖T‖_p = (∑ₙ sₙ(T)^p)^{1/p} ∈ [0, ∞]` (`ContinuousLinearMap.eSchattenNorm`),

and `T` is in the Schatten class `S_p` when `‖T‖_p < ∞` (`ContinuousLinearMap.IsSchatten`). An
operator of finite Schatten norm is compact (`ContinuousLinearMap.isCompactOperator_of_isSchatten`).
All inequalities are stated in `ℝ≥0∞` and need no membership hypothesis (real forms for members:
`schattenNorm_comp_le`, `schattenNorm_add_le`, `norm_tsum_inner_comp_apply_le`); the memberships
follow
(`IsSchatten.comp_left`, `IsSchatten.comp_right`, `IsSchatten.comp`, `IsSchatten.add`,
`IsSchatten.adjoint`).

* the ideal property `‖A T B‖_p ≤ ‖A‖ ‖T‖_p ‖B‖` (`eSchattenNorm_comp_le_norm_mul`,
  `eSchattenNorm_comp_le_mul_norm`), `‖T†‖_p = ‖T‖_p` (`eSchattenNorm_adjoint`), and
  `sₙ(A T) ≤ ‖A‖ sₙ(T)` (`approximationNumber_comp_le_norm_mul`);
* **Hölder's inequality** (`eSchattenNorm_comp_le`): `‖A B‖_r ≤ ‖A‖_p ‖B‖_q` for
  `1/r = 1/p + 1/q`, from Horn's inequality, weak log-majorization and Hölder's inequality for
  sums;
* **monotonicity in the exponent** (`eSchattenNorm_le_eSchattenNorm_of_le`, `IsSchatten.mono`):
  `‖T‖_q ≤ ‖T‖_p` for `p ≤ q`, so `S_p ⊆ S_q`;
* **Minkowski's inequality** (`eSchattenNorm_add_le`): `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p` for `p ≥ 1`,
  from Ky Fan's inequality;
* **the trace bound** (`tsum_enorm_inner_apply_le_eSchattenNorm_one`): in every Hilbert basis,
  `∑ᵢ |⟪eᵢ, T eᵢ⟫| ≤ ‖T‖₁`; with Hölder, `|tr (A B)| ≤ ‖A‖_p ‖B‖_q` for conjugate `p`, `q`
  (`enorm_tsum_inner_comp_apply_le`);
* **Hilbert–Schmidt** (`tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq`): `∑ᵢ ‖T eᵢ‖² = ‖T‖₂²`, so
  `S₂` is the class of Hilbert–Schmidt operators of
  `Analysis/InnerProductSpace/TraceClass/HilbertSchmidt.lean`, and the cyclicity of the trace
  there reads `tr (A B) = tr (B A)` for `A`, `B ∈ S₂` (`tsum_inner_comp_apply_comm_of_isSchatten`);
* **density and cyclicity**: operators of finite rank are dense in `S_q`
  (`exists_tendsto_eSchattenNorm_sub`, through `B P_V` with `V = range R†` for finite-rank
  approximants `R` and dominated convergence), and `tr (A B) = tr (B A)` for `A ∈ S_p`, `B ∈ S_q`,
  `1/p + 1/q = 1`, in any Hilbert bases (`tsum_inner_comp_apply_comm_of_holderConjugate`; with a
  finite-rank factor, `tsum_inner_comp_apply_comm_of_rank_lt`), and `tr (C T) = tr (T C)` for
  `T ∈ S₁` and `C` bounded (`tsum_inner_comp_apply_comm_of_isSchatten_one`), through
  `|tr X - tr Y| ≤ ‖X - Y‖₁` (`enorm_tsum_inner_apply_sub_le`); hence the trace of a trace-class
  operator does not depend on the Hilbert basis (`tsum_inner_apply_eq_of_isSchatten_one`);
* **finite dimensions** (`toReal_eSchattenNorm_eq_schattenNorm`): `‖T‖_p` is the Schatten norm
  `LinearMap.schattenNorm` of `Analysis/InnerProductSpace/SchattenNorm.lean`.
-/

@[expose] public section

open Filter Topology Finset ENNReal Submodule Module
open scoped InnerProduct InnerProductSpace NNReal

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The Schatten `p`-norm `(∑ₙ sₙ(T)^p)^{1/p} ∈ [0, ∞]`. -/
noncomputable def eSchattenNorm (T : E →L[𝕜] F) (p : ℝ) : ℝ≥0∞ :=
  (∑' n, ENNReal.ofReal (T.approximationNumber n) ^ p) ^ p⁻¹

/-- `T` is in the Schatten class `S_p`. -/
def IsSchatten (p : ℝ) (T : E →L[𝕜] F) : Prop := T.eSchattenNorm p ≠ ∞

/-- The Schatten `p`-norm as a real number (`0` outside `S_p`). -/
noncomputable def schattenNorm (T : E →L[𝕜] F) (p : ℝ) : ℝ := (T.eSchattenNorm p).toReal

variable {p q r : ℝ} {T : E →L[𝕜] F}

theorem eSchattenNorm_rpow (hp : 0 < p) (T : E →L[𝕜] F) :
    T.eSchattenNorm p ^ p = ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ p := by
  rw [eSchattenNorm, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

theorem eSchattenNorm_eq_top_iff (hp : 0 < p) :
    T.eSchattenNorm p = ∞ ↔ ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ p = ∞ := by
  rw [eSchattenNorm, ENNReal.rpow_eq_top_iff_of_pos (inv_pos.2 hp)]

theorem ofReal_approximationNumber_le_eSchattenNorm (hp : 0 < p) (T : E →L[𝕜] F) (n : ℕ) :
    ENNReal.ofReal (T.approximationNumber n) ≤ T.eSchattenNorm p := by
  have h : ENNReal.ofReal (T.approximationNumber n) ^ p ≤ T.eSchattenNorm p ^ p := by
    rw [eSchattenNorm_rpow hp]
    exact ENNReal.le_tsum (f := fun n ↦ ENNReal.ofReal (T.approximationNumber n) ^ p) n
  exact (ENNReal.rpow_le_rpow_iff hp).1 h

/-- `‖T‖ ≤ ‖T‖_p`. -/
theorem ofReal_norm_le_eSchattenNorm (hp : 0 < p) (T : E →L[𝕜] F) :
    ENNReal.ofReal ‖T‖ ≤ T.eSchattenNorm p := by
  simpa [approximationNumber_zero] using ofReal_approximationNumber_le_eSchattenNorm hp T 0

/-- An operator of finite Schatten norm is a norm limit of finite-rank operators. -/
theorem tendsto_approximationNumber_of_isSchatten (hp : 0 < p) (hT : T.IsSchatten p) :
    Tendsto T.approximationNumber atTop (𝓝 0) := by
  have hs := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top
    ((eSchattenNorm_eq_top_iff hp).not.1 hT)
  rw [Nat.cofinite_eq_atTop] at hs
  have h2 : Tendsto (fun n ↦ ENNReal.ofReal (T.approximationNumber n)) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp hs
    simp only [Function.comp_def, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
      ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] at h1
    exact h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simpa [Function.comp_def, ENNReal.toReal_ofReal (approximationNumber_nonneg T _)] using h3

theorem isCompactOperator_of_isSchatten [CompleteSpace F] (hp : 0 < p) (hT : T.IsSchatten p) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto_approximationNumber (tendsto_approximationNumber_of_isSchatten hp hT)

/-- `‖T‖_p = ∞` unless `T` is compact. -/
theorem eSchattenNorm_eq_top_of_not_tendsto (hp : 0 < p)
    (hT : ¬ Tendsto T.approximationNumber atTop (𝓝 0)) : T.eSchattenNorm p = ∞ := by
  by_contra h
  exact hT (tendsto_approximationNumber_of_isSchatten hp h)

theorem eSchattenNorm_eq_zero_iff (hp : 0 < p) : T.eSchattenNorm p = 0 ↔ T = 0 := by
  constructor
  · intro h
    have := ofReal_norm_le_eSchattenNorm hp T
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact norm_le_zero_iff.1 this
  · rintro rfl
    have h0 : ∀ n, (0 : E →L[𝕜] F).approximationNumber n = 0 := fun n ↦
      le_antisymm ((approximationNumber_le_norm _ n).trans_eq norm_zero)
        (approximationNumber_nonneg _ n)
    simp [eSchattenNorm, h0, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]

/-! ### Sums of powers of nonnegative sequences in `ℝ≥0∞` -/

theorem _root_.ENNReal.tsum_ofReal_rpow_eq_iSup {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hp : 0 ≤ p) :
    ∑' n, ENNReal.ofReal (a n) ^ p = ⨆ k, ENNReal.ofReal (∑ n ∈ range k, a n ^ p) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun k ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (ha n) p]
  exact sum_congr rfl fun n _ ↦ ENNReal.ofReal_rpow_of_nonneg (ha n) hp

theorem _root_.ENNReal.ofReal_sum_range_rpow_le_tsum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hp : 0 ≤ p) (k : ℕ) :
    ENNReal.ofReal (∑ n ∈ range k, a n ^ p) ≤ ∑' n, ENNReal.ofReal (a n) ^ p := by
  rw [ENNReal.tsum_ofReal_rpow_eq_iSup ha hp]
  exact le_iSup (fun k ↦ ENNReal.ofReal (∑ n ∈ range k, a n ^ p)) k

/-- If `aₙ ≤ c bₙ` then `(∑ aₙ^p)^{1/p} ≤ c (∑ bₙ^p)^{1/p}`. -/
theorem _root_.ENNReal.tsum_rpow_rpow_inv_le_mul {a b : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ n, a n ≤ c * b n) :
    (∑' n, a n ^ p) ^ p⁻¹ ≤ c * (∑' n, b n ^ p) ^ p⁻¹ := by
  calc (∑' n, a n ^ p) ^ p⁻¹ ≤ (∑' n, c ^ p * b n ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          exact ENNReal.rpow_le_rpow (h n) hp.le) (inv_nonneg.2 hp.le)
    _ = c * (∑' n, b n ^ p) ^ p⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

/-! ### The ideal property and adjoints -/

/-- `‖A T‖_p ≤ ‖A‖ ‖T‖_p`. -/
theorem eSchattenNorm_comp_le_norm_mul (hp : 0 < p) (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).eSchattenNorm p ≤ ENNReal.ofReal ‖A‖ * T.eSchattenNorm p :=
  ENNReal.tsum_rpow_rpow_inv_le_mul hp fun n ↦ by
    rw [← ENNReal.ofReal_mul (norm_nonneg A)]
    exact ENNReal.ofReal_le_ofReal (approximationNumber_comp_le_norm_mul A T n)

/-- `‖T B‖_p ≤ ‖T‖_p ‖B‖`. -/
theorem eSchattenNorm_comp_le_mul_norm (hp : 0 < p) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).eSchattenNorm p ≤ T.eSchattenNorm p * ENNReal.ofReal ‖B‖ := by
  rw [mul_comm]
  exact ENNReal.tsum_rpow_rpow_inv_le_mul hp fun n ↦ by
    rw [← ENNReal.ofReal_mul (norm_nonneg B), mul_comm]
    exact ENNReal.ofReal_le_ofReal (approximationNumber_comp_le_mul_norm T B n)

theorem eSchattenNorm_adjoint [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) :
    (T†).eSchattenNorm p = T.eSchattenNorm p := by
  simp only [eSchattenNorm, approximationNumber_adjoint]

/-! ### Hölder's inequality -/

/-- Hölder's inequality for the first `k` singular values. -/
theorem sum_range_approximationNumber_comp_rpow_le [CompleteSpace E] [CompleteSpace F]
    (hpqr : p.HolderTriple q r) (A : F →L[𝕜] G) {B : E →L[𝕜] F}
    (hB : Tendsto B.approximationNumber atTop (𝓝 0)) (k : ℕ) :
    ∑ i ∈ range k, (A ∘L B).approximationNumber i ^ r ≤
      (∑ i ∈ range k, A.approximationNumber i ^ p) ^ (r / p) *
        (∑ i ∈ range k, B.approximationNumber i ^ q) ^ (r / q) := by
  obtain ⟨hp, hq, hr⟩ := hpqr.all_pos
  set a := fun i ↦ A.approximationNumber i
  set b := fun i ↦ B.approximationNumber i
  have ha : ∀ i, 0 ≤ a i := A.approximationNumber_nonneg
  have hb : ∀ i, 0 ≤ b i := B.approximationNumber_nonneg
  -- Horn's inequality and weak log-majorization
  have h1 : ∑ i ∈ range k, (A ∘L B).approximationNumber i ^ r ≤
      ∑ i ∈ range k, (a i * b i) ^ r :=
    sum_range_rpow_le_of_prod_range_le (approximationNumber_antitone _)
      (approximationNumber_nonneg _) (fun i ↦ mul_nonneg (ha i) (hb i)) hr fun k _ ↦ by
        rw [prod_mul_distrib]
        exact prod_approximationNumber_comp_le A hB k
  -- Hölder's inequality for sums, with the conjugate exponents `p / r` and `q / r`
  have h2 : ∑ i ∈ range k, (a i * b i) ^ r ≤
      (∑ i ∈ range k, a i ^ p) ^ (r / p) * (∑ i ∈ range k, b i ^ q) ^ (r / q) := by
    have key := Real.inner_le_Lp_mul_Lq_of_nonneg (range k) hpqr.holderConjugate_div_div
      (f := fun i ↦ a i ^ r) (g := fun i ↦ b i ^ r) (fun i _ ↦ Real.rpow_nonneg (ha i) r)
      (fun i _ ↦ Real.rpow_nonneg (hb i) r)
    have e : ∀ (x s : ℝ), 0 ≤ x → 0 < s → (x ^ r) ^ (s / r) = x ^ s := fun x s hx hs ↦ by
      rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hr.ne']
    simp only [e _ _ (ha _) hp, e _ _ (hb _) hq, one_div_div] at key
    simpa only [Real.mul_rpow (ha _) (hb _)] using key
  exact h1.trans h2

/-- **Hölder's inequality for Schatten norms**: `‖A B‖_r ≤ ‖A‖_p ‖B‖_q` for
`1/r = 1/p + 1/q`. -/
theorem eSchattenNorm_comp_le [CompleteSpace E] [CompleteSpace F] (hpqr : p.HolderTriple q r)
    (A : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L B).eSchattenNorm r ≤ A.eSchattenNorm p * B.eSchattenNorm q := by
  obtain ⟨hp, hq, hr⟩ := hpqr.all_pos
  by_cases hB : Tendsto B.approximationNumber atTop (𝓝 0)
  swap
  · rw [eSchattenNorm_eq_top_of_not_tendsto hq hB]
    rcases eq_or_ne A 0 with rfl | hA
    · simp [(eSchattenNorm_eq_zero_iff hr).2]
    · rw [ENNReal.mul_top ((eSchattenNorm_eq_zero_iff hp).not.2 hA)]
      exact le_top
  set X := ∑' n, ENNReal.ofReal (A.approximationNumber n) ^ p
  set Y := ∑' n, ENNReal.ofReal (B.approximationNumber n) ^ q
  have hsum : ∑' n, ENNReal.ofReal ((A ∘L B).approximationNumber n) ^ r ≤
      X ^ (r / p) * Y ^ (r / q) := by
    rw [ENNReal.tsum_ofReal_rpow_eq_iSup (approximationNumber_nonneg _) hr.le]
    refine iSup_le fun k ↦ ?_
    refine (ENNReal.ofReal_le_ofReal
      (sum_range_approximationNumber_comp_rpow_le hpqr A hB k)).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sum_nonneg fun i _ ↦
      Real.rpow_nonneg (approximationNumber_nonneg _ i) _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun i _ ↦
        Real.rpow_nonneg (approximationNumber_nonneg _ i) _) (div_pos hr hp).le,
      ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun i _ ↦
        Real.rpow_nonneg (approximationNumber_nonneg _ i) _) (div_pos hr hq).le]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_sum_range_rpow_le_tsum
      (approximationNumber_nonneg _) hp.le k) (div_pos hr hp).le)
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_sum_range_rpow_le_tsum
      (approximationNumber_nonneg _) hq.le k) (div_pos hr hq).le)
  calc (A ∘L B).eSchattenNorm r ≤ (X ^ (r / p) * Y ^ (r / q)) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hr.le)
    _ = A.eSchattenNorm p * B.eSchattenNorm q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, eSchattenNorm, eSchattenNorm]
        congr 2 <;> field_simp

/-! ### Minkowski's inequality -/

/-- **Minkowski's inequality for Schatten norms**: `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p` for `p ≥ 1`. -/
theorem eSchattenNorm_add_le [CompleteSpace E] [CompleteSpace F] (hp : 1 ≤ p)
    (A B : E →L[𝕜] F) :
    (A + B).eSchattenNorm p ≤ A.eSchattenNorm p + B.eSchattenNorm p := by
  have hp₀ : 0 < p := by linarith
  by_cases hA : Tendsto A.approximationNumber atTop (𝓝 0)
  swap
  · rw [eSchattenNorm_eq_top_of_not_tendsto hp₀ hA, top_add]
    exact le_top
  by_cases hB : Tendsto B.approximationNumber atTop (𝓝 0)
  swap
  · rw [eSchattenNorm_eq_top_of_not_tendsto hp₀ hB, add_top]
    exact le_top
  set a := fun i ↦ A.approximationNumber i
  set b := fun i ↦ B.approximationNumber i
  have ha : ∀ i, 0 ≤ a i := A.approximationNumber_nonneg
  have hb : ∀ i, 0 ≤ b i := B.approximationNumber_nonneg
  -- the partial sums
  have hk : ∀ k, ENNReal.ofReal (∑ i ∈ range k, (A + B).approximationNumber i ^ p) ≤
      (A.eSchattenNorm p + B.eSchattenNorm p) ^ p := fun k ↦ by
    have h1 : ∑ i ∈ range k, (A + B).approximationNumber i ^ p ≤
        ∑ i ∈ range k, (a i + b i) ^ p :=
      sum_range_rpow_le_of_sum_range_le (approximationNumber_antitone _)
        (approximationNumber_nonneg _) (fun i ↦ add_nonneg (ha i) (hb i)) hp fun k _ ↦ by
          rw [sum_add_distrib]
          exact sum_approximationNumber_add_le hA hB k
    have h2 := Real.Lp_add_le_of_nonneg (range k) hp (f := a) (g := b) (fun i _ ↦ ha i)
      (fun i _ ↦ hb i)
    have hS : ∀ (x : ℕ → ℝ), (∀ i, 0 ≤ x i) → 0 ≤ ∑ i ∈ range k, x i ^ p :=
      fun x hx ↦ sum_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) p
    have h3 : (∑ i ∈ range k, (a i + b i) ^ p) ^ (1 / p) ≤
        (∑ i ∈ range k, a i ^ p) ^ (1 / p) + (∑ i ∈ range k, b i ^ p) ^ (1 / p) := h2
    have hle : ∑ i ∈ range k, (A + B).approximationNumber i ^ p ≤
        ((∑ i ∈ range k, a i ^ p) ^ (1 / p) + (∑ i ∈ range k, b i ^ p) ^ (1 / p)) ^ p := by
      refine h1.trans ?_
      have := Real.rpow_le_rpow (Real.rpow_nonneg (hS _ fun i ↦ add_nonneg (ha i) (hb i)) _) h3
        hp₀.le
      rwa [← Real.rpow_mul (hS _ fun i ↦ add_nonneg (ha i) (hb i)), one_div_mul_cancel hp₀.ne',
        Real.rpow_one] at this
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (add_nonneg (Real.rpow_nonneg (hS _ ha) _)
      (Real.rpow_nonneg (hS _ hb) _)) hp₀.le]
    refine ENNReal.rpow_le_rpow ?_ hp₀.le
    rw [ENNReal.ofReal_add (Real.rpow_nonneg (hS _ ha) _) (Real.rpow_nonneg (hS _ hb) _)]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_rpow_of_nonneg (hS _ ha) (by positivity), eSchattenNorm, one_div]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_sum_range_rpow_le_tsum ha hp₀.le k)
        (by positivity)
    · rw [← ENNReal.ofReal_rpow_of_nonneg (hS _ hb) (by positivity), eSchattenNorm, one_div]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_sum_range_rpow_le_tsum hb hp₀.le k)
        (by positivity)
  have hsum : (A + B).eSchattenNorm p ^ p ≤ (A.eSchattenNorm p + B.eSchattenNorm p) ^ p := by
    rw [eSchattenNorm_rpow hp₀, ENNReal.tsum_ofReal_rpow_eq_iSup (approximationNumber_nonneg _)
      hp₀.le]
    exact iSup_le hk
  exact (ENNReal.rpow_le_rpow_iff hp₀).1 hsum

/-! ### The trace bound -/

/-- In every orthonormal basis of a finite-dimensional space,
`∑ᵢ |⟪eᵢ, S eᵢ⟫| ≤ ∑ⱼ sⱼ(S)`: the diagonal is dominated by the trace norm. -/
theorem _root_.LinearMap.sum_norm_inner_apply_le_sum_singularValues {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] {ι : Type*}
    [Fintype ι] (ob : OrthonormalBasis ι 𝕜 V) (S : V →ₗ[𝕜] V) :
    ∑ i, ‖⟪ob i, S (ob i)⟫_𝕜‖ ≤ ∑ j ∈ range (finrank 𝕜 V), S.singularValues j := by
  classical
  set z : ι → 𝕜 := fun i ↦ ⟪ob i, S (ob i)⟫_𝕜
  set c : ι → 𝕜 := fun i ↦ if z i = 0 then 0 else star (z i) / (‖z i‖ : 𝕜)
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i ↦ by
    by_cases h : z i = 0
    · simp [c, h]
    · simp only [c, ite_eq_right h, norm_div, norm_star, RCLike.norm_ofReal,
        abs_norm]
      rw [div_self (norm_ne_zero_iff.2 h)]
  have hcz : ∀ i, c i * z i = (‖z i‖ : 𝕜) := fun i ↦ by
    by_cases h : z i = 0
    · simp [c, h]
    · simp only [c, ite_eq_right h]
      rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, div_eq_iff (by
        exact_mod_cast norm_ne_zero_iff.2 h)]
      ring
  set D : V →ₗ[𝕜] V := ∑ i, c i • (innerₛₗ 𝕜 (ob i)).smulRight (ob i)
  have hD : ∀ y, D y = ∑ i, (c i * ⟪ob i, y⟫_𝕜) • ob i := fun y ↦ by
    simp [D, mul_smul]
  have hDinner : ∀ i y, ⟪ob i, D y⟫_𝕜 = c i * ⟪ob i, y⟫_𝕜 := fun i y ↦ by
    rw [hD]
    exact ob.orthonormal.inner_right_sum _ (mem_univ i)
  have hD₁ : ∀ y, ‖D y‖ ≤ ‖y‖ := fun y ↦ by
    have h : ‖D y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← ob.sum_sq_norm_inner_right (D y), ← ob.sum_sq_norm_inner_right y]
      refine sum_le_sum fun i _ ↦ ?_
      rw [hDinner, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (hc i)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hrank : finrank 𝕜 (LinearMap.range D) ≤ finrank 𝕜 V := Submodule.finrank_le _
  have htr : LinearMap.trace 𝕜 V (D ∘ₗ S) = ((∑ i, ‖z i‖ : ℝ) : 𝕜) := by
    rw [LinearMap.trace_eq_sum_inner _ ob]
    push_cast
    exact sum_congr rfl fun i _ ↦ by
      rw [Function.comp_apply, hDinner, hcz]
  have h := LinearMap.norm_trace_comp_le_sum_singularValues hrank hD₁ S
  rwa [htr, RCLike.norm_ofReal, abs_of_nonneg (sum_nonneg fun i _ ↦ norm_nonneg _)] at h

/-- **The trace bound**: in every Hilbert basis, `∑ᵢ |⟪eᵢ, T eᵢ⟫| ≤ ‖T‖₁`. -/
theorem tsum_enorm_inner_apply_le_eSchattenNorm_one {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    (T : E →L[𝕜] E) : ∑' i, ‖⟪b i, T (b i)⟫_𝕜‖ₑ ≤ T.eSchattenNorm 1 := by
  classical
  have h1 : T.eSchattenNorm 1 = ∑' n, ENNReal.ofReal (T.approximationNumber n) := by
    simp [eSchattenNorm]
  rw [h1, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun I ↦ ?_
  set V := span 𝕜 (b '' I)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (I.finite_toSet.image b)
  set v : I → V := fun i ↦ ⟨b i, subset_span ⟨i, i.2, rfl⟩⟩
  have hon : Orthonormal 𝕜 v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [v]
      exact b.orthonormal.1 i
    · simp only [v, Submodule.coe_inner]
      exact b.orthonormal.2 (fun h ↦ hij (Subtype.ext h))
  have hsp : ⊤ ≤ span 𝕜 (Set.range v) := by
    rw [← span_span_coe_preimage (R := 𝕜) (s := b '' (I : Set ι))]
    refine span_mono fun x hx ↦ ?_
    obtain ⟨i, hi, hix⟩ := hx
    exact ⟨⟨i, hi⟩, Subtype.ext hix⟩
  set ob := OrthonormalBasis.mk hon hsp
  have hob : ∀ i, (ob i : E) = b i := fun i ↦ by simp [ob, v]
  set S := ((T.compress V V : V →L[𝕜] V) : V →ₗ[𝕜] V)
  have hS : ∀ i, ⟪ob i, S (ob i)⟫_𝕜 = ⟪b i, T (b i)⟫_𝕜 := fun i ↦ by
    simp only [S, compress, coe_coe, comp_apply, subtypeL_apply]
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left, hob]
  have hfin := LinearMap.sum_norm_inner_apply_le_sum_singularValues ob S
  simp only [hS] at hfin
  have hsum : ∑ i ∈ I, ‖⟪b i, T (b i)⟫_𝕜‖ₑ = ENNReal.ofReal (∑ i : I, ‖⟪b i, T (b i)⟫_𝕜‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _, ← sum_coe_sort I]
    exact sum_congr rfl fun i _ ↦ (ofReal_norm _).symm
  have hle : ∑ j ∈ range (finrank 𝕜 V), S.singularValues j ≤
      ∑ j ∈ range (finrank 𝕜 V), T.approximationNumber j := sum_le_sum fun j _ ↦ by
    rw [← approximationNumber_eq_singularValues]
    exact approximationNumber_compress_le T V V j
  rw [hsum]
  refine (ENNReal.ofReal_le_ofReal (hfin.trans hle)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ approximationNumber_nonneg T j]
  exact ENNReal.sum_le_tsum _

/-- **Hölder's inequality for the trace**: `|tr (A B)| ≤ ‖A‖_p ‖B‖_q` for conjugate `p`, `q`,
in every Hilbert basis. -/
theorem enorm_tsum_inner_comp_apply_le [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) (hpq : p.HolderConjugate q) (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ‖∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜‖ₑ ≤ A.eSchattenNorm p * B.eSchattenNorm q :=
  enorm_tsum_le_tsum_enorm.trans ((tsum_enorm_inner_apply_le_eSchattenNorm_one b _).trans
    (eSchattenNorm_comp_le hpq A B))

/-! ### Finite dimensions -/

theorem tsum_ofReal_rpow_eq_sum_range [FiniteDimensional 𝕜 E] (hp : 0 < p) (T : E →L[𝕜] F) :
    ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ p =
      ENNReal.ofReal (∑ n ∈ range (finrank 𝕜 E), T.approximationNumber n ^ p) := by
  have hN : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) ≤ finrank 𝕜 E :=
    LinearMap.finrank_range_le _
  have hzero : ∀ n, finrank 𝕜 E ≤ n → T.approximationNumber n = 0 := fun n hn ↦ by
    have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := inferInstance
    refine approximationNumber_eq_zero_of_rank_le ?_
    rw [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
    exact hN.trans hn
  rw [tsum_eq_sum (s := range (finrank 𝕜 E)) fun n hn ↦ by
      rw [hzero n (by simpa using hn), ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp],
    ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (approximationNumber_nonneg _ n) p]
  exact sum_congr rfl fun n _ ↦ ENNReal.ofReal_rpow_of_nonneg
    (approximationNumber_nonneg _ n) hp.le

theorem eSchattenNorm_ne_top [FiniteDimensional 𝕜 E] (hp : 0 < p) (T : E →L[𝕜] F) :
    T.eSchattenNorm p ≠ ∞ := by
  rw [eSchattenNorm, tsum_ofReal_rpow_eq_sum_range hp]
  exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) ENNReal.ofReal_ne_top

/-- In finite dimensions `‖T‖_p` is the Schatten norm `LinearMap.schattenNorm` of the linear map
`T`. -/
theorem toReal_eSchattenNorm_eq_schattenNorm [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (hp : 0 < p) (T : E →L[𝕜] F) :
    (T.eSchattenNorm p).toReal = (T : E →ₗ[𝕜] F).schattenNorm p := by
  have hS : 0 ≤ ∑ n ∈ range (finrank 𝕜 E), T.approximationNumber n ^ p :=
    sum_nonneg fun n _ ↦ Real.rpow_nonneg (approximationNumber_nonneg _ n) p
  rw [eSchattenNorm, tsum_ofReal_rpow_eq_sum_range hp, ENNReal.ofReal_rpow_of_nonneg hS
    (inv_nonneg.2 hp.le), ENNReal.toReal_ofReal (Real.rpow_nonneg hS _),
    LinearMap.schattenNorm_eq_sum_range _ hp.ne' (LinearMap.finrank_range_le _)]
  simp only [approximationNumber_eq_singularValues]

/-! ### Hilbert–Schmidt operators -/

/-- In finite dimensions, `∑ᵢ ‖S eᵢ‖² = ∑ⱼ sⱼ(S)²` in every orthonormal basis. -/
theorem sum_norm_apply_sq_eq_sum_approximationNumber_sq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] {ι : Type*} [Fintype ι]
    (ob : OrthonormalBasis ι 𝕜 V) (S : V →L[𝕜] W) :
    ∑ i, ‖S (ob i)‖ ^ 2 = ∑ j ∈ range (finrank 𝕜 V), S.approximationNumber j ^ (2 : ℝ) := by
  have h := (S : V →ₗ[𝕜] W).schattenNorm_two_sq ob
  rw [LinearMap.schattenNorm_eq_sum_range _ two_ne_zero (LinearMap.finrank_range_le _),
    ← Real.rpow_natCast, ← Real.rpow_mul (sum_nonneg fun j _ ↦ Real.rpow_nonneg
      (LinearMap.singularValues_nonneg _ j) _)] at h
  norm_num at h
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [approximationNumber_eq_singularValues, Real.rpow_two]

/-- The Hilbert–Schmidt sum is at most `∑ⱼ sⱼ(T)²`. -/
theorem tsum_enorm_apply_sq_le {ι : Type*} (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] F) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 ≤ ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ (2 : ℝ) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun I ↦ ?_
  set V := span 𝕜 (b '' I)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (I.finite_toSet.image b)
  set W := LinearMap.range ((T ∘L V.subtypeL : V →L[𝕜] F) : V →ₗ[𝕜] F)
  set v : I → V := fun i ↦ ⟨b i, subset_span ⟨i, i.2, rfl⟩⟩
  have hon : Orthonormal 𝕜 v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [v]
      exact b.orthonormal.1 i
    · simp only [v, Submodule.coe_inner]
      exact b.orthonormal.2 (fun h ↦ hij (Subtype.ext h))
  have hsp : ⊤ ≤ span 𝕜 (Set.range v) := by
    rw [← span_span_coe_preimage (R := 𝕜) (s := b '' (I : Set ι))]
    refine span_mono fun x hx ↦ ?_
    obtain ⟨i, hi, hix⟩ := hx
    exact ⟨⟨i, hi⟩, Subtype.ext hix⟩
  set ob := OrthonormalBasis.mk hon hsp
  have hob : ∀ i, (ob i : E) = b i := fun i ↦ by simp [ob, v]
  have hS : ∀ i, ‖(T.compress V W) (ob i)‖ = ‖T (b i)‖ := fun i ↦ by
    simp only [compress, comp_apply, subtypeL_apply]
    have hmem : T (ob i : E) ∈ W := LinearMap.mem_range.2 ⟨ob i, rfl⟩
    rw [Submodule.norm_orthogonalProjectionOnto_apply (K := W) hmem, hob]
  have hfin := sum_norm_apply_sq_eq_sum_approximationNumber_sq ob (T.compress V W)
  simp only [hS] at hfin
  have hsum : ∑ i ∈ I, ‖T (b i)‖ₑ ^ 2 = ENNReal.ofReal (∑ i : I, ‖T (b i)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← sum_coe_sort I]
    exact sum_congr rfl fun i _ ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hsum, hfin]
  refine le_trans (ENNReal.ofReal_le_ofReal (sum_le_sum fun j _ ↦ Real.rpow_le_rpow
    (approximationNumber_nonneg _ j) (approximationNumber_compress_le T V W j) zero_le_two))
    (ENNReal.ofReal_sum_range_rpow_le_tsum (approximationNumber_nonneg T) zero_le_two _)

/-- For a finite-dimensional subspace `V` with orthonormal basis `ob`, `∑ ‖T (ob i)‖²` is at most
the Hilbert–Schmidt sum of `T` in any Hilbert basis. -/
theorem sum_enorm_apply_sq_le_tsum [CompleteSpace E] [CompleteSpace F] {ι κ : Type*}
    [Fintype κ] (b : HilbertBasis ι 𝕜 E) (V : Submodule 𝕜 E) (ob : OrthonormalBasis κ 𝕜 V)
    (T : E →L[𝕜] F) : ∑ i, ‖T (ob i)‖ₑ ^ 2 ≤ ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  classical
  have hon : Orthonormal 𝕜 fun i ↦ (ob i : E) := ob.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  obtain ⟨w, b', hsw, hb'⟩ := hon.toSubtypeRange.exists_hilbertBasis_extension
  rw [tsum_enorm_apply_sq_eq T b b']
  set f : κ → w := fun i ↦ ⟨ob i, hsw ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j h ↦ by
    have h' : ((f i : w) : E) = ((f j : w) : E) := congrArg (fun x : w ↦ (x : E)) h
    exact hon.linearIndependent.injective h'
  calc ∑ i, ‖T (ob i)‖ₑ ^ 2 = ∑ x ∈ univ.image f, ‖T (b' x)‖ₑ ^ 2 := by
        rw [sum_image fun i _ j _ h ↦ hf h]
        exact sum_congr rfl fun i _ ↦ by rw [hb']
    _ ≤ ∑' x, ‖T (b' x)‖ₑ ^ 2 := ENNReal.sum_le_tsum _

/-- For compact `T`, `∑ⱼ sⱼ(T)²` is at most the Hilbert–Schmidt sum. -/
theorem tsum_approximationNumber_sq_le [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] F}
    (hT : Tendsto T.approximationNumber atTop (𝓝 0)) :
    ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ (2 : ℝ) ≤ ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  set HS := ∑' i, ‖T (b i)‖ₑ ^ 2
  rcases eq_or_ne HS ∞ with hHS | hHS
  · rw [hHS]; exact le_top
  rw [ENNReal.tsum_ofReal_rpow_eq_iSup (approximationNumber_nonneg T) zero_le_two]
  refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_toReal hHS]
  refine ENNReal.ofReal_le_ofReal ?_
  -- for each `ε ∈ (0, 1]`, compress `T` to a finite-rank approximant
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set C : ℝ := k * (2 * ‖T‖ + 1)
  set ε : ℝ := min 1 (δ / (C + 1))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : C * ε ≤ δ := by
    calc C * ε ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hδ.le]
  obtain ⟨R, hR, hRT⟩ := tendsto_approximationNumber_iff.1 hT ε hε
  set V := LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_adjoint_of_rank_lt hR
  set W := LinearMap.range ((T ∘L V.subtypeL : V →L[𝕜] F) : V →ₗ[𝕜] F)
  set σ := fun j ↦ (T.compress V W).approximationNumber j
  -- `sⱼ(T) ≤ σⱼ + ε`
  have hTP : ‖T - T ∘L V.starProjection‖ ≤ ε := by
    have heq : T - T ∘L V.starProjection = (T - R) ∘L (ContinuousLinearMap.id 𝕜 E -
        V.starProjection) := by
      ext x
      have hker : R (x - V.starProjection x) = 0 := by
        have h := (orthogonal_range_adjoint R).le (V.sub_starProjection_mem_orthogonal x)
        simpa using h
      simp only [sub_apply, comp_apply, id_apply, map_sub] at hker ⊢
      rw [sub_eq_zero.1 hker]
      abel
    rw [heq]
    refine (opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hRT.le (opNorm_le_bound _ zero_le_one fun x ↦ ?_)
      (norm_nonneg (ContinuousLinearMap.id 𝕜 E - V.starProjection)) hε.le).trans (mul_one ε).le
    rw [one_mul, sub_apply, id_apply]
    exact V.norm_sub_starProjection_le x
  have hσ : ∀ j, T.approximationNumber j ≤ σ j + ε := fun j ↦ by
    have h1 : T.approximationNumber j ≤ (T ∘L V.starProjection).approximationNumber j + ε := by
      have := abs_approximationNumber_sub_le T (T ∘L V.starProjection) j
      rw [abs_le] at this
      linarith
    have h2 : (T ∘L V.starProjection).approximationNumber j ≤ σ j := by
      have hfac : T ∘L V.starProjection =
          W.subtypeL ∘L T.compress V W ∘L V.orthogonalProjectionOnto := by
        ext x
        have hmem : T (V.starProjection x) ∈ W :=
          LinearMap.mem_range.2 ⟨V.orthogonalProjectionOnto x, rfl⟩
        simp only [compress, comp_apply, subtypeL_apply]
        rw [← starProjection_apply V x, ← starProjection_apply W,
          (starProjection_eq_self_iff (K := W)).2 hmem]
      rw [hfac]
      refine (approximationNumber_comp_le_norm_mul _ _ j).trans ?_
      refine (mul_le_mul_of_nonneg_right (norm_subtypeL_le W)
        (approximationNumber_nonneg _ j)).trans ?_
      rw [one_mul]
      exact (approximationNumber_comp_le_mul_norm _ _ j).trans (mul_le_of_le_one_right
        (approximationNumber_nonneg _ j) V.orthogonalProjectionOnto_norm_le)
    linarith
  -- `∑_{j<k} σⱼ² ≤ HS`
  have hσHS : ∑ j ∈ range k, σ j ^ (2 : ℝ) ≤ HS.toReal := by
    set ob := stdOrthonormalBasis 𝕜 V
    have h1 := sum_norm_apply_sq_eq_sum_approximationNumber_sq ob (T.compress V W)
    have hS : ∀ i, ‖(T.compress V W) (ob i)‖ = ‖T (ob i)‖ := fun i ↦ by
      have hmem : T (ob i : E) ∈ W := LinearMap.mem_range.2 ⟨ob i, rfl⟩
      simp only [compress, comp_apply, subtypeL_apply]
      rw [Submodule.norm_orthogonalProjectionOnto_apply (K := W) hmem]
    simp only [hS] at h1
    have h2 := sum_enorm_apply_sq_le_tsum b V ob T
    have h3 : ENNReal.ofReal (∑ j ∈ range k, σ j ^ (2 : ℝ)) ≤ HS := by
      refine (ENNReal.ofReal_sum_range_rpow_le_tsum (approximationNumber_nonneg _)
        zero_le_two k).trans ?_
      rw [tsum_ofReal_rpow_eq_sum_range zero_lt_two, ← h1,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
      refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) h2
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_le_iff_le_toReal hHS).1 h3
  -- combine
  have hσ0 : ∀ j, 0 ≤ σ j := fun j ↦ approximationNumber_nonneg _ j
  have hσT : ∀ j, σ j ≤ ‖T‖ := fun j ↦ (approximationNumber_compress_le T V W j).trans
    (approximationNumber_le_norm T j)
  calc ∑ j ∈ range k, T.approximationNumber j ^ (2 : ℝ)
      ≤ ∑ j ∈ range k, (σ j ^ (2 : ℝ) + ε * (2 * ‖T‖ + 1)) := sum_le_sum fun j _ ↦ by
        rw [Real.rpow_two, Real.rpow_two]
        have h0 := approximationNumber_nonneg T j
        nlinarith [hσ j, hσ0 j, hσT j, hε1, hε]
    _ = ∑ j ∈ range k, σ j ^ (2 : ℝ) + C * ε := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ HS.toReal + δ := add_le_add hσHS hεδ

/-- **A Hilbert–Schmidt operator is compact**: `‖T - T P_I‖² ≤ ∑_{i ∉ I} ‖T eᵢ‖² → 0`. -/
theorem tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top [CompleteSpace E]
    [CompleteSpace F] {ι : Type*} (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] F}
    (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) : Tendsto T.approximationNumber atTop (𝓝 0) := by
  classical
  refine tendsto_approximationNumber_iff.2 fun ε hε ↦ ?_
  have htail := ENNReal.tendsto_tsum_compl_atTop_zero hT
  obtain ⟨I, hI⟩ := (htail.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) <
    ENNReal.ofReal ε ^ 2 by positivity))).exists
  set V := span 𝕜 (b '' I)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (I.finite_toSet.image b)
  set R := T ∘L V.starProjection
  have hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0 := by
    have hfac : R = (T ∘L V.subtypeL) ∘L V.orthogonalProjectionOnto := by
      ext x
      simp only [R, comp_apply, subtypeL_apply, starProjection_apply]
    rw [hfac, toLinearMap_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans_lt (Module.rank_lt_aleph0 𝕜 _)
  refine ⟨R, hR, ?_⟩
  set S := T - R
  have hS : ∀ i, S (b i) = if i ∈ I then 0 else T (b i) := fun i ↦ by
    by_cases hi : i ∈ I
    · have hmem : b i ∈ V := subset_span ⟨i, hi, rfl⟩
      simp [S, R, hi, (starProjection_eq_self_iff (K := V)).2 hmem]
    · have horth : b i ∈ Vᗮ := by
        rw [mem_orthogonal]
        intro u hu
        refine span_induction (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by
          rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
            rw [inner_smul_left, hx, mul_zero]) hu
        obtain ⟨j, hj, rfl⟩ := hx
        exact b.orthonormal.2 fun h ↦ hi (h ▸ hj)
      have h0 : V.starProjection (b i) = 0 := (starProjection_apply_eq_zero_iff (K := V)).2 horth
      simp [S, R, hi, h0]
  have hSHS : ∑' i, ‖S (b i)‖ₑ ^ 2 = ∑' i : {i // i ∉ I}, ‖T (b i)‖ₑ ^ 2 := by
    rw [← ENNReal.sum_add_tsum_compl I]
    have h1 : ∑ i ∈ I, ‖S (b i)‖ₑ ^ 2 = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp [hS, hi]
    rw [h1, zero_add]
    exact tsum_congr fun i ↦ by rw [hS, ite_eq_right (show (i : ι) ∉ I from i.2)]
  have hnorm := enorm_sq_le_tsum_enorm_apply_sq S b
  rw [hSHS] at hnorm
  have hlt : ‖S‖ₑ ^ 2 < ENNReal.ofReal ε ^ 2 := hnorm.trans_lt hI
  have hlt' : ‖S‖ₑ < ENNReal.ofReal ε :=
    lt_of_not_ge fun h ↦ (pow_le_pow_left' h 2).not_gt hlt
  rw [← ofReal_norm] at hlt'
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hlt'

/-- **`S₂` is the Hilbert–Schmidt class**: in every Hilbert basis, `∑ᵢ ‖T eᵢ‖² = ‖T‖₂²`. -/
theorem tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq [CompleteSpace E] [CompleteSpace F]
    {ι : Type*} (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] F) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = T.eSchattenNorm 2 ^ (2 : ℝ) := by
  rw [eSchattenNorm_rpow two_pos]
  refine le_antisymm (tsum_enorm_apply_sq_le b T) ?_
  by_cases hT : Tendsto T.approximationNumber atTop (𝓝 0)
  · exact tsum_approximationNumber_sq_le b hT
  · have h : ∑' i, ‖T (b i)‖ₑ ^ 2 = ∞ := by
      by_contra h
      exact hT (tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b h)
    rw [h]
    exact le_top

theorem isSchatten_two_iff [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) : T.IsSchatten 2 ↔ ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞ := by
  rw [tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b, IsSchatten, Ne, Ne,
    ENNReal.rpow_eq_top_iff_of_pos two_pos]

/-- **Cyclicity of the trace on `S₂`**: `tr (A B) = tr (B A)` for `A`, `B` Hilbert–Schmidt,
in any Hilbert bases. -/
theorem tsum_inner_comp_apply_comm_of_isSchatten [CompleteSpace E] [CompleteSpace G]
    {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 G) {A : G →L[𝕜] E}
    {B : E →L[𝕜] G} (hA : A.IsSchatten 2) (hB : B.IsSchatten 2) :
    ∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜 = ∑' k, ⟪c k, (B ∘L A) (c k)⟫_𝕜 :=
  tsum_inner_comp_apply_comm b c ((isSchatten_two_iff c).1 hA) ((isSchatten_two_iff b).1 hB)

/-! ### Monotonicity in the exponent -/

/-- **`S_p ⊆ S_q` for `p ≤ q`**: `‖T‖_q ≤ ‖T‖_p`. -/
theorem eSchattenNorm_le_eSchattenNorm_of_le (hp : 0 < p) (hpq : p ≤ q) (T : E →L[𝕜] F) :
    T.eSchattenNorm q ≤ T.eSchattenNorm p := by
  have hq : 0 < q := hp.trans_le hpq
  set X := T.eSchattenNorm p
  rcases eq_or_ne X ∞ with hX | hX
  · rw [hX]; exact le_top
  have hterm : ∀ n, ENNReal.ofReal (T.approximationNumber n) ^ q ≤
      ENNReal.ofReal (T.approximationNumber n) ^ p * X ^ (q - p) := fun n ↦ by
    calc ENNReal.ofReal (T.approximationNumber n) ^ q
        = ENNReal.ofReal (T.approximationNumber n) ^ p *
            ENNReal.ofReal (T.approximationNumber n) ^ (q - p) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le (sub_nonneg.2 hpq), add_sub_cancel]
      _ ≤ ENNReal.ofReal (T.approximationNumber n) ^ p * X ^ (q - p) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow
            (ofReal_approximationNumber_le_eSchattenNorm hp T n) (sub_nonneg.2 hpq)) _
  have hsum : T.eSchattenNorm q ^ q ≤ X ^ q := by
    rw [eSchattenNorm_rpow hq]
    calc ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ q
        ≤ ∑' n, ENNReal.ofReal (T.approximationNumber n) ^ p * X ^ (q - p) :=
          ENNReal.tsum_le_tsum hterm
      _ = X ^ p * X ^ (q - p) := by rw [ENNReal.tsum_mul_right, ← eSchattenNorm_rpow hp]
      _ = X ^ q := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le (sub_nonneg.2 hpq), add_sub_cancel]
  exact (ENNReal.rpow_le_rpow_iff hq).1 hsum

theorem IsSchatten.mono (hp : 0 < p) (hpq : p ≤ q) {T : E →L[𝕜] F} (hT : T.IsSchatten p) :
    T.IsSchatten q :=
  ne_top_of_le_ne_top hT (eSchattenNorm_le_eSchattenNorm_of_le hp hpq T)

/-! ### Membership -/

theorem IsSchatten.comp_left (hp : 0 < p) (A : F →L[𝕜] G) {T : E →L[𝕜] F}
    (hT : T.IsSchatten p) : (A ∘L T).IsSchatten p :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT)
    (eSchattenNorm_comp_le_norm_mul hp A T)

theorem IsSchatten.comp_right (hp : 0 < p) {T : F →L[𝕜] G} (hT : T.IsSchatten p)
    (B : E →L[𝕜] F) : (T ∘L B).IsSchatten p :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top)
    (eSchattenNorm_comp_le_mul_norm hp T B)

theorem IsSchatten.comp [CompleteSpace E] [CompleteSpace F] (hpqr : p.HolderTriple q r)
    {A : F →L[𝕜] G} {B : E →L[𝕜] F} (hA : A.IsSchatten p) (hB : B.IsSchatten q) :
    (A ∘L B).IsSchatten r :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hB) (eSchattenNorm_comp_le hpqr A B)

theorem IsSchatten.add [CompleteSpace E] [CompleteSpace F] (hp : 1 ≤ p) {A B : E →L[𝕜] F}
    (hA : A.IsSchatten p) (hB : B.IsSchatten p) : (A + B).IsSchatten p :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hB⟩) (eSchattenNorm_add_le hp A B)

theorem IsSchatten.adjoint [CompleteSpace E] [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : T.IsSchatten p) : (T†).IsSchatten p := by
  rwa [IsSchatten, eSchattenNorm_adjoint]

/-- `aₙ(T) ≤ ‖T‖_p`. -/
theorem approximationNumber_le_schattenNorm (hp : 0 < p) (hT : T.IsSchatten p) (n : ℕ) :
    T.approximationNumber n ≤ T.schattenNorm p := by
  have := ofReal_approximationNumber_le_eSchattenNorm hp T n
  rwa [← ENNReal.ofReal_toReal hT, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at this

/-! ### Real forms -/

theorem schattenNorm_comp_le [CompleteSpace E] [CompleteSpace F] (hpqr : p.HolderTriple q r)
    {A : F →L[𝕜] G} {B : E →L[𝕜] F} (hA : A.IsSchatten p) (hB : B.IsSchatten q) :
    (A ∘L B).schattenNorm r ≤ A.schattenNorm p * B.schattenNorm q := by
  rw [schattenNorm, schattenNorm, schattenNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA hB) (eSchattenNorm_comp_le hpqr A B)

theorem schattenNorm_add_le [CompleteSpace E] [CompleteSpace F] (hp : 1 ≤ p) {A B : E →L[𝕜] F}
    (hA : A.IsSchatten p) (hB : B.IsSchatten p) :
    (A + B).schattenNorm p ≤ A.schattenNorm p + B.schattenNorm p := by
  rw [schattenNorm, schattenNorm, schattenNorm, ← ENNReal.toReal_add hA hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) (eSchattenNorm_add_le hp A B)

/-- `|tr (A B)| ≤ ‖A‖_p ‖B‖_q` for conjugate `p`, `q`, in every Hilbert basis. -/
theorem norm_tsum_inner_comp_apply_le [CompleteSpace E] [CompleteSpace F] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) (hpq : p.HolderConjugate q) {A : F →L[𝕜] E} {B : E →L[𝕜] F}
    (hA : A.IsSchatten p) (hB : B.IsSchatten q) :
    ‖∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜‖ ≤ A.schattenNorm p * B.schattenNorm q := by
  have h := enorm_tsum_inner_comp_apply_le b hpq A B
  rw [schattenNorm, schattenNorm, ← ENNReal.toReal_mul, ← ofReal_norm] at *
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hA hB)).1 h

/-! ### Finite rank and density -/

/-- An operator of finite rank is in every Schatten class. -/
theorem isSchatten_of_rank_lt (hp : 0 < p) {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) : R.IsSchatten p := by
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 hR
  rw [IsSchatten, Ne, eSchattenNorm_eq_top_iff hp, tsum_eq_sum (s := range N) fun n hn ↦ by
    rw [approximationNumber_eq_zero_of_rank_le (hN.le.trans (Nat.cast_le.2 (by simpa using hn))),
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]]
  exact ENNReal.sum_ne_top.2 fun n _ ↦ ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top

/-- If `R` has finite rank, `‖B - B P‖ ≤ ‖B - R‖` for the projection `P` on `range R†`. -/
theorem norm_sub_comp_starProjection_le [CompleteSpace E] [CompleteSpace F] (B : E →L[𝕜] F)
    {R : E →L[𝕜] F} (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) :
    have : FiniteDimensional 𝕜 (LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)) :=
      finiteDimensional_range_adjoint_of_rank_lt hR
    ‖B - B ∘L (LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)).starProjection‖ ≤ ‖B - R‖ := by
  intro this
  set V := LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  have heq : B - B ∘L V.starProjection = (B - R) ∘L (ContinuousLinearMap.id 𝕜 E -
      V.starProjection) := by
    ext x
    have hker : R (x - V.starProjection x) = 0 := by
      have h := (orthogonal_range_adjoint R).le (V.sub_starProjection_mem_orthogonal x)
      simpa using h
    simp only [sub_apply, comp_apply, id_apply, map_sub] at hker ⊢
    rw [sub_eq_zero.1 hker]
    abel
  rw [heq]
  refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, sub_apply, id_apply]
  exact V.norm_sub_starProjection_le x

/-- **Finite-rank operators are dense in `S_q`**: for `B ∈ S_q` there are finite-rank `Fₘ` with
`‖B - Fₘ‖_q → 0`. -/
theorem exists_tendsto_eSchattenNorm_sub [CompleteSpace E] [CompleteSpace F] (hq : 0 < q)
    {B : E →L[𝕜] F} (hB : B.IsSchatten q) :
    ∃ G : ℕ → E →L[𝕜] F, (∀ m, (G m : E →ₗ[𝕜] F).rank < Cardinal.aleph0) ∧
      Tendsto (fun m ↦ (B - G m).eSchattenNorm q) atTop (𝓝 0) := by
  obtain ⟨R, hR, hRB⟩ :=
    exists_tendsto_of_tendsto_approximationNumber (tendsto_approximationNumber_of_isSchatten hq hB)
  have hfd : ∀ m, FiniteDimensional 𝕜 (LinearMap.range (((R m)† : F →L[𝕜] E) : F →ₗ[𝕜] E)) :=
    fun m ↦ finiteDimensional_range_adjoint_of_rank_lt (hR m)
  set P : ℕ → E →L[𝕜] E := fun m ↦
    (LinearMap.range (((R m)† : F →L[𝕜] E) : F →ₗ[𝕜] E)).starProjection
  refine ⟨fun m ↦ B ∘L P m, fun m ↦ ?_, ?_⟩
  · have hle : LinearMap.range ((P m : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤
        LinearMap.range (((R m)† : F →L[𝕜] E) : F →ₗ[𝕜] E) := by
      rintro _ ⟨x, rfl⟩
      exact starProjection_apply_mem _ x
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1
      ((Submodule.rank_mono hle).trans_lt (Module.rank_lt_aleph0 𝕜 _))
    exact (rank_comp_le_of_le_left B (R := P m) hn.le).trans_lt Cardinal.natCast_lt_aleph0
  set D := fun m ↦ B - B ∘L P m
  have hDnorm : ∀ m, ‖D m‖ ≤ ‖B - R m‖ := fun m ↦ norm_sub_comp_starProjection_le B (hR m)
  have hDle : ∀ m j, (D m).approximationNumber j ≤ B.approximationNumber j := fun m j ↦ by
    have hfac : D m = B ∘L (ContinuousLinearMap.id 𝕜 E - P m) := by
      simp [D, comp_sub]
    rw [hfac]
    refine (approximationNumber_comp_le_mul_norm _ _ j).trans
      (mul_le_of_le_one_right (approximationNumber_nonneg _ j) ?_)
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, sub_apply, id_apply]
    exact Submodule.norm_sub_starProjection_le _ x
  have hBsum : Summable fun j ↦ B.approximationNumber j ^ q := by
    have h := (eSchattenNorm_eq_top_iff hq).not.1 hB
    have h' : ∑' j, ENNReal.ofReal (B.approximationNumber j ^ q) ≠ ∞ := by
      simpa only [ENNReal.ofReal_rpow_of_nonneg (approximationNumber_nonneg _ _) hq.le] using h
    exact (ENNReal.summable_toReal h').congr fun j ↦
      ENNReal.toReal_ofReal (Real.rpow_nonneg (approximationNumber_nonneg _ j) q)
  have hlim : Tendsto (fun m ↦ ∑' j, (D m).approximationNumber j ^ q) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun m j ↦ (D m).approximationNumber j ^ q)
      (g := fun _ ↦ 0) hBsum (fun j ↦ ?_) (Eventually.of_forall fun m j ↦ ?_)
    · simpa using h
    · have h0 : Tendsto (fun m ↦ (D m).approximationNumber j) atTop (𝓝 0) := by
        have hRB' : Tendsto (fun m ↦ ‖B - R m‖) atTop (𝓝 0) := by
          simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 hRB)
        exact squeeze_zero (fun m ↦ approximationNumber_nonneg _ j) (fun m ↦
          (approximationNumber_le_norm _ j).trans (hDnorm m)) hRB'
      simpa [Real.zero_rpow hq.ne'] using h0.rpow_const (Or.inr hq.le)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (approximationNumber_nonneg _ j) q)]
      exact Real.rpow_le_rpow (approximationNumber_nonneg _ j) (hDle m j) hq.le
  have hDsum : ∀ m, Summable fun j ↦ (D m).approximationNumber j ^ q := fun m ↦
    hBsum.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (approximationNumber_nonneg _ j) q)
      fun j ↦ Real.rpow_le_rpow (approximationNumber_nonneg _ j) (hDle m j) hq.le
  have hE : ∀ m, (D m).eSchattenNorm q =
      ENNReal.ofReal (∑' j, (D m).approximationNumber j ^ q) ^ q⁻¹ := fun m ↦ by
    rw [eSchattenNorm, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg
      (approximationNumber_nonneg _ j) q) (hDsum m)]
    simp only [ENNReal.ofReal_rpow_of_nonneg (approximationNumber_nonneg _ _) hq.le]
  simp only [D] at hE
  simp only [hE]
  have h1 := (ENNReal.tendsto_ofReal hlim)
  rw [ENNReal.ofReal_zero] at h1
  have h2 := ((ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at h2
  exact h2

/-! ### Cyclicity of the trace -/

theorem summable_inner_apply_of_isSchatten_one {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    {T : E →L[𝕜] E} (hT : T.IsSchatten 1) : Summable fun i ↦ ⟪b i, T (b i)⟫_𝕜 :=
  Summable.of_enorm (ne_top_of_le_ne_top hT (tsum_enorm_inner_apply_le_eSchattenNorm_one b T))

/-- **Cyclicity of the trace with a finite-rank factor**: `tr (A F) = tr (F A)` for `F` of finite
rank and `A` bounded, in any Hilbert bases of the two spaces. -/
theorem tsum_inner_comp_apply_comm_of_rank_lt [CompleteSpace E] [CompleteSpace F] {ι κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (A : F →L[𝕜] E) {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) :
    ∑' i, ⟪b i, (A ∘L R) (b i)⟫_𝕜 = ∑' k, ⟪c k, (R ∘L A) (c k)⟫_𝕜 := by
  set V := LinearMap.range ((R† : F →L[𝕜] E) : F →ₗ[𝕜] E)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_adjoint_of_rank_lt hR
  set P := V.starProjection
  have hRP : R ∘L P = R := by
    have h := norm_sub_comp_starProjection_le R hR
    simp only [sub_self, norm_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  have hP : P.IsSchatten 2 := isSchatten_of_rank_lt two_pos ((Submodule.rank_mono (by
    rintro _ ⟨x, rfl⟩
    exact starProjection_apply_mem _ x)).trans_lt (Module.rank_lt_aleph0 𝕜 V))
  have hR2 : R.IsSchatten 2 := isSchatten_of_rank_lt two_pos hR
  calc ∑' i, ⟪b i, (A ∘L R) (b i)⟫_𝕜 = ∑' i, ⟪b i, ((A ∘L R) ∘L P) (b i)⟫_𝕜 := by
        rw [comp_assoc, hRP]
    _ = ∑' i, ⟪b i, (P ∘L (A ∘L R)) (b i)⟫_𝕜 :=
        tsum_inner_comp_apply_comm_of_isSchatten b b (hR2.comp_left two_pos A) hP
    _ = ∑' i, ⟪b i, ((P ∘L A) ∘L R) (b i)⟫_𝕜 := rfl
    _ = ∑' k, ⟪c k, (R ∘L (P ∘L A)) (c k)⟫_𝕜 :=
        tsum_inner_comp_apply_comm_of_isSchatten b c (hP.comp_right two_pos A) hR2
    _ = ∑' k, ⟪c k, (R ∘L A) (c k)⟫_𝕜 := by rw [← comp_assoc, hRP]

/-- **Cyclicity of the trace**: `tr (A B) = tr (B A)` for `A ∈ S_p`, `B ∈ S_q`, `1/p + 1/q = 1`,
in any Hilbert bases of the two spaces. -/
theorem tsum_inner_comp_apply_comm_of_holderConjugate [CompleteSpace E] [CompleteSpace F]
    {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (hpq : p.HolderConjugate q)
    {A : F →L[𝕜] E} {B : E →L[𝕜] F} (hA : A.IsSchatten p) (hB : B.IsSchatten q) :
    ∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜 = ∑' k, ⟪c k, (B ∘L A) (c k)⟫_𝕜 := by
  obtain ⟨hp, hq, -⟩ := hpq.all_pos
  obtain ⟨G, hG, hGB⟩ := exists_tendsto_eSchattenNorm_sub hq hB
  have hpq' : q.HolderConjugate p := hpq.symm
  have h1 : ∀ m, ‖∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜 - ∑' i, ⟪b i, (A ∘L G m) (b i)⟫_𝕜‖ₑ ≤
      A.eSchattenNorm p * (B - G m).eSchattenNorm q := fun m ↦ by
    have hs1 := summable_inner_apply_of_isSchatten_one b (hA.comp hpq hB)
    have hs2 := summable_inner_apply_of_isSchatten_one b
      (hA.comp hpq (isSchatten_of_rank_lt hq (hG m)))
    rw [← hs1.tsum_sub hs2]
    have := enorm_tsum_inner_comp_apply_le b hpq A (B - G m)
    simpa only [comp_sub, sub_apply, inner_sub_right] using this
  have h2 : ∀ m, ‖∑' k, ⟪c k, (G m ∘L A) (c k)⟫_𝕜 - ∑' k, ⟪c k, (B ∘L A) (c k)⟫_𝕜‖ₑ ≤
      A.eSchattenNorm p * (B - G m).eSchattenNorm q := fun m ↦ by
    have hs1 := summable_inner_apply_of_isSchatten_one c (hB.comp hpq' hA)
    have hs2 := summable_inner_apply_of_isSchatten_one c
      ((isSchatten_of_rank_lt hq (hG m)).comp hpq' hA)
    rw [enorm_sub_rev, ← hs1.tsum_sub hs2, mul_comm]
    have := enorm_tsum_inner_comp_apply_le c hpq' (B - G m) A
    simpa only [sub_comp, sub_apply, inner_sub_right] using this
  have hlim : Tendsto (fun m ↦ A.eSchattenNorm p * (B - G m).eSchattenNorm q) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hGB (Or.inr hA)
  have hzero : ‖∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜 - ∑' k, ⟪c k, (B ∘L A) (c k)⟫_𝕜‖ₑ ≤ 0 := by
    have h2lim : Tendsto (fun m ↦ A.eSchattenNorm p * (B - G m).eSchattenNorm q +
        A.eSchattenNorm p * (B - G m).eSchattenNorm q) atTop (𝓝 0) := by
      simpa using hlim.add hlim
    refine ge_of_tendsto' h2lim fun m ↦ ?_
    have h2' := h2 m
    rw [← tsum_inner_comp_apply_comm_of_rank_lt b c A (hG m)] at h2'
    calc _ = ‖(∑' i, ⟪b i, (A ∘L B) (b i)⟫_𝕜 - ∑' i, ⟪b i, (A ∘L G m) (b i)⟫_𝕜) +
          (∑' i, ⟪b i, (A ∘L G m) (b i)⟫_𝕜 - ∑' k, ⟪c k, (B ∘L A) (c k)⟫_𝕜)‖ₑ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans (add_le_add (h1 m) h2')
  rw [nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at hzero
  exact hzero

/-- `|tr X - tr Y| ≤ ‖X - Y‖₁` for trace-class `X`, `Y`, in every Hilbert basis. -/
theorem enorm_tsum_inner_apply_sub_le {ι : Type*} (b : HilbertBasis ι 𝕜 E) {X Y : E →L[𝕜] E}
    (hX : X.IsSchatten 1) (hY : Y.IsSchatten 1) :
    ‖∑' i, ⟪b i, X (b i)⟫_𝕜 - ∑' i, ⟪b i, Y (b i)⟫_𝕜‖ₑ ≤ (X - Y).eSchattenNorm 1 := by
  rw [← (summable_inner_apply_of_isSchatten_one b hX).tsum_sub
    (summable_inner_apply_of_isSchatten_one b hY)]
  have := enorm_tsum_le_tsum_enorm.trans (tsum_enorm_inner_apply_le_eSchattenNorm_one b (X - Y))
  simpa only [sub_apply, inner_sub_right] using this

/-- **Cyclicity of the trace**: `tr (C T) = tr (T C)` for `T` trace class and `C` bounded, in any
Hilbert bases of the two spaces. -/
theorem tsum_inner_comp_apply_comm_of_isSchatten_one [CompleteSpace E] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.IsSchatten 1) (C : F →L[𝕜] E) {ι κ : Type*}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' i, ⟪b i, (C ∘L T) (b i)⟫_𝕜 = ∑' k, ⟪c k, (T ∘L C) (c k)⟫_𝕜 := by
  obtain ⟨G, hG, hGT⟩ := exists_tendsto_eSchattenNorm_sub one_pos hT
  have hG1 : ∀ m, (G m).IsSchatten 1 := fun m ↦ isSchatten_of_rank_lt one_pos (hG m)
  set a := ∑' i, ⟪b i, (C ∘L T) (b i)⟫_𝕜
  set a' := ∑' k, ⟪c k, (T ∘L C) (c k)⟫_𝕜
  have hle : ∀ m, ‖a - a'‖ₑ ≤ ENNReal.ofReal ‖C‖ * (T - G m).eSchattenNorm 1 +
      (T - G m).eSchattenNorm 1 * ENNReal.ofReal ‖C‖ := fun m ↦ by
    have h1 := enorm_tsum_inner_apply_sub_le b (hT.comp_left one_pos C)
      ((hG1 m).comp_left one_pos C)
    have h2 := enorm_tsum_inner_apply_sub_le c (hT.comp_right one_pos C)
      ((hG1 m).comp_right one_pos C)
    rw [← comp_sub] at h1
    rw [← sub_comp] at h2
    have hc := tsum_inner_comp_apply_comm_of_rank_lt b c C (hG m)
    calc ‖a - a'‖ₑ = ‖(a - ∑' i, ⟪b i, (C ∘L G m) (b i)⟫_𝕜) +
          (∑' k, ⟪c k, (G m ∘L C) (c k)⟫_𝕜 - a')‖ₑ := by rw [hc, sub_add_sub_cancel]
      _ ≤ ‖a - ∑' i, ⟪b i, (C ∘L G m) (b i)⟫_𝕜‖ₑ +
          ‖a' - ∑' k, ⟪c k, (G m ∘L C) (c k)⟫_𝕜‖ₑ := by
        refine (enorm_add_le _ _).trans_eq ?_
        congr 1
        exact enorm_sub_rev _ _
      _ ≤ _ := add_le_add (h1.trans (eSchattenNorm_comp_le_norm_mul one_pos C _))
          (h2.trans (eSchattenNorm_comp_le_mul_norm one_pos _ C))
  have hlim : Tendsto (fun m ↦ ENNReal.ofReal ‖C‖ * (T - G m).eSchattenNorm 1 +
      (T - G m).eSchattenNorm 1 * ENNReal.ofReal ‖C‖) atTop (𝓝 0) := by
    have h := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖C‖) hGT
      (Or.inr ofReal_ne_top)).add
      (ENNReal.Tendsto.mul_const (b := ENNReal.ofReal ‖C‖) hGT (Or.inr ofReal_ne_top))
    rwa [mul_zero, zero_mul, add_zero] at h
  have hzero := ge_of_tendsto' hlim hle
  rw [nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at hzero
  exact hzero

/-- **The trace of a trace-class operator does not depend on the Hilbert basis.** -/
theorem tsum_inner_apply_eq_of_isSchatten_one [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : T.IsSchatten 1) {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E) :
    ∑' i, ⟪b i, T (b i)⟫_𝕜 = ∑' k, ⟪c k, T (c k)⟫_𝕜 :=
  tsum_inner_comp_apply_comm_of_isSchatten_one hT (ContinuousLinearMap.id 𝕜 E) b c

end ContinuousLinearMap
