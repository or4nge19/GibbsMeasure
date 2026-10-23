/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Large-argument asymptotics from the derivative

* `integral_Ioi_inv_pow_succ`, `integrableOn_Ioi_inv_pow_succ`: `∫_M^∞ s^{-(k+1)} ds = M^{-k}/k`;
* `norm_add_le_of_hasDerivAt_of_tendsto_zero`: if `G → 0` at infinity and
  `‖G'(s) - s⁻⁶ c‖ ≤ K s⁻⁸` for `s ≥ M₀ > 0`, then `‖G(M) + M⁻⁵ c / 5‖ ≤ K M⁻⁷ / 7` for `M ≥ M₀`
  (the fundamental theorem of calculus on `(M, ∞)`, `integral_Ioi_of_hasDerivAt_of_tendsto`).

Intended home: `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`.

## Searches

Mathlib `d13f23b7` has `integral_Ioi_rpow_of_lt` (real powers) and
`integral_Ioi_of_hasDerivAt_of_tendsto`; no natural-power form and no asymptotic transfer from
the derivative.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

/-- `∫_{M}^∞ s^{-(k+1)} ds = M^{-k} / k`. -/
theorem integral_Ioi_inv_pow_succ {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 0 < k) :
    ∫ s in Ioi M, (s ^ (k + 1))⁻¹ = (M ^ k)⁻¹ / k := by
  have h := integral_Ioi_rpow_of_lt (a := -((k : ℝ) + 1)) (by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    linarith) hM
  have e : ∀ s ∈ Ioi M, (s ^ (k + 1))⁻¹ = s ^ (-((k : ℝ) + 1)) := fun s hs ↦ by
    rw [Real.rpow_neg (hM.le.trans (le_of_lt hs)), show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi e, h]
  rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring, Real.rpow_neg hM.le, Real.rpow_natCast]
  field_simp

theorem integrableOn_Ioi_inv_pow_succ {M : ℝ} (hM : 0 < M) {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (k + 1))⁻¹) (Ioi M) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -((k : ℝ) + 1)) (by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    linarith) hM
  refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  simp only
  rw [Real.rpow_neg (hM.le.trans (le_of_lt hs)), show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_natCast]

/-- **Asymptotics from the derivative**: if `G → 0` at infinity, `G' = c s⁻⁶ + O(s⁻⁸)` on
`[M₀, ∞)`, then `G(M) = -c M⁻⁵ / 5 + O(M⁻⁷)` there. -/
theorem norm_add_le_of_hasDerivAt_of_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G G' : ℝ → E} {c : E} {K M₀ : ℝ} (hM₀ : 0 < M₀)
    (hG : ∀ s, M₀ ≤ s → HasDerivAt G (G' s) s) (hlim : Tendsto G atTop (𝓝 0))
    (hbound : ∀ s, M₀ ≤ s → ‖G' s - (s ^ 6)⁻¹ • c‖ ≤ K * (s ^ 8)⁻¹) {M : ℝ} (hM : M₀ ≤ M) :
    ‖G M + ((M ^ 5)⁻¹ / 5) • c‖ ≤ K * ((M ^ 7)⁻¹ / 7) := by
  have hM0 : 0 < M := hM₀.trans_le hM
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hbound M hM)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hint6 := integrableOn_Ioi_inv_pow_succ hM0 (k := 5) (by norm_num)
  have hint8 := integrableOn_Ioi_inv_pow_succ hM0 (k := 7) (by norm_num)
  have hc6 : IntegrableOn (fun s : ℝ ↦ (s ^ 6)⁻¹ • c) (Ioi M) := hint6.smul_const c
  have hmeas : AEStronglyMeasurable (fun s ↦ G' s - (s ^ 6)⁻¹ • c) (volume.restrict (Ioi M)) := by
    have hd : ∀ s ∈ Ioi M, HasDerivAt G (G' s) s := fun s hs ↦ hG s (hM.trans (le_of_lt hs))
    have hmG' : AEStronglyMeasurable G' (volume.restrict (Ioi M)) :=
      (aestronglyMeasurable_deriv G _).congr ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s hs ↦ (hd s hs).deriv))
    exact hmG'.sub hc6.aestronglyMeasurable
  have hE : IntegrableOn (fun s ↦ G' s - (s ^ 6)⁻¹ • c) (Ioi M) :=
    (hint8.const_mul K).mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs ↦ hbound s (hM.trans (le_of_lt hs))))
  have hG'int : IntegrableOn G' (Ioi M) := by
    refine (hE.add hc6).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (hG M hM).continuousAt.continuousWithinAt
    (fun s hs ↦ hG s (hM.trans (le_of_lt hs))) hG'int hlim
  have e : G M = -∫ s in Ioi M, G' s := by rw [hftc]; simp
  have hsplit : ∫ s in Ioi M, G' s = (∫ s in Ioi M, (G' s - (s ^ 6)⁻¹ • c)) +
      ∫ s in Ioi M, (s ^ 6)⁻¹ • c := by
    rw [← integral_add hE hc6]; simp
  rw [e, hsplit, integral_smul_const, integral_Ioi_inv_pow_succ hM0 (by norm_num : 0 < 5)]
  rw [show -((∫ s in Ioi M, (G' s - (s ^ 6)⁻¹ • c)) + ((M ^ 5)⁻¹ / ((5 : ℕ) : ℝ)) • c) +
    ((M ^ 5)⁻¹ / 5) • c = -∫ s in Ioi M, (G' s - (s ^ 6)⁻¹ • c) by push_cast; abel]
  rw [norm_neg]
  calc ‖∫ s in Ioi M, (G' s - (s ^ 6)⁻¹ • c)‖ ≤ ∫ s in Ioi M, K * (s ^ 8)⁻¹ :=
        norm_integral_le_of_norm_le (hint8.const_mul K) ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun s hs ↦ hbound s (hM.trans (le_of_lt hs))))
    _ = K * ((M ^ 7)⁻¹ / 7) := by
        rw [integral_const_mul, integral_Ioi_inv_pow_succ hM0 (by norm_num : 0 < 7)]
        norm_num
