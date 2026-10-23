/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ProperTime
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.KillingForm

/-!
# The lattice one-loop law: the constant, the window and the drift

The one-loop constant of the coupling flow is `c₀ = (11 C_𝔤 / 24π²) log L`
(`oneLoopConstant`), `C_𝔤` the Casimir constant for the normalised trace; for `SU(N)`,
`C_𝔤 = 2N²` and `c₀ = (11N²/12π²) log L` (`oneLoopConstant_two_mul_sq`), `c₀ > 0` for `L > 1`
(`oneLoopConstant_pos`). The value `2N²` is the trace of `(ad t₀)²` on the `N × N` matrices for a
traceless `t₀` with `tr t₀² = 1`, `tr 1 = 1` (`Matrix.trace_commutator_comp_commutator_self`): the
sum `∑_q q² dim 𝔤_q` over the charges of `ad t₀` through which `C_𝔤` enters the heat coefficient.

* `abs_sum_Ico_sub_le`: **the window** ([CA] Lemma 4.2 (b), (4.2:eq-one-loop-3)): if
  `|∑_{l ≤ k} β_l - k c₀| ≤ c₂` for every `k`, then `|∑_{i < l ≤ n} β_l - (n - i) c₀| ≤ 2 c₂`.
* `abs_intervalIntegral_add_mul_oneLoopConstant_le`: **the drift of a heat integral** ([CA]
  Theorem 10.6, (one-loop-drift-3)–(4)): a heat integrand bounded on `[0, 1]` whose tail is
  `-(11 C_𝔤 / 48π²) / σ` up to `O(σ^{-3/2})`, integrated to the proper time `L^{2k}` of `k`
  blockings, equals `-k c₀` up to a constant independent of `k`.

The two inputs that make the one-loop lemma (ledger Y-B1, (P1)) a theorem are not here: the heat
integrand of the reference functional `-½ log det(D²_W + η²) + log det(Δ₀ + η²)` with its
large-time coefficient `11 C_𝔤 / 48π²` (the Wilson Hessian in background Feynman gauge and the
Faddeev–Popov operator on a constant curvature, through their symbols at zero momentum and the
Gaussian asymptotics `exists_abs_integral_brillouinZone_sub_le`), and the comparison
`|B_k - B_k^{ref}| ≤ ½ C_cmp` of the composite Gaussian normaliser with the reference.
-/

@[expose] public section

open MeasureTheory Real Set

namespace LatticeGauge

/-- **The one-loop constant** `c₀ = (11 C_𝔤 / 24π²) log L` of the blocking factor `L`, `C_𝔤` the
Casimir constant of the gauge algebra for the normalised trace (`C_𝔤 = 2N²` for `SU(N)`,
`oneLoopConstant_two_mul_sq`). -/
noncomputable def oneLoopConstant (C𝔤 L : ℝ) : ℝ :=
  11 * C𝔤 / (24 * π ^ 2) * log L

/-- For `SU(N)`, `C_𝔤 = 2N²` and `c₀ = (11N²/12π²) log L`. -/
theorem oneLoopConstant_two_mul_sq (N L : ℝ) :
    oneLoopConstant (2 * N ^ 2) L = 11 * N ^ 2 / (12 * π ^ 2) * log L := by
  unfold oneLoopConstant
  field_simp
  ring

theorem oneLoopConstant_pos {C𝔤 L : ℝ} (hC : 0 < C𝔤) (hL : 1 < L) : 0 < oneLoopConstant C𝔤 L :=
  mul_pos (by positivity) (log_pos hL)

/-- **The one-loop window** ([CA] Lemma 4.2 (b), MS (2.9)): if the partial sums of `β` stay within
`c₂` of `k c₀`, then every block of consecutive terms stays within `2 c₂` of its length times `c₀`
(a block is the difference of two depths, whose errors add); in particular
`∑_{i < l ≤ n} β_l ≥ (n - i) c₀ - 2 c₂`. -/
theorem abs_sum_Ico_sub_le {β : ℕ → ℝ} {c₀ c₂ : ℝ}
    (h : ∀ k : ℕ, |∑ l ∈ Finset.range k, β (l + 1) - k * c₀| ≤ c₂) {i n : ℕ} (hin : i ≤ n) :
    |∑ l ∈ Finset.Ico i n, β (l + 1) - (n - i : ℕ) * c₀| ≤ 2 * c₂ := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun l ↦ β (l + 1)) hin
  have hn := h n
  have hi := h i
  have heq : ∑ l ∈ Finset.Ico i n, β (l + 1) - (n - i : ℕ) * c₀ =
      (∑ l ∈ Finset.range n, β (l + 1) - n * c₀) - (∑ l ∈ Finset.range i, β (l + 1) - i * c₀) := by
    rw [← hsplit, Nat.cast_sub hin]
    ring
  rw [heq]
  calc |(∑ l ∈ Finset.range n, β (l + 1) - n * c₀) - (∑ l ∈ Finset.range i, β (l + 1) - i * c₀)|
      ≤ |∑ l ∈ Finset.range n, β (l + 1) - n * c₀| +
        |∑ l ∈ Finset.range i, β (l + 1) - i * c₀| := abs_sub _ _
    _ ≤ c₂ + c₂ := add_le_add hn hi
    _ = 2 * c₂ := by ring

/-- **The one-loop drift of a heat integral** ([CA] Theorem 10.6, (one-loop-drift-3)–(4)). A heat
integrand bounded by `C₀` on `[0, 1]` whose large-time tail is `-(11 C_𝔤 / 48π²) / σ` up to
`C₁ σ^{-3/2}`, integrated up to the proper time `L^{2k}` of `k` blockings, grows by `c₀` per step:
`|∫₀^{L^{2k}} h + k c₀| ≤ C₀ + 2 C₁`, uniformly in `k`. -/
theorem abs_intervalIntegral_add_mul_oneLoopConstant_le {h : ℝ → ℝ} {C𝔤 L C₀ C₁ : ℝ}
    (hL : 1 ≤ L) (k : ℕ) (hint : IntervalIntegrable h volume 0 (L ^ (2 * k)))
    (h₀ : ∀ σ ∈ Icc (0 : ℝ) 1, |h σ| ≤ C₀)
    (h₁ : ∀ σ, 1 ≤ σ → |h σ + 11 * C𝔤 / (48 * π ^ 2) / σ| ≤ C₁ * σ ^ (-(3 / 2 : ℝ))) :
    |(∫ σ in (0 : ℝ)..L ^ (2 * k), h σ) + k * oneLoopConstant C𝔤 L| ≤ C₀ + 2 * C₁ := by
  have hT : 1 ≤ L ^ (2 * k) := one_le_pow₀ hL
  have h := abs_intervalIntegral_add_mul_log_le hT hint h₀ fun σ hσ ↦ h₁ σ hσ.1
  have hlog : 11 * C𝔤 / (48 * π ^ 2) * log (L ^ (2 * k)) = k * oneLoopConstant C𝔤 L := by
    rw [log_pow, oneLoopConstant]
    push_cast
    field_simp
    ring
  rwa [hlog] at h

end LatticeGauge
