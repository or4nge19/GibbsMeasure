/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.WeightedBall
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mixed derivatives of local terms of domains touching separated supports

Let `Φ = ∑_{i ∈ I} ∑_{X ∈ 𝒴 i} e i X` be a sum over scales `i` and localization domains `X` of
functions analytic on the weighted ball `{∑ₗ aₗ ‖zₗ‖ < ϱ}` of `Fin n → ℂ`, with
`‖e i X‖ ≤ C e^{-(κ₁ + κ₂) d(X)}` there, and let `e i X` not depend on `z j` unless the cubes of `X`
(side `sᵢ`) come within `ρᵢ` of a set `A j`. If `A l₀ ⊆ closedBall x R` is at distance `≥ D` from
`A l₁`, then

`‖∂_{z₁} ⋯ ∂_{zₙ} Φ (0)‖ ≤`
`(n/ϱ)ⁿ ∏ₗ aₗ · C K₀ ∑ᵢ (2 (R + ρᵢ)/sᵢ + 2)ᵈ e^{-κ₂ [(D - 2ρᵢ)/sᵢ - 2√d]₊}`

for `κ₁ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`, `K₀ = e^{κ(d)} / (4d² (e - 1))`
(`EuclideanSpace.norm_iteratedFDeriv_sum_sum_le_of_separated` on `ℤᵈ`,
`EuclideanSpace.norm_iteratedFDeriv_sum_sum_le_of_separated_torus` on every torus): only the
domains near both `A l₀` and `A l₁` contribute (`norm_iteratedFDeriv_sum_sum_le_of_weightedBall`,
from `norm_iteratedFDeriv_sum_le_of_weightedBall`), and their sum at each scale is bounded by
`EuclideanSpace.sum_exp_neg_mul_(torus)TreeLength_le_of_separated_smul`.

This is [Y] Lemma 3.5 (mixed derivatives of the local vacuum energies), (3.10), for local terms
satisfying [Y]'s (d1)–(d3) as hypotheses on the data:
`EuclideanSpace.norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount` (`ℤ⁴`) and
`EuclideanSpace.norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount_torus` (`𝕋_m`) with [Y]'s constants:
sides `M / Lⁱ` (`i = K - j`), `ρᵢ = 2M/Lⁱ + ε`, `κ₁ = (3/4 - δ) κ`, `κ₂ = κ/4`, and

`C_UV(D; R) = C K₀ ∑_{i ≥ 0} (2 (R + 2) Lⁱ / M + 6)⁴ e^{-(κ/4) [D Lⁱ/(4M) - 4]₊}`,

`K₀` bounding [Y]'s `C_tree` and `C` being [Y]'s `C_e`. The series converges, is non-increasing
in `D`, and satisfies (3.11)
`∑ ≤ (1 + (R + 2)/D)⁴ (1 + [log_L (32M/D)]₊) (70⁴ + C_κ e^{-κ/2} / (1 - e^{-κ/2}))`,
`C_κ = (1536/κ)⁴ e^{κ/64}` (`summable_and_tsum_cubeCount_mul_exp_neg_le`,
`tsum_cubeCount_mul_exp_neg_anti`), by `summable_and_tsum_comp_mul_pow_le`: a function bounded by
`G₁` below `U` and by `G₂ e^{-ct}` above, summed along `u Lⁱ`.

The local terms are data. That Bałaban's sourced vacuum energies `e_j(X; w)` satisfy (d1)–(d3) with
some `C_e` is [Y] Theorem 3.1 (d), which rests on Bałaban's renormalization group (HT-B…F) and
the companion account; it is not proved here.
-/

@[expose] public section

noncomputable section

open Finset Metric Set Function

/-- **A function along a geometric sequence**: let `L ≥ 2` and `u, U, c > 0`, and let `g ≥ 0` on
`[0, ∞)` with `g t ≤ G₁` for `t < U` and `g t ≤ G₂ e^{-c t}` for `t ≥ U`. Then `i ↦ g (u Lⁱ)` is
summable and `∑ᵢ g (u Lⁱ) ≤ G₁ (1 + [log_L (U / u)]₊) + G₂ e^{-cU} / (1 - e^{-cU})`: at most
`1 + [log_L (U / u)]₊` indices have `u Lⁱ < U`, and the others are `u L^{i₀ + p} ≥ U (p + 1)`. -/
theorem summable_and_tsum_comp_mul_pow_le {g : ℝ → ℝ} {L u U c G₁ G₂ : ℝ} (hL : 2 ≤ L)
    (hu : 0 < u) (hU : 0 < U) (hc : 0 < c) (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg₁ : ∀ t, 0 ≤ t → t < U → g t ≤ G₁) (hg₂ : ∀ t, U ≤ t → g t ≤ G₂ * Real.exp (-c * t)) :
    Summable (fun i : ℕ => g (u * L ^ i)) ∧
      ∑' i : ℕ, g (u * L ^ i) ≤ G₁ * (1 + max 0 (Real.logb L (U / u))) +
        G₂ * (Real.exp (-c * U) / (1 - Real.exp (-c * U))) := by
  classical
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hpos : ∀ i : ℕ, 0 ≤ u * L ^ i := fun i => by positivity
  have hG₁ : 0 ≤ G₁ := (hg 0 le_rfl).trans (hg₁ 0 le_rfl hU)
  have hG₂ : 0 ≤ G₂ := by
    have := (hg U hU.le).trans (hg₂ U le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hex : ∃ i : ℕ, U ≤ u * L ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (U / u) hL1
    exact ⟨i, by rw [div_lt_iff₀ hu] at hi; linarith⟩
  set i₀ := Nat.find hex with hi₀
  have hlarge : ∀ p : ℕ, U * (p + 1) ≤ u * L ^ (p + i₀) := by
    intro p
    have h0 : U ≤ u * L ^ i₀ := Nat.find_spec hex
    have h2 : (1 : ℝ) + p ≤ L ^ p := by
      have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) p
      rw [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at this
      exact this.trans (pow_le_pow_left₀ (by norm_num) hL p)
    calc U * (p + 1) ≤ u * L ^ i₀ * L ^ p :=
          mul_le_mul h0 (by linarith) (by positivity) (by positivity)
      _ = u * L ^ (p + i₀) := by rw [pow_add]; ring
  set q := Real.exp (-c * U) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have htail : ∀ p : ℕ, g (u * L ^ (p + i₀)) ≤ G₂ * q * q ^ p := by
    intro p
    refine (hg₂ _ (le_trans (by nlinarith) (hlarge p))).trans ?_
    rw [mul_assoc, hq, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr
    nlinarith [hlarge p]
  have hsum_tail : Summable fun p : ℕ => g (u * L ^ (p + i₀)) :=
    Summable.of_nonneg_of_le (fun p => hg _ (hpos _)) htail
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  have hsum : Summable fun i : ℕ => g (u * L ^ i) := (summable_nat_add_iff i₀).1 hsum_tail
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add i₀]
  have hhead : ∑ i ∈ range i₀, g (u * L ^ i) ≤ i₀ * G₁ := by
    have := Finset.sum_le_sum (s := range i₀) fun i hi =>
      hg₁ _ (hpos i) (lt_of_not_ge (Nat.find_min hex (Finset.mem_range.1 hi)))
    simpa using this
  have hi₀le : (i₀ : ℝ) ≤ 1 + max 0 (Real.logb L (U / u)) := by
    rcases Nat.eq_zero_or_eq_succ_pred i₀ with h | h
    · rw [h, Nat.cast_zero]
      positivity
    · have hlt : u * L ^ (i₀ - 1) < U :=
        lt_of_not_ge (Nat.find_min hex (by omega))
      have hlog : ((i₀ - 1 : ℕ) : ℝ) < Real.logb L (U / u) := by
        rw [Real.lt_logb_iff_rpow_lt hL1 (by positivity), Real.rpow_natCast,
          lt_div_iff₀ hu, mul_comm]
        exact hlt
      have : (i₀ : ℝ) = ((i₀ - 1 : ℕ) : ℝ) + 1 := by
        rw [h]
        simp
      rw [this]
      linarith [le_max_right 0 (Real.logb L (U / u))]
  have htsum : ∑' p : ℕ, g (u * L ^ (p + i₀)) ≤ G₂ * (q / (1 - q)) := by
    refine (hsum_tail.tsum_le_tsum htail
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
    ring
  calc ∑ i ∈ range i₀, g (u * L ^ i) + ∑' p : ℕ, g (u * L ^ (p + i₀))
      ≤ i₀ * G₁ + G₂ * (q / (1 - q)) := add_le_add hhead htsum
    _ ≤ G₁ * (1 + max 0 (Real.logb L (U / u))) + G₂ * (q / (1 - q)) := by
        rw [mul_comm (i₀ : ℝ)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hi₀le hG₁) _

/-- `(2t + 6)⁴ e^{-ct} ≤ (24/c)⁴ eᶜ` for `t ≥ 0`, `c > 0`: `1 + t ≤ (4/c) e^{c(1 + t)/4}`. -/
theorem two_mul_add_six_pow_four_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (2 * t + 6) ^ 4 * Real.exp (-c * t) ≤ (24 / c) ^ 4 * Real.exp c := by
  have hy := Real.add_one_le_exp (c * (1 + t) / 4)
  have h1 : 1 + t ≤ 4 / c * Real.exp (c * (1 + t) / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [Real.exp_pos (c * (1 + t) / 4)]
  have h2 : 2 * t + 6 ≤ 24 / c * Real.exp (c * (1 + t) / 4) := by
    have : 24 / c * Real.exp (c * (1 + t) / 4) = 6 * (4 / c * Real.exp (c * (1 + t) / 4)) := by
      ring
    rw [this]
    linarith
  calc (2 * t + 6) ^ 4 * Real.exp (-c * t)
      ≤ (24 / c * Real.exp (c * (1 + t) / 4)) ^ 4 * Real.exp (-c * t) := by
        gcongr
    _ = (24 / c) ^ 4 * Real.exp c := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- **[Y]'s series of Lemma 3.5, (3.10)**: for `L ≥ 2`, `M, D, κ > 0`, `R ≥ 0`, the series
`∑ᵢ a(R, i) e^{-(κ/4) [D Lⁱ/(4M) - 4]₊}`, `a(R, i) = (2 (R + 2) Lⁱ / M + 6)⁴`, converges, and
(3.11) `∑ ≤ (1 + (R + 2)/D)⁴ (1 + [log_L (32M/D)]₊) (70⁴ + C_κ e^{-κ/2} / (1 - e^{-κ/2}))` with
`C_κ = (1536/κ)⁴ e^{κ/64} ≥ sup_{t ≥ 0} (2t + 6)⁴ e^{-κt/64}`. With `u = DLⁱ/M`,
`a(R, i) ≤ (1 + (R + 2)/D)⁴ (2u + 6)⁴`; the terms with `u < 32` are at most `70⁴` each, and for
`u ≥ 32`, `[u/4 - 4]₊ ≥ u/8` (`summable_and_tsum_comp_mul_pow_le`, `U = 32`, `c = κ/64`). -/
theorem summable_and_tsum_cubeCount_mul_exp_neg_le {L M D R κ : ℝ} (hL : 2 ≤ L) (hM : 0 < M)
    (hD : 0 < D) (hR : 0 ≤ R) (hκ : 0 < κ) :
    Summable (fun i : ℕ => (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
        Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4))) ∧
      ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) ≤
        (1 + (R + 2) / D) ^ 4 * (1 + max 0 (Real.logb L (32 * M / D))) *
          (70 ^ 4 + (1536 / κ) ^ 4 * Real.exp (κ / 64) *
            (Real.exp (-(κ / 2)) / (1 - Real.exp (-(κ / 2))))) := by
  set g : ℝ → ℝ := fun t => (2 * t + 6) ^ 4 * Real.exp (-(κ / 4) * max 0 (t / 4 - 4)) with hgdef
  set Cκ := (1536 / κ) ^ 4 * Real.exp (κ / 64)
  set P := (1 + (R + 2) / D) ^ 4
  have hL0 : 0 < L := by linarith
  have hu : 0 < D / M := div_pos hD hM
  have hgen := summable_and_tsum_comp_mul_pow_le (g := g) (L := L) (u := D / M) (U := 32)
    (c := κ / 64) (G₁ := 70 ^ 4) (G₂ := Cκ) hL hu (by norm_num) (by positivity)
    (fun t ht => by positivity)
    (fun t ht htU => by
      have h1 : (2 * t + 6) ^ 4 ≤ 70 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : Real.exp (-(κ / 4) * max 0 (t / 4 - 4)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [le_max_left 0 (t / 4 - 4)])
      calc g t ≤ 70 ^ 4 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = 70 ^ 4 := mul_one _)
    (fun t htU => by
      have ht : 0 ≤ t := by linarith
      have hmax : t / 8 ≤ max 0 (t / 4 - 4) := le_max_of_le_right (by linarith)
      have h1 : Real.exp (-(κ / 4) * max 0 (t / 4 - 4)) ≤
          Real.exp (-(κ / 64) * t) * Real.exp (-(κ / 64) * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have h2 := two_mul_add_six_pow_four_mul_exp_neg_le (c := κ / 64) (t := t)
        (by positivity) ht
      have h3 : 24 / (κ / 64) = 1536 / κ := by field_simp; norm_num
      rw [h3] at h2
      calc g t ≤ (2 * t + 6) ^ 4 * (Real.exp (-(κ / 64) * t) * Real.exp (-(κ / 64) * t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 * t + 6) ^ 4 * Real.exp (-(κ / 64) * t)) * Real.exp (-(κ / 64) * t) := by ring
        _ ≤ Cκ * Real.exp (-(κ / 64) * t) := by gcongr)
  -- the terms are bounded by `P g (u Lⁱ)`
  have hterm : ∀ i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
      Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) ≤ P * g (D / M * L ^ i) := by
    intro i
    have ht : 0 ≤ D / M * L ^ i := by positivity
    have hk : 0 ≤ (R + 2) / D := by positivity
    have hbase : 2 * (R + 2) * L ^ i / M + 6 ≤ (1 + (R + 2) / D) * (2 * (D / M * L ^ i) + 6) := by
      have e : 2 * (R + 2) * L ^ i / M = 2 * ((R + 2) / D) * (D / M * L ^ i) := by
        field_simp
      rw [e]
      nlinarith
    have hexp : D * L ^ i / (4 * M) = D / M * L ^ i / 4 := by ring
    rw [hexp, hgdef]
    calc (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D / M * L ^ i / 4 - 4))
        ≤ ((1 + (R + 2) / D) * (2 * (D / M * L ^ i) + 6)) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D / M * L ^ i / 4 - 4)) := by
          gcongr
      _ = P * ((2 * (D / M * L ^ i) + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D / M * L ^ i / 4 - 4))) := by
          rw [mul_pow]
          ring
  have hsumP : Summable fun i : ℕ => P * g (D / M * L ^ i) := hgen.1.mul_left P
  have hsum : Summable fun i : ℕ => (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
      Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hterm hsumP
  refine ⟨hsum, ?_⟩
  have hlog : (32 : ℝ) / (D / M) = 32 * M / D := by field_simp
  have hexp : Real.exp (-(κ / 64) * 32) = Real.exp (-(κ / 2)) := by congr 1; ring
  have hq1 : Real.exp (-(κ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq : 0 ≤ Real.exp (-(κ / 2)) / (1 - Real.exp (-(κ / 2))) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  have hl : 1 ≤ 1 + max 0 (Real.logb L (32 * M / D)) := by
    linarith [le_max_left 0 (Real.logb L (32 * M / D))]
  calc _ ≤ ∑' i : ℕ, P * g (D / M * L ^ i) := hsum.tsum_le_tsum hterm hsumP
    _ = P * ∑' i : ℕ, g (D / M * L ^ i) := tsum_mul_left
    _ ≤ P * (70 ^ 4 * (1 + max 0 (Real.logb L (32 * M / D))) +
          Cκ * (Real.exp (-(κ / 2)) / (1 - Real.exp (-(κ / 2))))) := by
        have := hgen.2
        rw [hlog, hexp] at this
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ P * ((1 + max 0 (Real.logb L (32 * M / D))) *
          (70 ^ 4 + Cκ * (Real.exp (-(κ / 2)) / (1 - Real.exp (-(κ / 2)))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ Cκ * (Real.exp (-(κ / 2)) / (1 - Real.exp (-(κ / 2)))) := by positivity
        nlinarith
    _ = _ := by ring

/-- **[Y]'s series is non-increasing in the separation** `D` ([Y] Lemma 3.5). -/
theorem tsum_cubeCount_mul_exp_neg_anti {L M D D' R κ : ℝ} (hL : 2 ≤ L) (hM : 0 < M)
    (hD : 0 < D) (hDD' : D ≤ D') (hR : 0 ≤ R) (hκ : 0 < κ) :
    ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
        Real.exp (-(κ / 4) * max 0 (D' * L ^ i / (4 * M) - 4)) ≤
      ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
        Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  refine Summable.tsum_le_tsum (fun i => ?_)
    (summable_and_tsum_cubeCount_mul_exp_neg_le hL hM (hD.trans_le hDD') hR hκ).1
    (summable_and_tsum_cubeCount_mul_exp_neg_le hL hM hD hR hκ).1
  have hL0 : 0 < L := by linarith
  have hm : max 0 (D * L ^ i / (4 * M) - 4) ≤ max 0 (D' * L ^ i / (4 * M) - 4) :=
    max_le_max le_rfl (by gcongr)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

section WeightedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Only the terms that see every coordinate contribute**: for a double sum
`∑_{i ∈ I} ∑_{X ∈ 𝒴 i} e i X` of functions analytic on `{∑ₗ aₗ ‖zₗ‖ < ϱ}` and bounded there by
`B i X`, where `e i X` does not depend on `z j` unless `P i X j`, for any two coordinates `l₀`,
`l₁`, `‖∂_{z₁} ⋯ ∂_{zₙ} (∑ᵢ ∑_X e i X) (0)‖ ≤ (n/ϱ)ⁿ ∏ₗ aₗ ∑ᵢ ∑_{X : P i X l₀ ∧ P i X l₁} B i X`
(`norm_iteratedFDeriv_sum_le_of_weightedBall` on the pairs `(i, X)`). -/
theorem norm_iteratedFDeriv_sum_sum_le_of_weightedBall {β : Type*} {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ l, 0 < a l) {ϱ : ℝ} (hϱ : 0 < ϱ) {I : Finset ℕ} {𝒴 : ℕ → Finset β}
    {e : ℕ → β → (Fin n → ℂ) → E}
    (he : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (e i X) {z | ∑ l, a l * ‖z l‖ < ϱ})
    {B : ℕ → β → ℝ} (hB : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ z, ∑ l, a l * ‖z l‖ < ϱ → ‖e i X z‖ ≤ B i X)
    (P : ℕ → β → Fin n → Prop) [∀ i X j, Decidable (P i X j)] (l₀ l₁ : Fin n)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ j, ¬ P i X j →
      ∀ z, ∑ l, a l * ‖z l‖ < ϱ → e i X (update z j 0) = e i X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ l, a l) * ∑ i ∈ I, ∑ X ∈ 𝒴 i with P i X l₀ ∧ P i X l₁, B i X := by
  have hfun : (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) =
      fun z => ∑ p ∈ I.sigma 𝒴, e p.1 p.2 z := by
    funext z
    rw [Finset.sum_sigma]
  rw [hfun]
  refine (norm_iteratedFDeriv_sum_le_of_weightedBall ha hϱ (𝒴 := I.sigma 𝒴)
    (e := fun p => e p.1 p.2) (fun p hp => he _ (mem_sigma.1 hp).1 _ (mem_sigma.1 hp).2)
    (B := fun p => B p.1 p.2) (fun p hp => hB _ (mem_sigma.1 hp).1 _ (mem_sigma.1 hp).2)
    (fun p => P p.1 p.2 l₀ ∧ P p.1 p.2 l₁) (fun p hp hTp => ?_)).trans_eq ?_
  · obtain ⟨hi, hX⟩ := mem_sigma.1 hp
    by_cases h0 : P p.1 p.2 l₀
    · exact ⟨l₁, hloc _ hi _ hX l₁ fun h1 => hTp ⟨h0, h1⟩⟩
    · exact ⟨l₀, hloc _ hi _ hX l₀ h0⟩
  · rw [Finset.sum_filter, Finset.sum_sigma]
    simp only [← Finset.sum_filter]

end WeightedBall

namespace EuclideanSpace

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Mixed derivatives of sums of local terms of domains touching separated sets** (the geometric
half of [Y] Lemma 3.5; the analytic half is `norm_iteratedFDeriv_sum_le_of_weightedBall`). At the
scales `i ∈ I` let the domains `X ∈ 𝒴 i` be wall-connected sets of cubes of `ℤᵈ`, of side `s i`,
and let `e i X` be analytic on the weighted ball `{∑ₗ aₗ ‖zₗ‖ < ϱ}` and bounded there by
`C e^{-(κ₁ + κ₂) d(X)}`, `κ₁ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`, `κ₂ ≥ 0`. Let `e i X` not depend on
`z j` unless a point of `A j` lies within `ρ i` of the cubes of `X`, and let
`A l₀ ⊆ closedBall x R` be at distance `≥ D` from `A l₁`. Then
`‖∂_{z₁} ⋯ ∂_{zₙ} (∑ᵢ ∑_X e i X) (0)‖ ≤ (n/ϱ)ⁿ ∏ₗ aₗ · C K₀ ·
∑ᵢ (2 (R + ρᵢ)/sᵢ + 2)ᵈ e^{-κ₂ [(D - 2ρᵢ)/sᵢ - 2√d]₊}`, `K₀ = e^{κ(d)} / (4d² (e - 1))`. -/
theorem norm_iteratedFDeriv_sum_sum_le_of_separated {d n : ℕ} (hd : 1 ≤ d)
    {a : Fin n → ℝ} (ha : ∀ l, 0 < a l) {ϱ : ℝ} (hϱ : 0 < ϱ) {I : Finset ℕ} {s ρ : ℕ → ℝ}
    (hs : ∀ i ∈ I, 0 < s i) (hρ : ∀ i ∈ I, 0 ≤ ρ i) {𝒴 : ℕ → Finset (Finset (Fin d → ℤ))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin d => Pi.single k (1 : ℤ))).induce
        (X : Set (Fin d → ℤ))).Connected)
    {e : ℕ → Finset (Fin d → ℤ) → (Fin n → ℂ) → E}
    (he : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (e i X) {z | ∑ l, a l * ‖z l‖ < ϱ})
    {C κ₁ κ₂ : ℝ} (hC : 0 ≤ C) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ z, ∑ l, a l * ‖z l‖ < ϱ → ‖e i X z‖ ≤
      C * Real.exp (-(κ₁ + κ₂) * (treeLength (⋃ m ∈ X, unitCube m) (unitCube '' X)).toReal))
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} {l₀ l₁ : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    {R D : ℝ} (hR : 0 ≤ R) (hA : A l₀ ⊆ closedBall x R)
    (hsep : ∀ p ∈ A l₀, ∀ q ∈ A l₁, D ≤ dist p q)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ j,
      (∀ m ∈ X, ∀ w ∈ unitCube m, ∀ p ∈ A j, ρ i < dist (s i • w) p) →
        ∀ z, ∑ l, a l * ‖z l‖ < ϱ → e i X (update z j 0) = e i X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ l, a l) *
        (C * (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)))) *
        ∑ i ∈ I, (2 * (R + ρ i) / s i + 2) ^ d *
          Real.exp (-κ₂ * max 0 ((D - 2 * ρ i) / s i - 2 * √d)) := by
  classical
  refine (norm_iteratedFDeriv_sum_sum_le_of_weightedBall ha hϱ he hbd
    (fun i X j => ∃ m ∈ X, ∃ w ∈ unitCube m, ∃ q ∈ A j, dist (s i • w) q ≤ ρ i) l₀ l₁
    fun i hi X hX j hj => hloc i hi X hX j fun m hm w hw q hq =>
      lt_of_not_ge fun h => hj ⟨m, hm, w, hw, q, hq, h⟩).trans ?_
  rw [mul_assoc ((n / ϱ) ^ n * ∏ l, a l)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => (ha l).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((sum_exp_neg_mul_treeLength_le_of_separated_smul hd
    (fun X hX => h𝒴 i hi X (Finset.mem_filter.1 hX).1) (A := A l₀) (B := A l₁) (x := x)
    (hs i hi) hR (hρ i hi) hκ₁ hκ₂ hA hsep (fun X hX => (Finset.mem_filter.1 hX).2.1)
    (fun X hX => (Finset.mem_filter.1 hX).2.2)).trans_eq ?_) hC
  ring

/-- **Mixed derivatives of sums of local terms of torus domains touching separated sets**: the
torus form of `norm_iteratedFDeriv_sum_sum_le_of_separated`. At scale `i` the torus is
`ℝᵈ / sᵢNᵢℤᵈ`, its cubes `(ℤ/Nᵢ)ᵈ` of side `sᵢ`; its sets are represented by their periodic
preimages `A j ⊆ ℝᵈ`; `A l₀` lies in the torus ball of radius `R` about `x`, at torus distance
`≥ D` from `A l₁`; the size is `torusTreeLength Nᵢ`. No condition on `Nᵢ`. -/
theorem norm_iteratedFDeriv_sum_sum_le_of_separated_torus {d n : ℕ} (hd : 1 ≤ d)
    {a : Fin n → ℝ} (ha : ∀ l, 0 < a l) {ϱ : ℝ} (hϱ : 0 < ϱ) {I : Finset ℕ} {s ρ : ℕ → ℝ}
    {N : ℕ → ℕ} (hs : ∀ i ∈ I, 0 < s i) (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    {𝒴 : ∀ i, Finset (Finset (Fin d → ZMod (N i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin d => Pi.single k (1 : ZMod (N i)))).induce
        (X : Set (Fin d → ZMod (N i)))).Connected)
    {e : ∀ i, Finset (Fin d → ZMod (N i)) → (Fin n → ℂ) → E}
    (he : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (e i X) {z | ∑ l, a l * ‖z l‖ < ϱ})
    {C κ₁ κ₂ : ℝ} (hC : 0 ≤ C) (hκ₁ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ z, ∑ l, a l * ‖z l‖ < ϱ → ‖e i X z‖ ≤
      C * Real.exp (-(κ₁ + κ₂) * (torusTreeLength (N i) X).toReal))
    {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} {l₀ l₁ : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    {R D : ℝ} (hR : 0 ≤ R)
    (hper : ∀ i ∈ I, ∀ j, ∀ p ∈ A j, ∀ t : Fin d → ℤ, (∀ k, (t k : ZMod (N i)) = 0) →
      s i • WithLp.toLp 2 (fun k => (t k : ℝ)) + p ∈ A j)
    (hA : ∀ i ∈ I, ∀ p ∈ A l₀, ∃ t : Fin d → ℤ, (∀ k, (t k : ZMod (N i)) = 0) ∧
      dist p (s i • WithLp.toLp 2 (fun k => (t k : ℝ)) + x) ≤ R)
    (hsep : ∀ p ∈ A l₀, ∀ q ∈ A l₁, D ≤ dist p q)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ j, (∀ m : Fin d → ℤ, (fun k => (m k : ZMod (N i))) ∈ X →
        ∀ w ∈ unitCube m, ∀ p ∈ A j, ρ i < dist (s i • w) p) →
      ∀ z, ∑ l, a l * ‖z l‖ < ϱ → e i X (update z j 0) = e i X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ l, a l) *
        (C * (Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)))) *
        ∑ i ∈ I, (2 * (R + ρ i) / s i + 2) ^ d *
          Real.exp (-κ₂ * max 0 ((D - 2 * ρ i) / s i - 2 * √d)) := by
  classical
  -- the double sum over the scales and the torus domains, as one sum over pairs
  set 𝒵 : ℕ → Finset (Σ i, Finset (Fin d → ZMod (N i))) := fun i => (𝒴 i).map
    ⟨fun X => ⟨i, X⟩, fun X X' h => by simpa using h⟩
  have hsum : ∀ z, ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z = ∑ i ∈ I, ∑ p ∈ 𝒵 i, e p.1 p.2 z :=
    fun z => Finset.sum_congr rfl fun i _ => by rw [Finset.sum_map]; rfl
  simp only [hsum]
  refine (norm_iteratedFDeriv_sum_sum_le_of_weightedBall
    (β := Σ i, Finset (Fin d → ZMod (N i))) ha hϱ (𝒴 := 𝒵) (e := fun _ p => e p.1 p.2)
    (fun i hi p hp => by
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.1 hp
      exact he i hi X hX)
    (B := fun _ p => C * Real.exp (-(κ₁ + κ₂) * (torusTreeLength (N p.1) p.2).toReal))
    (fun i hi p hp z hz => by
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.1 hp
      exact hbd i hi X hX z hz)
    (fun _ p j => ∃ m : Fin d → ℤ, (fun k => (m k : ZMod (N p.1))) ∈ p.2 ∧
      ∃ w ∈ unitCube m, ∃ q ∈ A j, dist (s p.1 • w) q ≤ ρ p.1) l₀ l₁
    fun i hi p hp j hj => by
      obtain ⟨X, hX, rfl⟩ := Finset.mem_map.1 hp
      exact hloc i hi X hX j fun m hm w hw q hq =>
        lt_of_not_ge fun h => hj ⟨m, hm, w, hw, q, hq, h⟩).trans ?_
  rw [mul_assoc ((n / ϱ) ^ n * ∏ l, a l)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => (ha l).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.filter_map, Finset.sum_map, ← Finset.mul_sum, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((sum_exp_neg_mul_torusTreeLength_le_of_separated_smul hd
    (fun X hX => h𝒴 i hi X (Finset.mem_filter.1 hX).1) (A := A l₀) (B := A l₁) (x := x)
    (hs i hi) hR (hρ i hi) hκ₁ hκ₂ (hper i hi l₀) (hper i hi l₁) (hA i hi) hsep
    (fun X hX => (Finset.mem_filter.1 hX).2.1)
    (fun X hX => (Finset.mem_filter.1 hX).2.2)).trans_eq ?_) hC
  ring

/-- [Y]'s comparison of terms (Lemma 3.5): for cubes of side `M / Lⁱ` and `ρ = 2 M / Lⁱ + ε`,
`0 ≤ ε ≤ min 1 (M / Lⁱ)`, the term `(2 (R + ρ)/s + 2)⁴ e^{-(κ/4) [(D - 2ρ)/s - 2√4]₊}` of
`norm_iteratedFDeriv_sum_sum_le_of_separated` is at most [Y]'s
`(2 (R + 2) Lⁱ / M + 6)⁴ e^{-(κ/4) [D Lⁱ/(4M) - 4]₊}`: with `u = D Lⁱ / M`,
`[u/4 - 4]₊ ≤ [u - 10]₊`. -/
theorem cubeCount_mul_exp_neg_le {L M ε R D κ : ℝ} {i : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hεs : ε ≤ M / L ^ i) (hR : 0 ≤ R) (hκ : 0 ≤ κ) :
    (2 * (R + (2 * (M / L ^ i) + ε)) / (M / L ^ i) + 2) ^ 4 *
        Real.exp (-(κ / 4) *
          max 0 ((D - 2 * (2 * (M / L ^ i) + ε)) / (M / L ^ i) - 2 * √((4 : ℕ) : ℝ))) ≤
      (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
        Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  set t := L ^ i / M with ht
  have ht0 : 0 < t := by positivity
  have hs : M / L ^ i = t⁻¹ := by rw [ht, inv_div]
  have hεt : ε * t ≤ 1 :=
    calc ε * t ≤ t⁻¹ * t := mul_le_mul_of_nonneg_right (hs ▸ hεs) ht0.le
      _ = 1 := inv_mul_cancel₀ ht0.ne'
  have hsqrt : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e1 : 2 * (R + (2 * (M / L ^ i) + ε)) / (M / L ^ i) + 2 = 2 * (R + ε) * t + 6 := by
    rw [hs]
    field_simp
    ring
  have e2 : (D - 2 * (2 * (M / L ^ i) + ε)) / (M / L ^ i) - 2 * √((4 : ℕ) : ℝ) =
      D * t - 8 - 2 * (ε * t) := by
    rw [hs, hsqrt]
    field_simp
    ring
  have e3 : 2 * (R + 2) * L ^ i / M = 2 * (R + 2) * t := by rw [ht]; ring
  have e4 : D * L ^ i / (4 * M) = D * t / 4 := by rw [ht]; ring
  rw [e1, e2, e3, e4]
  have hmax : max 0 (D * t / 4 - 4) ≤ max 0 (D * t - 8 - 2 * (ε * t)) := by
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt (D * t / 4 - 4) 0 with h | h
    · exact h.trans (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hb0 : 0 ≤ 2 * (R + ε) * t + 6 := by nlinarith [mul_nonneg (add_nonneg hR hε) ht0.le]
  exact mul_le_mul (pow_le_pow_left₀ hb0 (by nlinarith) 4) (Real.exp_le_exp.2 (by nlinarith))
    (Real.exp_pos _).le (by positivity)

/-- The scale sum of `norm_iteratedFDeriv_sum_sum_le_of_separated` with [Y]'s parameters
(`d = 4`, side `M / Lⁱ`, `ρ = 2 M / Lⁱ + ε`, `κ₂ = κ/4`) is at most [Y]'s series. -/
theorem sum_cubeCount_mul_exp_neg_le_tsum {I : Finset ℕ} {L M ε R D κ : ℝ} (hL : 2 ≤ L)
    (hM : 0 < M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i) (hR : 0 ≤ R)
    (hD : 0 < D) (hκ : 0 < κ) :
    ∑ i ∈ I, (2 * (R + (2 * (M / L ^ i) + ε)) / (M / L ^ i) + 2) ^ 4 *
        Real.exp (-(κ / 4) *
          max 0 ((D - 2 * (2 * (M / L ^ i) + ε)) / (M / L ^ i) - 2 * √((4 : ℕ) : ℝ))) ≤
      ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
        Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) :=
  (Finset.sum_le_sum fun i hi => cubeCount_mul_exp_neg_le (by linarith) hM hε hε₁ (hεs i hi) hR
    hκ.le).trans ((summable_and_tsum_cubeCount_mul_exp_neg_le hL hM hD hR hκ).1.sum_le_tsum I
      fun i _ => by positivity)

/-- `K₀` for `d = 4`: `e^{κ(4)} / (4 · 4² (e - 1)) = e^{5⁴ (2 log 8 + 1)} / (64 (e - 1))`. -/
theorem domainCount_four :
    Real.exp (5 ^ 4 * (2 * Real.log (2 * ((4 : ℕ) : ℝ)) + 1)) /
        (4 * ((4 : ℕ) : ℝ) ^ 2 * (Real.exp 1 - 1)) =
      Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)) := by
  norm_num

/-- **[Y] Lemma 3.5, (3.10), on `ℤ⁴`**: at the scales `i = K - j ∈ I` the cubes have side
`M / Lⁱ` (`L ≥ 2`, `M > 0`), the local terms `e i X` are bounded by `C e^{-(1 - δ) κ d(X)}` with
`(3/4 - δ) κ ≥ κ(4) = 5⁴ (2 log 8 + 1)`, and `e i X` does not depend on `z j` unless a point of
`A j` lies within `2 M / Lⁱ + ε` of the cubes of `X` (`ε ≤ 1`, `ε ≤ M / Lⁱ`: the cubes of the hull
`X⁺` are within `√4 M / Lⁱ` of `X`, and a plaquette of side `ε` meeting `X⁺` has its barycentre
within `ε` of it). If `A l₀ ⊆ closedBall x R` and `A l₁` are at distance `≥ D > 0`, then
`‖∂_{z₁} ⋯ ∂_{zₙ} Φ (0)‖ ≤ (n/ϱ)ⁿ ∏ₗ aₗ · C K₀ ∑ᵢ a(R, i) e^{-(κ/4) [D Lⁱ/(4M) - 4]₊}`,
`a(R, i) = (2 (R + 2) Lⁱ / M + 6)⁴`, the sum over all `i ≥ 0`, and `K₀ = e^{κ(4)} / (64 (e - 1))`
bounds [Y]'s `C_tree`; this is [Y]'s `C_UV(D; R) = C_e C_tree ∑ᵢ …` with `C_e = C`. The series is
summable, non-increasing in `D`, and bounded by (3.11)
(`summable_and_tsum_cubeCount_mul_exp_neg_le`, `tsum_cubeCount_mul_exp_neg_anti`). -/
theorem norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ l, 0 < a l) {ϱ : ℝ} (hϱ : 0 < ϱ) {I : Finset ℕ} {L M ε : ℝ} (hL : 2 ≤ L)
    (hM : 0 < M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i)
    {𝒴 : ℕ → Finset (Finset (Fin 4 → ℤ))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ℤ))).induce
        (X : Set (Fin 4 → ℤ))).Connected)
    {e : ℕ → Finset (Fin 4 → ℤ) → (Fin n → ℂ) → E}
    (he : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (e i X) {z | ∑ l, a l * ‖z l‖ < ϱ})
    {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ) * κ)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ z, ∑ l, a l * ‖z l‖ < ϱ → ‖e i X z‖ ≤
      C * Real.exp (-((1 - δ) * κ) *
        (treeLength (⋃ m ∈ X, unitCube m) (unitCube '' X)).toReal))
    {A : Fin n → Set (EuclideanSpace ℝ (Fin 4))} {l₀ l₁ : Fin n} {x : EuclideanSpace ℝ (Fin 4)}
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D) (hA : A l₀ ⊆ closedBall x R)
    (hsep : ∀ p ∈ A l₀, ∀ q ∈ A l₁, D ≤ dist p q)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ j, (∀ m ∈ X, ∀ w ∈ unitCube m, ∀ p ∈ A j,
        2 * (M / L ^ i) + ε < dist ((M / L ^ i) • w) p) →
      ∀ z, ∑ l, a l * ‖z l‖ < ϱ → e i X (update z j 0) = e i X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ l, a l) *
        (C * (Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)))) *
        ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  have hL0 : 0 < L := by linarith
  have h := norm_iteratedFDeriv_sum_sum_le_of_separated (d := 4) (by norm_num) ha hϱ (I := I)
    (s := fun i => M / L ^ i) (ρ := fun i => 2 * (M / L ^ i) + ε) (fun i _ => by positivity)
    (fun i _ => by positivity) h𝒴 he hC (κ₁ := (3 / 4 - δ) * κ) (κ₂ := κ / 4)
    (by norm_num; norm_num at hκδ; linarith) (by positivity)
    (fun i hi X hX z hz => by
      have := hbd i hi X hX z hz
      rwa [show -((3 / 4 - δ) * κ + κ / 4) = -((1 - δ) * κ) by ring])
    hR hA hsep hloc
  rw [domainCount_four] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_cubeCount_mul_exp_neg_le_tsum hL hM hε hε₁ hεs hR
    hD hκ) (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => (ha l).le))
      (mul_nonneg hC (by rw [← domainCount_four]; exact domainCount_nonneg (by norm_num)))))

/-- **[Y] Lemma 3.5, (3.10), on the torus `𝕋_m`**: the torus form of
`norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount`. At scale `i` the torus `ℝ⁴ / (M/Lⁱ) Nᵢ ℤ⁴` (for
[Y], side `2Lᵐ`) has cubes `(ℤ/Nᵢ)⁴` of side `M / Lⁱ`; its sets are represented by their periodic
preimages; `A l₀` lies in the torus ball of radius `R` about `x`, at torus distance `≥ D > 0` from
`A l₁`; the size is `torusTreeLength Nᵢ`. No condition on `Nᵢ` or on the volume: the constant is
[Y]'s `C_UV(D; R)`, which does not depend on `m`. -/
theorem norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount_torus {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ l, 0 < a l) {ϱ : ℝ} (hϱ : 0 < ϱ) {I : Finset ℕ} {L M ε : ℝ} (hL : 2 ≤ L)
    (hM : 0 < M) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i) {N : ℕ → ℕ}
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (N i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (N i)))).induce
        (X : Set (Fin 4 → ZMod (N i)))).Connected)
    {e : ∀ i, Finset (Fin 4 → ZMod (N i)) → (Fin n → ℂ) → E}
    (he : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (e i X) {z | ∑ l, a l * ‖z l‖ < ϱ})
    {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ) * κ)
    (hbd : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ z, ∑ l, a l * ‖z l‖ < ϱ → ‖e i X z‖ ≤
      C * Real.exp (-((1 - δ) * κ) * (torusTreeLength (N i) X).toReal))
    {A : Fin n → Set (EuclideanSpace ℝ (Fin 4))} {l₀ l₁ : Fin n} {x : EuclideanSpace ℝ (Fin 4)}
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hper : ∀ i ∈ I, ∀ j, ∀ p ∈ A j, ∀ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) →
      (M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + p ∈ A j)
    (hA : ∀ i ∈ I, ∀ p ∈ A l₀, ∃ t : Fin 4 → ℤ, (∀ k, (t k : ZMod (N i)) = 0) ∧
      dist p ((M / L ^ i) • WithLp.toLp 2 (fun k => (t k : ℝ)) + x) ≤ R)
    (hsep : ∀ p ∈ A l₀, ∀ q ∈ A l₁, D ≤ dist p q)
    (hloc : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ j, (∀ m : Fin 4 → ℤ, (fun k => (m k : ZMod (N i))) ∈ X →
        ∀ w ∈ unitCube m, ∀ p ∈ A j, 2 * (M / L ^ i) + ε < dist ((M / L ^ i) • w) p) →
      ∀ z, ∑ l, a l * ‖z l‖ < ϱ → e i X (update z j 0) = e i X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ l, a l) *
        (C * (Real.exp (5 ^ 4 * (2 * Real.log 8 + 1)) / (64 * (Real.exp 1 - 1)))) *
        ∑' i : ℕ, (2 * (R + 2) * L ^ i / M + 6) ^ 4 *
          Real.exp (-(κ / 4) * max 0 (D * L ^ i / (4 * M) - 4)) := by
  have hL0 : 0 < L := by linarith
  have h := norm_iteratedFDeriv_sum_sum_le_of_separated_torus (d := 4) (by norm_num) ha hϱ
    (I := I) (s := fun i => M / L ^ i) (ρ := fun i => 2 * (M / L ^ i) + ε)
    (fun i _ => by positivity) (fun i _ => by positivity) h𝒴 he hC (κ₁ := (3 / 4 - δ) * κ)
    (κ₂ := κ / 4) (by norm_num; norm_num at hκδ; linarith) (by positivity)
    (fun i hi X hX z hz => by
      have := hbd i hi X hX z hz
      rwa [show -((3 / 4 - δ) * κ + κ / 4) = -((1 - δ) * κ) by ring])
    hR hper hA hsep hloc
  rw [domainCount_four] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_cubeCount_mul_exp_neg_le_tsum hL hM hε hε₁ hεs hR
    hD hκ) (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => (ha l).le))
      (mul_nonneg hC (by rw [← domainCount_four]; exact domainCount_nonneg (by norm_num)))))

end EuclideanSpace

end
