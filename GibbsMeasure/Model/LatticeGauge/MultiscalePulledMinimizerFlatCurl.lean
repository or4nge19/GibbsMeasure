/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLift
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.SelfAdjointComplexify

/-!
# The flat curl of a right inverse of the averages at a pure gauge

T. Bałaban, CMP 102 (1985), 277, (46), p. 285, bounds the operator `H` of the chart by
`|H B| ≤ B₀ (L^j η)⁻¹ |B|` and `|∇ H B| ≤ B₀ (L^j η)⁻² |B|` on `Ω_j`. Read with the FLAT curl of
`H B` (the derivative of the layered curl-aware scaling `layerCurlScaling`), the second bound is
not uniform in the depth at a pure gauge `W(x, x + e) = u(x) u(x + e)⁻¹` of the flat field (all
plaquettes `1`, current `0`): a right inverse of the averages there has the gauge rotation
`Ad u(x)` in its values, and when `u` alternates along a direction `ν` transverse to the row, the
`ν`-alternation of the line sums costs a flat curl of order `ℓ⁻¹ |B|`, so `ℓ² |curl H B| ~ ℓ |B|`.
The derivative part of (46) is to be read covariantly (with the covariant differences at `W`).
The failure is compiled for the lift of the constrained minimiser `H_π` of CMP 99 (3.126) in
`not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le` and, at the `2 × 2`
matrices, in `exists_diagonal_not_exists_forall_norm_retainedLift_layerCurlScaling_le`.

* `abs_sum_range_neg_one_pow_mul_le`: an alternating sum of a slowly varying sequence;
* `abs_sum_range_add_sub_sum_range_le_of_curl`: line sums of a real field with a small curl vary
  slowly across the lines;
* `abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le`: the alternating sum over a block;
* `abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le`: the alternating block sum of the line
  sums of a real field with a small curl;
* `exists_levelGaugeN_eq`: the restricted gauge transformations take the values of `u`;
* `abs_realPart_curl_le_of_norm_curlC_le`: the real curl of a field in one real coordinate;
* `map_towerBlockSumAverage_one_frameConjInv_eq`: the flat average of a field conjugated by an
  alternating gauge is an alternating block sum of line sums;
* `abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq`: the block-sum equation at a pure
  gauge, read at the flat field;
* `abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq`: for EVERY field `Z` with
  `Q^B_i(u · 1)(ℜ Z)(c) + i Q^B_i(u · 1)(ℑ Z)(c) = B` at an alternating pure gauge,
  `|φ(ℜ B)| ≤ L^{K-i} k / 2 + 2 a` when `‖Z‖ ≤ a` and `‖curl Z‖ ≤ k`;
* `map_ite_inv_mul_mul_star_eq_neg_one_pow`: a gauge alternating in stripes;
* `abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le`: every lift inverting the
  averages at an alternating pure gauge of the whole torus has `|φ(ℜ B)| L^K ≤ (5/2) ‖H‖ ‖B‖`;
* `not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le`: no bound of the lift of
  `H_π` on `layerCurlScaling` uniform in the depth, at the stripe gauge of a unitary `v` with
  `φ ∘ Ad v⁻¹ = -φ`;
* `exists_diagonal_not_exists_forall_norm_retainedLift_layerCurlScaling_le`: the same at the
  `2 × 2` matrices with `v = diag(1, -1)`, `φ = ℜ (·)₀₁`, `B = σ_x`.

## References

* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (45)–(46), p. 285.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

/-- **An alternating sum of a slowly varying sequence**: if consecutive terms of `g` on `[0, m)`
differ by at most `D ≥ 0` and every term is at most `G ≥ 0` in absolute value, then
`|∑_{s < m} (-1)^s g(s)| ≤ m D / 2 + G` (the terms cancel in pairs up to `D`). -/
theorem abs_sum_range_neg_one_pow_mul_le {g : ℕ → ℝ} {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    ∀ m : ℕ, (∀ s, s + 1 < m → |g (s + 1) - g s| ≤ D) → (∀ s < m, |g s| ≤ G) →
      |∑ s ∈ range m, (-1) ^ s * g s| ≤ m * D / 2 + G
  | 0, _, _ => by
    simp only [Finset.sum_range_zero, abs_zero, Nat.cast_zero, zero_mul, zero_div, zero_add]
    exact hG
  | 1, _, hgG => by
    simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.cast_one]
    have h := hgG 0 one_pos
    have h2 : 0 ≤ D / 2 := div_nonneg hD two_pos.le
    linarith
  | m + 2, hgD, hgG => by
    have ih := abs_sum_range_neg_one_pow_mul_le hD hG m (fun s hs ↦ hgD s (by omega))
      (fun s hs ↦ hgG s (by omega))
    have h1 := hgD m (by omega)
    have e : ∑ s ∈ range (m + 2), (-1 : ℝ) ^ s * g s =
        ∑ s ∈ range m, (-1) ^ s * g s + (-1) ^ m * (g m - g (m + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      ring
    have h2 : |(-1 : ℝ) ^ m * (g m - g (m + 1))| ≤ D := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
      exact h1
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : ((m + 2 : ℕ) : ℝ) * D / 2 + G = (m * D / 2 + G) + D := by
      push_cast
      ring
    rw [h3]
    exact add_le_add ih h2

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **The line sums of a real field with a small curl vary slowly across the lines**: for a real
field `f` on the links of an abelian group with the unit steps `e` and directions `μ`, `ν`, if
`|f(x, μ) + f(x + e_μ, ν) - f(x + e_ν, μ) - f(x, ν)| ≤ k` at every `x` and `|f| ≤ a`, the sums of
`f` along `m` consecutive `μ`-links from `y + e_ν` and from `y` differ by at most `m k + 2 a` (the
curl telescopes along the line to the two end `ν`-links). -/
theorem abs_sum_range_add_sub_sum_range_le_of_curl {X : Type*} [AddCommGroup X] (e : ι → X)
    (f : LatticeLink X ι → ℝ) {μ ν : ι} {a k : ℝ} (ha : ∀ l, |f l| ≤ a)
    (hk : ∀ x, |f ⟨x, μ⟩ + f ⟨x + e μ, ν⟩ - f ⟨x + e ν, μ⟩ - f ⟨x, ν⟩| ≤ k) (y : X) (m : ℕ) :
    |∑ t ∈ range m, f ⟨y + e ν + t • e μ, μ⟩ - ∑ t ∈ range m, f ⟨y + t • e μ, μ⟩| ≤
      m * k + 2 * a := by
  have key : ∀ n : ℕ, ∑ t ∈ range n, f ⟨y + e ν + t • e μ, μ⟩ -
      ∑ t ∈ range n, f ⟨y + t • e μ, μ⟩ = (f ⟨y + n • e μ, ν⟩ - f ⟨y, ν⟩) -
        ∑ t ∈ range n, (f ⟨y + t • e μ, μ⟩ + f ⟨y + t • e μ + e μ, ν⟩ -
          f ⟨y + t • e μ + e ν, μ⟩ - f ⟨y + t • e μ, ν⟩) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        show y + e ν + n • e μ = y + n • e μ + e ν from add_right_comm _ _ _,
        show y + (n + 1) • e μ = y + n • e μ + e μ by rw [succ_nsmul, add_assoc]]
      linarith [ih]
  rw [key m]
  have h1 : |f ⟨y + m • e μ, ν⟩ - f ⟨y, ν⟩| ≤ 2 * a := by
    have hp := abs_le.1 (ha ⟨y + m • e μ, ν⟩)
    have hq := abs_le.1 (ha ⟨y, ν⟩)
    exact abs_le.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
  have h2 : |∑ t ∈ range m, (f ⟨y + t • e μ, μ⟩ + f ⟨y + t • e μ + e μ, ν⟩ -
      f ⟨y + t • e μ + e ν, μ⟩ - f ⟨y + t • e μ, ν⟩)| ≤ m * k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := range m) fun t _ ↦ hk (y + t • e μ)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  calc _ ≤ |f ⟨y + m • e μ, ν⟩ - f ⟨y, ν⟩| + |∑ t ∈ range m, (f ⟨y + t • e μ, μ⟩ +
        f ⟨y + t • e μ + e μ, ν⟩ - f ⟨y + t • e μ + e ν, μ⟩ - f ⟨y + t • e μ, ν⟩)| :=
        abs_sub _ _
    _ ≤ 2 * a + m * k := add_le_add h1 h2
    _ = m * k + 2 * a := add_comm _ _

/-- **An alternating sum over a block of a field that varies slowly in one direction**: on the
torus `(ℤ/n)^ι`, for a block of side `m = L^j` (`m ∣ n`) and a direction `ν`, if `g` changes by
at most `D ≥ 0` under the step `e_ν` and `|g| ≤ G`, then
`|∑_{x ∈ block} (-1)^{x_ν} g(x)| m ≤ m^d (m D / 2 + G)`: the block is cut into the `m` slices of
constant `x_ν mod m`; consecutive slices are translates by `e_ν`, so their sums differ by at most
`m^{d-1} D`, and the alternating sum of the slice sums cancels in pairs
(`abs_sum_range_neg_one_pow_mul_le`). -/
theorem abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le {n L j : ℕ} [NeZero n] (hL : 0 < L)
    (hLn : L ^ j ∣ n) (c : ι → ZMod n) (ν : ι) (g : (ι → ZMod n) → ℝ) {D G : ℝ} (hD : 0 ≤ D)
    (hG : 0 ≤ G) (hgD : ∀ x, |g (x + Pi.single ν 1) - g x| ≤ D) (hgG : ∀ x, |g x| ≤ G) :
    |∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c),
        (-1 : ℝ) ^ (x ν).val * g x| * (L : ℝ) ^ j ≤
      ((L : ℝ) ^ j) ^ Fintype.card ι * ((L : ℝ) ^ j * D / 2 + G) := by
  obtain ⟨m, hm⟩ : ∃ m, m = L ^ j := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact pow_pos hL j
  obtain ⟨q, hq⟩ : ∃ q, q = (c ν).val / m := ⟨_, rfl⟩
  have hmemS : ∀ x, x ∈ univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c) ↔
      ∀ μ, (x μ).val / m = (c μ).val / m := fun x ↦ by
    rw [hm, mem_filter, blockCorner_eq_iff hL]
    exact and_iff_right (mem_univ x)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset (ι → ZMod n), ∀ s, T s =
      (univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c)).filter
        (fun x ↦ (x ν).val % m = s) := ⟨_, fun _ ↦ rfl⟩
  have hmemT : ∀ s x, x ∈ T s ↔ (∀ μ, (x μ).val / m = (c μ).val / m) ∧ (x ν).val % m = s :=
    fun s x ↦ by rw [hT, mem_filter, hmemS]
  have hval : ∀ s x, x ∈ T s → (x ν).val = m * q + s := fun s x hx ↦ by
    have h1 := ((hmemT s x).1 hx).1 ν
    have h2 := ((hmemT s x).1 hx).2
    have h := Nat.div_add_mod (x ν).val m
    rw [h1, ← hq, h2] at h
    exact h.symm
  have hfit : m * q + m ≤ n := by
    obtain ⟨r, hr⟩ := hLn
    rw [← hm] at hr
    have h1 : m * q ≤ (c ν).val := by rw [hq]; exact Nat.mul_div_le _ _
    have h2 : (c ν).val < m * r := by rw [← hr]; exact ZMod.val_lt (c ν)
    have h3 : q < r := Nat.lt_of_mul_lt_mul_left (h1.trans_lt h2)
    calc m * q + m = m * (q + 1) := by ring
      _ ≤ m * r := Nat.mul_le_mul_left _ h3
      _ = n := hr.symm
  have hadd : ∀ x : ι → ZMod n, (x ν).val + 1 < n →
      ((x + Pi.single ν 1 : ι → ZMod n) ν).val = (x ν).val + 1 := fun x hx ↦ by
    have e : (x + Pi.single ν 1 : ι → ZMod n) ν = (((x ν).val + 1 : ℕ) : ZMod n) := by
      rw [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hsub : ∀ y : ι → ZMod n, 1 ≤ (y ν).val →
      ((y - Pi.single ν 1 : ι → ZMod n) ν).val = (y ν).val - 1 := fun y hy ↦ by
    have e : (y - Pi.single ν 1 : ι → ZMod n) ν = (((y ν).val - 1 : ℕ) : ZMod n) := by
      rw [Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub hy, Nat.cast_one, ZMod.natCast_zmod_val]
    have hlt := ZMod.val_lt (y ν)
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ s, s + 1 < m → ∀ x ∈ T s, x + Pi.single ν 1 ∈ T (s + 1) := by
    intro s hs x hx
    have hv := hval s x hx
    have hx1 : ((x + Pi.single ν 1 : ι → ZMod n) ν).val = m * q + (s + 1) := by
      rw [hadd x (by omega), hv, Nat.add_assoc]
    refine (hmemT (s + 1) _).2 ⟨fun μ ↦ ?_, ?_⟩
    · by_cases hμ : μ = ν
      · rw [hμ, hx1, add_comm (m * q) (s + 1), Nat.add_mul_div_left _ _ hm0,
          Nat.div_eq_of_lt hs, zero_add, hq]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]
        exact ((hmemT s x).1 hx).1 μ
    · rw [hx1, add_comm (m * q) (s + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have hunstep : ∀ s, s + 1 < m → ∀ y ∈ T (s + 1), y - Pi.single ν 1 ∈ T s := by
    intro s hs y hy
    have hv := hval (s + 1) y hy
    have hy1 : ((y - Pi.single ν 1 : ι → ZMod n) ν).val = m * q + s := by
      rw [hsub y (by omega), hv]
      omega
    refine (hmemT s _).2 ⟨fun μ ↦ ?_, ?_⟩
    · by_cases hμ : μ = ν
      · rw [hμ, hy1, add_comm (m * q) s, Nat.add_mul_div_left _ _ hm0,
          Nat.div_eq_of_lt (by omega : s < m), zero_add, hq]
      · rw [Pi.sub_apply, Pi.single_eq_of_ne hμ, sub_zero]
        exact ((hmemT (s + 1) y).1 hy).1 μ
    · rw [hy1, add_comm (m * q) s, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : s < m)]
  have hsum : ∀ s, s + 1 < m → ∑ x ∈ T s, g (x + Pi.single ν 1) = ∑ y ∈ T (s + 1), g y :=
    fun s hs ↦ Finset.sum_nbij' (fun x ↦ x + Pi.single ν 1) (fun y ↦ y - Pi.single ν 1)
      (hstep s hs) (hunstep s hs) (fun x _ ↦ add_sub_cancel_right x _)
      (fun y _ ↦ sub_add_cancel y _) (fun x _ ↦ rfl)
  have hcard : ∀ s, s + 1 < m → (T s).card = (T (s + 1)).card := fun s hs ↦
    Finset.card_nbij' (fun x ↦ x + Pi.single ν 1) (fun y ↦ y - Pi.single ν 1)
      (fun x hx ↦ hstep s hs x hx) (fun y hy ↦ hunstep s hs y hy)
      (fun x _ ↦ add_sub_cancel_right x _) (fun y _ ↦ sub_add_cancel y _)
  have hcard0 : ∀ s, s < m → (T s).card = (T 0).card := by
    intro s
    induction s with
    | zero => exact fun _ ↦ rfl
    | succ s ih => exact fun hs ↦ (hcard s hs).symm.trans (ih (by omega))
  have htot : m * (T 0).card = m ^ Fintype.card ι := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : ι → ZMod n ↦ (x ν).val % m)
      (s := univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c)) (t := range m)
      (fun x _ ↦ mem_range.2 (Nat.mod_lt _ hm0))
    rw [card_filter_blockCorner_eq hL hLn c, ← hm] at h1
    have h2 : ∑ b ∈ range m, ((univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c)).filter
        (fun x ↦ (x ν).val % m = b)).card = ∑ b ∈ range m, (T 0).card :=
      Finset.sum_congr rfl fun b hb ↦ (congrArg card (hT b).symm).trans
        (hcard0 b (mem_range.1 hb))
    rw [h2, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    exact h1.symm
  have hdec : ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c),
      (-1 : ℝ) ^ (x ν).val * g x =
        ∑ s ∈ range m, (-1) ^ (m * q) * ((-1) ^ s * ∑ x ∈ T s, g x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun x ↦ blockCorner L j x =
      blockCorner L j c)) (t := range m) (g := fun x : ι → ZMod n ↦ (x ν).val % m)
      (fun x _ ↦ mem_range.2 (Nat.mod_lt _ hm0)) (fun x ↦ (-1 : ℝ) ^ (x ν).val * g x)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, hT s]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hval s x (by rw [hT s]; exact hx), pow_add]
    ring
  have hD' : ∀ s, s + 1 < m →
      |∑ x ∈ T (s + 1), g x - ∑ x ∈ T s, g x| ≤ ((T 0).card : ℝ) * D := fun s hs ↦ by
    rw [← hsum s hs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ ↦ hgD x).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard0 s (by omega)]
  have hG' : ∀ s, s < m → |∑ x ∈ T s, g x| ≤ ((T 0).card : ℝ) * G := fun s hs ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ ↦ hgG x).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard0 s hs]
  have h1d := abs_sum_range_neg_one_pow_mul_le (g := fun s ↦ ∑ x ∈ T s, g x)
    (mul_nonneg (Nat.cast_nonneg ((T 0).card)) hD) (mul_nonneg (Nat.cast_nonneg ((T 0).card)) hG)
    m hD' hG'
  have hS : |∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c),
      (-1 : ℝ) ^ (x ν).val * g x| = |∑ s ∈ range m, (-1) ^ s * ∑ x ∈ T s, g x| := by
    rw [hdec, ← Finset.mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hmR : ((m : ℕ) : ℝ) = (L : ℝ) ^ j := by rw [hm, Nat.cast_pow]
  have htotR : (m : ℝ) * (T 0).card = (m : ℝ) ^ Fintype.card ι := by exact_mod_cast htot
  rw [hS, ← hmR]
  calc |∑ s ∈ range m, (-1) ^ s * ∑ x ∈ T s, g x| * (m : ℝ) ≤
        ((m : ℝ) * ((T 0).card * D) / 2 + (T 0).card * G) * m :=
        mul_le_mul_of_nonneg_right h1d (Nat.cast_nonneg _)
    _ = ((m : ℝ) * (T 0).card) * (m * D / 2 + G) := by ring
    _ = (m : ℝ) ^ Fintype.card ι * (m * D / 2 + G) := by rw [htotR]

/-- **The alternating block sum of the line sums of a real field with a small curl**: on the torus
`(ℤ/n)^ι`, for a block of side `m = L^j` (`m ∣ n`) and directions `μ`, `ν`, if a real field `f` on
the links has `|f| ≤ a` and `|f(x, μ) + f(x + e_μ, ν) - f(x + e_ν, μ) - f(x, ν)| ≤ k` at every
`x`, then `|∑_{x ∈ block} (-1)^{x_ν} ∑_{t < m} f(x + t e_μ, μ)| ≤ m^d (m k / 2 + 2 a)`: the line
sums vary by at most `m k + 2 a` under `e_ν` (`abs_sum_range_add_sub_sum_range_le_of_curl`), are
at most `m a`, and cancel in pairs of slices (`abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le`).
-/
theorem abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le {n L j : ℕ} [NeZero n] (hL : 0 < L)
    (hLn : L ^ j ∣ n) (c : ι → ZMod n) (f : LatticeLink (ι → ZMod n) ι → ℝ) {μ ν : ι} {a k : ℝ}
    (ha : ∀ l, |f l| ≤ a)
    (hk : ∀ x, |f ⟨x, μ⟩ + f ⟨x + Pi.single μ 1, ν⟩ - f ⟨x + Pi.single ν 1, μ⟩ - f ⟨x, ν⟩| ≤ k) :
    |∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = blockCorner L j c),
        (-1 : ℝ) ^ (x ν).val * ∑ t ∈ range (L ^ j), f ⟨x + t • Pi.single μ 1, μ⟩| ≤
      ((L : ℝ) ^ j) ^ Fintype.card ι * ((L : ℝ) ^ j * k / 2 + 2 * a) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hgD : ∀ x : ι → ZMod n, |∑ t ∈ range (L ^ j), f ⟨x + Pi.single ν 1 + t • Pi.single μ 1, μ⟩ -
      ∑ t ∈ range (L ^ j), f ⟨x + t • Pi.single μ 1, μ⟩| ≤ (L : ℝ) ^ j * k + 2 * a := fun x ↦ by
    have h := abs_sum_range_add_sub_sum_range_le_of_curl
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) f ha hk x (L ^ j)
    rw [Nat.cast_pow] at h
    exact h
  have hgG : ∀ x : ι → ZMod n, |∑ t ∈ range (L ^ j), f ⟨x + t • Pi.single μ 1, μ⟩| ≤
      (L : ℝ) ^ j * a := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ ha _).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  have hcore := abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le hL hLn c ν
    (fun x ↦ ∑ t ∈ range (L ^ j), f ⟨x + t • Pi.single μ 1, μ⟩)
    ((abs_nonneg _).trans (hgD 0)) ((abs_nonneg _).trans (hgG 0)) hgD hgG
  refine le_of_mul_le_mul_right (hcore.trans (le_of_eq ?_)) (pow_pos hL0 j)
  ring

section Gauge

variable {A : Type*} [CStarAlgebra A]

omit [Fintype ι] [LinearOrder ι] in
/-- **The restricted gauge transformations take the values of the gauge transformation**: the
gauge transformation of level `i ≤ K` at every site of level `i` is `u` at some fine site. -/
theorem exists_levelGaugeN_eq {L N K : ℕ} (u : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ}
    (hi : i ≤ K) : ∀ z : ι → ZMod (towerSize L N i), ∃ x, levelGaugeN A L N K u i z = u x := by
  induction hi using Nat.decreasingInduction with
  | self => exact fun z ↦ ⟨z, by rw [levelGaugeN_self]⟩
  | of_succ i hi ih =>
    exact fun z ↦ (ih (torusBlockCenter L (towerSize L N i) z)).imp fun x hx ↦
      (levelGaugeN_succ u hi z).trans hx

omit [Fintype ι] in
/-- **The real curl of a field in one real coordinate**: for an `ℝ`-linear functional `φ` with
`|φ y| ≤ ‖y‖`, the real field `f(l) = φ(ℜ Z(l))` has `|f(x, μ) + f(x + e_μ, ν) - f(x + e_ν, μ) -
f(x, ν)| ≤ k` at every `x` whenever `‖curl Z(p)‖ ≤ k` on every plaquette (the combination is
`± φ(ℜ curl Z(p))` at the plaquette of the plane `{μ, ν}` at `x`). -/
theorem abs_realPart_curl_le_of_norm_curlC_le {X : Type*} [AddCommGroup X] (e : ι → X)
    (φ : A →ₗ[ℝ] ℝ) (hφ : ∀ y, |φ y| ≤ ‖y‖) (Z : LatticeLink X ι → A) {k : ℝ}
    (hk : ∀ p, ‖curlC e Z p‖ ≤ k) {μ ν : ι} (hμν : μ ≠ ν) (x : X) :
    |φ (realPart (Z ⟨x, μ⟩) : A) + φ (realPart (Z ⟨x + e μ, ν⟩) : A) -
        φ (realPart (Z ⟨x + e ν, μ⟩) : A) - φ (realPart (Z ⟨x, ν⟩) : A)| ≤ k := by
  have hψ : ∀ y : A, |φ (realPart y : A)| ≤ ‖y‖ := fun y ↦ (hφ _).trans (norm_coe_realPart_le y)
  have hlin : φ (realPart (Z ⟨x, μ⟩) : A) + φ (realPart (Z ⟨x + e μ, ν⟩) : A) -
      φ (realPart (Z ⟨x + e ν, μ⟩) : A) - φ (realPart (Z ⟨x, ν⟩) : A) =
      φ (realPart (Z ⟨x, μ⟩ + Z ⟨x + e μ, ν⟩ - Z ⟨x + e ν, μ⟩ - Z ⟨x, ν⟩) : A) := by
    simp only [map_add, map_sub, AddMemClass.coe_add, AddSubgroupClass.coe_sub]
  rcases lt_or_gt_of_ne hμν with h | h
  · have e2 : curlC e Z ⟨x, μ, ν, h⟩ =
        Z ⟨x, μ⟩ + Z ⟨x + e μ, ν⟩ - Z ⟨x + e ν, μ⟩ - Z ⟨x, ν⟩ := curlC_eq_sub e Z _
    rw [hlin, ← e2]
    exact (hψ _).trans (hk _)
  · have e2 : curlC e Z ⟨x, ν, μ, h⟩ =
        Z ⟨x, ν⟩ + Z ⟨x + e ν, μ⟩ - Z ⟨x + e μ, ν⟩ - Z ⟨x, μ⟩ := curlC_eq_sub e Z _
    have e3 : Z ⟨x, μ⟩ + Z ⟨x + e μ, ν⟩ - Z ⟨x + e ν, μ⟩ - Z ⟨x, ν⟩ =
        -curlC e Z ⟨x, ν, μ, h⟩ := by
      rw [e2]
      abel
    rw [hlin, e3, map_neg, NegMemClass.coe_neg, map_neg, abs_neg]
    exact (hψ _).trans (hk _)

/-- **The flat block-sum average of a field conjugated by an alternating gauge**: if
`φ(u(x)⁻¹ y u(x)) = (-1)^{x_ν} φ(y)` and the link `c` of level `i ≤ K` has direction `≠ ν`, then
`φ(Q^B_i(1)(Ad u⁻¹ Y)(c)) = L^{-d (K - i)} ∑_{x ∈ block} (-1)^{x_ν} ∑_{t < L^{K-i}} φ(Y(x + t e_μ))`
over the block of `c` (`map_towerBlockSumAverage_one`; the sign is constant along the lines). -/
theorem map_towerBlockSumAverage_one_frameConjInv_eq {L N K : ℕ} [NeZero L] [NeZero N]
    (φ : A →ₗ[ℝ] ℝ) {ν : ι} (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hu : ∀ x (y : A), φ (((u x)⁻¹ : unitary A) * y * star (((u x)⁻¹ : unitary A) : A)) =
      (-1) ^ (x ν).val * φ y)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hcν : c.dir ≠ ν) :
    φ (towerBlockSumAverage contourFamily 1 i (frameConjInv u Y) c : A) =
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x =
            blockCorner L (K - i) (towerCorner L N K i c.site)),
          (-1 : ℝ) ^ (x ν).val * ∑ t ∈ range (L ^ (K - i)),
            φ (Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) := by
  have hflat := map_towerBlockSumAverage_one φ hi (frameConjInv u Y) c
  have hline : ∀ x : ι → ZMod (towerSize L N K),
      ∑ t ∈ range (L ^ (K - i)), φ (frameConjInv u Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) =
        (-1) ^ (x ν).val * ∑ t ∈ range (L ^ (K - i)),
          φ (Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsite : (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K))) ν = x ν := by
      simp [Pi.single_eq_of_ne hcν.symm]
    have h1 := congrArg φ (coe_frameConjInv_apply u Y ⟨x + t • Pi.single c.dir 1, c.dir⟩)
    have h2 := hu (x + t • Pi.single c.dir 1) (Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A)
    rw [hsite] at h2
    exact h1.trans h2
  rw [hflat, blockLineSum, blockCorner_towerCorner hi]
  exact congrArg (HMul.hMul _) (Finset.sum_congr rfl fun x _ ↦ hline x)

/-- **The block-sum equation at a pure gauge, read at the flat field**: if
`Q^B_i(u · 1)(ℜ Z)(c) + i Q^B_i(u · 1)(ℑ Z)(c) = B` for the pure gauge `u · 1` of the flat field
and `φ(u(x)⁻¹ y u(x)) = ± φ(y)` at every `x`, then `|φ(ℜ B)| = |φ(Q^B_i(1)(Ad u⁻¹ ℜ Z)(c))|`: the
gauge covariance of the averages (`exists_coe_towerBlockSumAverage_gaugeTransform` at the flat
field, `towerLoopsNear_one`) and `exists_levelGaugeN_eq`. -/
theorem abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq {L N K : ℕ} [NeZero L]
    [NeZero N] (φ : A →ₗ[ℝ] ℝ) {ν : ι} (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hu : ∀ x (y : A), φ (((u x)⁻¹ : unitary A) * y * star (((u x)⁻¹ : unitary A) : A)) =
      (-1) ^ (x ν).val * φ y)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (B : A)
    (h45 : ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u 1) i (fun l ↦ realPart (Z l)) c :
          selfAdjoint A) : A) +
      Complex.I • ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u 1) i (fun l ↦ imaginaryPart (Z l)) c :
          selfAdjoint A) : A) = B) :
    |φ (realPart B : A)| =
      |φ (towerBlockSumAverage contourFamily 1 i (frameConjInv u (fun l ↦ realPart (Z l))) c :
        A)| := by
  have hre : towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u 1) i (fun l ↦ realPart (Z l)) c = realPart B := by
    have h := congrArg realPart h45
    rwa [map_add, selfAdjoint.realPart_coe, realPart_I_smul, selfAdjoint.imaginaryPart_coe,
      neg_zero, add_zero] at h
  obtain ⟨r, hr, Hcov⟩ := exists_coe_towerBlockSumAverage_gaugeTransform (ι := ι) (A := A)
    (L := L)
  have hcov := Hcov N K 1 (towerLoopsNear_one hr) u contourFamily hi (fun l ↦ realPart (Z l)) c
  obtain ⟨x₀, hx₀⟩ := exists_levelGaugeN_eq u hi c.site
  have hX : (towerBlockSumAverage contourFamily 1 i (frameConjInv u (fun l ↦ realPart (Z l))) c :
      A) = unitaryConj (u x₀)⁻¹ (realPart B : A) := by
    rw [← hre, hcov, hx₀, unitaryConj_inv_unitaryConj]
  have hφX : φ (towerBlockSumAverage contourFamily 1 i (frameConjInv u (fun l ↦ realPart (Z l))) c :
      A) = (-1) ^ (x₀ ν).val * φ (realPart B : A) := by
    rw [hX, unitaryConj_apply]
    exact hu x₀ _
  rw [hφX, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Said first: a statement on EVERY field `Z` (no operator `H` is involved); the averages are
the carrier's tower block-sum averages at the contour family (a READING of `Q_j(U)`).

**A right inverse of the averages at an alternating pure gauge has a large curl or large values**:
let `u` be a gauge transformation of the finest torus of a tower of depth `K` and `φ` an
`ℝ`-linear functional with `|φ y| ≤ ‖y‖` such that `φ(u(x)⁻¹ y u(x)) = (-1)^{x_ν} φ(y)` (`u`
alternates along the direction `ν`, e.g. `u(x) = 1` or `v` with `φ ∘ Ad v = -φ`). If a field `Z`
on the links has `‖Z‖ ≤ a`, `‖curl Z‖ ≤ k` and, at a link `c` of level `i ≤ K` with direction
`≠ ν`, `Q^B_i(W)(ℜ Z)(c) + i Q^B_i(W)(ℑ Z)(c) = B` for the pure gauge `W = u · 1` of the flat
field (`W(x, x + e) = u(x) u(x + e)⁻¹`), then `|φ(ℜ B)| ≤ L^{K-i} k / 2 + 2 a`. Proof:
`|φ(ℜ B)| = |φ(Q^B_i(1)(Ad u⁻¹ ℜ Z)(c))|`
(`abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq`), which is `m^{-d}` times the
alternating sum over the block of side `m = L^{K-i}` of the line sums of `φ(ℜ Z)` along the
direction of `c` (`map_towerBlockSumAverage_one_frameConjInv_eq`), at most
`m^d (m k / 2 + 2 a)` (`abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le`). -/
theorem abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq {L N K : ℕ} [NeZero L]
    [NeZero N] (φ : A →ₗ[ℝ] ℝ) (hφ : ∀ y, |φ y| ≤ ‖y‖) {ν : ι}
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hu : ∀ x (y : A), φ (((u x)⁻¹ : unitary A) * y * star (((u x)⁻¹ : unitary A) : A)) =
      (-1) ^ (x ν).val * φ y)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {a k : ℝ}
    (ha : ∀ l, ‖Z l‖ ≤ a) (hk : ∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ k)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hcν : c.dir ≠ ν)
    (B : A)
    (h45 : ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u 1) i (fun l ↦ realPart (Z l)) c :
          selfAdjoint A) : A) +
      Complex.I • ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u 1) i (fun l ↦ imaginaryPart (Z l)) c :
          selfAdjoint A) : A) = B) :
    |φ (realPart B : A)| ≤ (L : ℝ) ^ (K - i) * k / 2 + 2 * a := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLn : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  have ha' : ∀ l, |φ (realPart (Z l) : A)| ≤ a := fun l ↦
    (hφ _).trans ((norm_coe_realPart_le _).trans (ha l))
  have hbd := abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le (NeZero.pos L) hLn
    (towerCorner L N K i c.site) (fun l ↦ φ (realPart (Z l) : A)) ha'
    (abs_realPart_curl_le_of_norm_curlC_le
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) φ hφ Z hk hcν)
  rw [abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq φ u hu Z hi c B h45,
    map_towerBlockSumAverage_one_frameConjInv_eq φ u hu (fun l ↦ realPart (Z l)) hi c hcν,
    abs_mul, abs_inv,
    abs_of_pos (pow_pos hL0 _), inv_mul_le_iff₀ (pow_pos hL0 _), mul_comm (Fintype.card ι),
    pow_mul]
  exact hbd

end Gauge

section Lift

variable {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows

/-- **A gauge that alternates in stripes**: for a unitary `v` with `φ(v⁻¹ y v) = -φ(y)` and any
`s : X → ℕ`, the gauge `u(x) = 1` for even `s(x)` and `u(x) = v` for odd `s(x)` has
`φ(u(x)⁻¹ y u(x)) = (-1)^{s(x)} φ(y)`. -/
theorem map_ite_inv_mul_mul_star_eq_neg_one_pow {X : Type*} (φ : A →ₗ[ℝ] ℝ) (v : unitary A)
    (hv : ∀ y : A, φ (((v⁻¹ : unitary A) : A) * y * star ((v⁻¹ : unitary A) : A)) = -φ y)
    (s : X → ℕ) (x : X) (y : A) :
    φ (((if s x % 2 = 0 then 1 else v : unitary A)⁻¹ : unitary A) * y *
        star (((if s x % 2 = 0 then 1 else v : unitary A)⁻¹ : unitary A) : A)) =
      (-1) ^ s x * φ y := by
  by_cases h : s x % 2 = 0
  · rw [ite_eq_left h, inv_one, OneMemClass.coe_one, one_mul, star_one, mul_one,
      Even.neg_one_pow (Nat.even_iff.2 h), one_mul]
  · rw [ite_eq_right h, hv y, Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_mul]

/-- Said first: an operator form at the whole torus (`Ω_j = T` for every `j`, so the rows of level
`0` are all retained and every site has the scale `L^K`); the averages a READING of `Q_j(U)`.

**A lift that inverts the averages at an alternating pure gauge has a flat curl norm of order
`L^K`**: let `u` alternate along `ν` (`φ(u(x)⁻¹ y u(x)) = (-1)^{x_ν} φ(y)`, `|φ y| ≤ ‖y‖`) and let
`H = retainedLift S b R H₀` on the layered curl-aware scaling `S` of the whole torus satisfy the
first clause of (45) at the pure gauge `W = u · 1` of the flat field,
`Q^B_j(W)(ℜ (H w))(c) + i Q^B_j(W)(ℑ (H w))(c) = w(j, c)` for every datum `w` and retained row
`(j, c)`. If `‖H‖ ≤ η`, then `|φ(ℜ B)| L^K ≤ (5/2) η ‖B‖` for every `B`. Proof: the datum `w`
equal to `B` on the row `⟨0, e_μ⟩` (`μ ≠ ν`) of level `0` and `0` elsewhere has `‖w‖ ≤ ‖B‖`;
`‖H w‖ ≤ η ‖B‖` gives `‖H w(l)‖ ≤ η ‖B‖ L^{-K}` and `‖curl H w‖ ≤ η ‖B‖ L^{-2K}`
(`CurlNorm.norm_le_iff`, `layer_const_univ`), and
`abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq` at `i = 0` bounds `|φ(ℜ B)|` by
`L^K η ‖B‖ L^{-2K} / 2 + 2 η ‖B‖ L^{-K}`. -/
theorem abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N]
    (φ : A →ₗ[ℝ] ℝ) (hφ : ∀ y, |φ y| ≤ ‖y‖) {ν : ι}
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hu : ∀ x (y : A), φ (((u x)⁻¹ : unitary A) * y * star (((u x)⁻¹ : unitary A) : A)) =
      (-1) ^ (x ν).val * φ y)
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), retainedBonds L N K
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j) × κ) ℂ)
    (h45 : ∀ (w : (j : Fin (K + 1)) → retainedBonds L N K (fun _ ↦ univ) j → A)
        (j : Fin (K + 1)) (c : retainedBonds L N K (fun _ ↦ univ) j),
      ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u 1) j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift (layerCurlScaling A L K N fun _ ↦ univ) b
              (retainedBonds L N K fun _ ↦ univ) H₀ w) l)) c.1 : selfAdjoint A) : A) +
        Complex.I • ((towerBlockSumAverage contourFamily (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u 1) j (fun l ↦ imaginaryPart (ScaledSup.toFun
            (retainedLift (layerCurlScaling A L K N fun _ ↦ univ) b
              (retainedBonds L N K fun _ ↦ univ) H₀ w) l)) c.1 : selfAdjoint A) : A) = w j c)
    {μ : ι} (hμν : μ ≠ ν) (B : A) {η : ℝ}
    (hη : ‖retainedLift (layerCurlScaling A L K N fun _ ↦ univ) b
      (retainedBonds L N K fun _ ↦ univ) H₀‖ ≤ η) :
    |φ (realPart B : A)| * (L : ℝ) ^ K ≤ 5 / 2 * (η * ‖B‖) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hc : (⟨0, μ⟩ : LatticeLink (ι → ZMod (towerSize L N ((0 : Fin (K + 1)) : ℕ))) ι) ∈
      retainedBonds L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) 0 := by
    have h : retainedBonds L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) 0 =
        univ := by
      rw [retainedBonds_univ]
      exact ite_eq_left (by simp : ((0 : Fin (K + 1)) : ℕ) = 0)
    rw [h]
    exact Finset.mem_univ _
  have hwn : ‖(fun j b' ↦ (Pi.single ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ B :
      (Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) → A) ⟨j, b'⟩ :
        (j : Fin (K + 1)) → retainedBonds L N K (fun _ ↦ univ) j → A)‖ ≤ ‖B‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun j ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b' ↦ ?_
    change ‖(Pi.single ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ B :
      (Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) → A) ⟨j, b'⟩‖ ≤ ‖B‖
    by_cases h : (⟨j, b'⟩ : Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) =
      ⟨0, ⟨⟨0, μ⟩, hc⟩⟩
    · exact le_of_eq (by rw [h, Pi.single_eq_same])
    · exact (le_of_eq (by rw [Pi.single_eq_of_ne h, norm_zero])).trans (norm_nonneg B)
  obtain ⟨Z, hZ⟩ : ∃ Z : ScaledSup (layerCurlScaling A L K N fun _ ↦ univ),
      Z = retainedLift (layerCurlScaling A L K N fun _ ↦ univ) b
        (retainedBonds L N K fun _ ↦ univ) H₀ (fun j b' ↦ (Pi.single ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ B :
          (Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) → A) ⟨j, b'⟩) := ⟨_, rfl⟩
  have hHZ : ‖Z‖ ≤ η * ‖B‖ := by
    rw [hZ]
    exact ((retainedLift _ b _ H₀).le_opNorm _).trans
      (mul_le_mul hη hwn (norm_nonneg _) ((norm_nonneg _).trans hη))
  have hcn := (CurlNorm.norm_le_iff (norm_nonneg Z)).1 le_rfl
  have hsc : ∀ x : ι → ZMod (towerSize L N K),
      layerScale L K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ K :=
    fun x ↦ by rw [layerScale, layer_const_univ]
  have ha : ∀ l, ‖ScaledSup.toFun Z l‖ ≤ ‖Z‖ * ((L : ℝ) ^ K)⁻¹ := fun l ↦
    (hcn.1 l).trans_eq (by rw [hsc])
  have hk : ∀ p, ‖curlC (Pi.single · 1) (ScaledSup.toFun Z) p‖ ≤ ‖Z‖ * (((L : ℝ) ^ K)⁻¹) ^ 2 :=
    fun p ↦ (hcn.2 p).trans_eq (by rw [hsc])
  have hw0 : (Pi.single ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ B :
      (Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) → A) ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ = B :=
    Pi.single_eq_same _ _
  have h45' := (h45 (fun j b' ↦ (Pi.single ⟨0, ⟨⟨0, μ⟩, hc⟩⟩ B :
    (Σ j : Fin (K + 1), retainedBonds L N K (fun _ ↦ univ) j) → A) ⟨j, b'⟩) 0
      ⟨⟨0, μ⟩, hc⟩).trans hw0
  rw [← hZ] at h45'
  have hF := abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq φ hφ u hu
    (ScaledSup.toFun Z) ha hk (Fin.is_le (0 : Fin (K + 1))) ⟨0, μ⟩ hμν B h45'
  have e0 : K - ((0 : Fin (K + 1)) : ℕ) = K := by simp
  rw [e0] at hF
  have hm : (0 : ℝ) < (L : ℝ) ^ K := pow_pos hL0 K
  have hinv : (L : ℝ) ^ K * ((L : ℝ) ^ K)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have e : (L : ℝ) ^ K * (‖Z‖ * (((L : ℝ) ^ K)⁻¹) ^ 2) / 2 + 2 * (‖Z‖ * ((L : ℝ) ^ K)⁻¹) =
      5 / 2 * ‖Z‖ * ((L : ℝ) ^ K)⁻¹ := by
    linear_combination (‖Z‖ * ((L : ℝ) ^ K)⁻¹ / 2) * hinv
  calc |φ (realPart B : A)| * (L : ℝ) ^ K ≤ 5 / 2 * ‖Z‖ * ((L : ℝ) ^ K)⁻¹ * (L : ℝ) ^ K :=
        mul_le_mul_of_nonneg_right (hF.trans_eq e) hm.le
    _ = 5 / 2 * ‖Z‖ := by linear_combination (5 / 2 * ‖Z‖) * hinv
    _ ≤ 5 / 2 * (η * ‖B‖) := mul_le_mul_of_nonneg_left hHZ (by norm_num)

end Lift

section Regime

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

open _root_.Matrix in
open scoped Matrix.Norms.L2Operator in
/-- Said first: the averages a READING of `Q_j(U)` (the carrier's tower block-sum averages at the
contour family); the objects of (3.126) of CMP 99 at the whole torus (`Ω_j = T` for every `j`)
and at the pure gauge of the flat field that alternates in stripes (`u(x) = 1` for even `x_ν`,
`u(x) = v` for odd `x_ν`); the norm of `H` is its operator norm into the layered curl-aware
scaling `layerCurlScaling` (links `ℓ |Z(l)|`, flat curls `ℓ² |curl Z(p)|`, `ℓ = L^K` on the whole
torus).

**The flat-curl reading of the derivative half of (46) fails uniformly in the depth** (T. Bałaban,
CMP 102 (1985), 277, (46), p. 285, `|∇ H B| ≤ B₀ (L^j η)⁻² |B|` read with the flat curl): for
`L ≥ 3`, `a > 0`, two directions `μ ≠ ν`, a unitary `v` and an `ℝ`-linear `φ` with
`|φ y| ≤ ‖y‖`, `φ(v⁻¹ y v) = -φ(y)` and `φ(ℜ B) ≠ 0`, there are `ϱ₀` and `N₀` such that for every
`N ≥ N₀`, `M` and `ϱ ≥ ϱ₀`, no `η` bounds the lift `H = retainedLift S b R H₀` of the constrained
minimiser `H_π` on `layerCurlScaling` at every depth `K`. Proof: the first clause of (45) holds
at these objects (`exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette`; the
plaquettes of a pure gauge of the flat field are `1`, `plaquetteHolonomy_gaugeTransform_one`), so
`|φ(ℜ B)| L^K ≤ (5/2) η ‖B‖` at every depth
(`abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le`), which fails once
`L^K > (5/2) η ‖B‖ / |φ(ℜ B)|`. The value half of (46) is not affected (it holds on every layered
value scaling, `exists_norm_retainedLift_pullbackGauge_le_of_plaquette`); the derivative half is
to be read with the covariant differences at the background. -/
theorem not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (φ : A →ₗ[ℝ] ℝ) (hφ : ∀ y, |φ y| ≤ ‖y‖) (v : unitary A)
    (hv : ∀ y : A, φ (((v⁻¹ : unitary A) : A) * y * star ((v⁻¹ : unitary A) : A)) = -φ y)
    {μ ν : ι} (hμν : μ ≠ ν) (B : A) (hB : φ (realPart B : A) ≠ 0) :
    ∃ ϱ₀ : ℝ, ∃ N₀ : ℕ, ∀ (N Mc : ℕ) [NeZero N], N₀ ≤ N → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ¬ ∃ η : ℝ, ∀ (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      Ω = (fun _ ↦ univ) → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ if (x ν).val % 2 = 0 then 1 else v) 1 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ‖retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀‖ ≤ η := by
  have : Nonempty ι := ⟨μ⟩
  obtain ⟨ϱ₀, ε₁, N₀, hε₁, H⟩ :=
    exists_towerBlockSumAverage_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, N₀, fun N Mc _ hN ϱ hϱ hex ↦ hex.elim fun η hη ↦ ?_⟩
  have key : ∀ K : ℕ, |φ (realPart B : A)| * (L : ℝ) ^ K ≤ 5 / 2 * (η * ‖B‖) := fun K ↦ by
    have hΩ := LargeField.isDomainSequence_univ (ι := ι) (L := L) (N := N) K Mc ϱ
    have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1))
            (fun x : ι → ZMod (towerSize L N K) ↦ if (x ν).val % 2 = 0 then 1 else v) 1) p :
              unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
      fun p ↦ by
        rw [plaquetteHolonomy_gaugeTransform_one, OneMemClass.coe_one, sub_self, norm_zero]
        exact div_nonneg hε₁.le (sq_nonneg _)
    exact abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le b φ hφ _
      (map_ite_inv_mul_mul_star_eq_neg_one_pow φ v hv
        (fun x : ι → ZMod (towerSize L N K) ↦ (x ν).val)) _
      (H N K Mc hN ϱ _ hΩ hϱ _ hW _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _) hμν B
      (hη K _ rfl hΩ _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl)
  have hpos : 0 < |φ (realPart B : A)| := abs_pos.2 hB
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (5 / 2 * (η * ‖B‖) / |φ (realPart B : A)|)
    (Nat.one_lt_cast.2 (by omega : 1 < L))
  rw [div_lt_iff₀ hpos] at hK
  linarith [key K]

end Regime

section Witness

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

open _root_.Matrix in
/-- Said first: the instance at the `2 × 2` matrices of
`not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le`; the trace data `b`, `τ`
are binders, as in the witnesses of the chart of the lift.

**The flat-curl reading of CMP 102 (46) fails at the `2 × 2` matrices**: on `A = M₂(ℂ)` with the
operator norm, `v = diag(1, -1)`, `φ(y) = ℜ y₀₁` (`|ℜ y₀₁| ≤ ‖y‖`, `φ(v⁻¹ y v) = -φ(y)`) and
`B = σ_x` (self-adjoint, `φ(ℜ σ_x) = 1`), at the gauge `u(x) = 1` for even `x_ν` and `v` for odd
`x_ν` of the flat field: no `η` bounds the lift of `H_π` on the layered curl-aware scaling at every
depth. The derivative half of T. Bałaban, CMP 102 (1985), 277, (46), p. 285, is therefore read
covariantly (with the covariant differences at the background), not with the flat curl; the
value half is not affected. -/
theorem exists_diagonal_not_exists_forall_norm_retainedLift_layerCurlScaling_le [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) {μ ν : ι} (hμν : μ ≠ ν) :
    ∃ v : unitary 𝕄, (v : 𝕄) = diagonal ![1, -1] ∧
    ∃ ϱ₀ : ℝ, ∃ N₀ : ℕ, ∀ (N Mc : ℕ) [NeZero N], N₀ ≤ N → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ¬ ∃ η : ℝ, ∀ (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      Ω = (fun _ ↦ univ) → ∀ hΩ : IsDomainSequence L N K Mc ϱ Ω,
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary 𝕄,
      W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ if (x ν).val % 2 = 0 then 1 else v) 1 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ‖retainedLift (layerCurlScaling 𝕄 L K N Ω) b (retainedBonds L N K Ω) H₀‖ ≤ η := by
  have hd : star (diagonal ![(1 : ℂ), -1] : 𝕄) = diagonal ![(1 : ℂ), -1] := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  have hmem : (diagonal ![(1 : ℂ), -1] : 𝕄) ∈ unitary 𝕄 := by
    refine mem_unitaryGroup_iff.2 ?_
    rw [hd, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  obtain ⟨v, hv0⟩ : ∃ v : unitary 𝕄, (v : 𝕄) = diagonal ![1, -1] := ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨v, hv0, ?_⟩
  obtain ⟨φ, hφd⟩ : ∃ φ : 𝕄 →ₗ[ℝ] ℝ, ∀ y : 𝕄, φ y = (y 0 1).re :=
    ⟨Complex.reLm.comp ((entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2)).restrictScalars ℝ),
      fun _ ↦ rfl⟩
  have hφ : ∀ y : 𝕄, |φ y| ≤ ‖y‖ := fun y ↦ by
    rw [hφd]
    exact (Complex.abs_re_le_norm _).trans (norm_apply_le_l2_opNorm y 0 1)
  have hv : ∀ y : 𝕄, φ (((v⁻¹ : unitary 𝕄) : 𝕄) * y * star ((v⁻¹ : unitary 𝕄) : 𝕄)) = -φ y :=
    fun y ↦ by
      rw [← Unitary.star_eq_inv, Unitary.coe_star, _root_.star_star, hv0, hd, hφd, hφd,
        mul_diagonal, diagonal_mul]
      simp
  have hBsa : IsSelfAdjoint (!![(0 : ℂ), 1; 1, 0] : 𝕄) := by
    change star _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hB : φ (realPart (!![(0 : ℂ), 1; 1, 0] : 𝕄) : 𝕄) ≠ 0 := by
    rw [hBsa.coe_realPart, hφd]
    simp
  exact not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le b τ htr hb hL ha φ
    hφ v hv hμν _ hB

end Witness

/-- info:
'LatticeGauge.Multiscale.abs_sum_range_neg_one_pow_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sum_range_neg_one_pow_mul_le

/-- info:
'LatticeGauge.Multiscale.abs_sum_range_add_sub_sum_range_le_of_curl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sum_range_add_sub_sum_range_le_of_curl

/-- info:
'LatticeGauge.Multiscale.abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sum_filter_blockCorner_neg_one_pow_mul_mul_le

/-- info:
'LatticeGauge.Multiscale.abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sum_filter_blockCorner_neg_one_pow_mul_lineSum_le

/-- info:
'LatticeGauge.Multiscale.exists_levelGaugeN_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_levelGaugeN_eq

/-- info:
'LatticeGauge.Multiscale.abs_realPart_curl_le_of_norm_curlC_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_realPart_curl_le_of_norm_curlC_le

/-- info:
'LatticeGauge.Multiscale.map_towerBlockSumAverage_one_frameConjInv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_towerBlockSumAverage_one_frameConjInv_eq

/-- info:
'LatticeGauge.Multiscale.abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_map_realPart_eq_of_towerBlockSumAverage_gaugeTransform_eq

/-- info:
'LatticeGauge.Multiscale.abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_realPart_le_of_towerBlockSumAverage_gaugeTransform_eq

/-- info:
'LatticeGauge.Multiscale.map_ite_inv_mul_mul_star_eq_neg_one_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_ite_inv_mul_mul_star_eq_neg_one_pow

/-- info:
'LatticeGauge.Multiscale.abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_realPart_mul_pow_le_of_norm_retainedLift_layerCurlScaling_le

/-- info:
'LatticeGauge.Multiscale.not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le

/-- info:
'LatticeGauge.Multiscale.exists_diagonal_not_exists_forall_norm_retainedLift_layerCurlScaling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_diagonal_not_exists_forall_norm_retainedLift_layerCurlScaling_le

end LatticeGauge.Multiscale
