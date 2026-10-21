/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Holomorphic functions on a weighted `ℓ¹` ball: Schwarz, Cauchy, logarithms

For weights `aᵢ > 0` the weighted `ℓ¹` ball `{z | ∑ᵢ aᵢ ‖zᵢ‖ < ϱ}` of `Fin n → ℂ` contains the
polydisc of radii `ϱ / (n aᵢ)`. For `F` holomorphic on it:

* `dist_le_div_mul_sum_of_mapsTo`: **the Schwarz lemma** on the ball (any finite `ι`): if `F` maps
  it into `closedBall (F 0) Q`, then `‖F z - F 0‖ ≤ (Q / ϱ) ∑ᵢ aᵢ ‖zᵢ‖` (the one-variable Schwarz
  lemma on the complex line through `z`);
* `norm_iteratedFDeriv_le_of_weightedBall`: **Cauchy's estimate**, if `‖F‖ ≤ K` on the ball then
  `‖∂_{z₁} ⋯ ∂_{zₙ} F (0)‖ ≤ K (n / ϱ)ⁿ ∏ᵢ aᵢ` (`norm_iteratedFDeriv_apply_pi_single_le` on the
  polydisc of radii `ϱ / (n aᵢ)`);
* `iteratedFDeriv_apply_pi_single_eq_zero`: the mixed derivative vanishes when `F` does not depend
  on one of the coordinates differentiated;
* `norm_iteratedFDeriv_sum_le_of_weightedBall`: for a finite sum `∑_{X ∈ 𝒴} e_X` of such
  functions, bounded by `B_X`, `‖∂_{z₁} ⋯ ∂_{zₙ} (∑ e_X) (0)‖ ≤ (n / ϱ)ⁿ ∏ aᵢ ∑_{X : T X} B_X`,
  where `T X` holds whenever `e_X` depends on every coordinate;
* `norm_sub_one_le_of_weightedBall`, `analyticOnNhd_log_of_weightedBall`,
  `norm_iteratedFDeriv_log_le`: if `F 0 = 1` and `‖F‖ ≤ Q` on `{∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}`, then
  `‖F z - 1‖ ≤ (Q + 1) 𝔯 ∑ᵢ aᵢ ‖zᵢ‖` there, `log F` is analytic on
  `{∑ᵢ aᵢ ‖zᵢ‖ < 1/(𝔯 (Q + 1))}`, and
  `‖∂_{z₁} ⋯ ∂_{zₙ} log F (0)‖ ≤ log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`;
  with `Complex.norm_log_one_add_le_neg_log`, `‖log (1 + z)‖ ≤ -log (1 - ‖z‖)`;
* `iteratedFDeriv_log_eq_add_of_counterterm`, `norm_iteratedFDeriv_log_sub_le_of_counterterm`,
  `norm_iteratedFDeriv_log_sub_log_le_of_counterterm`: a holomorphic counterterm `𝓔` with
  `𝓔 0 = 0` splits off `log Z` near `0` (`log Z = log Z(0) + 𝓔 + log (e^{-𝓔} Z / Z(0))`), so a
  bound `‖e^{-𝓔} Z / Z(0)‖ ≤ Q` bounds the mixed derivatives of `log Z - 𝓔`, and the counterterm
  cancels between two generating functions that share it.

With `aₗ = ‖hₗ‖♯` and radius `ϱ` (the domain `𝔻_ϱ(h)`), the sum bound is the analytic part of
[Y] Lemma 3.5 (mixed derivatives of a sum of local vacuum energies `e_j(X; ∑ ζₗ hₗ)`, each
depending only on the `hₗ` touching `X⁺`); with `aᵢ = ‖fᵢ‖♯ / ϱ` and radius `1/𝔯`, the logarithm
bounds are [Y] Lemma 3.6 (Schwarz and Cauchy for `Log 𝔥`). Both bound joint cumulants. The
geometric part of Lemma 3.5, the sum over `X` of `C_e e^{-(1 - δ) κ d_j(X)}` through [Y]
Lemma 3.4, is `EuclideanSpace.norm_iteratedFDeriv_sum_sum_le_tsum_cubeCount(_torus)`
(`GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.UnitCube.MixedDerivative`).
-/

@[expose] public section

open Finset Metric Set Function

namespace Complex

/-- `‖log (1 + z)‖ ≤ -log (1 - ‖z‖)` on the unit disc: the Taylor series of `log (1 + z)` is
dominated termwise by that of `-log (1 - ‖z‖)`. -/
theorem norm_log_one_add_le_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    ‖log (1 + z)‖ ≤ -Real.log (1 - ‖z‖) := by
  have hf := hasSum_taylorSeries_log hz
  have hf' : HasSum (fun n : ℕ => (-1) ^ (n + 1 + 1) * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      (log (1 + z)) := by
    have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (-1) ^ (n + 1) * z ^ n / (n : ℂ))).2 hf
    simpa using this
  have hg := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖z‖) (by rwa [abs_norm])
  refine hf'.norm_le_of_bounded hg fun n => le_of_eq ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  push_cast
  rfl

end Complex

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Schwarz lemma on a weighted `ℓ¹` ball**: if `h` is holomorphic on
`{z | ∑ᵢ aᵢ ‖zᵢ‖ < R}` (`aᵢ > 0`) and maps it into `closedBall (h 0) Q`, then
`dist (h z) (h 0) ≤ (Q / R) ∑ᵢ aᵢ ‖zᵢ‖` there. -/
theorem dist_le_div_mul_sum_of_mapsTo {a : ι → ℝ} (ha : ∀ i, 0 < a i) {R Q : ℝ}
    {h : (ι → ℂ) → E} (hd : DifferentiableOn ℂ h {z | ∑ i, a i * ‖z i‖ < R})
    (hmaps : MapsTo h {z | ∑ i, a i * ‖z i‖ < R} (closedBall (h 0) Q)) {z : ι → ℂ}
    (hz : ∑ i, a i * ‖z i‖ < R) : dist (h z) (h 0) ≤ Q / R * ∑ i, a i * ‖z i‖ := by
  set p := ∑ i, a i * ‖z i‖ with hp_def
  have hp0 : 0 ≤ p := sum_nonneg fun i _ => mul_nonneg (ha i).le (norm_nonneg _)
  rcases hp0.eq_or_lt with hp | hp
  · have hz0 : z = 0 := by
      funext i
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (ha i).le (norm_nonneg _)).1
        hp.symm i (mem_univ i)
      simpa [(ha i).ne'] using h1
    simp [hz0, ← hp]
  · have hline : ∀ t : ℂ, ‖t‖ < R / p → ∑ i, a i * ‖(t • z) i‖ < R := by
      intro t ht
      have : ∑ i, a i * ‖(t • z) i‖ = ‖t‖ * p := by
        rw [hp_def, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, norm_smul]
        ring
      rw [this]
      rwa [lt_div_iff₀ hp] at ht
    set g : ℂ → E := fun t => h (t • z) with hg
    have hgd : DifferentiableOn ℂ g (ball 0 (R / p)) :=
      hd.comp (fun t _ => ((differentiableAt_id.smul_const z)).differentiableWithinAt)
        fun t ht => hline t (mem_ball_zero_iff.1 ht)
    have hgm : MapsTo g (ball 0 (R / p)) (closedBall (g 0) Q) := fun t ht => by
      simpa [hg] using hmaps (hline t (mem_ball_zero_iff.1 ht))
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (R / p) := by
      rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hp, one_mul]
      exact hz
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm h1
    simp only [hg, one_smul, zero_smul, dist_zero_right, norm_one, mul_one] at this
    rwa [div_div_eq_mul_div, mul_div_right_comm] at this

/-- The polydisc of radii `ϱ / (n aᵢ)` lies in the weighted ball `{∑ᵢ aᵢ ‖zᵢ‖ < ϱ}`. -/
theorem univ_pi_ball_subset_weightedBall {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {ϱ : ℝ}
    (hϱ : 0 < ϱ) :
    (univ.pi fun i => ball (0 : ℂ) (ϱ / (n * a i))) ⊆ {z | ∑ i, a i * ‖z i‖ < ϱ} := by
  intro z hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hϱ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have i₀ : Fin n := ⟨0, hn⟩
  calc ∑ i, a i * ‖z i‖ < ∑ i : Fin n, a i * (ϱ / (n * a i)) :=
        sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
          (mem_ball_zero_iff.1 (hz i (mem_univ i))).le (ha i).le)
          ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (hz i₀ (mem_univ _)))
            (ha i₀)⟩
    _ = ϱ := by
        rw [sum_congr rfl fun i _ => show a i * (ϱ / (n * a i)) = ϱ / n by
          field_simp [(ha i).ne']]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Cauchy's estimate on a weighted `ℓ¹` ball**: if `F` is analytic on
`{z | ∑ᵢ aᵢ ‖zᵢ‖ < ϱ}` (`aᵢ > 0`) and bounded by `K` there, then
`‖∂_{z₁} ⋯ ∂_{zₙ} F (0)‖ ≤ K (n / ϱ)ⁿ ∏ᵢ aᵢ`. -/
theorem norm_iteratedFDeriv_le_of_weightedBall [CompleteSpace E] {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {ϱ K : ℝ} (hϱ : 0 < ϱ) {F : (Fin n → ℂ) → E}
    (hF : AnalyticOnNhd ℂ F {z | ∑ i, a i * ‖z i‖ < ϱ})
    (hK : ∀ z, ∑ i, a i * ‖z i‖ < ϱ → ‖F z‖ ≤ K) :
    ‖iteratedFDeriv ℂ n F 0 (fun l => Pi.single l 1)‖ ≤ K * (n / ϱ) ^ n * ∏ i, a i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
    exact hK 0 (by simpa using hϱ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ : ∀ i, 0 < ϱ / (n * a i) := fun i => by have := ha i; positivity
  have hsub := univ_pi_ball_subset_weightedBall ha hϱ
  refine (norm_iteratedFDeriv_apply_pi_single_le hρ (hF.mono hsub) (fun z hz => hK z (hsub hz))
    (v := fun l : Fin n => l) Function.injective_id).trans_eq ?_
  rw [div_eq_mul_inv, ← prod_inv_distrib]
  simp only [inv_div, prod_div_distrib, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, div_pow]
  field_simp

/-- **A mixed derivative vanishes in a coordinate the function does not see**: if `F` is analytic
on an open `U ∋ 0` stable under `z ↦ update z j 0`, and `F (update z j 0) = F z` on `U`, then
`∂_{v 1} ⋯ ∂_{v n} F (0) = 0` whenever some `v l₀ = j`. -/
theorem iteratedFDeriv_apply_pi_single_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace E] {F : (ι → ℂ) → E} {U : Set (ι → ℂ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : AnalyticOnNhd ℂ F U) {j : ι} (hUj : ∀ z ∈ U, update z j 0 ∈ U)
    (hFj : ∀ z ∈ U, F (update z j 0) = F z) {n : ℕ} (v : Fin n → ι) {l₀ : Fin n}
    (hl₀ : v l₀ = j) : iteratedFDeriv ℂ n F 0 (fun l => Pi.single (v l) 1) = 0 := by
  -- the projection killing the coordinate `j`
  set π : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun i => if i = j then 0 else LinearMap.proj i)
    with hπ
  have hπ_apply : ∀ z, π z = update z j 0 := fun z => by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [hπ]
    · simp [hπ, hi]
  have hU' : IsOpen (π ⁻¹' U) := hU.preimage π.continuous
  have h0' : (0 : ι → ℂ) ∈ π ⁻¹' U := by simpa [Set.mem_preimage] using h0
  -- `F = F ∘ π` near `0`
  have hev : F =ᶠ[nhds 0] F ∘ π := by
    filter_upwards [hU.mem_nhds h0] with z hz
    simp only [Function.comp_apply, hπ_apply]
    exact (hFj z hz).symm
  have hcomp := π.iteratedFDerivWithin_comp_right (n := n) (i := n)
    (hF.contDiffOn_of_completeSpace) hU.uniqueDiffOn hU'.uniqueDiffOn h0' le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hU' h0', iteratedFDerivWithin_of_isOpen n hU h0'] at hcomp
  rw [(hev.iteratedFDeriv ℂ n).eq_of_nhds, hcomp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ l₀ ?_
  rw [hπ_apply, hl₀]
  ext i
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

/-- **Mixed derivatives of a sum of local terms on a weighted `ℓ¹` ball** (the analytic part of
[Y] Lemma 3.5): let `e_X`, `X ∈ 𝒴`, be analytic on `{∑ᵢ aᵢ ‖zᵢ‖ < ϱ}` and bounded there by `B_X`,
and let `T X` hold for every `X` such that `e_X` depends on all the coordinates. Then
`‖∂_{z₁} ⋯ ∂_{zₙ} (∑_{X ∈ 𝒴} e_X) (0)‖ ≤ (n / ϱ)ⁿ ∏ᵢ aᵢ ∑_{X ∈ 𝒴, T X} B_X`. -/
theorem norm_iteratedFDeriv_sum_le_of_weightedBall [CompleteSpace E] {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {ϱ : ℝ} (hϱ : 0 < ϱ) {β : Type*} {𝒴 : Finset β}
    {e : β → (Fin n → ℂ) → E} (he : ∀ X ∈ 𝒴, AnalyticOnNhd ℂ (e X) {z | ∑ i, a i * ‖z i‖ < ϱ})
    {B : β → ℝ} (hB : ∀ X ∈ 𝒴, ∀ z, ∑ i, a i * ‖z i‖ < ϱ → ‖e X z‖ ≤ B X) (T : β → Prop)
    [DecidablePred T] (hT : ∀ X ∈ 𝒴, ¬ T X →
      ∃ j, ∀ z, ∑ i, a i * ‖z i‖ < ϱ → e X (update z j 0) = e X z) :
    ‖iteratedFDeriv ℂ n (fun z => ∑ X ∈ 𝒴, e X z) 0 (fun l => Pi.single l 1)‖ ≤
      (n / ϱ) ^ n * (∏ i, a i) * ∑ X ∈ 𝒴 with T X, B X := by
  set D := {z : Fin n → ℂ | ∑ i, a i * ‖z i‖ < ϱ} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_norm.comp (continuous_apply i))) continuous_const
  have h0 : (0 : Fin n → ℂ) ∈ D := by simpa [hD] using hϱ
  have hDj : ∀ j, ∀ z ∈ D, update z j 0 ∈ D := fun j z hz => by
    change ∑ i, a i * ‖update z j 0 i‖ < ϱ
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) (show ∑ i, a i * ‖z i‖ < ϱ from hz)
    rcases eq_or_ne i j with rfl | hij
    · simp only [update_self, norm_zero, mul_zero]
      exact mul_nonneg (ha i).le (norm_nonneg _)
    · rw [update_of_ne hij]
  have hsum := iteratedFDerivWithin_fun_sum_apply (𝕜 := ℂ) (i := n) (u := 𝒴) (f := e)
    hDo.uniqueDiffOn h0 fun X hX => ((he X hX).contDiffOn_of_completeSpace) 0 h0
  rw [iteratedFDerivWithin_of_isOpen n hDo h0] at hsum
  set d : β → E := fun X => iteratedFDerivWithin ℂ n (e X) D 0 (fun l => Pi.single l 1)
    with hd
  have hzero : ∑ X ∈ 𝒴 with ¬ T X, ‖d X‖ = 0 := by
    refine sum_eq_zero fun X hX => ?_
    obtain ⟨hX𝒴, hTX⟩ := mem_filter.1 hX
    obtain ⟨j, hj⟩ := hT X hX𝒴 hTX
    change ‖iteratedFDerivWithin ℂ n (e X) D 0 (fun l => Pi.single l 1)‖ = 0
    rw [iteratedFDerivWithin_of_isOpen n hDo h0,
      iteratedFDeriv_apply_pi_single_eq_zero hDo h0 (he X hX𝒴) (hDj j) hj (fun l => l) rfl,
      norm_zero]
  rw [hsum, _root_.sum_apply]
  calc ‖∑ X ∈ 𝒴, d X‖ ≤ ∑ X ∈ 𝒴, ‖d X‖ := norm_sum_le _ _
    _ = ∑ X ∈ 𝒴 with T X, ‖d X‖ := by
        rw [← sum_filter_add_sum_filter_not 𝒴 T, hzero, add_zero]
    _ ≤ ∑ X ∈ 𝒴 with T X, (n / ϱ) ^ n * (∏ i, a i) * B X := sum_le_sum fun X hX => by
        change ‖iteratedFDerivWithin ℂ n (e X) D 0 (fun l => Pi.single l 1)‖ ≤ _
        rw [iteratedFDerivWithin_of_isOpen n hDo h0]
        have := norm_iteratedFDeriv_le_of_weightedBall ha hϱ (he X (mem_filter.1 hX).1)
          (hB X (mem_filter.1 hX).1)
        calc _ ≤ _ := this
          _ = (n / ϱ) ^ n * (∏ i, a i) * B X := by ring
    _ = _ := by rw [mul_sum]

/-! ### Logarithms ([Y] Lemma 3.6) -/

section Log

variable {a : ι → ℝ} {𝔯 Q : ℝ} {h : (ι → ℂ) → ℂ}

/-- **Schwarz for `h` near `1`** ([Y] Lemma 3.6, first claim): if `h` is holomorphic on
`{∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` with `h 0 = 1` and `‖h‖ ≤ Q` there, then
`‖h z - 1‖ ≤ (Q + 1) 𝔯 ∑ᵢ aᵢ ‖zᵢ‖`. -/
theorem norm_sub_one_le_of_weightedBall (ha : ∀ i, 0 < a i)
    (hd : DifferentiableOn ℂ h {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}) (h0 : h 0 = 1)
    (hQ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖h z‖ ≤ Q) {z : ι → ℂ}
    (hz : ∑ i, a i * ‖z i‖ < 1 / 𝔯) : ‖h z - 1‖ ≤ (Q + 1) * 𝔯 * ∑ i, a i * ‖z i‖ := by
  have hmaps : MapsTo h {z : ι → ℂ | ∑ i, a i * ‖z i‖ < 1 / 𝔯} (closedBall (h 0) (Q + 1)) :=
    fun z hz => by
      rw [mem_closedBall, dist_eq_norm, h0]
      exact (norm_sub_le _ _).trans (by simpa using add_le_add_right (hQ z hz) 1)
  have := dist_le_div_mul_sum_of_mapsTo ha hd hmaps hz
  rwa [dist_eq_norm, h0, one_div, div_inv_eq_mul] at this

/-- **`log h` is holomorphic near `0`** ([Y] Lemma 3.6, second claim): under the hypotheses of
`norm_sub_one_le_of_weightedBall`, `z ↦ log (h z)` is analytic on
`{∑ᵢ aᵢ ‖zᵢ‖ < 1/(𝔯 (Q + 1))}`. -/
theorem analyticOnNhd_log_of_weightedBall (ha : ∀ i, 0 < a i) (h𝔯 : 0 < 𝔯)
    (han : AnalyticOnNhd ℂ h {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}) (h0 : h 0 = 1)
    (hQ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖h z‖ ≤ Q) :
    AnalyticOnNhd ℂ (fun z => Complex.log (h z)) {z | ∑ i, a i * ‖z i‖ < 1 / (𝔯 * (Q + 1))} := by
  have hQ1 : 1 ≤ Q := by simpa [h0] using hQ 0 (by simpa using h𝔯)
  intro z hz
  have hz' : ∑ i, a i * ‖z i‖ < 1 / 𝔯 := hz.trans_le
    (one_div_le_one_div_of_le h𝔯 (le_mul_of_one_le_right h𝔯.le (by linarith)))
  refine (han z hz').clog ?_
  have h1 := norm_sub_one_le_of_weightedBall ha han.differentiableOn h0 hQ hz'
  have h2 : (Q + 1) * 𝔯 * ∑ i, a i * ‖z i‖ < 1 := by
    have : 0 < 𝔯 * (Q + 1) := by positivity
    rw [mem_ofPred_eq, lt_div_iff₀ this] at hz
    linarith
  simpa using Complex.mem_slitPlane_of_norm_lt_one (z := h z - 1) (h1.trans_lt h2)

/-- **Mixed derivatives of `log h`** ([Y] Lemma 3.6, (3.12)): let `aᵢ > 0`, `𝔯 > 0`, and let `h` be
analytic on `{z | ∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` with `h 0 = 1` and `‖h‖ ≤ Q` there. Then
`‖∂_{z₁} ⋯ ∂_{zₙ} log h (0)‖ ≤ log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`: on
`{∑ᵢ aᵢ ‖zᵢ‖ < 1/(2 (Q + 1) 𝔯)}` one has `‖h - 1‖ ≤ 1/2`, hence `‖log h‖ ≤ log 2`, and Cauchy's
estimate on that weighted ball applies. -/
theorem norm_iteratedFDeriv_log_le {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (h𝔯 : 0 < 𝔯)
    {h : (Fin n → ℂ) → ℂ} (han : AnalyticOnNhd ℂ h {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (h0 : h 0 = 1) (hQ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖h z‖ ≤ Q) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (h z)) 0 (fun l => Pi.single l 1)‖ ≤
      Real.log 2 * (2 * (Q + 1) * 𝔯 * n) ^ n * ∏ i, a i := by
  have hQ1 : 1 ≤ Q := by simpa [h0] using hQ 0 (by simpa using h𝔯)
  set ϱ : ℝ := 1 / (2 * (Q + 1) * 𝔯) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hsub : ∀ z : Fin n → ℂ, ∑ i, a i * ‖z i‖ < ϱ →
      ∑ i, a i * ‖z i‖ < 1 / (𝔯 * (Q + 1)) := fun z hz =>
    hz.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hsub' : ∀ z : Fin n → ℂ, ∑ i, a i * ‖z i‖ < ϱ → ∑ i, a i * ‖z i‖ < 1 / 𝔯 := fun z hz =>
    hz.trans_le (one_div_le_one_div_of_le h𝔯 (by nlinarith))
  have hlog := norm_iteratedFDeriv_le_of_weightedBall ha hϱ0 (K := Real.log 2)
    ((analyticOnNhd_log_of_weightedBall ha h𝔯 han h0 hQ).mono fun z hz => hsub z hz)
    fun z hz => by
      have h1 := norm_sub_one_le_of_weightedBall ha han.differentiableOn h0 hQ (hsub' z hz)
      have h2 : ‖h z - 1‖ ≤ 1 / 2 := h1.trans (by
        calc (Q + 1) * 𝔯 * ∑ i, a i * ‖z i‖ ≤ (Q + 1) * 𝔯 * ϱ :=
              mul_le_mul_of_nonneg_left hz.le (by positivity)
          _ = 1 / 2 := by rw [hϱ]; field_simp)
      have h3 := Complex.norm_log_one_add_le_neg_log (z := h z - 1) (h2.trans_lt (by norm_num))
      rw [add_sub_cancel] at h3
      refine h3.trans ?_
      have hlt : 0 < 1 - ‖h z - 1‖ := by linarith
      rw [← Real.log_inv]
      refine Real.log_le_log (inv_pos.2 hlt) ?_
      rw [inv_le_iff_one_le_mul₀ hlt]
      linarith
  refine hlog.trans_eq ?_
  rw [hϱ, one_div, div_inv_eq_mul]
  ring

/-- **A holomorphic counterterm splits off the logarithm**: let `Z` and `𝓔` be analytic at `0`
with `Z 0 = r > 0` and `𝓔 0 = 0`, and put `h = e^{-𝓔} Z / Z 0`. Near `0`,
`log Z = log r + 𝓔 + log h`, so for `n ≠ 0` the `n`-th derivatives at `0` satisfy
`Dⁿ (log Z) = Dⁿ 𝓔 + Dⁿ (log h)`. -/
theorem iteratedFDeriv_log_eq_add_of_counterterm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {Z 𝓔 : F → ℂ} (hZ : AnalyticAt ℂ Z 0) (h𝓔 : AnalyticAt ℂ 𝓔 0) {r : ℝ}
    (hr : 0 < r) (hZ0 : Z 0 = r) (h𝓔0 : 𝓔 0 = 0) {n : ℕ} (hn : n ≠ 0) :
    iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 =
      iteratedFDeriv ℂ n 𝓔 0 +
        iteratedFDeriv ℂ n (fun z => Complex.log (Complex.exp (-𝓔 z) * Z z / Z 0)) 0 := by
  set h : F → ℂ := fun z => Complex.exp (-𝓔 z) * Z z / Z 0 with hh
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hhan : AnalyticAt ℂ h 0 :=
    ((h𝓔.neg.cexp).mul hZ).div analyticAt_const (by rw [hZ0]; exact hr')
  have hh0 : h 0 = 1 := by simp [hh, h𝓔0, hZ0, hr']
  have hlogh : AnalyticAt ℂ (fun z => Complex.log (h z)) 0 :=
    hhan.clog (by rw [hh0]; exact Complex.one_mem_slitPlane)
  set w : F → ℂ := fun z => (Real.log r : ℂ) + 𝓔 z + Complex.log (h z) with hw
  have hwc : ContinuousAt w 0 :=
    (continuousAt_const.add h𝓔.continuousAt).add hlogh.continuousAt
  have hw0 : w 0 = Real.log r := by simp [hw, h𝓔0, hh0]
  have him : ∀ᶠ z in nhds (0 : F), -Real.pi < (w z).im ∧ (w z).im ≤ Real.pi := by
    have hc : ContinuousAt (fun z => (w z).im) 0 := Complex.continuous_im.continuousAt.comp hwc
    have h0 : (w 0).im = 0 := by rw [hw0, Complex.ofReal_im]
    have h1 : ∀ᶠ z in nhds (0 : F), (w z).im ∈ Set.Ioo (-Real.pi) Real.pi :=
      hc.eventually (Ioo_mem_nhds (by simp only [h0]; linarith [Real.pi_pos])
        (by simp only [h0]; exact Real.pi_pos))
    filter_upwards [h1] with z hz using ⟨hz.1, hz.2.le⟩
  have hne : ∀ᶠ z in nhds (0 : F), h z ≠ 0 :=
    hhan.continuousAt.eventually_ne (by rw [hh0]; exact one_ne_zero)
  have hev : (fun z => Complex.log (Z z)) =ᶠ[nhds 0] w := by
    filter_upwards [him, hne] with z hz hz'
    have hexp : Complex.exp (w z) = Z z := by
      change Complex.exp ((Real.log r : ℂ) + 𝓔 z + Complex.log (h z)) = Z z
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hz', ← Complex.ofReal_exp,
        Real.exp_log hr]
      change (r : ℂ) * Complex.exp (𝓔 z) * (Complex.exp (-𝓔 z) * Z z / Z 0) = Z z
      rw [hZ0, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
    rw [← hexp, Complex.log_exp hz.1 hz.2]
  rw [(hev.iteratedFDeriv ℂ n).eq_of_nhds]
  have hc𝓔 : ContDiffAt ℂ n 𝓔 0 := h𝓔.contDiffAt
  have hclog : ContDiffAt ℂ n (fun z => Complex.log (h z)) 0 := hlogh.contDiffAt
  rw [hw, fun_iteratedFDeriv_add_apply (contDiffAt_const.add hc𝓔) hclog,
    fun_iteratedFDeriv_add_apply contDiffAt_const hc𝓔, iteratedFDeriv_const_of_ne hn,
    Pi.zero_apply, zero_add]

/-- **Mixed derivatives of `log Z` with a counterterm** ([Y] Theorem 3.10, Step 5; Theorem 6.13,
Step 5): let `aᵢ > 0`, `𝔯 > 0`, `n ≠ 0`, let `Z`, `𝓔` be analytic on
`B = {z | ∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` with `Z 0 = r > 0` and `𝓔 0 = 0`, and let `‖e^{-𝓔} Z / Z 0‖ ≤ Q` on
`B`. Then `‖∂_{z₁} ⋯ ∂_{zₙ} log Z (0) - ∂_{z₁} ⋯ ∂_{zₙ} 𝓔 (0)‖ ≤ log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`:
the counterterm carries the part of `log Z` that is not controlled by a bound on its modulus. -/
theorem norm_iteratedFDeriv_log_sub_le_of_counterterm {n : ℕ} (hn : n ≠ 0) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {𝔯 Q : ℝ} (h𝔯 : 0 < 𝔯) {Z 𝓔 : (Fin n → ℂ) → ℂ}
    (hZ : AnalyticOnNhd ℂ Z {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (h𝓔 : AnalyticOnNhd ℂ 𝓔 {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}) {r : ℝ} (hr : 0 < r)
    (hZ0 : Z 0 = r) (h𝓔0 : 𝓔 0 = 0)
    (hQ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖Complex.exp (-𝓔 z) * Z z / Z 0‖ ≤ Q) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 (fun l => Pi.single l 1) -
        iteratedFDeriv ℂ n 𝓔 0 (fun l => Pi.single l 1)‖ ≤
      Real.log 2 * (2 * (Q + 1) * 𝔯 * n) ^ n * ∏ i, a i := by
  have h0B : (0 : Fin n → ℂ) ∈ {z : Fin n → ℂ | ∑ i, a i * ‖z i‖ < 1 / 𝔯} := by
    simpa using h𝔯
  rw [iteratedFDeriv_log_eq_add_of_counterterm (hZ 0 h0B) (h𝓔 0 h0B) hr hZ0 h𝓔0 hn,
    add_apply, add_sub_cancel_left]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine norm_iteratedFDeriv_log_le ha h𝔯 (fun z hz => ?_) (by simp [h𝓔0, hZ0, hr']) hQ
  exact (((h𝓔 z hz).neg.cexp).mul (hZ z hz)).div analyticAt_const (by rw [hZ0]; exact hr')

/-- **Two generating functions with one counterterm** ([Y] Theorem 6.13, Step 5): if `Z₁`, `Z₂`
both satisfy the hypotheses of `norm_iteratedFDeriv_log_sub_le_of_counterterm` with the same
counterterm `𝓔` and the same `Q`, their mixed logarithmic derivatives at `0` differ by at most
`2 log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`; the counterterm cancels. -/
theorem norm_iteratedFDeriv_log_sub_log_le_of_counterterm {n : ℕ} (hn : n ≠ 0)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {𝔯 Q : ℝ} (h𝔯 : 0 < 𝔯) {Z₁ Z₂ 𝓔 : (Fin n → ℂ) → ℂ}
    (hZ₁ : AnalyticOnNhd ℂ Z₁ {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (hZ₂ : AnalyticOnNhd ℂ Z₂ {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (h𝓔 : AnalyticOnNhd ℂ 𝓔 {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hZ₁0 : Z₁ 0 = r₁) (hZ₂0 : Z₂ 0 = r₂) (h𝓔0 : 𝓔 0 = 0)
    (hQ₁ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖Complex.exp (-𝓔 z) * Z₁ z / Z₁ 0‖ ≤ Q)
    (hQ₂ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖Complex.exp (-𝓔 z) * Z₂ z / Z₂ 0‖ ≤ Q) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z₁ z)) 0 (fun l => Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z => Complex.log (Z₂ z)) 0 (fun l => Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Q + 1) * 𝔯 * n) ^ n * ∏ i, a i) := by
  have h₁ := norm_iteratedFDeriv_log_sub_le_of_counterterm hn ha h𝔯 hZ₁ h𝓔 hr₁ hZ₁0 h𝓔0 hQ₁
  have h₂ := norm_iteratedFDeriv_log_sub_le_of_counterterm hn ha h𝔯 hZ₂ h𝓔 hr₂ hZ₂0 h𝓔0 hQ₂
  calc _ = ‖(iteratedFDeriv ℂ n (fun z => Complex.log (Z₁ z)) 0 (fun l => Pi.single l 1) -
          iteratedFDeriv ℂ n 𝓔 0 (fun l => Pi.single l 1)) -
        (iteratedFDeriv ℂ n (fun z => Complex.log (Z₂ z)) 0 (fun l => Pi.single l 1) -
          iteratedFDeriv ℂ n 𝓔 0 (fun l => Pi.single l 1))‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith

end Log
