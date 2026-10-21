/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Conj
public import GibbsMeasure.Mathlib.Analysis.Complex.WeightedBall
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Positive

/-!
# Re-centred counterterms: mixed logarithmic derivatives from chessboard bounds

A generating function `Z(z)` of a lattice measure with sources, `z ∈ ℂⁿ`, is bounded on a polydisc
only up to a factor `e^{Re 𝓔(z)}` whose exponent grows with the volume; its mixed logarithmic
derivatives at `0` (the connected correlations) are controlled once a holomorphic counterterm
`𝓔''` with `𝓔'' (0) = 0` and controlled mixed derivatives makes `e^{-𝓔''} Z / Z(0)` bounded
(`norm_iteratedFDeriv_log_sub_le_of_counterterm`). This file proves that bound from the inputs of
the two arguments of [Y] in which the counterterm is re-centred on a chessboard of cells:

* `analyticOnNhd_and_norm_iteratedFDeriv_le_of_recentred`: the re-centred counterterm, a
  weighted sum of local terms some of which are conjugated (`z ↦ conj (e_X (star z))`, the copies
  on the cells of odd parity), is analytic and its mixed derivative at `0` is bounded by the local
  bounds of the terms that see every coordinate ([Y] Theorem 3.10, Step 1; Theorem 6.13, Step 4).
* `norm_exp_neg_mul_div_le_of_chessboard`, `norm_iteratedFDeriv_log_sub_le_of_chessboard`,
  `norm_iteratedFDeriv_log_le_of_chessboard`: a
  chessboard estimate `‖Z‖ / Z(0) ≤ ∏_c P_c^{1/M}` over `M` cells, each periodised value bounded by
  `e^{Re 𝓔^bulk_c + Re 𝓔^∂_c + V}`, a counterterm whose real part is the cell average of the bulk
  energies plus a face term, and bounds on the face terms give
  `‖e^{-𝓔''} Z / Z(0)‖ ≤ e^{2nC + nv}` on the half ball, hence the bound on
  `∂_{z₁} ⋯ ∂_{zₙ} log Z (0)` ([Y] Theorem 3.10, Steps 1–5, from (d4) at the periodised weights,
  the face bounds of Lemma 3.13 and a counterterm of local terms).
* `norm_exp_neg_mul_div_le_of_transfer`, `norm_iteratedFDeriv_log_sub_log_le_of_transfer`: two
  tori, a chessboard estimate on the large one, a trace inequality between them, upper stability
  on the small one, lower stability at zero source on the large one, an extensive vacuum constant
  and one counterterm formed on the small torus give the same bound for both normalised quotients,
  hence the difference of the mixed logarithmic derivatives is bounded independently of both
  volumes ([Y] Theorem 6.13, Steps 1–5).
* `pow_le_pow_pow_of_forall_update_mul`: the trace inequality `Z(k𝔫) ≤ Z(𝔫)^{k^d}` from
  per-direction inequalities `Z(𝔫^{(μ,k)}) ≤ Z(𝔫)^k` ([Y] Lemma 6.4 (5)), and
  `toReal_tsum_enorm_inner_pow_apply_le_pow`: those per-direction inequalities when
  `Z(𝔫^{(μ,j)}) = Tr 𝒯^j` for a positive operator `𝒯` (the transfer operator of the direction
  `μ`).

The inputs are numbers and holomorphic functions: the chessboard estimate is
`LatticeGauge.norm_integral_mul_exp_pow_le_of_cellLinks_complex` for the Wilson weight; the
stability bounds, locality and decay of the local vacuum energies are Bałaban's ([Y] Theorem 3.1
(d1)–(d4), Proposition 6.1) and are not proved here.
-/

@[expose] public section

open Finset Metric Set

open scoped ComplexConjugate

/-! ### The re-centred counterterm -/

/-- **The re-centred counterterm** ([Y] Theorem 3.10, Step 1; Theorem 6.13, Step 4). Let
`B = {z | ∑ᵢ aᵢ ‖zᵢ‖ < ϱ}` (`aᵢ > 0`), and let local terms `e_X`, `X ∈ 𝒴`, be analytic on `B`,
bounded there by `b_X`, vanishing at `0`, with `T X` holding whenever `e_X` depends on every
coordinate. For weights `w_X ≥ 0` and parities `s_X`, the counterterm
`𝓔 z = ∑_X w_X · (e_X z, or conj (e_X (star z)) when s_X)` is analytic on `B`, vanishes at `0`,
and `‖∂_{z₁} ⋯ ∂_{zₙ} 𝓔 (0)‖ ≤ (n / ϱ)ⁿ ∏ᵢ aᵢ ∑_{X ∈ 𝒴, T X} w_X b_X`. -/
theorem analyticOnNhd_and_norm_iteratedFDeriv_le_of_recentred {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {ϱ : ℝ} (hϱ : 0 < ϱ) {β : Type*} {𝒴 : Finset β}
    {e : β → (Fin n → ℂ) → ℂ} (he : ∀ X ∈ 𝒴, AnalyticOnNhd ℂ (e X) {z | ∑ i, a i * ‖z i‖ < ϱ})
    {b : β → ℝ} (hb : ∀ X ∈ 𝒴, ∀ z, ∑ i, a i * ‖z i‖ < ϱ → ‖e X z‖ ≤ b X)
    (he0 : ∀ X ∈ 𝒴, e X 0 = 0) (T : β → Prop) [DecidablePred T]
    (hT : ∀ X ∈ 𝒴, ¬ T X → ∃ j, ∀ z, ∑ i, a i * ‖z i‖ < ϱ → e X (Function.update z j 0) = e X z)
    (w : β → ℝ) (hw : ∀ X, 0 ≤ w X) (s : β → Bool) :
    AnalyticOnNhd ℂ (fun z ↦ ∑ X ∈ 𝒴,
        (w X : ℂ) * (if s X then conj (e X (star z)) else e X z)) {z | ∑ i, a i * ‖z i‖ < ϱ} ∧
      (fun z : Fin n → ℂ ↦ ∑ X ∈ 𝒴,
        (w X : ℂ) * (if s X then conj (e X (star z)) else e X z)) 0 = 0 ∧
      ‖iteratedFDeriv ℂ n (fun z ↦ ∑ X ∈ 𝒴,
          (w X : ℂ) * (if s X then conj (e X (star z)) else e X z)) 0 (fun l ↦ Pi.single l 1)‖ ≤
        (n / ϱ) ^ n * (∏ i, a i) * ∑ X ∈ 𝒴 with T X, w X * b X := by
  set D := {z : Fin n → ℂ | ∑ i, a i * ‖z i‖ < ϱ}
  have hstar : ∀ z ∈ D, star z ∈ D := fun z hz ↦ by
    change ∑ i, a i * ‖(star z) i‖ < ϱ
    have hz' : ∑ i, a i * ‖z i‖ < ϱ := hz
    simpa [Pi.star_apply, norm_star] using hz'
  set e' : β → (Fin n → ℂ) → ℂ := fun X z ↦
    (w X : ℂ) * (if s X then conj (e X (star z)) else e X z) with he'
  have he'an : ∀ X ∈ 𝒴, AnalyticOnNhd ℂ (e' X) D := fun X hX ↦ by
    refine analyticOnNhd_const.mul ?_
    cases s X
    · simpa using he X hX
    · simpa using (he X hX).conj_comp_star hstar
  have he'b : ∀ X ∈ 𝒴, ∀ z ∈ D, ‖e' X z‖ ≤ w X * b X := fun X hX z hz ↦ by
    simp only [he', norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw X)]
    refine mul_le_mul_of_nonneg_left ?_ (hw X)
    cases s X
    · simpa using hb X hX z hz
    · simpa [Complex.norm_conj] using hb X hX (star z) (hstar z hz)
  have he'T : ∀ X ∈ 𝒴, ¬ T X → ∃ j, ∀ z ∈ D, e' X (Function.update z j 0) = e' X z := by
    intro X hX hTX
    obtain ⟨j, hj⟩ := hT X hX hTX
    refine ⟨j, fun z hz ↦ ?_⟩
    have hsu : star (Function.update z j 0) = Function.update (star z) j 0 := by
      funext i
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    simp only [he', hsu, hj z hz, hj (star z) (hstar z hz)]
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.analyticOnNhd_fun_sum 𝒴 (𝕜 := ℂ) he'an
    simpa [he'] using this
  · refine Finset.sum_eq_zero fun X hX ↦ ?_
    cases s X <;> simp [he0 X hX]
  · exact norm_iteratedFDeriv_sum_le_of_weightedBall ha hϱ he'an he'b T he'T

/-! ### The bulk cancels: one torus -/

/-- **The bulk cancels** ([Y] Theorem 3.10, Steps 2–4, at one point). Let `M > 0` cells, `ι` the
occupied ones (`card ι ≤ n`), `r > 0` and, for `c ∈ ι`, `P c ≥ 0` with the chessboard bound
`‖Z‖ / r ≤ ∏_c P_c^{1/M}` and the stability bound `P_c ≤ e^{Re B_c + Re F_c + V}`. If
`Re 𝓔 = ∑_c Re B_c / M + Re Ψ`, `‖F_c‖ / M ≤ k_c C` with `∑_c k_c = n`, `‖Ψ‖ ≤ n C` and
`V / M ≤ v`, `v ≥ 0`, then `‖e^{-𝓔} Z / r‖ ≤ e^{2nC + nv}`: the bulk energies `B_c`, unbounded
in the volume, cancel identically. -/
theorem norm_exp_neg_mul_div_le_of_chessboard {ι : Type*} [Fintype ι] {M n : ℕ} (hM : 0 < M)
    {Z 𝓔 Ψ : ℂ} {r : ℝ} (hr : 0 < r) {P : ι → ℝ} (hP : ∀ c, 0 ≤ P c)
    (hch : ‖Z‖ / r ≤ ∏ c, P c ^ (1 / (M : ℝ))) {B F : ι → ℂ} {V : ℝ}
    (hd4 : ∀ c, P c ≤ Real.exp ((B c).re + (F c).re + V))
    (hRe : 𝓔.re = ∑ c, (B c).re / M + Ψ.re) {C : ℝ} {k : ι → ℝ}
    (hF : ∀ c, ‖F c‖ / M ≤ k c * C) (hk : ∑ c, k c = n) (hΨ : ‖Ψ‖ ≤ n * C)
    (hcard : Fintype.card ι ≤ n) {v : ℝ} (hV : V / M ≤ v) (hv : 0 ≤ v) :
    ‖Complex.exp (-𝓔) * Z / r‖ ≤ Real.exp (2 * n * C + n * v) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : ∀ c, P c ^ (1 / (M : ℝ)) ≤ Real.exp (((B c).re + (F c).re + V) / M) := fun c ↦ by
    calc P c ^ (1 / (M : ℝ)) ≤ Real.exp ((B c).re + (F c).re + V) ^ (1 / (M : ℝ)) :=
          Real.rpow_le_rpow (hP c) (hd4 c) (by positivity)
      _ = Real.exp (((B c).re + (F c).re + V) / M) := by
          rw [← Real.exp_mul, mul_one_div]
  have hprod : ∏ c, P c ^ (1 / (M : ℝ)) ≤ Real.exp (∑ c, ((B c).re + (F c).re + V) / M) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun c _ ↦ Real.rpow_nonneg (hP c) _) fun c _ ↦ hpow c
  have hnorm : ‖Complex.exp (-𝓔) * Z / r‖ = Real.exp (-𝓔.re) * (‖Z‖ / r) := by
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_div_assoc]
  rw [hnorm]
  calc Real.exp (-𝓔.re) * (‖Z‖ / r)
      ≤ Real.exp (-𝓔.re) * Real.exp (∑ c, ((B c).re + (F c).re + V) / M) :=
        mul_le_mul_of_nonneg_left (hch.trans hprod) (Real.exp_pos _).le
    _ = Real.exp (∑ c, (F c).re / M - Ψ.re + Fintype.card ι * (V / M)) := by
        rw [← Real.exp_add, hRe]
        congr 1
        simp only [add_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ Real.exp (2 * n * C + n * v) := by
        refine Real.exp_le_exp.2 ?_
        have h₁ : ∑ c, (F c).re / M ≤ n * C := by
          calc ∑ c, (F c).re / M ≤ ∑ c, k c * C := sum_le_sum fun c _ ↦
                (div_le_div_of_nonneg_right (Complex.re_le_norm _) hM'.le).trans (hF c)
            _ = n * C := by rw [← sum_mul, hk]
        have h₂ : -Ψ.re ≤ n * C := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hΨ)
        have h₃ : (Fintype.card ι : ℝ) * (V / M) ≤ n * v :=
          calc (Fintype.card ι : ℝ) * (V / M) ≤ Fintype.card ι * v :=
                mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
            _ ≤ n * v := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hv
        linarith

/-- **Mixed logarithmic derivatives from a re-centred chessboard bound** ([Y] Theorem 3.10,
Steps 2–5). Let `aᵢ > 0`, `n ≠ 0`, and on the half ball `B = {z | ∑ᵢ aᵢ ‖zᵢ‖ < 1/2}` let `Z`, `𝓔`
be analytic with `Z 0 = r > 0`, `𝓔 0 = 0`. Suppose that at every `z ∈ B` the hypotheses of
`norm_exp_neg_mul_div_le_of_chessboard` hold for `Z z`, `𝓔 z` and data `P z`, `B z`, `F z`,
`Ψ z` (`M` cells, `ι` occupied, face constant `C`, per-cell volume bound `v`). Then
`‖∂_{z₁} ⋯ ∂_{zₙ} log Z (0) - ∂_{z₁} ⋯ ∂_{zₙ} 𝓔 (0)‖ ≤ log 2 · (4 (Q + 1) n)ⁿ ∏ᵢ aᵢ` with
`Q = e^{2nC + nv}`: no factor depending on the volume. -/
theorem norm_iteratedFDeriv_log_sub_le_of_chessboard {n : ℕ} (hn : n ≠ 0) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {Z 𝓔 : (Fin n → ℂ) → ℂ}
    (hZ : AnalyticOnNhd ℂ Z {z | ∑ i, a i * ‖z i‖ < 1 / 2})
    (h𝓔 : AnalyticOnNhd ℂ 𝓔 {z | ∑ i, a i * ‖z i‖ < 1 / 2}) {r : ℝ} (hr : 0 < r)
    (hZ0 : Z 0 = r) (h𝓔0 : 𝓔 0 = 0) {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    (hcard : Fintype.card ι ≤ n) {C v : ℝ} (hv : 0 ≤ v) {k : ι → ℝ} (hk : ∑ c, k c = n)
    {P : (Fin n → ℂ) → ι → ℝ} {B F : (Fin n → ℂ) → ι → ℂ} {Ψ : (Fin n → ℂ) → ℂ} {V : ℝ}
    (hV : V / M ≤ v)
    (hP : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, 0 ≤ P z c)
    (hch : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ‖Z z‖ / r ≤ ∏ c, P z c ^ (1 / (M : ℝ)))
    (hd4 : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, P z c ≤ Real.exp ((B z c).re + (F z c).re + V))
    (hRe : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → (𝓔 z).re = ∑ c, (B z c).re / M + (Ψ z).re)
    (hF : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, ‖F z c‖ / M ≤ k c * C)
    (hΨ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ‖Ψ z‖ ≤ n * C) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 (fun l => Pi.single l 1) -
        iteratedFDeriv ℂ n 𝓔 0 (fun l => Pi.single l 1)‖ ≤
      Real.log 2 * (2 * (Real.exp (2 * n * C + n * v) + 1) * 2 * n) ^ n * ∏ i, a i := by
  refine norm_iteratedFDeriv_log_sub_le_of_counterterm hn ha (by norm_num : (0 : ℝ) < 2)
    hZ h𝓔 hr hZ0 h𝓔0 fun z hz ↦ ?_
  rw [hZ0]
  exact norm_exp_neg_mul_div_le_of_chessboard hM hr (hP z hz) (hch z hz) (hd4 z hz) (hRe z hz)
    (hF z hz) hk (hΨ z hz) hcard hV hv

/-- **The per-ball bound from a re-centred chessboard** ([Y] Theorem 3.10, Steps 1–5). Let
`aᵢ > 0` (`aᵢ = ‖fᵢ‖♯ / ϱ`), `n ≠ 0`, and let `Z` be analytic on the half ball
`{z | ∑ᵢ aᵢ ‖zᵢ‖ < 1/2}` with `Z 0 = r > 0`. Let the counterterm `𝓔 z = ∑_X w_X · e_X^{(s_X)}` be
built from local terms `e_X` analytic and bounded by `b_X` on the ball `{∑ᵢ aᵢ ‖zᵢ‖ < 1}`,
vanishing at `0`, as in `analyticOnNhd_and_norm_iteratedFDeriv_le_of_recentred`, and let the
hypotheses of `norm_exp_neg_mul_div_le_of_chessboard` hold on the half ball for `Z` and `𝓔`. Then
`‖∂_{z₁} ⋯ ∂_{zₙ} log Z (0)‖ ≤ nⁿ ∏ᵢ aᵢ ∑_{T X} w_X b_X + log 2 · (4 (Q + 1) n)ⁿ ∏ᵢ aᵢ`,
`Q = e^{2nC + nv}`. With `aᵢ = ‖fᵢ‖♯ / ϱ` and `∑_{T X} w_X b_X ≤ 2 C_UV(𝖽; R)` (the tree sum of
[Y] Lemma 3.5) this is (3.14). -/
theorem norm_iteratedFDeriv_log_le_of_chessboard {n : ℕ} (hn : n ≠ 0) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {Z : (Fin n → ℂ) → ℂ}
    (hZ : AnalyticOnNhd ℂ Z {z | ∑ i, a i * ‖z i‖ < 1 / 2}) {r : ℝ} (hr : 0 < r)
    (hZ0 : Z 0 = r) {β : Type*} {𝒴 : Finset β} {e : β → (Fin n → ℂ) → ℂ}
    (he : ∀ X ∈ 𝒴, AnalyticOnNhd ℂ (e X) {z | ∑ i, a i * ‖z i‖ < 1})
    {b : β → ℝ} (hb : ∀ X ∈ 𝒴, ∀ z, ∑ i, a i * ‖z i‖ < 1 → ‖e X z‖ ≤ b X)
    (he0 : ∀ X ∈ 𝒴, e X 0 = 0) (T : β → Prop) [DecidablePred T]
    (hT : ∀ X ∈ 𝒴, ¬ T X → ∃ j, ∀ z, ∑ i, a i * ‖z i‖ < 1 → e X (Function.update z j 0) = e X z)
    (w : β → ℝ) (hw : ∀ X, 0 ≤ w X) (s : β → Bool)
    {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M) (hcard : Fintype.card ι ≤ n) {C v : ℝ}
    (hv : 0 ≤ v) {k : ι → ℝ} (hk : ∑ c, k c = n) {P : (Fin n → ℂ) → ι → ℝ}
    {B F : (Fin n → ℂ) → ι → ℂ} {Ψ : (Fin n → ℂ) → ℂ} {V : ℝ} (hV : V / M ≤ v)
    (hP : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, 0 ≤ P z c)
    (hch : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ‖Z z‖ / r ≤ ∏ c, P z c ^ (1 / (M : ℝ)))
    (hd4 : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, P z c ≤ Real.exp ((B z c).re + (F z c).re + V))
    (hRe : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 →
      (∑ X ∈ 𝒴, (w X : ℂ) * (if s X then conj (e X (star z)) else e X z)).re =
        ∑ c, (B z c).re / M + (Ψ z).re)
    (hF : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ∀ c, ‖F z c‖ / M ≤ k c * C)
    (hΨ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 2 → ‖Ψ z‖ ≤ n * C) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 (fun l => Pi.single l 1)‖ ≤
      n ^ n * (∏ i, a i) * ∑ X ∈ 𝒴 with T X, w X * b X +
        Real.log 2 * (2 * (Real.exp (2 * n * C + n * v) + 1) * 2 * n) ^ n * ∏ i, a i := by
  obtain ⟨han, h0, hder⟩ := analyticOnNhd_and_norm_iteratedFDeriv_le_of_recentred ha one_pos he
    hb he0 T hT w hw s
  set 𝓔 : (Fin n → ℂ) → ℂ := fun z ↦ ∑ X ∈ 𝒴,
    (w X : ℂ) * (if s X then conj (e X (star z)) else e X z)
  have hsub : {z : Fin n → ℂ | ∑ i, a i * ‖z i‖ < 1 / 2} ⊆ {z | ∑ i, a i * ‖z i‖ < 1} :=
    fun z hz ↦ (show ∑ i, a i * ‖z i‖ < 1 / 2 from hz).trans (by norm_num)
  have hlog := norm_iteratedFDeriv_log_sub_le_of_chessboard hn ha hZ (han.mono hsub) hr hZ0 h0 hM
    hcard hv hk hV hP hch hd4 hRe hF hΨ
  have hder' : ‖iteratedFDeriv ℂ n 𝓔 0 (fun l ↦ Pi.single l 1)‖ ≤
      n ^ n * (∏ i, a i) * ∑ X ∈ 𝒴 with T X, w X * b X := by
    simpa using hder
  calc ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 (fun l => Pi.single l 1)‖
      ≤ ‖iteratedFDeriv ℂ n 𝓔 0 (fun l ↦ Pi.single l 1)‖ +
          ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z z)) 0 (fun l => Pi.single l 1) -
            iteratedFDeriv ℂ n 𝓔 0 (fun l ↦ Pi.single l 1)‖ := norm_le_insert' _ _
    _ ≤ _ := add_le_add hder' hlog

/-! ### Volume transfer: two tori -/

/-- **The normalised quotient on the large torus is bounded** ([Y] Theorem 6.13, Steps 1–4, at
one point). On a large torus (`M₁` cells) and a small one (`M₂` cells), with `ℓ₄ = ℓ⁴` the volume
per cell (volumes `ℓ₄ M₁`, `ℓ₄ M₂`), let `Z₁ = Z_m(w_z)`, `r₁ = Z_m(0) > 0`, and let
`P₁ = Z_m(W_z)`, `P₂ = Z_{m'}(W_z)` be the generating functions at the mirror-periodic weight.
Suppose
* (chessboard) `‖Z₁‖ / r₁ ≤ (P₁ / r₁)^{1/M₁}`;
* (trace inequality) `0 ≤ P₁`, `0 ≤ P₂` and `P₁^{1/M₁} ≤ P₂^{1/M₂}`;
* (S) `P₂ ≤ e^{E₂ + Re 𝓔' + Eₛ ℓ₄ M₂}`, (F) `e^{E₁ - C_low ℓ₄ M₁} ≤ r₁`;
* (vacuum constant, extensive) `E₂ / (ℓ₄ M₂) - E₁ / (ℓ₄ M₁) ≤ δ̄`;
* (faces) `Re 𝓔' / M₂ - Re 𝓔'' ≤ 2 C_face`.
Then `‖e^{-𝓔''} Z₁ / r₁‖ ≤ e^{(Eₛ + C_low + δ̄) ℓ₄ + 2 C_face}`: the two vacuum constants enter
only per cell, and the bulk of the counterterm cancels against the periodised energy. -/
theorem norm_exp_neg_mul_div_le_of_transfer {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {ℓ₄ : ℝ} (hℓ₄ : 0 < ℓ₄) {Z₁ 𝓔' 𝓔'' : ℂ} {r₁ P₁ P₂ : ℝ} (hr₁ : 0 < r₁) (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hch : ‖Z₁‖ / r₁ ≤ (P₁ / r₁) ^ (1 / (M₁ : ℝ)))
    (htr : P₁ ^ (1 / (M₁ : ℝ)) ≤ P₂ ^ (1 / (M₂ : ℝ))) {E₁ E₂ Eₛ Cl δ Cf : ℝ}
    (hS : P₂ ≤ Real.exp (E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)))
    (hF : Real.exp (E₁ - Cl * (ℓ₄ * M₁)) ≤ r₁)
    (hvac : E₂ / (ℓ₄ * M₂) - E₁ / (ℓ₄ * M₁) ≤ δ)
    (hface : 𝓔'.re / M₂ - 𝓔''.re ≤ 2 * Cf) :
    ‖Complex.exp (-𝓔'') * Z₁ / r₁‖ ≤ Real.exp ((Eₛ + Cl + δ) * ℓ₄ + 2 * Cf) := by
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂' : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have h₂ : P₂ ^ (1 / (M₂ : ℝ)) ≤ Real.exp ((E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)) / M₂) := by
    calc P₂ ^ (1 / (M₂ : ℝ)) ≤ Real.exp (E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)) ^ (1 / (M₂ : ℝ)) :=
          Real.rpow_le_rpow hP₂ hS (by positivity)
      _ = _ := by rw [← Real.exp_mul, mul_one_div]
  have h₁ : Real.exp ((E₁ - Cl * (ℓ₄ * M₁)) / M₁) ≤ r₁ ^ (1 / (M₁ : ℝ)) := by
    calc Real.exp ((E₁ - Cl * (ℓ₄ * M₁)) / M₁)
        = Real.exp (E₁ - Cl * (ℓ₄ * M₁)) ^ (1 / (M₁ : ℝ)) := by rw [← Real.exp_mul, mul_one_div]
      _ ≤ r₁ ^ (1 / (M₁ : ℝ)) := Real.rpow_le_rpow (Real.exp_pos _).le hF (by positivity)
  have hr₁' : 0 < r₁ ^ (1 / (M₁ : ℝ)) := Real.rpow_pos_of_pos hr₁ _
  have hZ : ‖Z₁‖ / r₁ ≤ Real.exp ((E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)) / M₂) /
      Real.exp ((E₁ - Cl * (ℓ₄ * M₁)) / M₁) := by
    calc ‖Z₁‖ / r₁ ≤ (P₁ / r₁) ^ (1 / (M₁ : ℝ)) := hch
      _ = P₁ ^ (1 / (M₁ : ℝ)) / r₁ ^ (1 / (M₁ : ℝ)) := Real.div_rpow hP₁ hr₁.le _
      _ ≤ Real.exp ((E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)) / M₂) / r₁ ^ (1 / (M₁ : ℝ)) :=
          div_le_div_of_nonneg_right (htr.trans h₂) hr₁'.le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) h₁
  have hnorm : ‖Complex.exp (-𝓔'') * Z₁ / r₁‖ = Real.exp (-𝓔''.re) * (‖Z₁‖ / r₁) := by
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.norm_real,
      Real.norm_of_nonneg hr₁.le, mul_div_assoc]
  rw [hnorm]
  calc Real.exp (-𝓔''.re) * (‖Z₁‖ / r₁)
      ≤ Real.exp (-𝓔''.re) * (Real.exp ((E₂ + 𝓔'.re + Eₛ * (ℓ₄ * M₂)) / M₂) /
          Real.exp ((E₁ - Cl * (ℓ₄ * M₁)) / M₁)) :=
        mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
    _ = Real.exp (ℓ₄ * (E₂ / (ℓ₄ * M₂) - E₁ / (ℓ₄ * M₁)) + (𝓔'.re / M₂ - 𝓔''.re) +
          (Eₛ + Cl) * ℓ₄) := by
        rw [← Real.exp_sub, ← Real.exp_add]
        congr 1
        field_simp
        ring
    _ ≤ Real.exp ((Eₛ + Cl + δ) * ℓ₄ + 2 * Cf) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hvac hℓ₄.le
        nlinarith

/-- **Volume transfer** ([Y] Theorem 6.13, Steps 1–5). Let `aᵢ > 0`, `n ≠ 0`, `𝔯 > 0`, and on
`B = {z | ∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` let `Z₁ = Z_m(w_z)`, `Z₂ = Z_{m'}(w_z)` and one counterterm `𝓔''`
formed on the small torus be analytic, with `Zₖ 0 = rₖ > 0`, `𝓔'' 0 = 0`. Suppose at every
`z ∈ B` the hypotheses of `norm_exp_neg_mul_div_le_of_transfer` hold for the large torus
(chessboard estimate there, trace inequality to the small torus, (S) on the small torus, (F) on
the large one), the chessboard estimate and (F) hold on the small torus, and `δ̄ ≥ 0`. Then
`‖∂_{z₁} ⋯ ∂_{zₙ} log Z₁ (0) - ∂_{z₁} ⋯ ∂_{zₙ} log Z₂ (0)‖ ≤ 2 log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`,
`Q = e^{(Eₛ + C_low + δ̄) ℓ⁴ + 2 C_face}`, independently of both volumes; for `n = 2`,
`aᵢ = ‖Fᵢ‖♯ / ϱ`, this is (6.12). -/
theorem norm_iteratedFDeriv_log_sub_log_le_of_transfer {n : ℕ} (hn : n ≠ 0) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {𝔯 : ℝ} (h𝔯 : 0 < 𝔯) {Z₁ Z₂ 𝓔' 𝓔'' : (Fin n → ℂ) → ℂ}
    (hZ₁ : AnalyticOnNhd ℂ Z₁ {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (hZ₂ : AnalyticOnNhd ℂ Z₂ {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (h𝓔 : AnalyticOnNhd ℂ 𝓔'' {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hZ₁0 : Z₁ 0 = r₁) (hZ₂0 : Z₂ 0 = r₂) (h𝓔0 : 𝓔'' 0 = 0) {M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {ℓ₄ : ℝ} (hℓ₄ : 0 < ℓ₄) {P₁ P₂ : (Fin n → ℂ) → ℝ}
    {E₁ E₂ Eₛ Cl δ Cf : ℝ} (hδ : 0 ≤ δ)
    (hP₁ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → 0 ≤ P₁ z)
    (hP₂ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → 0 ≤ P₂ z)
    (hch₁ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖Z₁ z‖ / r₁ ≤ (P₁ z / r₁) ^ (1 / (M₁ : ℝ)))
    (hch₂ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ‖Z₂ z‖ / r₂ ≤ (P₂ z / r₂) ^ (1 / (M₂ : ℝ)))
    (htr : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → P₁ z ^ (1 / (M₁ : ℝ)) ≤ P₂ z ^ (1 / (M₂ : ℝ)))
    (hS : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → P₂ z ≤ Real.exp (E₂ + (𝓔' z).re + Eₛ * (ℓ₄ * M₂)))
    (hF₁ : Real.exp (E₁ - Cl * (ℓ₄ * M₁)) ≤ r₁) (hF₂ : Real.exp (E₂ - Cl * (ℓ₄ * M₂)) ≤ r₂)
    (hvac : E₂ / (ℓ₄ * M₂) - E₁ / (ℓ₄ * M₁) ≤ δ)
    (hface : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → (𝓔' z).re / M₂ - (𝓔'' z).re ≤ 2 * Cf) :
    ‖iteratedFDeriv ℂ n (fun z => Complex.log (Z₁ z)) 0 (fun l => Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z => Complex.log (Z₂ z)) 0 (fun l => Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Real.exp ((Eₛ + Cl + δ) * ℓ₄ + 2 * Cf) + 1) * 𝔯 * n) ^ n *
        ∏ i, a i) := by
  refine norm_iteratedFDeriv_log_sub_log_le_of_counterterm hn ha h𝔯 hZ₁ hZ₂ h𝓔 hr₁ hr₂ hZ₁0
    hZ₂0 h𝓔0 (fun z hz ↦ ?_) fun z hz ↦ ?_
  · rw [hZ₁0]
    exact norm_exp_neg_mul_div_le_of_transfer hM₁ hM₂ hℓ₄ hr₁ (hP₁ z hz) (hP₂ z hz) (hch₁ z hz)
      (htr z hz) (hS z hz) hF₁ hvac (hface z hz)
  · rw [hZ₂0]
    refine (norm_exp_neg_mul_div_le_of_transfer hM₂ hM₂ hℓ₄ hr₂ (hP₂ z hz) (hP₂ z hz) (hch₂ z hz)
      le_rfl (hS z hz) hF₂ (by rw [sub_self]; exact hδ) (hface z hz)).trans le_rfl

/-! ### The trace inequality in every direction -/

/-- **From one direction to all** ([Y] Lemma 6.4 (5)): let `Z ≥ 0` on a set `A` of sizes
`(Fin d → ℕ)` stable under multiplying one entry by `k`, with `Z(𝔫^{(μ,k)}) ≤ Z(𝔫)^k` for every
`𝔫 ∈ A` and direction `μ`, `𝔫^{(μ,k)}` being `𝔫` with `𝔫_μ` replaced by `k 𝔫_μ`. Then
`Z(k 𝔫) ≤ Z(𝔫)^{k^d}`, passing from `𝔫` to `k 𝔫` one direction at a time through rectangular
tori. -/
theorem pow_le_pow_pow_of_forall_update_mul {d k : ℕ} {A : Set (Fin d → ℕ)}
    {Z : (Fin d → ℕ) → ℝ} (hZ : ∀ 𝔫 ∈ A, 0 ≤ Z 𝔫)
    (hA : ∀ 𝔫 ∈ A, ∀ μ, Function.update 𝔫 μ (k * 𝔫 μ) ∈ A)
    (hdir : ∀ 𝔫 ∈ A, ∀ μ, Z (Function.update 𝔫 μ (k * 𝔫 μ)) ≤ Z 𝔫 ^ k) {𝔫 : Fin d → ℕ}
    (h𝔫 : 𝔫 ∈ A) : Z (k • 𝔫) ≤ Z 𝔫 ^ (k ^ d) := by
  set m : ℕ → Fin d → ℕ := fun j i ↦ if i.val < j then k * 𝔫 i else 𝔫 i with hm
  have hstep : ∀ j (hj : j < d), m (j + 1) = Function.update (m j) ⟨j, hj⟩ (k * m j ⟨j, hj⟩) := by
    intro j hj
    funext i
    rcases lt_trichotomy i.val j with h | h | h
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h; exact lt_irrefl _ h
      simp [hm, Function.update_of_ne hi, h, Nat.lt_succ_of_lt h]
    · have hi : i = ⟨j, hj⟩ := Fin.ext h
      subst hi
      simp [hm]
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h; exact lt_irrefl _ h
      have h' : ¬ i.val < j + 1 := by omega
      simp [hm, Function.update_of_ne hi, h', not_lt.2 h.le]
  have hmem : ∀ j ≤ d, m j ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa [hm] using h𝔫
    | succ j ih =>
        intro hj
        rw [hstep j hj]
        exact hA _ (ih (by omega)) _
  have hle : ∀ j ≤ d, Z (m j) ≤ Z 𝔫 ^ (k ^ j) := by
    intro j
    induction j with
    | zero => intro _; simp [hm]
    | succ j ih =>
        intro hj
        rw [hstep j hj, pow_succ, pow_mul]
        exact (hdir _ (hmem j (by omega)) _).trans
          (pow_le_pow_left₀ (hZ _ (hmem j (by omega))) (ih (by omega)) k)
  have hd : m d = k • 𝔫 := by
    funext i
    simp [hm, i.isLt]
  rw [← hd]
  exact hle d le_rfl

/-- **The trace inequality in one direction** ([Y] Lemma 6.4 (3)–(4)): if
`Z(𝔫^{(μ,j)}) = Tr 𝒯^j` for every `j ≥ 1`, `𝒯` a positive trace-class operator (the transfer
operator of the direction `μ`, `Tr 𝒯 < ∞` in the Hilbert basis `b`), then
`0 ≤ Z(𝔫^{(μ,k)}) ≤ Z(𝔫)^k`. -/
theorem toReal_tsum_enorm_inner_pow_apply_le_pow {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT : 0 ≤ T) (hfin : ∑' i, ‖inner ℂ (b i) (T (b i))‖ₑ ≠ ⊤) {k : ℕ} (hk : k ≠ 0) :
    (∑' i, ‖inner ℂ (b i) ((T ^ k) (b i))‖ₑ).toReal ≤
      (∑' i, ‖inner ℂ (b i) (T (b i))‖ₑ).toReal ^ k := by
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hfin)
    (ContinuousLinearMap.tsum_enorm_inner_pow_apply_le b hT hk)

end
