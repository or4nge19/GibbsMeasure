/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripDecay
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.PiProd

/-!
# Aliasing: sampling a function on the torus on the grid `(ℤ/N)^ι`

For a continuous `G` on the torus `(ℝ/ℤ)^ι` with summable Fourier coefficients `Ĝ`, the discrete
Fourier transform of its samples on a shifted `N`-grid is the sum of the aliases of `Ĝ`:

  `∑_{k ∈ (ℤ/N)^ι} e_{-x}(k/N + s) G(k/N + s) = N^{|ι|} ∑_{l ∈ ℤ^ι} Ĝ(x + N l) e_{N l}(s)`
  (`UnitAddTorus.sum_mFourier_mul_add_eq_card_mul_tsum`; unshifted:
  `UnitAddTorus.sum_mFourier_mul_eq_card_mul_tsum`; Riemann sums, `x = 0`:
  `UnitAddTorus.sum_add_eq_card_mul_tsum`),

the discrete Poisson summation formula, from the orthogonality of the characters of `(ℤ/N)^ι`
(`UnitAddTorus.sum_mFourier_toUnitAddTorus`).

**Exponential decay on the finite torus, uniformly in `N`.** If `‖Ĝ(m)‖ ≤ M e^{-a‖m‖}` (sup norm;
e.g. from `UnitAddTorus.norm_mFourierCoeff_le_of_strip_sup` with `a = 2πκ`), then for the minimal
representative `x` (`2|x_μ| ≤ N`) the lifts satisfy `‖x‖ + ‖l‖ ≤ ‖x + N l‖ + 1`
(`UnitAddTorus.norm_add_norm_le_norm_add_smul_add_one`), so the inverse discrete transform obeys
`‖N^{-|ι|} ∑_k e_{-x}(k/N) G(k/N)‖ ≤ M e^a (∑_l e^{-a‖l‖}) e^{-a‖x‖}`
(`UnitAddTorus.norm_inv_card_mul_sum_mFourier_mul_le`), and the Riemann sums converge
exponentially: `‖N^{-|ι|} ∑_k G(k/N + s) - Ĝ(0)‖ ≤ M (∑_l e^{-a‖l‖}) e^{-a(N-1)}`
(`UnitAddTorus.norm_inv_card_mul_sum_add_sub_le`).
-/

@[expose] public section

open Complex Real Finset

namespace UnitAddTorus

/-- `m - x ≡ 0 (mod N)` exactly when `m = x + N l`. -/
theorem intCast_sub_eq_zero_iff {ι : Type*} {N : ℕ} (m x : ι → ℤ) :
    (fun c ↦ (((m - x) c : ℤ) : ZMod N)) = 0 ↔ ∃ l : ι → ℤ, m = x + (N : ℤ) • l := by
  constructor
  · intro h
    have : ∀ c, ∃ l : ℤ, m c = x c + N * l := fun c ↦ by
      have hc := congrFun h c
      simp only [Pi.sub_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
      obtain ⟨l, hl⟩ := hc
      exact ⟨l, by linarith⟩
    choose l hl using this
    exact ⟨l, funext fun c ↦ by simp [hl c]⟩
  · rintro ⟨l, rfl⟩
    funext c
    simp

/-- The lifts of a minimal representative: if `2|x_μ| ≤ N` for every `μ`, then
`‖x‖ + ‖l‖ ≤ ‖x + N l‖ + 1` (sup norms). -/
theorem norm_add_norm_le_norm_add_smul_add_one {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    {x : ι → ℤ} (hx : ∀ μ, 2 * |x μ| ≤ N) (l : ι → ℤ) :
    ‖x‖ + ‖l‖ ≤ ‖x + (N : ℤ) • l‖ + 1 := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hxμ : ∀ μ, 2 * |(x μ : ℝ)| ≤ N := fun μ ↦ by exact_mod_cast hx μ
  have hcoord : ∀ μ, ‖(x + (N : ℤ) • l) μ‖ = |(x μ : ℝ) + N * l μ| := fun μ ↦ by
    simp [Int.norm_eq_abs]
  -- coordinatewise, the lift is longer: `|x_μ + N l_μ| ≥ N |l_μ| - |x_μ|`
  have hlow : ∀ μ, (N : ℝ) * |(l μ : ℝ)| - |(x μ : ℝ)| ≤ |(x μ : ℝ) + N * l μ| := fun μ ↦ by
    have := abs_sub_abs_le_abs_sub ((N : ℝ) * l μ) (-(x μ : ℝ))
    rw [abs_mul, abs_neg, Nat.abs_cast, sub_neg_eq_add, add_comm] at this
    exact this
  have hint : ∀ μ, l μ = 0 ∨ (1 : ℝ) ≤ |(l μ : ℝ)| := fun μ ↦ by
    rcases eq_or_ne (l μ) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h)
  have hxle : ‖x‖ ≤ ‖x + (N : ℤ) • l‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦ by
    refine le_trans ?_ (norm_le_pi_norm _ μ)
    rw [hcoord, Int.norm_eq_abs]
    rcases hint μ with h | h
    · simp [h]
    · nlinarith [hlow μ, hxμ μ, abs_nonneg (l μ : ℝ)]
  have hxN : 2 * ‖x‖ ≤ N := by
    have : ‖x‖ ≤ N / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
      rw [Int.norm_eq_abs]; linarith [hxμ μ]
    linarith
  have hl : ‖l‖ ≤ ‖x + (N : ℤ) • l‖ + 1 - ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun ν ↦ by
      rw [Int.norm_eq_abs]
      rcases hint ν with h | h
      · simp only [h, Int.cast_zero, abs_zero]; linarith
      · have h1 := norm_le_pi_norm (x + (N : ℤ) • l) ν
        rw [hcoord] at h1
        nlinarith [hlow ν, hxμ ν, mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 h)]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **Aliasing on a shifted grid**, the discrete Poisson summation formula on the torus:
`∑_k e_{-x}(k/N + s) G(k/N + s) = N^{|ι|} ∑_l Ĝ(x + N l) e_{N l}(s)`. -/
theorem hasSum_mFourierCoeff_mul_add (G : C(UnitAddTorus ι, ℂ))
    (hG : Summable (mFourierCoeff G)) (x : ι → ℤ) (s : UnitAddTorus ι) :
    HasSum (fun l : ι → ℤ ↦ (Fintype.card (ι → ZMod N) : ℂ) *
        (mFourierCoeff G (x + (N : ℤ) • l) * mFourier ((N : ℤ) • l) s))
      (∑ k : ι → ZMod N,
        mFourier (-x) (ZMod.toUnitAddTorus k + s) * G (ZMod.toUnitAddTorus k + s)) := by
  -- expand `G` in its Fourier series at each grid point
  have hk : ∀ k : ι → ZMod N, HasSum
      (fun m ↦ mFourierCoeff G m *
        (mFourier (m - x) (ZMod.toUnitAddTorus k) * mFourier (m - x) s))
      (mFourier (-x) (ZMod.toUnitAddTorus k + s) * G (ZMod.toUnitAddTorus k + s)) := fun k ↦ by
    have h := (hasSum_mFourier_series_apply_of_summable hG (ZMod.toUnitAddTorus k + s)).mul_left
      (mFourier (-x) (ZMod.toUnitAddTorus k + s))
    convert h using 2 with m
    rw [smul_eq_mul, ← mFourier_add_apply, sub_eq_add_neg, mFourier_add]
    ring
  have hsum := hasSum_sum (s := univ) fun k _ ↦ hk k
  -- orthogonality of the characters of `(ℤ/N)^ι`
  set f : (ι → ℤ) → ℂ := fun m ↦ if (fun c ↦ (((m - x) c : ℤ) : ZMod N)) = 0 then
    (Fintype.card (ι → ZMod N) : ℂ) * (mFourierCoeff G m * mFourier (m - x) s) else 0 with hf
  have horth : ∀ m : ι → ℤ, ∑ k : ι → ZMod N, mFourierCoeff G m *
      (mFourier (m - x) (ZMod.toUnitAddTorus k) * mFourier (m - x) s) = f m := fun m ↦ by
    rw [show (∑ k : ι → ZMod N, mFourierCoeff G m *
        (mFourier (m - x) (ZMod.toUnitAddTorus k) * mFourier (m - x) s)) =
        mFourierCoeff G m * mFourier (m - x) s *
          ∑ k : ι → ZMod N, mFourier (m - x) (ZMod.toUnitAddTorus k) by
      rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring]
    rw [sum_mFourier_toUnitAddTorus, hf]
    by_cases h : (fun c ↦ (((m - x) c : ℤ) : ZMod N)) = 0
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false, mul_zero]
  simp only [horth] at hsum
  -- the surviving terms are the aliases `x + N l`
  have hinj : Function.Injective fun l : ι → ℤ ↦ x + (N : ℤ) • l := fun l l' h ↦ by
    have := congrArg (· - x) h
    simp only [add_sub_cancel_left] at this
    exact smul_right_injective _ (Int.natCast_ne_zero.2 (NeZero.ne N)) this
  have halias := (hinj.hasSum_iff (f := f) fun m hm ↦ ite_eq_right fun h' ↦ by
    obtain ⟨l, hl⟩ := (intCast_sub_eq_zero_iff m x).1 h'
    exact hm ⟨l, hl.symm⟩).2 hsum
  have hfun : f ∘ (fun l : ι → ℤ ↦ x + (N : ℤ) • l) = fun l ↦ (Fintype.card (ι → ZMod N) : ℂ) *
      (mFourierCoeff G (x + (N : ℤ) • l) * mFourier ((N : ℤ) • l) s) := funext fun l ↦ by
    simp only [Function.comp_apply, hf]
    rw [ite_eq_left ((intCast_sub_eq_zero_iff _ x).2 ⟨l, rfl⟩), add_sub_cancel_left]
  rwa [hfun] at halias

theorem sum_mFourier_mul_add_eq_card_mul_tsum (G : C(UnitAddTorus ι, ℂ))
    (hG : Summable (mFourierCoeff G)) (x : ι → ℤ) (s : UnitAddTorus ι) :
    ∑ k : ι → ZMod N,
        mFourier (-x) (ZMod.toUnitAddTorus k + s) * G (ZMod.toUnitAddTorus k + s) =
      (Fintype.card (ι → ZMod N) : ℂ) *
        ∑' l : ι → ℤ, mFourierCoeff G (x + (N : ℤ) • l) * mFourier ((N : ℤ) • l) s := by
  rw [← (hasSum_mFourierCoeff_mul_add G hG x s).tsum_eq, tsum_mul_left]

/-- **Aliasing**: `∑_k e_{-x}(k/N) G(k/N) = N^{|ι|} ∑_l Ĝ(x + N l)`. -/
theorem sum_mFourier_mul_eq_card_mul_tsum (G : C(UnitAddTorus ι, ℂ))
    (hG : Summable (mFourierCoeff G)) (x : ι → ℤ) :
    ∑ k : ι → ZMod N, mFourier (-x) (ZMod.toUnitAddTorus k) * G (ZMod.toUnitAddTorus k) =
      (Fintype.card (ι → ZMod N) : ℂ) * ∑' l : ι → ℤ, mFourierCoeff G (x + (N : ℤ) • l) := by
  simpa [mFourier_zero_apply] using sum_mFourier_mul_add_eq_card_mul_tsum (N := N) G hG x 0

/-- **Riemann sums on a shifted grid**: `∑_k G(k/N + s) = N^{|ι|} ∑_l Ĝ(N l) e_{N l}(s)`. -/
theorem sum_add_eq_card_mul_tsum (G : C(UnitAddTorus ι, ℂ))
    (hG : Summable (mFourierCoeff G)) (s : UnitAddTorus ι) :
    ∑ k : ι → ZMod N, G (ZMod.toUnitAddTorus k + s) =
      (Fintype.card (ι → ZMod N) : ℂ) *
        ∑' l : ι → ℤ, mFourierCoeff G ((N : ℤ) • l) * mFourier ((N : ℤ) • l) s := by
  simpa [mFourier_zero] using sum_mFourier_mul_add_eq_card_mul_tsum (N := N) G hG 0 s

omit [DecidableEq ι] in
theorem summable_mFourierCoeff_of_le {G : C(UnitAddTorus ι, ℂ)} {a M : ℝ} (ha : 0 < a)
    (hG : ∀ m, ‖mFourierCoeff G m‖ ≤ M * rexp (-(a * ‖m‖))) : Summable (mFourierCoeff G) :=
  Summable.of_norm_bounded ((summable_exp_neg_mul_norm_int ha).mul_left M) hG

omit [DecidableEq ι] in
theorem nonneg_of_norm_mFourierCoeff_le {G : C(UnitAddTorus ι, ℂ)} {a M : ℝ}
    (hG : ∀ m, ‖mFourierCoeff G m‖ ≤ M * rexp (-(a * ‖m‖))) : 0 ≤ M := by
  by_contra h
  have := hG 0
  nlinarith [Real.exp_pos (-(a * ‖(0 : ι → ℤ)‖)), norm_nonneg (mFourierCoeff G 0)]

/-- **Exponential decay of the inverse discrete transform on the finite torus, uniformly in
`N`**: if `‖Ĝ(m)‖ ≤ M e^{-a‖m‖}` and `2|x_μ| ≤ N`, then
`‖N^{-|ι|} ∑_k e_{-x}(k/N) G(k/N)‖ ≤ M e^a (∑_l e^{-a‖l‖}) e^{-a‖x‖}`. -/
theorem norm_inv_card_mul_sum_mFourier_mul_le (G : C(UnitAddTorus ι, ℂ)) {a M : ℝ} (ha : 0 < a)
    (hG : ∀ m, ‖mFourierCoeff G m‖ ≤ M * rexp (-(a * ‖m‖))) {x : ι → ℤ}
    (hx : ∀ μ, 2 * |x μ| ≤ N) :
    ‖(Fintype.card (ι → ZMod N) : ℂ)⁻¹ *
        ∑ k : ι → ZMod N, mFourier (-x) (ZMod.toUnitAddTorus k) * G (ZMod.toUnitAddTorus k)‖ ≤
      M * (rexp a * ∑' l : ι → ℤ, rexp (-(a * ‖l‖))) * rexp (-(a * ‖x‖)) := by
  have hM := nonneg_of_norm_mFourierCoeff_le hG
  have hcard : (Fintype.card (ι → ZMod N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_mFourier_mul_eq_card_mul_tsum G (summable_mFourierCoeff_of_le ha hG) x,
    inv_mul_cancel_left₀ hcard]
  have hsum := ((summable_exp_neg_mul_norm_int (ι := ι) ha).hasSum.mul_left
    (M * rexp a * rexp (-(a * ‖x‖))))
  refine (tsum_of_norm_bounded hsum fun l ↦ ?_).trans_eq (by ring)
  refine (hG _).trans ?_
  rw [mul_assoc M, mul_assoc M, ← Real.exp_add, ← Real.exp_add]
  gcongr
  nlinarith [norm_add_norm_le_norm_add_smul_add_one hx l]

/-- **Exponential convergence of Riemann sums on a shifted grid**: if `‖Ĝ(m)‖ ≤ M e^{-a‖m‖}`,
then `‖N^{-|ι|} ∑_k G(k/N + s) - Ĝ(0)‖ ≤ M (∑_l e^{-a‖l‖}) e^{-a(N-1)}`. -/
theorem norm_inv_card_mul_sum_add_sub_le (G : C(UnitAddTorus ι, ℂ)) {a M : ℝ} (ha : 0 < a)
    (hG : ∀ m, ‖mFourierCoeff G m‖ ≤ M * rexp (-(a * ‖m‖))) (s : UnitAddTorus ι) :
    ‖(Fintype.card (ι → ZMod N) : ℂ)⁻¹ * ∑ k : ι → ZMod N, G (ZMod.toUnitAddTorus k + s) -
        mFourierCoeff G 0‖ ≤
      M * (∑' l : ι → ℤ, rexp (-(a * ‖l‖))) * rexp (-(a * (N - 1))) := by
  have hM := nonneg_of_norm_mFourierCoeff_le hG
  have hcard : (Fintype.card (ι → ZMod N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hGs := summable_mFourierCoeff_of_le ha hG
  set F : (ι → ℤ) → ℂ := fun l ↦ mFourierCoeff G ((N : ℤ) • l) * mFourier ((N : ℤ) • l) s
  have hF : Summable F := (hasSum_mFourierCoeff_mul_add (N := N) G hGs 0 s).summable.mul_left
    (Fintype.card (ι → ZMod N) : ℂ)⁻¹ |>.congr fun l ↦ by
      simp only [F, zero_add, inv_mul_cancel_left₀ hcard]
  rw [sum_add_eq_card_mul_tsum G hGs s, inv_mul_cancel_left₀ hcard, hF.tsum_eq_add_tsum_ite 0]
  have hF0 : F 0 = mFourierCoeff G 0 := by simp [F, mFourier_zero]
  rw [hF0, add_sub_cancel_left]
  have hsum := ((summable_exp_neg_mul_norm_int (ι := ι) ha).hasSum.mul_left
    (M * rexp (-(a * (N - 1)))))
  refine (tsum_of_norm_bounded hsum fun l ↦ ?_).trans_eq (by ring)
  split_ifs with hl
  · rw [norm_zero]; positivity
  · simp only [F, norm_mul, norm_mFourier_apply, mul_one]
    refine (hG _).trans ?_
    rw [mul_assoc M, ← Real.exp_add]
    gcongr
    have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))
    have h1 : (1 : ℝ) ≤ ‖l‖ := by
      obtain ⟨ν, hν⟩ := Function.ne_iff.1 hl
      refine le_trans ?_ (norm_le_pi_norm l ν)
      rw [Int.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hν
    have h2 : ‖(N : ℤ) • l‖ = N * ‖l‖ := by
      rw [norm_smul, Int.norm_natCast]
    rw [h2]
    nlinarith [mul_nonneg ha.le (mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 h1))]

end UnitAddTorus
