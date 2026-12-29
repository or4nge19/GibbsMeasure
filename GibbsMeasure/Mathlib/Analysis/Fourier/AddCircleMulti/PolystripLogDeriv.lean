/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripOscillation
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PartialDeriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Det
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.MomentumBlock
public import GibbsMeasure.Mathlib.Analysis.Matrix.AnalyticEntries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Periodic functions whose partial derivatives are holomorphic in a polystrip

A periodic function `F` on `ℝ^d` need not extend holomorphically; it suffices that its partial
derivatives do. Integration by parts (`UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt`) and the
contour shift of the derivative (`UnitAddTorus.norm_mFourierCoeff_le_of_polystrip_lt`) give the
Fourier decay of `F`, and absolute summation its oscillation. This is the form needed for
`F = log det D` along a periodic holomorphic family of invertible matrices: only the derivative
trace `tr (D⁻¹ ∂D)` is shifted into the complex domain, so no complex logarithm is chosen there.

* `UnitAddTorus.norm_mFourierCoeff_le_of_hasDerivAt_polystrip`: if `∂_ν F` extends to a
  `1`-periodic `G`, holomorphic and bounded by `M` on `|Im w_μ| < κ`, then for `m_ν ≠ 0`,
  `‖F̂(m)‖ ≤ M / (2π |m_ν|) e^{-2πκ ‖m‖₁}`;
* `UnitAddTorus.norm_sub_le_of_norm_mFourierCoeff_le`: geometric coefficient decay
  `‖ĝ(m)‖ ≤ A ∏ q^{|m_i|}` (`m ≠ 0`) bounds the oscillation by `2A [((1 + q)/(1 - q))^d - 1]`;
* `UnitAddTorus.norm_sub_le_of_hasDerivAt_polystrip` and the `2π`-periodic forms
  `Complex.norm_mFourierCoeff_le_of_hasDerivAt_two_pi_polystrip`,
  `Complex.norm_sub_le_of_hasDerivAt_two_pi_polystrip`: with every partial derivative bounded by
  `B` on `|Im θ_μ| < τ`, `‖F̂(m)‖ ≤ B / |m_ν| e^{-τ ‖m‖₁}` and
  `‖F θ - F θ'‖ ≤ 2B [((1 + e^{-τ})/(1 - e^{-τ}))^d - 1]`;
* `Complex.norm_log_sub_log_le_of_two_pi_polystrip`: the same for `F = log δ` of a periodic
  function `δ` analytic and nonvanishing on the polystrip, real-slit at real points, with
  `|∂_ν δ / δ| ≤ B`;
* `Matrix.fderiv_det_apply_single_eq`, `Matrix.norm_fderiv_det_apply_single_le` (Jacobi):
  `∂_ν det D = det D · tr (D⁻¹ ∂_ν D)` and `|tr (D⁻¹ ∂_ν D)| ≤ |ι| ‖D⁻¹‖ ‖∂_ν D‖` in the `L²`
  operator norm; `Matrix.norm_log_det_sub_le_of_two_pi_polystrip` and
  `Matrix.norm_mFourierCoeff_log_det_le_of_two_pi_polystrip`: for a periodic analytic family of
  invertible matrices with `‖D⁻¹‖ ≤ g` and `‖∂_ν D‖ ≤ δ` on the polystrip, the bounds above hold
  with `B = |ι| g δ`.

Searched (pin `d13f23b7`): Mathlib's `Mathlib/Analysis/Fourier/AddCircleMulti.lean` has no
derivative or strip estimate; the carrier's `PolystripOscillation` (bound on the function itself),
`TwistSum` (`r`-th derivative in a one-variable strip, decay in `‖m‖_∞` only), `PartialDeriv`
(integration by parts), `Deriv/Det` (Jacobi), `Matrix/AnalyticEntries` and
`Matrix.norm_trace_le_card_mul_l2_opNorm` (`FiniteAbelian/MomentumBlock`) are consumed.

## References

* QED3.tex 31a47c5 (`QED3/QED3.tex` of the paper host), proof of `prop:term-block-twist`,
  L14761–14781: the derivative trace, its periodicity, and `|F̂(m)| ≤ 8 g₁ C_K' ℓ² e^{-c_τ ℓ|m|₁}`
  by integration by parts and the contour shift of the derivative trace.
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

/-- A function invariant under the shifts by `c` along each coordinate is invariant under every
integer combination of them. -/
theorem apply_add_zsmul_single_eq {ι R E : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup R]
    (f : (ι → R) → E) (c : R) (hper : ∀ μ y, f (y + Pi.single μ c) = f y) (y : ι → R)
    (k : ι → ℤ) : f (y + fun i ↦ k i • c) = f y := by
  have := Fintype.ofFinite ι
  have hPk : Function.Periodic f (∑ μ, k μ • Pi.single μ c) :=
    Finset.sum_induction _ (fun a ↦ Function.Periodic f a) (fun a b ha hb ↦ ha.add_period hb)
      (fun w ↦ by simp) fun μ _ ↦
        (show Function.Periodic f (Pi.single μ c) from hper μ).zsmul (k μ)
  have hk : (∑ μ, k μ • Pi.single μ c) = fun i ↦ k i • c := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hk]
  exact hPk y

/-- A `1`-periodic function on `ℂ^d` restricted to real points is `ℤ^d`-periodic. -/
theorem Complex.apply_ofReal_add_intCast {d : ℕ} {G : (Fin d → ℂ) → ℂ}
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w) (y : Fin d → ℝ) (k : Fin d → ℤ) :
    G (fun i ↦ ((y + fun i ↦ (k i : ℝ)) i : ℂ)) = G fun i ↦ (y i : ℂ) := by
  have h := apply_add_zsmul_single_eq G 1 hper (fun i ↦ (y i : ℂ)) k
  refine Eq.trans ?_ h
  congr 1
  funext i
  simp

/-- Real points commute with `Function.update`. -/
theorem Complex.ofReal_update {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (ν : ι) (t : ℝ) :
    (fun i ↦ (Function.update y ν t i : ℂ)) = Function.update (fun i ↦ (y i : ℂ)) ν (t : ℂ) :=
  funext fun j ↦ Function.apply_update (fun _ ↦ Complex.ofReal) y ν t j

namespace UnitAddTorus

/-- **Fourier decay from a holomorphic partial derivative in an open polystrip**: if `F` on
`ℝ^{n+1}` is continuous and `ℤ^{n+1}`-periodic, and `∂_ν F` extends to a `1`-periodic `G`,
holomorphic and bounded by `M` on the open polystrip `|Im w_μ| < κ`, then for `m_ν ≠ 0`,
`‖F̂(m)‖ ≤ M / (2π |m_ν|) e^{-2πκ ∑_i |m_i|}`. -/
theorem norm_mFourierCoeff_le_of_hasDerivAt_polystrip {n : ℕ} (ν : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℂ} (hFc : Continuous F)
    (hFper : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ), F (y + fun i ↦ (k i : ℝ)) = F y)
    {G : (Fin (n + 1) → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 < κ)
    (hF : ∀ y, HasDerivAt (fun t : ℝ ↦ F (Function.update y ν t)) (G fun i ↦ y i) (y ν))
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < κ})
    (hM : ∀ w, (∀ μ, |(w μ).im| < κ) → ‖G w‖ ≤ M) {m : Fin (n + 1) → ℤ} (hm : m ν ≠ 0) :
    ‖mFourierCoeff (descend F) m‖ ≤
      M / (2 * π * |(m ν : ℝ)|) * rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)) := by
  set G₀ : (Fin (n + 1) → ℝ) → ℂ := fun y ↦ G fun i ↦ y i
  have hG₀per : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ),
      G₀ (y + fun i ↦ (k i : ℝ)) = G₀ y := fun y k ↦ Complex.apply_ofReal_add_intCast hper y k
  have hG₀c : Continuous G₀ :=
    hd.continuousOn.comp_continuous (by fun_prop) fun x μ ↦ by simpa using hκ
  have hgG : ∀ y, descend G₀ (fun i ↦ (y i : UnitAddCircle)) = G₀ y := descend_coe hG₀per
  have hibp := mFourierCoeff_eq_mul_of_hasDerivAt ν (continuous_descend hFper hFc)
    (continuous_descend hG₀per hG₀c) (descend_coe hFper) hgG hF m
  have hs := norm_mFourierCoeff_le_of_polystrip_lt hκ hgG hper hd hM m
  rw [hibp, norm_mul] at hs
  have hc : ‖2 * (π : ℂ) * I * (m ν : ℂ)‖ = 2 * π * |(m ν : ℝ)| := by
    simp [abs_of_pos pi_pos]
  rw [hc] at hs
  have hpos : 0 < 2 * π * |(m ν : ℝ)| := by
    have : (0 : ℝ) < |(m ν : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact hs

/-- **The oscillation from geometric coefficient decay**: if `g` is continuous on the torus
`(ℝ/ℤ)^d` and `‖ĝ(m)‖ ≤ A ∏_i q^{|m_i|}` for `m ≠ 0`, with `A ≥ 0` and `0 ≤ q < 1`, then
`‖g x - g y‖ ≤ 2A [((1 + q)/(1 - q))^d - 1]`. -/
theorem norm_sub_le_of_norm_mFourierCoeff_le {d : ℕ} {g : UnitAddTorus (Fin d) → ℂ}
    (hg : Continuous g) {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcoef : ∀ m, m ≠ 0 → ‖mFourierCoeff g m‖ ≤ A * ∏ i, q ^ (m i).natAbs)
    (x y : UnitAddTorus (Fin d)) :
    ‖g x - g y‖ ≤ 2 * A * (((1 + q) / (1 - q)) ^ d - 1) := by
  set w : (Fin d → ℤ) → ℝ := fun m ↦ ∏ i, q ^ (m i).natAbs
  have hw0 : ∀ m, 0 ≤ w m := fun m ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg hq0 _
  have hw : HasSum w (((1 + q) / (1 - q)) ^ d) :=
    hasSum_fin_prod (hasSum_pow_natAbs hq0 hq1) (fun k ↦ pow_nonneg hq0 _) d
  have hbd : ∀ m, ‖mFourierCoeff g m‖ ≤
      (if m = 0 then ‖mFourierCoeff g 0‖ else 0) + A * w m := fun m ↦ by
    split_ifs with hm
    · subst hm
      linarith [mul_nonneg hA (hw0 0)]
    · rw [zero_add]
      exact hcoef m hm
  have hsum : Summable (mFourierCoeff g) :=
    Summable.of_norm_bounded ((hasSum_ite_eq (0 : Fin d → ℤ)
      ‖mFourierCoeff g 0‖).summable.add (hw.summable.mul_left A)) hbd
  set gc : C(UnitAddTorus (Fin d), ℂ) := ⟨g, hg⟩
  have hx := hasSum_mFourier_series_apply_of_summable (f := gc) hsum x
  have hy := hasSum_mFourier_series_apply_of_summable (f := gc) hsum y
  have hb : HasSum (fun m ↦ if m = 0 then 0 else 2 * A * w m)
      (2 * A * (((1 + q) / (1 - q)) ^ d - 1)) := by
    convert hasSum_ite_sub_hasSum (hw.mul_left (2 * A)) 0 using 1
    simp [w]
    ring
  refine (hx.sub hy).norm_le_of_bounded hb fun m ↦ ?_
  split_ifs with hm
  · subst hm
    simp [mFourier_zero]
  · rw [← smul_sub, norm_smul]
    have h2 : ‖mFourier m x - mFourier m y‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mFourier_apply, norm_mFourier_apply]
      norm_num
    calc _ ≤ A * w m * 2 :=
          mul_le_mul (hcoef m hm) h2 (norm_nonneg _) ((norm_nonneg _).trans (hcoef m hm))
      _ = 2 * A * w m := by ring

/-- `e^{-2πκ ∑_i |m_i|} = ∏_i (e^{-2πκ})^{|m_i|}`. -/
theorem exp_neg_two_pi_mul_sum_abs_eq_prod {d : ℕ} (κ : ℝ) (m : Fin d → ℤ) :
    rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)) = ∏ i, rexp (-(2 * π * κ)) ^ (m i).natAbs := by
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
  ring_nf

/-- **The oscillation of a periodic function whose partial derivatives are holomorphic in an
open polystrip**: if `F` on `ℝ^{n+1}` is continuous and `ℤ^{n+1}`-periodic, and every partial
derivative `∂_ν F` extends to a `1`-periodic `G_ν`, holomorphic and bounded by `M` on
`|Im w_μ| < κ`, then, with `q = e^{-2πκ}`, `‖F x - F y‖ ≤ (M/π) [((1 + q)/(1 - q))^{n+1} - 1]`. -/
theorem norm_sub_le_of_hasDerivAt_polystrip {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ}
    (hFc : Continuous F)
    (hFper : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ), F (y + fun i ↦ (k i : ℝ)) = F y)
    {G : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 < κ)
    (hF : ∀ ν y, HasDerivAt (fun t : ℝ ↦ F (Function.update y ν t)) (G ν fun i ↦ y i) (y ν))
    (hper : ∀ ν μ w, G ν (w + Pi.single μ 1) = G ν w)
    (hd : ∀ ν, DifferentiableOn ℂ (G ν) {w | ∀ μ, |(w μ).im| < κ})
    (hM : ∀ ν w, (∀ μ, |(w μ).im| < κ) → ‖G ν w‖ ≤ M) (x y : Fin (n + 1) → ℝ) :
    ‖F x - F y‖ ≤
      M / π * (((1 + rexp (-(2 * π * κ))) / (1 - rexp (-(2 * π * κ)))) ^ (n + 1) - 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 fun μ ↦ by simpa using hκ)
  have hq1 : rexp (-(2 * π * κ)) < 1 := Real.exp_lt_one_iff.2 (by have := pi_pos; nlinarith)
  have hcoef : ∀ m : Fin (n + 1) → ℤ, m ≠ 0 → ‖mFourierCoeff (descend F) m‖ ≤
      M / (2 * π) * ∏ i, rexp (-(2 * π * κ)) ^ (m i).natAbs := fun m hm ↦ by
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 hm
    have h := norm_mFourierCoeff_le_of_hasDerivAt_polystrip ν hFc hFper hκ (hF ν) (hper ν)
      (hd ν) (hM ν) hν
    rw [exp_neg_two_pi_mul_sum_abs_eq_prod] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (Real.exp_pos _).le _))
    have h1 : (1 : ℝ) ≤ |(m ν : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hν
    exact div_le_div_of_nonneg_left hM0 (by positivity) (by nlinarith [pi_pos])
  have h := norm_sub_le_of_norm_mFourierCoeff_le (continuous_descend hFper hFc)
    (div_nonneg hM0 two_pi_pos.le) (Real.exp_pos _).le hq1 hcoef
    (fun i ↦ (x i : UnitAddCircle)) (fun i ↦ (y i : UnitAddCircle))
  rw [descend_coe hFper, descend_coe hFper] at h
  refine h.trans_eq ?_
  field_simp

end UnitAddTorus

namespace Complex

/-- The `2π`-rescaling of a real point commutes with `Function.update`. -/
theorem two_pi_mul_update {ι : Type*} [DecidableEq ι] (y : ι → ℝ) (ν : ι) (t : ℝ) :
    (fun i ↦ 2 * π * Function.update y ν t i) =
      Function.update (fun i ↦ 2 * π * y i) ν (2 * π * t) :=
  funext fun j ↦ Function.apply_update (fun _ x ↦ 2 * π * x) y ν t j

/-- The rescaled data of a `2π`-periodic function and its partial derivatives, for the
`1`-periodic statements: `F̃(x) = F(2πx)` and `G̃_ν(w) = 2π G_ν(2πw)`. -/
theorem hasDerivAt_two_pi_rescale {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ}
    {G : (Fin (n + 1) → ℂ) → ℂ} {ν : Fin (n + 1)}
    (hF : ∀ y, HasDerivAt (fun t : ℝ ↦ F (Function.update y ν t)) (G fun i ↦ y i) (y ν))
    (y : Fin (n + 1) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ F fun i ↦ 2 * π * Function.update y ν t i)
      (2 * π * G ((2 * π : ℂ) • fun i ↦ (y i : ℂ))) (y ν) := by
  have h := hF (fun i ↦ 2 * π * y i)
  have hs : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) (y ν) := by
    simpa using (hasDerivAt_id (y ν)).const_mul (2 * π)
  have hc := h.scomp (y ν) hs
  have hpt : ((2 * π : ℂ) • fun i ↦ (y i : ℂ)) = fun i ↦ ((2 * π * y i : ℝ) : ℂ) := by
    funext i
    simp
  rw [hpt]
  convert hc using 1
  · funext t
    simp only [Function.comp_apply, two_pi_mul_update]
  · simp

/-- **Fourier decay of a `2π`-periodic function from holomorphic partial derivatives**: if `F`
on `ℝ^{n+1}` is continuous and `2π`-periodic in every variable, and `∂_ν F` extends to a
`2π`-periodic `G`, holomorphic and bounded by `B` on `|Im θ_μ| < τ`, then the Fourier
coefficients `F̂(m) = (2π)^{-(n+1)} ∫_{[0,2π]^{n+1}} F(θ) e^{-i m·θ} dθ` obey
`‖F̂(m)‖ ≤ B / |m_ν| e^{-τ ∑_i |m_i|}` for `m_ν ≠ 0`. -/
theorem norm_mFourierCoeff_le_of_hasDerivAt_two_pi_polystrip {n : ℕ} (ν : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℂ} (hFc : Continuous F)
    (hFper : ∀ μ y, F (y + Pi.single μ (2 * π)) = F y)
    {G : (Fin (n + 1) → ℂ) → ℂ} {τ B : ℝ} (hτ : 0 < τ)
    (hF : ∀ y, HasDerivAt (fun t : ℝ ↦ F (Function.update y ν t)) (G fun i ↦ y i) (y ν))
    (hper : ∀ μ w, G (w + Pi.single μ (2 * π : ℂ)) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < τ})
    (hB : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖G w‖ ≤ B) {m : Fin (n + 1) → ℤ} (hm : m ν ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff (UnitAddTorus.descend fun x ↦ F fun i ↦ 2 * π * x i) m‖ ≤
      B / |(m ν : ℝ)| * rexp (-(τ * ∑ i, |(m i : ℝ)|)) := by
  have h2π : (0 : ℝ) < 2 * π := two_pi_pos
  have hstrip : ∀ w : Fin (n + 1) → ℂ, (∀ μ, |(w μ).im| < τ / (2 * π)) →
      ∀ μ, |(((2 * π : ℂ) • w) μ).im| < τ := fun w hw μ ↦ by
    have := hw μ
    rw [lt_div_iff₀ h2π] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (2 * (π : ℂ) * w μ).im = 2 * π * (w μ).im by simp, abs_mul, abs_of_pos h2π]
    linarith
  have hFper' : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ),
      (fun x : Fin (n + 1) → ℝ ↦ F fun i ↦ 2 * π * x i) (y + fun i ↦ (k i : ℝ)) =
        F fun i ↦ 2 * π * y i := fun y k ↦ by
    have h := apply_add_zsmul_single_eq F (2 * π) hFper (fun i ↦ 2 * π * y i) k
    refine Eq.trans (congrArg F ?_) h
    funext i
    simp only [Pi.add_apply, zsmul_eq_mul]
    ring
  have h := UnitAddTorus.norm_mFourierCoeff_le_of_hasDerivAt_polystrip ν
    (F := fun x ↦ F fun i ↦ 2 * π * x i)
    (G := fun w ↦ 2 * π * G ((2 * π : ℂ) • w)) (κ := τ / (2 * π)) (M := 2 * π * B)
    (hFc.comp (by fun_prop)) hFper' (div_pos hτ h2π) (hasDerivAt_two_pi_rescale hF)
    (fun μ w ↦ by rw [smul_add, ← Pi.single_smul', smul_eq_mul, mul_one, hper])
    ((differentiableOn_const _).mul (hd.comp (by fun_prop) fun w hw ↦ hstrip w hw))
    (fun w hw ↦ by
      rw [norm_mul, show ‖(2 * π : ℂ)‖ = 2 * π by simp [abs_of_pos pi_pos]]
      exact mul_le_mul_of_nonneg_left (hB _ (hstrip w hw)) h2π.le) hm
  refine h.trans_eq ?_
  rw [show 2 * π * (τ / (2 * π)) = τ by field_simp]
  have : (0 : ℝ) < |(m ν : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  field_simp

/-- **The oscillation of a `2π`-periodic function whose partial derivatives are holomorphic in
an open polystrip**: if `F` on `ℝ^{n+1}` is continuous and `2π`-periodic in every variable, and
every `∂_ν F` extends to a `2π`-periodic `G_ν`, holomorphic and bounded by `B` on
`|Im θ_μ| < τ`, then `‖F θ - F θ'‖ ≤ 2B [((1 + e^{-τ})/(1 - e^{-τ}))^{n+1} - 1]`. -/
theorem norm_sub_le_of_hasDerivAt_two_pi_polystrip {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ}
    (hFc : Continuous F) (hFper : ∀ μ y, F (y + Pi.single μ (2 * π)) = F y)
    {G : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℂ} {τ B : ℝ} (hτ : 0 < τ)
    (hF : ∀ ν y, HasDerivAt (fun t : ℝ ↦ F (Function.update y ν t)) (G ν fun i ↦ y i) (y ν))
    (hper : ∀ ν μ w, G ν (w + Pi.single μ (2 * π : ℂ)) = G ν w)
    (hd : ∀ ν, DifferentiableOn ℂ (G ν) {w | ∀ μ, |(w μ).im| < τ})
    (hB : ∀ ν w, (∀ μ, |(w μ).im| < τ) → ‖G ν w‖ ≤ B) (θ θ' : Fin (n + 1) → ℝ) :
    ‖F θ - F θ'‖ ≤ 2 * B * (((1 + rexp (-τ)) / (1 - rexp (-τ))) ^ (n + 1) - 1) := by
  have h2π : (0 : ℝ) < 2 * π := two_pi_pos
  have hstrip : ∀ w : Fin (n + 1) → ℂ, (∀ μ, |(w μ).im| < τ / (2 * π)) →
      ∀ μ, |(((2 * π : ℂ) • w) μ).im| < τ := fun w hw μ ↦ by
    have := hw μ
    rw [lt_div_iff₀ h2π] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (2 * (π : ℂ) * w μ).im = 2 * π * (w μ).im by simp, abs_mul, abs_of_pos h2π]
    linarith
  have hFper' : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ),
      (fun x : Fin (n + 1) → ℝ ↦ F fun i ↦ 2 * π * x i) (y + fun i ↦ (k i : ℝ)) =
        F fun i ↦ 2 * π * y i := fun y k ↦ by
    have h := apply_add_zsmul_single_eq F (2 * π) hFper (fun i ↦ 2 * π * y i) k
    refine Eq.trans (congrArg F ?_) h
    funext i
    simp only [Pi.add_apply, zsmul_eq_mul]
    ring
  have h := UnitAddTorus.norm_sub_le_of_hasDerivAt_polystrip
    (F := fun x ↦ F fun i ↦ 2 * π * x i)
    (G := fun ν w ↦ 2 * π * G ν ((2 * π : ℂ) • w)) (κ := τ / (2 * π)) (M := 2 * π * B)
    (hFc.comp (by fun_prop)) hFper' (div_pos hτ h2π)
    (fun ν ↦ hasDerivAt_two_pi_rescale (hF ν))
    (fun ν μ w ↦ by rw [smul_add, ← Pi.single_smul', smul_eq_mul, mul_one, hper])
    (fun ν ↦ (differentiableOn_const _).mul
      ((hd ν).comp (by fun_prop) fun w hw ↦ hstrip w hw))
    (fun ν w hw ↦ by
      rw [norm_mul, show ‖(2 * π : ℂ)‖ = 2 * π by simp [abs_of_pos pi_pos]]
      exact mul_le_mul_of_nonneg_left (hB ν _ (hstrip w hw)) h2π.le)
    (fun i ↦ θ i / (2 * π)) (fun i ↦ θ' i / (2 * π))
  rw [show 2 * π * (τ / (2 * π)) = τ by field_simp] at h
  have hθ : ∀ θ : Fin (n + 1) → ℝ, (fun i ↦ 2 * π * (θ i / (2 * π))) = θ := fun θ ↦ by
    funext i
    field_simp
  simp only [hθ] at h
  refine h.trans_eq ?_
  field_simp

/-- **The oscillation of `log δ`** for `δ` analytic on the open polystrip `|Im θ_μ| < τ`,
nonvanishing there, `2π`-periodic in every variable and in the slit plane at real points, with
`|∂_ν δ / δ| ≤ B` on the polystrip: for real `θ, θ'`,
`‖log δ(θ) - log δ(θ')‖ ≤ 2B [((1 + e^{-τ})/(1 - e^{-τ}))^{n+1} - 1]`. Only the logarithmic
derivative is continued into the polystrip; no complex logarithm is chosen there. -/
theorem norm_log_sub_log_le_of_two_pi_polystrip {n : ℕ} {δ : (Fin (n + 1) → ℂ) → ℂ}
    {τ B : ℝ} (hτ : 0 < τ) (hδ : AnalyticOnNhd ℂ δ {w | ∀ μ, |(w μ).im| < τ})
    (hδ0 : ∀ w, (∀ μ, |(w μ).im| < τ) → δ w ≠ 0)
    (hslit : ∀ θ : Fin (n + 1) → ℝ, δ (fun i ↦ θ i) ∈ slitPlane)
    (hper : ∀ μ w, δ (w + Pi.single μ (2 * π : ℂ)) = δ w)
    (hB : ∀ ν w, (∀ μ, |(w μ).im| < τ) → ‖fderiv ℂ δ w (Pi.single ν 1)‖ ≤ B * ‖δ w‖)
    (θ θ' : Fin (n + 1) → ℝ) :
    ‖log (δ fun i ↦ θ i) - log (δ fun i ↦ θ' i)‖ ≤
      2 * B * (((1 + rexp (-τ)) / (1 - rexp (-τ))) ^ (n + 1) - 1) := by
  have hreal : ∀ θ : Fin (n + 1) → ℝ, ∀ μ, |((fun i ↦ (θ i : ℂ)) μ).im| < τ := fun θ μ ↦ by
    simpa using hτ
  refine norm_sub_le_of_hasDerivAt_two_pi_polystrip (F := fun θ ↦ log (δ fun i ↦ θ i))
    (G := fun ν w ↦ fderiv ℂ δ w (Pi.single ν 1) / δ w) ?_ ?_ hτ ?_ ?_ ?_ ?_ θ θ'
  · exact ((hδ.continuousOn.comp_continuous (by fun_prop) hreal)).clog hslit
  · intro μ y
    rw [← hper μ (fun i ↦ (y i : ℂ))]
    congr 2
    funext i
    simp [Pi.single_apply, apply_ite]
  · intro ν y
    have hda : HasFDerivAt δ (fderiv ℂ δ fun i ↦ (y i : ℂ)) (Function.update
        (fun i ↦ (y i : ℂ)) ν ((y ν : ℝ) : ℂ)) := by
      rw [Function.update_eq_self]
      exact (hδ _ (hreal y)).differentiableAt.hasFDerivAt
    have hc := (hda.comp_hasDerivAt ((y ν : ℝ) : ℂ) (hasDerivAt_update _ ν _)).clog
      (by rw [Function.comp_apply, Function.update_eq_self]; exact hslit y)
    have hr := hc.comp_ofReal
    rw [Function.comp_apply, Function.update_eq_self] at hr
    convert hr using 2 with t
    simp only [Function.comp_apply, Complex.ofReal_update]
  · intro ν μ w
    have hf : (fun x ↦ δ (x + Pi.single μ (2 * π : ℂ))) = δ := funext (hper μ)
    rw [hper, ← fderiv_comp_add_right, hf]
  · intro ν
    have hfd := (hδ.fderiv (𝕜 := ℂ)).differentiableOn
    simp only [div_eq_mul_inv]
    exact (hfd.clm_apply (differentiableOn_const _)).fun_mul (hδ.differentiableOn.fun_inv hδ0)
  · intro ν w hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hδ0 w hw))]
    exact hB ν w hw

/-- **Fourier decay of `log δ`** under the hypotheses of
`Complex.norm_log_sub_log_le_of_two_pi_polystrip`: for `m_ν ≠ 0`, the Fourier coefficients of
`θ ↦ log δ(θ)` (period `2π`) obey `‖(log δ)^(m)‖ ≤ B / |m_ν| e^{-τ ∑_i |m_i|}`. -/
theorem norm_mFourierCoeff_log_le_of_two_pi_polystrip {n : ℕ} (ν : Fin (n + 1))
    {δ : (Fin (n + 1) → ℂ) → ℂ} {τ B : ℝ} (hτ : 0 < τ)
    (hδ : AnalyticOnNhd ℂ δ {w | ∀ μ, |(w μ).im| < τ})
    (hδ0 : ∀ w, (∀ μ, |(w μ).im| < τ) → δ w ≠ 0)
    (hslit : ∀ θ : Fin (n + 1) → ℝ, δ (fun i ↦ θ i) ∈ slitPlane)
    (hper : ∀ μ w, δ (w + Pi.single μ (2 * π : ℂ)) = δ w)
    (hB : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖fderiv ℂ δ w (Pi.single ν 1)‖ ≤ B * ‖δ w‖)
    {m : Fin (n + 1) → ℤ} (hm : m ν ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff
        (UnitAddTorus.descend fun x ↦ log (δ fun i ↦ ((2 * π * x i : ℝ) : ℂ))) m‖ ≤
      B / |(m ν : ℝ)| * rexp (-(τ * ∑ i, |(m i : ℝ)|)) := by
  have hreal : ∀ θ : Fin (n + 1) → ℝ, ∀ μ, |((fun i ↦ (θ i : ℂ)) μ).im| < τ := fun θ μ ↦ by
    simpa using hτ
  refine norm_mFourierCoeff_le_of_hasDerivAt_two_pi_polystrip ν
    (F := fun θ ↦ log (δ fun i ↦ θ i))
    (G := fun w ↦ fderiv ℂ δ w (Pi.single ν 1) / δ w) ?_ ?_ hτ ?_ ?_ ?_ ?_ hm
  · exact ((hδ.continuousOn.comp_continuous (by fun_prop) hreal)).clog hslit
  · intro μ y
    rw [← hper μ (fun i ↦ (y i : ℂ))]
    congr 2
    funext i
    simp [Pi.single_apply, apply_ite]
  · intro y
    have hda : HasFDerivAt δ (fderiv ℂ δ fun i ↦ (y i : ℂ)) (Function.update
        (fun i ↦ (y i : ℂ)) ν ((y ν : ℝ) : ℂ)) := by
      rw [Function.update_eq_self]
      exact (hδ _ (hreal y)).differentiableAt.hasFDerivAt
    have hc := (hda.comp_hasDerivAt ((y ν : ℝ) : ℂ) (hasDerivAt_update _ ν _)).clog
      (by rw [Function.comp_apply, Function.update_eq_self]; exact hslit y)
    have hr := hc.comp_ofReal
    rw [Function.comp_apply, Function.update_eq_self] at hr
    convert hr using 2 with t
    simp only [Function.comp_apply, Complex.ofReal_update]
  · intro μ w
    have hf : (fun x ↦ δ (x + Pi.single μ (2 * π : ℂ))) = δ := funext (hper μ)
    rw [hper, ← fderiv_comp_add_right, hf]
  · have hfd := (hδ.fderiv (𝕜 := ℂ)).differentiableOn
    simp only [div_eq_mul_inv]
    exact (hfd.clm_apply (differentiableOn_const _)).fun_mul (hδ.differentiableOn.fun_inv hδ0)
  · intro w hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hδ0 w hw))]
    exact hB w hw

end Complex

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Jacobi's formula for a partial derivative**: if `det ∘ D` is differentiable at `w`, `D` has
the partial derivative `D'` along `ν` at `w` and `det D(w) ≠ 0`, then
`∂_ν det D(w) = det D(w) · tr (D(w)⁻¹ D')`. -/
theorem fderiv_det_apply_single_eq {n : ℕ} {D : (Fin (n + 1) → ℂ) → Matrix ι ι ℂ}
    {w : Fin (n + 1) → ℂ} (ν : Fin (n + 1))
    (hδ : DifferentiableAt ℂ (fun w ↦ (D w).det) w) {D' : Matrix ι ι ℂ}
    (hD' : HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) D' (w ν))
    (hdet : (D w).det ≠ 0) :
    fderiv ℂ (fun w ↦ (D w).det) w (Pi.single ν 1) = (D w).det * ((D w)⁻¹ * D').trace := by
  have h1 : HasFDerivAt (fun w ↦ (D w).det) (fderiv ℂ (fun w ↦ (D w).det) w)
      (Function.update w ν (w ν)) := by
    rw [Function.update_eq_self]
    exact hδ.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (w ν) (hasDerivAt_update w ν (w ν))
  have h3 := hD'.matrix_det_of_isUnit (by
    simp only [Function.update_eq_self]
    exact isUnit_iff_ne_zero.2 hdet)
  simp only [Function.update_eq_self] at h3
  exact h2.unique h3

/-- **The derivative trace bound**: under the hypotheses of `fderiv_det_apply_single_eq`,
`|∂_ν det D(w)| ≤ |ι| ‖D(w)⁻¹‖ ‖D'‖ |det D(w)|` (`|tr (D⁻¹ D')| ≤ |ι| ‖D⁻¹ D'‖`). -/
theorem norm_fderiv_det_apply_single_le {n : ℕ} {D : (Fin (n + 1) → ℂ) → Matrix ι ι ℂ}
    {w : Fin (n + 1) → ℂ} (ν : Fin (n + 1))
    (hδ : DifferentiableAt ℂ (fun w ↦ (D w).det) w) {D' : Matrix ι ι ℂ}
    (hD' : HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) D' (w ν))
    (hdet : (D w).det ≠ 0) :
    ‖fderiv ℂ (fun w ↦ (D w).det) w (Pi.single ν 1)‖ ≤
      Fintype.card ι * ‖(D w)⁻¹‖ * ‖D'‖ * ‖(D w).det‖ := by
  rw [fderiv_det_apply_single_eq ν hδ hD' hdet, norm_mul, mul_comm, mul_assoc _ ‖(D w)⁻¹‖]
  exact mul_le_mul_of_nonneg_right ((norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))) (norm_nonneg _)

/-- The derivative-trace bound on the polystrip from `‖D⁻¹‖ ≤ g` and `‖∂_ν D‖ ≤ δ`. -/
theorem norm_fderiv_det_le_of_polystrip {n : ℕ} {D : (Fin (n + 1) → ℂ) → Matrix ι ι ℂ}
    {D' : Fin (n + 1) → (Fin (n + 1) → ℂ) → Matrix ι ι ℂ} {τ g δ : ℝ}
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) {w | ∀ μ, |(w μ).im| < τ})
    (hdet : ∀ w, (∀ μ, |(w μ).im| < τ) → (D w).det ≠ 0)
    (hD' : ∀ ν w, (∀ μ, |(w μ).im| < τ) →
      HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) (D' ν w) (w ν))
    (hg : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖(D w)⁻¹‖ ≤ g)
    (hδ : ∀ ν w, (∀ μ, |(w μ).im| < τ) → ‖D' ν w‖ ≤ δ) (ν : Fin (n + 1))
    (w : Fin (n + 1) → ℂ) (hw : ∀ μ, |(w μ).im| < τ) :
    ‖fderiv ℂ (fun w ↦ (D w).det) w (Pi.single ν 1)‖ ≤
      Fintype.card ι * g * δ * ‖(D w).det‖ := by
  refine (norm_fderiv_det_apply_single_le ν ((analyticOnNhd_det hD) w hw).differentiableAt
    (hD' ν w hw) (hdet w hw)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg w hw)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hg w hw) (Nat.cast_nonneg _)) (hδ ν w hw)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hg0)

/-- **The oscillation of `log det` along a periodic analytic family of invertible matrices**:
if the entries of `D` are analytic on the open polystrip `|Im θ_μ| < τ`, `det D ≠ 0` there,
`det D` is `2π`-periodic in every variable and in the slit plane at real points, and on the
polystrip `‖D⁻¹‖ ≤ g` and the partial derivatives `D'_ν = ∂_ν D` obey `‖D'_ν‖ ≤ δ` (`L²`
operator norms), then for real `θ, θ'`,
`‖log det D(θ) - log det D(θ')‖ ≤ 2 |ι| g δ [((1 + e^{-τ})/(1 - e^{-τ}))^{n+1} - 1]`. -/
theorem norm_log_det_sub_le_of_two_pi_polystrip {n : ℕ} {D : (Fin (n + 1) → ℂ) → Matrix ι ι ℂ}
    {D' : Fin (n + 1) → (Fin (n + 1) → ℂ) → Matrix ι ι ℂ} {τ g δ : ℝ} (hτ : 0 < τ)
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) {w | ∀ μ, |(w μ).im| < τ})
    (hdet : ∀ w, (∀ μ, |(w μ).im| < τ) → (D w).det ≠ 0)
    (hslit : ∀ θ : Fin (n + 1) → ℝ, (D fun i ↦ θ i).det ∈ slitPlane)
    (hper : ∀ μ w, (D (w + Pi.single μ (2 * π : ℂ))).det = (D w).det)
    (hD' : ∀ ν w, (∀ μ, |(w μ).im| < τ) →
      HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) (D' ν w) (w ν))
    (hg : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖(D w)⁻¹‖ ≤ g)
    (hδ : ∀ ν w, (∀ μ, |(w μ).im| < τ) → ‖D' ν w‖ ≤ δ) (θ θ' : Fin (n + 1) → ℝ) :
    ‖log (D fun i ↦ θ i).det - log (D fun i ↦ θ' i).det‖ ≤
      2 * (Fintype.card ι * g * δ) * (((1 + rexp (-τ)) / (1 - rexp (-τ))) ^ (n + 1) - 1) :=
  Complex.norm_log_sub_log_le_of_two_pi_polystrip (δ := fun w ↦ (D w).det) hτ
    (analyticOnNhd_det hD) hdet hslit hper
    (fun ν w hw ↦ norm_fderiv_det_le_of_polystrip hD hdet hD' hg hδ ν w hw) θ θ'

/-- **Fourier decay of `log det`** under the hypotheses of
`Matrix.norm_log_det_sub_le_of_two_pi_polystrip`: for `m_ν ≠ 0`,
`‖(log det D)^(m)‖ ≤ |ι| g δ / |m_ν| e^{-τ ∑_i |m_i|}` (period `2π`). -/
theorem norm_mFourierCoeff_log_det_le_of_two_pi_polystrip {n : ℕ}
    {D : (Fin (n + 1) → ℂ) → Matrix ι ι ℂ}
    {D' : Fin (n + 1) → (Fin (n + 1) → ℂ) → Matrix ι ι ℂ} {τ g δ : ℝ} (hτ : 0 < τ)
    (hD : ∀ a c, AnalyticOnNhd ℂ (fun w ↦ D w a c) {w | ∀ μ, |(w μ).im| < τ})
    (hdet : ∀ w, (∀ μ, |(w μ).im| < τ) → (D w).det ≠ 0)
    (hslit : ∀ θ : Fin (n + 1) → ℝ, (D fun i ↦ θ i).det ∈ slitPlane)
    (hper : ∀ μ w, (D (w + Pi.single μ (2 * π : ℂ))).det = (D w).det)
    (hD' : ∀ ν w, (∀ μ, |(w μ).im| < τ) →
      HasDerivAt (fun t : ℂ ↦ D (Function.update w ν t)) (D' ν w) (w ν))
    (hg : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖(D w)⁻¹‖ ≤ g)
    (hδ : ∀ ν w, (∀ μ, |(w μ).im| < τ) → ‖D' ν w‖ ≤ δ) (ν : Fin (n + 1))
    {m : Fin (n + 1) → ℤ} (hm : m ν ≠ 0) :
    ‖UnitAddTorus.mFourierCoeff
        (UnitAddTorus.descend fun x ↦ log (D fun i ↦ ((2 * π * x i : ℝ) : ℂ)).det) m‖ ≤
      Fintype.card ι * g * δ / |(m ν : ℝ)| * rexp (-(τ * ∑ i, |(m i : ℝ)|)) :=
  Complex.norm_mFourierCoeff_log_le_of_two_pi_polystrip ν (δ := fun w ↦ (D w).det) hτ
    (analyticOnNhd_det hD) hdet hslit hper
    (fun w hw ↦ norm_fderiv_det_le_of_polystrip hD hdet hD' hg hδ ν w hw) hm

end Matrix
