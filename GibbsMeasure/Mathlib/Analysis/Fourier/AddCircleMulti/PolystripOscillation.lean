/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripDecay
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripShift
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Periodic holomorphic functions in an open polystrip: the oscillation on the real torus

A function `G` on `ℂ^d`, periodic in every variable, holomorphic on the **open** polystrip
`|Im w_μ| < κ` and bounded there by `M`, has Fourier coefficients
`‖ĝ(m)‖ ≤ M e^{-2πκ ‖m‖₁}` (`UnitAddTorus.norm_mFourierCoeff_le_of_polystrip_lt`, from the
closed-polystrip bound `UnitAddTorus.norm_mFourierCoeff_le_of_polystrip` of `PolystripDecay`
by letting the strip width increase to `κ`). Its Fourier series then converges absolutely to it,
and the nonconstant part bounds its oscillation on the real torus:

* `Complex.norm_sub_le_of_polystrip`: for real `x, y`, with `q = e^{-2πκ}`,
  `‖G x - G y‖ ≤ 2 M [((1 + q)/(1 - q))^d - 1]`;
* `Complex.norm_sub_le_of_two_pi_polystrip`: the same for `2π`-periodic `G` and the strip
  `|Im w_μ| < τ`, with `q = e^{-τ}`;
* `Complex.norm_sub_le_of_two_pi_polystrip_three`: in three variables with `τ ≥ 1`,
  `‖G θ - G θ'‖ ≤ 50 B e^{-τ}`, through
  `Real.one_add_div_one_sub_pow_three_sub_one_le`: `((1 + x)/(1 - x))³ - 1 ≤ 25 x` for
  `0 ≤ x ≤ e⁻¹`.

The sums `∑_{k ∈ ℤ} q^{|k|} = (1 + q)/(1 - q)` (`hasSum_pow_natAbs`) and their products over
`Fin d` (`hasSum_fin_prod`) are the bookkeeping. RRM1's (interacting-twist-suppression) applies
this to `g_D^θ` with `B = B₁` and `τ = τ_s`, giving `52 B₁ e^{-τ_s}`; the constant here is
`50`.

Searched (pin `d13f23b7`): `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`
(`Mathlib/Analysis/Fourier/AddCircleMulti.lean`), `hasSum_geometric_of_lt_one`,
`HasSum.of_nat_of_neg`, `Summable.mul_of_nonneg` and `hasSum_ite_sub_hasSum` are consumed; the
carrier's `PolystripDecay` (closed polystrip) and `StripShift` (`UnitAddTorus.descend`). No
oscillation bound for periodic holomorphic functions and no two-sided geometric sum over `ℤ`
in Mathlib (`natAbs` with `HasSum` under `Mathlib/Analysis/SpecificLimits`: none).

## References

* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), proof of
  Proposition 7.1 (`prop:interacting-one-cell`), the short Fourier estimate and
  (interacting-twist-suppression).
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Interval

/-! ### Sums over `ℤ` and `ℤ^d` -/

/-- The two-sided geometric series: `∑_{k ∈ ℤ} q^{|k|} = (1 + q) / (1 - q)` for `0 ≤ q < 1`. -/
theorem hasSum_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℤ ↦ q ^ k.natAbs) ((1 + q) / (1 - q)) := by
  have h := hasSum_geometric_of_lt_one hq0 hq1
  have h' := HasSum.of_nat_of_neg (f := fun k : ℤ ↦ q ^ k.natAbs) (by simpa using h)
    (by simpa using h)
  convert h' using 1
  have : 1 - q ≠ 0 := by linarith
  field_simp
  simp

/-- A product of nonnegative functions of the coordinates of `x : Fin d → α` has, as sum, the
`d`-th power of the sum of one factor. -/
theorem hasSum_fin_prod {α : Type*} {f : α → ℝ} {a : ℝ} (hf : HasSum f a) (hf0 : ∀ x, 0 ≤ f x)
    (d : ℕ) : HasSum (fun x : Fin d → α ↦ ∏ i, f (x i)) (a ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprod := hf.mul ih (Summable.mul_of_nonneg (ι := α) (ι' := Fin d → α) (f := f)
      (g := fun y : Fin d → α ↦ ∏ i, f (y i)) hf.summable ih.summable (fun x ↦ hf0 x)
      fun y ↦ Finset.prod_nonneg fun i _ ↦ hf0 (y i))
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ α).hasSum_iff, pow_succ']
    convert hprod using 2 with p
    simp [Fin.prod_univ_succ]

/-! ### Several variables -/

namespace UnitAddTorus

/-- **Fourier coefficients on the torus of a function holomorphic in an open polystrip decay at
the `ℓ¹` rate**: if `g` on `(ℝ/ℤ)^{n+1}` lifts to `G` on `ℝ^{n+1} ⊂ ℂ^{n+1}`, with `G` periodic,
holomorphic on the open polystrip `|Im w_μ| < κ` and bounded there by `M`, then
`‖ĝ(m)‖ ≤ M e^{-2πκ ∑_μ |m_μ|}`. -/
theorem norm_mFourierCoeff_le_of_polystrip_lt {n : ℕ} {g : UnitAddTorus (Fin (n + 1)) → ℂ}
    {G : (Fin (n + 1) → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 < κ)
    (hgG : ∀ x : Fin (n + 1) → ℝ, g (fun i ↦ (x i : UnitAddCircle)) = G (fun i ↦ x i))
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < κ})
    (hM : ∀ w, (∀ μ, |(w μ).im| < κ) → ‖G w‖ ≤ M) (m : Fin (n + 1) → ℤ) :
    ‖mFourierCoeff g m‖ ≤ M * rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)) := by
  have hlim : Tendsto (fun s : ℝ ↦ M * rexp (-(2 * π * s * ∑ i, |(m i : ℝ)|))) (𝓝[<] κ)
      (𝓝 (M * rexp (-(2 * π * κ * ∑ i, |(m i : ℝ)|)))) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      M * rexp (-(2 * π * s * ∑ i, |(m i : ℝ)|))).tendsto κ).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hκ) fun s hs ↦ ?_)
  exact norm_mFourierCoeff_le_of_polystrip hs.1.le hgG hper
    (hd.mono fun w hw μ ↦ lt_of_le_of_lt (hw μ) hs.2)
    (fun w hw ↦ hM w fun μ ↦ lt_of_le_of_lt (hw μ) hs.2) m

end UnitAddTorus

/-! ### The oscillation on the real torus -/

namespace Complex

/-- **The oscillation of a periodic function holomorphic in an open polystrip**: if `G` on `ℂ^d`
is `1`-periodic in every variable, holomorphic on the open polystrip `|Im w_μ| < κ` and bounded
there by `M`, then for real `x, y`, with `q = e^{-2πκ}`,
`‖G x - G y‖ ≤ 2M [((1 + q) / (1 - q))^d - 1]`. -/
theorem norm_sub_le_of_polystrip {d : ℕ} {G : (Fin d → ℂ) → ℂ} {κ M : ℝ} (hκ : 0 < κ)
    (hper : ∀ μ w, G (w + Pi.single μ 1) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < κ})
    (hM : ∀ w, (∀ μ, |(w μ).im| < κ) → ‖G w‖ ≤ M) (x y : Fin d → ℝ) :
    ‖G (fun i ↦ x i) - G (fun i ↦ y i)‖ ≤
      2 * M * (((1 + rexp (-(2 * π * κ))) / (1 - rexp (-(2 * π * κ)))) ^ d - 1) := by
  cases d with
  | zero =>
    obtain rfl : x = y := Subsingleton.elim _ _
    simp
  | succ n =>
  set q := rexp (-(2 * π * κ))
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by have := pi_pos; nlinarith)
  set F : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ G (fun i ↦ x i)
  have hperZ : ∀ (y : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℤ),
      F (y + fun i ↦ (k i : ℝ)) = F y := by
    intro y k
    have hPk : Function.Periodic G (∑ μ, (k μ) • Pi.single μ (1 : ℂ)) :=
      Finset.sum_induction _ (fun c ↦ Function.Periodic G c) (fun a b ha hb ↦ ha.add_period hb)
        (fun w ↦ by simp) fun μ _ ↦
          (show Function.Periodic G (Pi.single μ (1 : ℂ)) from hper μ).zsmul (k μ)
    have hk : (∑ μ, (k μ) • Pi.single μ (1 : ℂ)) = fun i ↦ (k i : ℂ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [F]
    rw [← hPk (fun i ↦ (y i : ℂ)), hk]
    congr 1
    funext i
    simp
  have hFc : Continuous F :=
    hd.continuousOn.comp_continuous (by fun_prop) fun x μ ↦ by simpa using hκ
  set g := UnitAddTorus.descend F
  have hgG : ∀ x : Fin (n + 1) → ℝ, g (fun i ↦ (x i : UnitAddCircle)) = G (fun i ↦ x i) :=
    UnitAddTorus.descend_coe hperZ
  have hgc : Continuous g := UnitAddTorus.continuous_descend hperZ hFc
  set w : (Fin (n + 1) → ℤ) → ℝ := fun m ↦ ∏ i, q ^ (m i).natAbs
  have hw : HasSum w (((1 + q) / (1 - q)) ^ (n + 1)) :=
    hasSum_fin_prod (hasSum_pow_natAbs hq0 hq1) (fun k ↦ pow_nonneg hq0 _) (n + 1)
  have hcoef : ∀ m, ‖UnitAddTorus.mFourierCoeff g m‖ ≤ M * w m := fun m ↦ by
    refine (UnitAddTorus.norm_mFourierCoeff_le_of_polystrip_lt hκ hgG hper hd hM m).trans_eq ?_
    congr 1
    simp only [w, q, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
    ring_nf
  have hsum : Summable (UnitAddTorus.mFourierCoeff g) :=
    Summable.of_norm_bounded (hw.summable.mul_left M) hcoef
  set gc : C(UnitAddTorus (Fin (n + 1)), ℂ) := ⟨g, hgc⟩
  have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := gc) hsum
    (fun i ↦ (x i : UnitAddCircle))
  have hy := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := gc) hsum
    (fun i ↦ (y i : UnitAddCircle))
  have hb : HasSum (fun m ↦ if m = 0 then 0 else 2 * M * w m)
      (2 * M * (((1 + q) / (1 - q)) ^ (n + 1) - 1)) := by
    convert hasSum_ite_sub_hasSum (hw.mul_left (2 * M)) 0 using 1
    simp [w]
    ring
  rw [← hgG x, ← hgG y]
  refine (hx.sub hy).norm_le_of_bounded hb fun m ↦ ?_
  split_ifs with hm
  · subst hm
    simp [UnitAddTorus.mFourier_zero]
  · rw [← smul_sub, norm_smul]
    have h2 : ‖UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) -
        UnitAddTorus.mFourier m (fun i ↦ (y i : UnitAddCircle))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [UnitAddTorus.norm_mFourier_apply, UnitAddTorus.norm_mFourier_apply]
      norm_num
    calc _ ≤ M * w m * 2 :=
          mul_le_mul (hcoef m) h2 (norm_nonneg _) ((norm_nonneg _).trans (hcoef m))
      _ = 2 * M * w m := by ring

/-- **The oscillation of a `2π`-periodic function holomorphic in an open polystrip**: if `G` on
`ℂ^d` is `2π`-periodic in every variable, holomorphic on the open polystrip `|Im w_μ| < τ` and
bounded there by `B`, then for real `θ, θ'`, with `q = e^{-τ}`,
`‖G θ - G θ'‖ ≤ 2B [((1 + q) / (1 - q))^d - 1]`. -/
theorem norm_sub_le_of_two_pi_polystrip {d : ℕ} {G : (Fin d → ℂ) → ℂ} {τ B : ℝ} (hτ : 0 < τ)
    (hper : ∀ μ w, G (w + Pi.single μ (2 * π : ℂ)) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < τ})
    (hB : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖G w‖ ≤ B) (θ θ' : Fin d → ℝ) :
    ‖G (fun i ↦ θ i) - G (fun i ↦ θ' i)‖ ≤
      2 * B * (((1 + rexp (-τ)) / (1 - rexp (-τ))) ^ d - 1) := by
  have h2π : (0 : ℝ) < 2 * π := two_pi_pos
  have hstrip : ∀ w : Fin d → ℂ, (∀ μ, |(w μ).im| < τ / (2 * π)) →
      ∀ μ, |(((2 * π : ℂ) • w) μ).im| < τ := fun w hw μ ↦ by
    have := hw μ
    rw [lt_div_iff₀ h2π] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (2 * (π : ℂ) * w μ).im = 2 * π * (w μ).im by simp, abs_mul, abs_of_pos h2π]
    linarith
  have h := norm_sub_le_of_polystrip (G := fun w ↦ G ((2 * π : ℂ) • w)) (κ := τ / (2 * π))
    (M := B) (div_pos hτ h2π)
    (fun μ w ↦ by
      rw [smul_add, ← Pi.single_smul', smul_eq_mul, mul_one, hper])
    (hd.comp (by fun_prop) fun w hw ↦ hstrip w hw) (fun w hw ↦ hB _ (hstrip w hw))
    (fun i ↦ θ i / (2 * π)) (fun i ↦ θ' i / (2 * π))
  rw [show 2 * π * (τ / (2 * π)) = τ by field_simp] at h
  convert h using 4 <;>
  · funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp

end Complex

/-! ### The numerical constant in three variables -/

/-- `((1 + x) / (1 - x))³ - 1 ≤ 25 x` for `0 ≤ x ≤ e⁻¹`. -/
theorem Real.one_add_div_one_sub_pow_three_sub_one_le {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ rexp (-1)) : ((1 + x) / (1 - x)) ^ 3 - 1 ≤ 25 * x := by
  have he : rexp (-1) < 46 / 125 := by
    rw [Real.exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hx1 : x < 46 / 125 := hx.trans_lt he
  have h1 : 0 < 1 - x := by linarith
  have ht : 0 ≤ 46 / 125 - x := by linarith
  have hp : 0 ≤ 19 - 75 * x + 73 * x ^ 2 - 25 * x ^ 3 := by
    nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (pow_pos h1 3)]
  nlinarith [mul_nonneg hx0 hp]

namespace Complex

/-- **The oscillation in three variables**: under the hypotheses of
`Complex.norm_sub_le_of_two_pi_polystrip` with `d = 3` and `τ ≥ 1`,
`‖G θ - G θ'‖ ≤ 50 B e^{-τ}`. -/
theorem norm_sub_le_of_two_pi_polystrip_three {G : (Fin 3 → ℂ) → ℂ} {τ B : ℝ} (hτ : 1 ≤ τ)
    (hper : ∀ μ w, G (w + Pi.single μ (2 * π : ℂ)) = G w)
    (hd : DifferentiableOn ℂ G {w | ∀ μ, |(w μ).im| < τ})
    (hB : ∀ w, (∀ μ, |(w μ).im| < τ) → ‖G w‖ ≤ B) (θ θ' : Fin 3 → ℝ) :
    ‖G (fun i ↦ θ i) - G (fun i ↦ θ' i)‖ ≤ 50 * B * rexp (-τ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 fun μ ↦ by simp; linarith)
  refine (norm_sub_le_of_two_pi_polystrip (by linarith) hper hd hB θ θ').trans ?_
  have := Real.one_add_div_one_sub_pow_three_sub_one_le (exp_pos (-τ)).le
    (Real.exp_le_exp.2 (by linarith))
  nlinarith

end Complex

end
