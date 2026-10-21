/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The two-constants lemma

A holomorphic function on a disc or a polydisc, bounded by `M` everywhere and by `δ` at the real
points, is bounded by a geometric interpolation of `δ` and `M` on a smaller (poly)disc.

## Main results

* `Complex.norm_le_rpow_mul_rpow_of_norm_le_on_real`: if `f` is holomorphic on `ball 0 R ⊆ ℂ`,
  `‖f‖ ≤ M` there and `‖f x‖ ≤ δ` for real `x` with `|x| < R`, then for `q < 1` and `‖z‖ ≤ q R`,
  `‖f z‖ ≤ δ ^ (1 - ω) * M ^ ω` with `ω = (4 / π) arctan q`.
* `Complex.norm_le_rpow_mul_rpow_of_norm_le_on_real_pi`: the same hypotheses on the polydisc
  `∀ i, ‖z i‖ < R` of `ι → ℂ` give `‖f z‖ ≤ δ ^ a * M ^ (1 - a)` with `a = (1 - ω) ^ card ι`
  whenever `‖z i‖ ≤ q R` for all `i`.
* `Complex.norm_le_pow_mul_pow_of_norm_le_on_real`: if moreover `δ ≤ M`, then
  `‖f z‖ ≤ δ ^ (1 / 3) * M ^ (2 / 3)` on the polydisc of radius `R / (2 card ι)`.

## Proof

The map `s ↦ (u - 1) / (u + 1)`, `u = exp (π / 2 * I * s)`, sends the line `re s = 0` into the
real segment `(-1, 1)` and the strip `0 ≤ re s < 1` into the open unit disc. Hadamard's
three-lines theorem on `0 ≤ re s ≤ b`, `b < 1`, followed by `b → 1`, bounds
`‖f (R (u - 1) / (u + 1))‖` by `δ ^ (1 - re s) * M ^ re s`
(`Complex.TwoConstants.norm_le_rpow_mul_rpow_of_re_lt_one`). A point `ζ` of the upper half of the
unit disc is reached by `s = -(2 / π) I log ((1 + ζ) / (1 - ζ))`, whose real part
`(2 / π) arg ((1 + ζ) / (1 - ζ))` is at most `(4 / π) arctan ‖ζ‖`
(`Complex.TwoConstants.exists_re_le_arctan`); the lower half follows from `z ↦ f (-z)`.
On the polydisc the bound is applied in one coordinate at a time. For `q = 1 / (2 n)`,
`arctan q ≤ q` gives `n ω ≤ 2 / π`, and Bernoulli's inequality gives
`(1 - ω) ^ n ≥ 1 - 2 / π ≥ 1 / 3`.
-/

@[expose] public section

open Set Metric Filter Function Real

open scoped Topology ComplexConjugate

namespace Real

/-- For `0 ≤ a ≤ b`, the geometric interpolation `a ^ (1 - t) * b ^ t` is monotone in `t ≤ 1`. -/
theorem monotoneOn_rpow_one_sub_mul_rpow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MonotoneOn (fun t : ℝ ↦ a ^ (1 - t) * b ^ t) (Iic 1) := by
  intro s hs t ht hst
  simp only [mem_Iic] at hs ht
  dsimp only
  rcases ha.eq_or_lt with rfl | ha
  · rcases hs.lt_or_eq with hs | rfl
    · rw [zero_rpow (sub_pos.2 hs).ne', zero_mul]
      exact mul_nonneg (rpow_nonneg le_rfl _) (rpow_nonneg hab _)
    · rw [le_antisymm ht hst]
  · have key : ∀ x : ℝ, a ^ (1 - x) * b ^ x = a * (b / a) ^ x := fun x ↦ by
      rw [rpow_sub ha, rpow_one, div_rpow (ha.trans_le hab).le ha.le, div_mul_eq_mul_div,
        mul_div_assoc]
    rw [key, key]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ((one_le_div ha).2 hab) hst)
      ha.le

end Real

namespace Complex

/-- The Cayley transform `u ↦ (u - 1) / (u + 1)` maps the open right half-plane into the open unit
disc. -/
theorem norm_sub_one_div_add_one_lt_one {u : ℂ} (hu : 0 < u.re) : ‖(u - 1) / (u + 1)‖ < 1 := by
  have h1 : 0 < ‖u + 1‖ := norm_pos_iff.2 fun h ↦ by
    have := congrArg re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  rw [norm_div, div_lt_one h1]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TwoConstants

/-- On the strip `0 ≤ re s < 1`, the point `exp (π / 2 * I * s)` lies in the open right
half-plane. -/
theorem re_exp_pi_div_two_mul_I_mul_pos {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re < 1) :
    0 < (exp (π / 2 * I * s)).re := by
  rw [exp_re]
  refine mul_pos (Real.exp_pos _) (cos_pos_of_mem_Ioo ?_)
  have : (↑π / 2 * I * s).im = π / 2 * s.re := by simp [mul_im, mul_re]
  rw [this]
  constructor <;> nlinarith [pi_pos]

/-- The two-constants bound on the image of the strip `0 ≤ re s < 1`: if `f` is holomorphic on the
disc of radius `R`, bounded by `M > 0` there and by `δ` at its real points, then at the point
`R (u - 1) / (u + 1)`, `u = exp (π / 2 * I * s)`, it is at most `δ ^ (1 - re s) * M ^ re s`. -/
theorem norm_le_rpow_mul_rpow_of_re_lt_one {f : ℂ → E} {R M δ : ℝ} (hR : 0 < R) (hM0 : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M)
    (hδ : ∀ x : ℝ, |x| < R → ‖f x‖ ≤ δ) {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re < 1) :
    ‖f (R * ((exp (π / 2 * I * s) - 1) / (exp (π / 2 * I * s) + 1)))‖ ≤
      δ ^ (1 - s.re) * M ^ s.re := by
  set φ : ℂ → ℂ := fun s ↦ (exp (π / 2 * I * s) - 1) / (exp (π / 2 * I * s) + 1) with hφ
  set F : ℂ → E := fun s ↦ f (R * φ s)
  have hmem : ∀ t : ℂ, 0 ≤ t.re → t.re < 1 → (R : ℂ) * φ t ∈ ball (0 : ℂ) R := by
    intro t h0 h1
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR
      (norm_sub_one_div_add_one_lt_one (re_exp_pi_div_two_mul_I_mul_pos h0 h1))
  have hdiff : ∀ t : ℂ, 0 ≤ t.re → t.re < 1 → DifferentiableAt ℂ F t := by
    intro t h0 h1
    have hne : exp (π / 2 * I * t) + 1 ≠ 0 := fun h ↦ by
      have := congrArg re h
      simp only [add_re, one_re, zero_re] at this
      linarith [re_exp_pi_div_two_mul_I_mul_pos h0 h1]
    have hφt : DifferentiableAt ℂ φ t := by
      simp only [hφ]
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) hne
    exact (hf.differentiableAt (isOpen_ball.mem_nhds (hmem t h0 h1))).comp t (hφt.const_mul _)
  have hbound : ∀ b : ℝ, s.re < b → b < 1 → ‖F s‖ ≤ δ ^ (1 - s.re / b) * M ^ (s.re / b) := by
    intro b hb hb1
    have hb0 : 0 < b := hs0.trans_lt hb
    have := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := s)
      (a := δ) (b := M) hb0 ⟨hs0, hb.le⟩ ?_ ?_ ?_ ?_
    · simpa using this
    · apply DifferentiableOn.diffContOnCl
      rw [HadamardThreeLines.verticalStrip, closure_preimage_re, closure_Ioo hb0.ne]
      exact fun t ht ↦ (hdiff t ht.1 (ht.2.trans_lt hb1)).differentiableWithinAt
    · refine ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hM _ (hmem t ht.1 (ht.2.trans_lt hb1))
    · intro t ht
      simp only [mem_preimage, mem_singleton_iff] at ht
      have hw : (↑π / 2 * I * t) = ((-(π / 2 * t.im) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [mul_re, mul_im, ht]
      have hx : (R : ℂ) * φ t =
          ((R * ((Real.exp (-(π / 2 * t.im)) - 1) / (Real.exp (-(π / 2 * t.im)) + 1)) : ℝ) :
            ℂ) := by
        simp only [hφ, hw, ← ofReal_exp]
        push_cast
        ring
      have hlt := hmem t ht.symm.le (ht ▸ zero_lt_one)
      rw [hx, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at hlt
      change ‖f (R * φ t)‖ ≤ δ
      rw [hx]
      exact hδ _ hlt
    · intro t ht
      simp only [mem_preimage, mem_singleton_iff] at ht
      exact hM _ (hmem t (ht ▸ hb0.le) (ht ▸ hb1))
  have hc : ContinuousAt (fun b : ℝ ↦ δ ^ (1 - s.re / b) * M ^ (s.re / b)) 1 := by
    have h1 : ContinuousAt (fun b : ℝ ↦ s.re / b) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    refine ContinuousAt.mul ?_ ?_
    · exact continuousAt_const.rpow (continuousAt_const.sub h1) (Or.inr (by simpa using hs1))
    · exact continuousAt_const.rpow h1 (Or.inl hM0.ne')
  have hlim := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  simp only [div_one] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hs1] with b hb using hbound b hb.1 hb.2

/-- Every point `ζ` of the closed upper half of the open unit disc is `(u - 1) / (u + 1)` with
`u = exp (π / 2 * I * s)` for some `s` with `0 ≤ re s ≤ (4 / π) arctan ‖ζ‖`. -/
theorem exists_re_le_arctan {ζ : ℂ} (hζ : ‖ζ‖ < 1) (him : 0 ≤ ζ.im) :
    ∃ s : ℂ, 0 ≤ s.re ∧ s.re ≤ 4 / π * arctan ‖ζ‖ ∧
      (exp (π / 2 * I * s) - 1) / (exp (π / 2 * I * s) + 1) = ζ := by
  have h1 : (1 : ℂ) - ζ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hζ
    exact lt_irrefl _ hζ
  have h2 : (1 : ℂ) + ζ ≠ 0 := by
    intro h
    rw [add_eq_zero_iff_neg_eq] at h
    rw [← h, norm_neg, norm_one] at hζ
    exact lt_irrefl _ hζ
  set w := (1 + ζ) / (1 - ζ) with hw
  have hw0 : w ≠ 0 := div_ne_zero h2 h1
  -- `w` is a positive multiple of `v = (1 + ζ) * conj (1 - ζ)`
  set v := (1 + ζ) * conj (1 - ζ) with hv
  have hwv : w = v * ((normSq (1 - ζ))⁻¹ : ℝ) := by
    rw [hw, hv, div_eq_mul_inv, inv_def, mul_assoc]
  have hargw : arg w = arg v := by
    rw [hwv, arg_mul_real (inv_pos.2 (normSq_pos.2 h1))]
  have hnorm : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hvre : v.re = 1 - ‖ζ‖ ^ 2 := by
    rw [hnorm, hv]
    simp only [mul_re, add_re, one_re, map_sub, map_one, sub_re, conj_re, add_im, one_im,
      sub_im, conj_im]
    ring
  have hvim : v.im = 2 * ζ.im := by
    rw [hv]
    simp only [mul_im, add_re, one_re, map_sub, map_one, sub_im, one_im, conj_im, add_im,
      sub_re, conj_re]
    ring
  have hvre0 : 0 < v.re := by
    rw [hvre]
    nlinarith [norm_nonneg ζ]
  have harg0 : 0 ≤ arg w := by
    rw [hargw, arg_nonneg_iff, hvim]
    positivity
  have harg1 : arg w ≤ 2 * arctan ‖ζ‖ := by
    have habs := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hvre0))
    rw [hargw, ← arctan_tan habs.1 habs.2, tan_arg, hvim, hvre,
      two_mul_arctan (by linarith [norm_nonneg ζ]) hζ]
    refine arctan_strictMono.monotone ?_
    have : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    gcongr
    exact im_le_norm ζ
  refine ⟨((2 / π : ℝ) : ℂ) * -(log w * I), ?_, ?_, ?_⟩
  · rw [re_ofReal_mul, neg_re, mul_I_re, neg_neg, log_im]
    positivity
  · rw [re_ofReal_mul, neg_re, mul_I_re, neg_neg, log_im]
    calc 2 / π * arg w ≤ 2 / π * (2 * arctan ‖ζ‖) := by gcongr
      _ = 4 / π * arctan ‖ζ‖ := by ring
  · have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
    have hs : (π : ℂ) / 2 * I * (((2 / π : ℝ) : ℂ) * -(log w * I)) = log w := by
      push_cast
      field_simp
      rw [I_sq]
      ring
    rw [hs, exp_log hw0, hw, div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1]
    ring

end TwoConstants

open TwoConstants in
/-- **Two-constants lemma** on a disc. Let `f` be holomorphic on the disc of radius `R > 0`,
bounded by `M` there and by `δ` at its real points. Then for `q < 1` and `‖z‖ ≤ q R`,
`‖f z‖ ≤ δ ^ (1 - ω) * M ^ ω` with `ω = (4 / π) arctan q`. -/
theorem norm_le_rpow_mul_rpow_of_norm_le_on_real {f : ℂ → E} {R M δ q : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M)
    (hδ : ∀ x : ℝ, |x| < R → ‖f x‖ ≤ δ) (hq : q < 1) {z : ℂ} (hz : ‖z‖ ≤ q * R) :
    ‖f z‖ ≤ δ ^ (1 - 4 / π * arctan q) * M ^ (4 / π * arctan q) := by
  have hq0 : 0 ≤ q := (mul_nonneg_iff_of_pos_right hR).1 ((norm_nonneg z).trans hz)
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact hz.trans_lt (mul_lt_of_lt_one_left hR hq)
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0R)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (by simpa using hR))
  have harctan : ∀ {p : ℝ}, p < 1 → 4 / π * arctan p < 1 := fun {p} hp ↦ by
    have : arctan p < π / 4 := by
      rw [← arctan_one]
      exact arctan_strictMono hp
    calc 4 / π * arctan p < 4 / π * (π / 4) := by gcongr
      _ = 1 := by field_simp
  set ω := 4 / π * arctan q with hω
  have hω0 : 0 ≤ ω := by
    rw [hω]
    have := arctan_nonneg.2 hq0
    positivity
  have hω1 : ω < 1 := harctan hq
  -- the trivial cases `M = 0` and `M < δ`
  rcases hM0.eq_or_lt with rfl | hMpos
  · exact (hM z hzR).trans (mul_nonneg (rpow_nonneg hδ0 _) (rpow_nonneg le_rfl _))
  rcases lt_or_ge M δ with hMδ | hδM
  · calc ‖f z‖ ≤ M := hM z hzR
      _ = M ^ (1 - ω) * M ^ ω := by rw [← rpow_add' hM0 (by simp), sub_add_cancel, rpow_one]
      _ ≤ δ ^ (1 - ω) * M ^ ω := by gcongr
  -- the case `0 < M`, `δ ≤ M`, on the upper half disc
  have key : ∀ g : ℂ → E, DifferentiableOn ℂ g (ball 0 R) → (∀ w ∈ ball (0 : ℂ) R, ‖g w‖ ≤ M) →
      (∀ x : ℝ, |x| < R → ‖g x‖ ≤ δ) → ∀ w : ℂ, ‖w‖ ≤ q * R → 0 ≤ w.im →
      ‖g w‖ ≤ δ ^ (1 - ω) * M ^ ω := by
    intro g hg hgM hgδ w hw him
    have hζ : ‖w / R‖ ≤ q := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
      exact hw
    have hζim : 0 ≤ (w / R).im := by
      rw [div_ofReal_im]
      positivity
    obtain ⟨s, hs0, hs1, hs⟩ := exists_re_le_arctan (hζ.trans_lt hq) hζim
    have hsω : s.re ≤ ω := hs1.trans <| by
      rw [hω]
      exact mul_le_mul_of_nonneg_left (arctan_strictMono.monotone hζ) (by positivity)
    have := norm_le_rpow_mul_rpow_of_re_lt_one hR hMpos hg hgM hgδ hs0
      (hs1.trans_lt (harctan (hζ.trans_lt hq)))
    rw [hs, mul_div_cancel₀ _ (ofReal_ne_zero.2 hR.ne')] at this
    exact this.trans (Real.monotoneOn_rpow_one_sub_mul_rpow hδ0 hδM
      (mem_Iic.2 (hsω.trans hω1.le)) (mem_Iic.2 hω1.le) hsω)
  rcases le_or_gt 0 z.im with him | him
  · exact key f hf hM hδ z hz him
  · have := key (fun w ↦ f (-w))
      (hf.comp (differentiableOn_neg _) fun w hw ↦ by simpa using hw)
      (fun w hw ↦ hM _ (by simpa using hw))
      (fun x hx ↦ by simpa using hδ (-x) (by simpa using hx)) (-z) (by simpa using hz)
      (by simp only [neg_im]; linarith)
    simpa using this

/-- **Two-constants lemma** on a polydisc, sharp form. Let `f` be holomorphic on the polydisc
`‖z i‖ < R` of `ι → ℂ`, bounded by `M` there and by `δ` at its real points. Then for `q < 1` and
`‖z i‖ ≤ q R` for all `i`, `‖f z‖ ≤ δ ^ a * M ^ (1 - a)` with `a = (1 - ω) ^ card ι` and
`ω = (4 / π) arctan q`. -/
theorem norm_le_rpow_mul_rpow_of_norm_le_on_real_pi {ι : Type*} [Fintype ι] {f : (ι → ℂ) → E}
    {R M δ q : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i‖ < R})
    (hM : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) → ‖f z‖ ≤ M)
    (hδ : ∀ x : ι → ℝ, (∀ i, |x i| < R) → ‖f (fun i ↦ (x i : ℂ))‖ ≤ δ) (hq : q < 1)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ q * R) :
    ‖f z‖ ≤ δ ^ ((1 - 4 / π * arctan q) ^ Fintype.card ι) *
      M ^ (1 - (1 - 4 / π * arctan q) ^ Fintype.card ι) := by
  classical
  have hqR : q * R < R := mul_lt_of_lt_one_left hR hq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 fun i ↦ by simpa using hR)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 fun i ↦ by simpa using hR)
  set ω := 4 / π * arctan q with hω
  rcases hM0.eq_or_lt with rfl | hMpos
  · exact (hM z fun i ↦ (hz i).trans_lt hqR).trans
      (mul_nonneg (rpow_nonneg hδ0 _) (rpow_nonneg le_rfl _))
  have key : ∀ s : Finset ι, ∀ y : ι → ℂ, (∀ i ∈ s, ‖y i‖ ≤ q * R) →
      (∀ i ∉ s, (y i).im = 0 ∧ ‖y i‖ < R) →
      ‖f y‖ ≤ δ ^ ((1 - ω) ^ s.card) * M ^ (1 - (1 - ω) ^ s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hy
      have hy' : y = fun i ↦ ((y i).re : ℂ) :=
        funext fun i ↦ Complex.ext (by simp) (by simp [(hy i (Finset.notMem_empty i)).1])
      rw [Finset.card_empty, pow_zero, rpow_one, sub_self, rpow_zero, mul_one, hy']
      exact hδ _ fun i ↦ (abs_re_le_norm (y i)).trans_lt (hy i (Finset.notMem_empty i)).2
    | insert i s hi ih =>
      intro y hsmall hreal
      have hyR : ∀ j, ‖y j‖ < R := fun j ↦ by
        by_cases hj : j ∈ insert i s
        · exact (hsmall j hj).trans_lt hqR
        · exact (hreal j hj).2
      have hupd : ∀ t ∈ ball (0 : ℂ) R, ∀ j, ‖update y i t j‖ < R := by
        intro t ht j
        rcases eq_or_ne j i with rfl | hj
        · simpa using ht
        · simpa [hj] using hyR j
      have hg : DifferentiableOn ℂ (fun t ↦ f (update y i t)) (ball 0 R) :=
        hf.comp (fun t _ ↦ (hasFDerivAt_update y t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ hupd t ht
      have := norm_le_rpow_mul_rpow_of_norm_le_on_real
        (δ := δ ^ ((1 - ω) ^ s.card) * M ^ (1 - (1 - ω) ^ s.card)) hR hg
        (fun t ht ↦ hM _ (hupd t ht)) ?_ hq (hsmall i (Finset.mem_insert_self i s))
      · rw [update_eq_self] at this
        refine this.trans_eq ?_
        rw [Finset.card_insert_of_notMem hi, mul_rpow (rpow_nonneg hδ0 _) (rpow_nonneg hM0 _),
          ← rpow_mul hδ0, ← rpow_mul hM0, mul_assoc, ← rpow_add hMpos, pow_succ]
        congr 2
        ring
      · intro x hx
        apply ih
        · intro j hj
          rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact hsmall j (Finset.mem_insert_of_mem hj)
        · intro j hj
          rcases eq_or_ne j i with rfl | hji
          · simpa using hx
          · rw [update_of_ne hji]
            exact hreal j (by simp [hji, hj])
  simpa using key Finset.univ z (fun i _ ↦ hz i) (by simp)

/-- **Two-constants lemma** on a polydisc. Let `f` be holomorphic on the polydisc `‖z i‖ < R` of
`ι → ℂ`, bounded by `M` there and by `δ ≤ M` at its real points. Then
`‖f z‖ ≤ δ ^ (1 / 3) * M ^ (2 / 3)` on the polydisc of radius `R / (2 n)`, `n = card ι`. -/
theorem norm_le_pow_mul_pow_of_norm_le_on_real {ι : Type*} [Fintype ι] {f : (ι → ℂ) → E}
    {R M δ : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i‖ < R})
    (hM : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) → ‖f z‖ ≤ M)
    (hδ : ∀ x : ι → ℝ, (∀ i, |x i| < R) → ‖f (fun i ↦ (x i : ℂ))‖ ≤ δ) (hδM : δ ≤ M)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ R / (2 * Fintype.card ι)) :
    ‖f z‖ ≤ δ ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
  set n := Fintype.card ι
  set q : ℝ := (2 * n)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hnq : n * q ≤ 1 / 2 := by
    rcases eq_or_ne (n : ℝ) 0 with h | h
    · rw [h, zero_mul]
      norm_num
    · refine le_of_eq ?_
      rw [hq]
      field_simp
  have hq12 : q ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [hq, h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [hq, one_div]
      exact inv_anti₀ two_pos (by linarith)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 fun i ↦ by simpa using hR)
  have hsharp := norm_le_rpow_mul_rpow_of_norm_le_on_real_pi hR hf hM hδ (by linarith)
    (fun i ↦ (hz i).trans_eq (div_eq_inv_mul _ _))
  set ω := 4 / π * arctan q with hω
  have hωq : ω ≤ 4 / π * q := by
    rw [hω]
    gcongr
    exact arctan_le_self hq0
  have h2π : 2 / π ≤ 2 / 3 := by
    gcongr
    exact pi_gt_three.le
  have hnω : n * ω ≤ 2 / π :=
    calc (n : ℝ) * ω ≤ n * (4 / π * q) := by gcongr
      _ = 4 / π * (n * q) := by ring
      _ ≤ 4 / π * (1 / 2) := by gcongr
      _ = 2 / π := by ring
  have hω1 : ω ≤ 1 :=
    calc ω ≤ 4 / π * q := hωq
      _ ≤ 4 / π * (1 / 2) := by gcongr
      _ = 2 / π := by ring
      _ ≤ 1 := by linarith
  have hω0 : 0 ≤ ω := by
    have := arctan_nonneg.2 hq0
    positivity
  set a := (1 - ω) ^ n
  have ha13 : 1 / 3 ≤ a := by
    have := one_add_mul_le_pow (a := -ω) (by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  have ha1 : a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine hsharp.trans ?_
  have h := Real.monotoneOn_rpow_one_sub_mul_rpow hδ0 hδM (mem_Iic.2 (by linarith : 1 - a ≤ 1))
    (mem_Iic.2 (by norm_num : (2 / 3 : ℝ) ≤ 1)) (by linarith : 1 - a ≤ 2 / 3)
  simp only [sub_sub_cancel] at h
  convert h using 3
  norm_num

end Complex
