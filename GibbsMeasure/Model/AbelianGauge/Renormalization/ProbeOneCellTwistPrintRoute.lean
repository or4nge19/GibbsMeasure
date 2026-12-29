/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistCurve
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistBase

/-!
# The one-cell coarse logarithm at a complex twist by the print's route; periodicity, holomorphy

In the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18353–18374) the bound `𝒮` of the
fine inverse is the terminal input on `𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}`
(l.17416–17421), the enlarged set is `𝒲⁺ = {A + A_1 : A ∈ 𝒲, e_*|A_1|_∞ ≤ c_τ}` (l.17679), and
the curve `c_θ + s t ĉ_c` at a complex twist lies in `𝒲⁺` (l.18355–18357). This file takes that
route as a REDUCTION on the terminal input at the points of the insertion curve of the REAL twists
(a real twisted base times a complex insertion), with ONE Neumann enlargement by the imaginary
twist alone, at the print's form `146 c 𝒮 ≤ 1/2` at the `𝒮` of the premise; and it proves the
periodicity in each twist variable and the holomorphy of the logarithmic series (l.18369–18374).

* `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le_of_curveInput`:
  the enlarged inverse `2𝒮` on the insertion curve at a complex twist from the terminal input at
  the curve points of the real twists.
* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput`: the bound
  `16 g_1 C_K' p x` at a complex twist on the print's strip, a REDUCTION on that terminal input.
* `AffineSignedPerm.tsum_trace_log_twistCoarseOperatorC_curve_add_two_pi`: the logarithmic
  series of the insertion is `2π`-periodic in each twist variable, at every complex twist.
* `AffineSignedPerm.analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve`: it is analytic in
  the twist on every open set where the operators are invertible and the insertion is small.

Label RV149-c. A REDUCTION ON THE FINE INVERSE AT THE CURVE POINTS OF THE REAL TWISTS; `𝒮` IS THE
PARAMETER OF THAT PREMISE. The premise `hW` bounds `‖F⁻¹‖_ω` by `𝒮` at `(c_{θ_r} e^{t c}, ψ_{θ_r}
e^{t d})` for every real `θ_r` and `t ∈ [0, 1]`, for the statement's own `c` and `d`. These are
points of the print's `𝒲` (l.17416–17421) when `t c` lies in `𝔛_*` (both thresholds, l.8728–8731)
and `d` is the block-phase direction of `c`; the statement asks neither, and the premise is not
proved in this file. "The print's strip" is the print's form `146 c 𝒮 ≤ 1/2`, `c ≤ 1/8`, with
`c(2√(hh′)+6) ≤ μ/2` in place of `c_τ ≤ μ₋/48` (implied by it at the chamber rows `h = h′ = 9/2`, `μ
≥ μ₋`) and the two further conditions `c + ε ≤ 1/4`, `e^{c+ε} h ≤ 8`, at the `𝒮` of the premise; it
is the print's `τ_s` (l.17676, l.18192) when that `𝒮` is `C^F(24/γ^F)³` (l.17438–17442). The closed
strip only: the print's larger open strip (l.18359–18368) is not reached. (On the first two
statements.)

Label RV149-d. HOLOMORPHY FOR A VARIABLE OPEN SET UNDER FOUR HYPOTHESES. `S` is any open set of
twists on which the two fine block operators and `D(c_θ)` are invertible and `‖X(θ)‖ < 1`. The
print's "holomorphic there" (l.18369) is on its larger open strip (l.18366); the instance at a
strip, with the four hypotheses derived from the strip statements, is not stated in this file. (On
the last statement.)

## References

* QED3.tex 31a47c5: l.14744–14775, l.17409–17421, l.17676–17714, l.17807–17824,
  l.18169–18193, l.18353–18373.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section PrintRoute

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

/-- **eq:interacting-enlarged-inverse on the insertion curve at a complex twist, by the print's
route: a REDUCTION on the terminal input at the curve points of the real twists** (QED3.tex 31a47c5
l.18354–18357 with l.17679–17696 and l.17409–17421). Label RV149-c. A REDUCTION ON THE FINE INVERSE
AT THE CURVE POINTS OF THE REAL TWISTS; `𝒮` IS THE PARAMETER OF THAT PREMISE. The premise `hW`
bounds `‖F⁻¹‖_ω` by `𝒮` at `(c_{θ_r} e^{t c}, ψ_{θ_r} e^{t d})` for every real `θ_r` and `t ∈ [0,
1]`, for the statement's own `c` and `d`. These are points of the print's `𝒲` (l.17416–17421) when
`t c` lies in `𝔛_*` (both thresholds, l.8728–8731) and `d` is the block-phase direction of `c`; the
statement asks neither, and the premise is not proved in this file. "The print's strip" is the
print's form `146 c 𝒮 ≤ 1/2`, `c ≤ 1/8`, with `c(2√(hh′)+6) ≤ μ/2` in place of `c_τ ≤ μ₋/48`
(implied by it at the chamber rows `h = h′ = 9/2`, `μ ≥ μ₋`) and the two further conditions `c + ε ≤
1/4`, `e^{c+ε} h ≤ 8`, at the `𝒮` of the premise; it is the print's `τ_s` (l.17676, l.18192) when
that `𝒮` is `C^F(24/γ^F)³` (l.17438–17442). The closed strip only: the print's larger open strip
(l.18359–18368) is not reached. PREMISE, named first: at every REAL twist `θ_r` and every `t ∈ [0,
1]` the fine block operator at the point `(c_{θ_r} e^{t c}, ψ_{θ_r} e^{t d})` (a real field times a
complex insertion; the print's `𝒲`, which carries the complex external connection, l.17416–17421) is
invertible with `‖F⁻¹‖_ω ≤ 𝒮` (the print's terminal input, l.17409–17413). The strip is the print's:
`|Im θ_μ| ≤ c J` with `146 c 𝒮 ≤ 1/2` (`c = c_τ`, l.17676, l.17690–17694). WEAKER than the print,
besides: `c + ε ≤ 1/4` and `e^{c+ε} h ≤ 8` (the phase bounds on the segment; the print: `𝔦 < 1/4` on
`𝒲⁺`, l.17681–17682), where `(L^k)⁻¹ ε` bounds the photon charges of the insertion `c` and `(3/2) ε`
its phase direction `d`; odd `L`, `0 ≤ b ≤ 1` and the unit-block geometry of
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`. CONCLUSION: at every point of the
insertion curve from the complex twisted base, `F` is invertible with `‖F⁻¹‖_ω ≤ 2𝒮`. PROOF: ONE
Neumann enlargement (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`) of the
point of the real twist along the imaginary twist, with charges at most `(L^k)⁻¹ c`. -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le_of_curveInput
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hL : Odd L)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {h cs ε 𝒮 : ℝ} (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hcs : 0 ≤ cs) (hε : 0 ≤ ε) (h4 : cs + ε ≤ 1 / 4) (hθh : Real.exp (cs + ε) * h ≤ 8)
    (h𝒮 : 0 ≤ 𝒮) (hsmall : 146 * cs * 𝒮 ≤ 1 / 2)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε)
    (hW : ∀ θ : Fin 3 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t)).det ∧
      (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t))⁻¹ : ℝ) ≤ 𝒮)
    {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cs * J) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J θ * U t)).det ∧
      (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J θ * U t))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  intro t ht
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  have hη1 : ((L ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLk1
  set θr : Fin 3 → ℂ := fun μ ↦ ((θ μ).re : ℂ) with hθr
  set θi : Fin 3 → ℂ := fun μ ↦ ((θ μ).im : ℂ) * Complex.I with hθi
  have hθ1 : θr + (1 : ℂ) • θi = θ := funext fun μ ↦ by
    simp only [hθr, hθi, Pi.add_apply, one_smul, Complex.re_add_im]
  have hθin : ∀ μ, ‖θi μ‖ ≤ cs * J := fun μ ↦ by
    simp only [hθi, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hθ μ
  have hθr0 : ∀ μ, |(θr μ).im| ≤ 0 := fun μ ↦ by simp [hθr]
  have hJN : cs * J / ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ)⁻¹ * cs := by
    rw [hN]
    field_simp
  have hph : ((2 : ℕ) + 1 : ℝ) * (cs * J) / (2 * J) = 3 * cs / 2 := by
    field_simp
    ring
  have hexp : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖Complex.exp (u * a)‖ ≤ Real.exp ‖a‖ := fun u hu a ↦
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2))
  have hexp' : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖(Complex.exp (u * a))⁻¹‖ ≤ Real.exp ‖a‖ := fun u hu a ↦ by
    rw [← Complex.exp_neg, ← mul_neg]
    exact (hexp u hu (-a)).trans_eq (by rw [norm_neg])
  set ci : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ :=
    fun l ↦ θi (linkEquiv.symm l).2 / ((L ^ k * J : ℕ) : ℂ) * Complex.I with hci
  set di : (Fin 3 → ZMod (L ^ k * J)) → ℂ := fun x ↦ (∑ ν, θi ν / ((L ^ k * J : ℕ) : ℂ) *
    (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * Complex.I with hdidef
  have hci' : ∀ x, ‖bondChargeC p ci x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * cs := fun x ↦ by
    rw [← hJN, hci]
    exact norm_bondChargeC_twist_le p hθin x _
  have hdib : ∀ x, ‖di x‖ ≤ 3 * cs / 2 := fun x ↦ by
    have hb := norm_twistPhaseCharge_le (k := k) (J := J) hL hθin x
    rw [hph] at hb
    rw [hdidef]
    exact hb
  have hd' : ∀ x, ((L ^ k : ℕ) : ℝ)⁻¹ * ‖di x‖ ≤ 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * cs) :=
    fun x ↦ by
      calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 * cs / 2) := mul_le_mul_of_nonneg_left (hdib x) hη.le
        _ = _ := by ring
  have hψr : ∀ x, ‖(twistBlockPhase L k J θr x : ℂ)‖ ≤ 1 ∧
      ‖(((twistBlockPhase L k J θr x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x ↦ by
    have hb := norm_twistBlockPhase_le (k := k) (J := J) hL hθr0 x
    simp only [mul_zero, zero_div, Real.exp_zero] at hb
    exact hb
  have hzr : ∀ x, ‖bondPhaseC p (constantLinkC fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ)) x
      (Fin.last 3)‖ ≤ 1 := fun x ↦ by
    have hb := norm_bondPhaseC_constantLinkC_le p (N := L ^ k * J) hθr0 x (Fin.last 3)
    simpa only [zero_div, Real.exp_zero] using hb
  have hct : ∀ x, ‖Complex.exp (t * bondChargeC p c x (Fin.last 3))‖ ≤ Real.exp ε := fun x ↦
    (hexp t ht _).trans (Real.exp_le_exp.2 ((hcε x).trans (mul_le_of_le_one_left hε hη1)))
  have hUt : ∀ x, ‖((U t x : ℂˣ) : ℂ)‖ ≤ Real.exp (3 / 2 * ε) ∧
      ‖(((U t x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 / 2 * ε) := fun x ↦ by
    constructor
    · rw [hU]
      exact (hexp t ht _).trans (Real.exp_le_exp.2 (hd x))
    · rw [Units.val_inv_eq_inv_val, hU]
      exact (hexp' t ht _).trans (Real.exp_le_exp.2 (hd x))
  have hsum : Real.exp (3 / 2 * ε) * Real.exp (3 * cs / 2) = Real.exp (3 * (cs + ε) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ
    (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd
    hwm hwn (z := fun l ↦ constantLinkC (fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ)) l *
      Complex.exp (t * c l))
    (c := ci) (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * cs) (θ := Real.exp (cs + ε)) (𝔦 := cs + ε)
    (mul_nonneg hη.le hcs) (Real.exp_pos _).le hh hθh h4 hci' hhop (twistBlockPhase L k J θr * U t)
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * di x)) (Complex.exp_ne_zero _))
    di (fun r x ↦ rfl) hd' (fun u hu x _ ↦ ?_) (fun u hu x ↦ ?_) (fun u hu x ↦ ?_) h𝒮
    (hW (fun μ ↦ (θ μ).re) t ht).1 (hW (fun μ ↦ (θ μ).re) t ht).2 ?_ (T := 1)
    ⟨zero_le_one, le_rfl⟩
  · simp only [Complex.ofReal_one] at hseg
    have hlink : (fun l ↦ constantLinkC (fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (t * c l) * Complex.exp (1 * ci l)) =
        fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
          Complex.exp (t * c l) := by
      funext l
      have e := congrFun (constantLinkC_add_smul (X := Fin 3 → ZMod (L ^ k * J))
        ((L ^ k * J : ℕ) : ℂ) θr θi 1) l
      rw [hθ1] at e
      rw [e, hci]
      simp only [one_mul]
      ring
    have hphase : (twistBlockPhase L k J θr * U t * fun x ↦
        Units.mk0 (Complex.exp (1 * di x)) (Complex.exp_ne_zero _)) =
        twistBlockPhase L k J θ * U t := by
      have e := twistBlockPhase_add_smul (L := L) (k := k) (J := J) θr θi 1
      rw [hθ1] at e
      rw [e]
      funext x
      apply Units.ext
      simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0, hdidef, one_mul]
      ring
    rw [hlink, hphase] at hseg
    exact hseg
  · rw [bondPhaseC_mul_exp, norm_mul, bondPhaseC_mul_exp, norm_mul]
    have h3 : ‖Complex.exp (u * bondChargeC p ci x (Fin.last 3))‖ ≤ Real.exp cs :=
      (hexp u hu _).trans (Real.exp_le_exp.2 ((hci' x).trans (mul_le_of_le_one_left hcs hη1)))
    calc _ ≤ 1 * Real.exp ε * Real.exp cs :=
          mul_le_mul (mul_le_mul (hzr x) (hct x) (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
            (by positivity)
      _ = Real.exp (cs + ε) := by rw [one_mul, ← Real.exp_add, add_comm]
  · simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0, norm_mul]
    calc _ ≤ 1 * Real.exp (3 / 2 * ε) * Real.exp ‖di x‖ :=
          mul_le_mul (mul_le_mul (hψr x).1 (hUt x).1 (norm_nonneg _) zero_le_one) (hexp u hu _)
            (norm_nonneg _) (by positivity)
      _ ≤ 1 * Real.exp (3 / 2 * ε) * Real.exp (3 * cs / 2) := by
          gcongr
          exact hdib x
      _ = Real.exp (3 * (cs + ε) / 2) := by rw [one_mul, hsum]
  · simp only [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul]
    have h2 : ‖(((Units.mk0 (Complex.exp (u * di x)) (Complex.exp_ne_zero _))⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp ‖di x‖ := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact hexp' u hu _
    calc _ ≤ 1 * Real.exp (3 / 2 * ε) * Real.exp ‖di x‖ :=
          mul_le_mul (mul_le_mul (hψr x).2 (hUt x).2 (norm_nonneg _) zero_le_one) h2
            (norm_nonneg _) (by positivity)
      _ ≤ 1 * Real.exp (3 / 2 * ε) * Real.exp (3 * cs / 2) := by
          gcongr
          exact hdib x
      _ = Real.exp (3 * (cs + ε) / 2) := by rw [one_mul, hsum]
  · calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * cs) * 𝒮 = ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * cs * 𝒮) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hη.le
      _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^θ| ≤ B_1` at a complex twist on the print's strip, by the print's route: a REDUCTION on
the terminal input at the curve points of the real twists** (QED3.tex 31a47c5
prop:interacting-one-cell, proof l.18353–18368, with eq:interacting-free-coarse-log l.18169–18172,
`B_1` l.18180, l.18190 and l.18220–18235). Label RV149-c. A REDUCTION ON THE FINE INVERSE AT THE
CURVE POINTS OF THE REAL TWISTS; `𝒮` IS THE PARAMETER OF THAT PREMISE. The premise `hW` bounds
`‖F⁻¹‖_ω` by `𝒮` at `(c_{θ_r} e^{t c}, ψ_{θ_r} e^{t d})` for every real `θ_r` and `t ∈ [0, 1]`, for
the statement's own `c` and `d`. These are points of the print's `𝒲` (l.17416–17421) when `t c` lies
in `𝔛_*` (both thresholds, l.8728–8731) and `d` is the block-phase direction of `c`; the statement
asks neither, and the premise is not proved in this file. "The print's strip" is the print's form
`146 c 𝒮 ≤ 1/2`, `c ≤ 1/8`, with `c(2√(hh′)+6) ≤ μ/2` in place of `c_τ ≤ μ₋/48` (implied by it at
the chamber rows `h = h′ = 9/2`, `μ ≥ μ₋`) and the two further conditions `c + ε ≤ 1/4`, `e^{c+ε} h
≤ 8`, at the `𝒮` of the premise; it is the print's `τ_s` (l.17676, l.18192) when that `𝒮` is
`C^F(24/γ^F)³` (l.17438–17442). The closed strip only: the print's larger open strip (l.18359–18368)
is not reached. PREMISE, named first: at every REAL twist `θ_r` and every `t ∈ [0, 1]` the fine
block operator at `(c_{θ_r} e^{t c}, ψ_{θ_r} e^{t d})` is invertible with `‖F⁻¹‖_ω ≤ 𝒮` (the print's
terminal input on `𝒲`, l.17409–17421). THE PRINT'S LINES: "For `|Im θ_μ| ≤ τ_s`": `|Im θ_μ| ≤ c J`
with the print's `146 c 𝒮 ≤ 1/2` (l.17676), `0 < c ≤ 1/8` and `c (2 √(h h') + 6) ≤ μ/2` (the print's
`c_τ ≤ μ₋/48`); "the connections `c_θ + s t ĉ_c` lie in `𝒲⁺`": DISCHARGED from the premise by ONE
enlargement by the imaginary twist
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le_of_curveInput`); "and
`‖D_*(c_θ)⁻¹‖_op ≤ g_1`": DISCHARGED
(`isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip`), `b⁻¹ + 4/μ ≤ g_1`; "the same
matrix power-series bound `|g_D^θ| ≤ B_1`": the conclusion `16 g_1 C_K' p x`, `C_K' = 1328 𝒮²`
(l.17678) at the `𝒮` of the premise, with `2 g_1 C_K' x ≤ 1/2` (l.18190), `|P| ≤ p` (`p_β`) and `ε ≤
x` (`e_*^{2ε}`). WEAKER than the print, besides: `c + ε ≤ 1/4`, `e^{c+ε} h ≤ 8`; the pure twist base
(no seam), a general insertion curve with the data of
`insertionBounds_coarseOperatorC_of_enlargedInverse`, one `θ`; the strip margin (l.18359–18365) is
not used. The exponential of the series is `det D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ)
    (hL : Odd L) {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1) (hs : Fintype.card s ≤ 4) {h h' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (α : s),
      ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h')
    {cs ε 𝒮 : ℝ} (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (hcsμ : cs * (2 * √(h * h') + 6) ≤ μ / 2)
    (hε : 0 ≤ ε) (h4 : cs + ε ≤ 1 / 4) (hθh : Real.exp (cs + ε) * h ≤ 8) (h𝒮 : 1 ≤ 𝒮)
    (hsmall : 146 * cs * 𝒮 ≤ 1 / 2)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    (hW : ∀ θ : Fin 3 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t)).det ∧
      (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t))⁻¹ : ℝ) ≤ 𝒮)
    (θ : Fin 3 → ℂ) (hθ : ∀ μ, |(θ μ).im| ≤ cs * J) {g₁ : ℝ} (hg₁ : b⁻¹ + 4 / μ ≤ g₁)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {p₀ x : ℝ} (hP : (#P : ℝ) ≤ p₀) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) * (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i‖ ≤
        16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) *
            (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
              (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
                twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i) =
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T)).det /
          (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det := by
  obtain ⟨hDu, hD⟩ := isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip p γ w ρ b μ
    hγ hρ hw0 hw hL hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ θ hθ
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  have hη1 : ((L ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLk1
  have hJN : cs * J / ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ)⁻¹ * cs := by
    rw [hN]
    field_simp
  have hph : ((2 : ℕ) + 1 : ℝ) * (cs * J) / (2 * J) = 3 * cs / 2 := by
    field_simp
    ring
  have hexp : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖Complex.exp (u * a)‖ ≤ Real.exp ‖a‖ := fun u hu a ↦
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2))
  have hexp' : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖(Complex.exp (u * a))⁻¹‖ ≤ Real.exp ‖a‖ := fun u hu a ↦ by
    rw [← Complex.exp_neg, ← mul_neg]
    exact (hexp u hu (-a)).trans_eq (by rw [norm_neg])
  have hd' : ∀ y, ‖d y‖ ≤ 3 / 2 * ε := fun y ↦ (hd y).trans (by split_ifs <;> linarith)
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le_of_curveInput
    p γ w ρ b μ hw hb.le hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcs.le hε h4 hθh
    (by linarith) hsmall hcε d hU hd' hW hθ
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, bondChargeC p c y (Fin.last 3) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (t * c l)) y (Fin.last 3)‖ ≤ Real.exp (cs + ε) := by
    intro t ht y _
    rw [bondPhaseC_mul_exp, norm_mul]
    have h1 := norm_bondPhaseC_constantLinkC_le p (N := L ^ k * J) hθ y (Fin.last 3)
    rw [hJN] at h1
    have h2 : ‖Complex.exp (t * bondChargeC p c y (Fin.last 3))‖ ≤ Real.exp ε :=
      (hexp t ht _).trans (Real.exp_le_exp.2 ((hcε y).trans (mul_le_of_le_one_left hε hη1)))
    calc _ ≤ Real.exp (((L ^ k : ℕ) : ℝ)⁻¹ * cs) * Real.exp ε :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp cs * Real.exp ε := by
          gcongr
          exact mul_le_of_le_one_left hcs.le hη1
      _ = Real.exp (cs + ε) := (Real.exp_add _ _).symm
  have hψθ : ∀ y, ‖(twistBlockPhase L k J θ y : ℂ)‖ ≤ Real.exp (3 * cs / 2) ∧
      ‖(((twistBlockPhase L k J θ y)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * cs / 2) := fun y ↦ by
    have hb := norm_twistBlockPhase_le (k := k) (J := J) hL hθ y
    rw [hph] at hb
    exact hb
  have hsum : Real.exp (3 * cs / 2) * Real.exp (3 / 2 * ε) = Real.exp (3 * (cs + ε) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      ‖((twistBlockPhase L k J θ * U t) y : ℂ)‖ ≤ Real.exp (3 * (cs + ε) / 2) := by
    intro t ht y
    rw [Pi.mul_apply, Units.val_mul, norm_mul, hU]
    calc _ ≤ Real.exp (3 * cs / 2) * Real.exp ‖d y‖ :=
          mul_le_mul (hψθ y).1 (hexp t ht _) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (3 * cs / 2) * Real.exp (3 / 2 * ε) := by
          gcongr
          exact hd' y
      _ = _ := hsum
  have hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      ‖((((twistBlockPhase L k J θ * U t) y)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * (cs + ε) / 2) := by
    intro t ht y
    rw [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val (U t y), hU]
    calc _ ≤ Real.exp (3 * cs / 2) * Real.exp ‖d y‖ :=
          mul_le_mul (hψθ y).2 (hexp' t ht _) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (3 * cs / 2) * Real.exp (3 / 2 * ε) := by
          gcongr
          exact hd' y
      _ = _ := hsum
  exact norm_tsum_trace_log_twistCoarseOperatorC_le_of_enlargedInverse p γ w ρ b μ hw hb.le hb1
    hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hhop θ hDu (hD.trans hg₁)
    (θph := Real.exp (cs + ε)) (𝔦 := cs + ε) hε (Real.exp_pos _).le hθh h4 hcP hcε d hU hd hz
    hψ hψ' h𝒮 hseg hT hP hεx hcond

end PrintRoute

section Periodic

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ η b μ : ℝ)

/-- **The logarithmic series of the insertion is `2π`-periodic in each twist variable** (QED3.tex
31a47c5 l.18369–18374: "`2π`-periodic in each twist variable. For real twists, periodicity is
conjugation by the periodic gauge factor `exp(-2πi c_μ/ℓ_*)`; the identity theorem extends it to the
strip"). Here the conjugation holds at EVERY complex twist, and the identity principle is not
needed: for balanced weights, `η ≠ 0` and `p` sending unit vectors to unit vectors, the twist `θ +
2π e_{ν₀}` conjugates both the twisted base `D(c_θ)` and the insertion point `D(c_θ e^{T c}, ψ_θ V)`
by the same block diagonal (`coarseOperatorC_gauge`, the gauge factor of
`det_twistCoarseOperatorC_add_two_pi`), and the trace powers of `D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ V) -
D(c_θ))` are invariant (`Matrix.trace_pow_conj_inv_mul_sub`). Any link direction `c`, any phase
factor `V` and any `T ∈ ℂ`. -/
theorem tsum_trace_log_twistCoarseOperatorC_curve_add_two_pi
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : η ≠ 0)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) (θ : Fin (n + 1) → ℂ) (ν₀ : Fin (n + 1))
    (c : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → ℂ)
    (V : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ) (T : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ η b μ
            (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ))⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
            (fun l ↦ constantLinkC (fun ν ↦
              (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) ν /
                ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l))
            (twistBlockPhase L k J (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) * V) -
          twistCoarseOperatorC p γ w ρ η b μ
            (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ))) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * V) -
          twistCoarseOperatorC p γ w ρ η b μ θ)) ^ i).trace / i := by
  set g : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ :=
    fun x ↦ Circle.toUnits (ZMod.toCircle (x ν₀)) with hg
  set κ : (Fin (n + 1) → ZMod J) → ℂˣ :=
    fun y ↦ Circle.toUnits (ZMod.toCircle (torusBlockCenter (L ^ k) J y ν₀)) with hκ
  have hψ0 : twistBlockPhase L k J (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) =
      fun x ↦ twistBlockPhase L k J θ x * g x * (κ (torusBlockIndex (L ^ k) J x))⁻¹ :=
    funext fun x ↦ twistBlockPhase_add_two_pi θ ν₀ x
  have hψV : twistBlockPhase L k J (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) * V =
      fun x ↦ (twistBlockPhase L k J θ * V) x * g x * (κ (torusBlockIndex (L ^ k) J x))⁻¹ := by
    rw [hψ0]
    funext x
    simp only [Pi.mul_apply]
    ac_rfl
  have hg0 := coarseOperatorC_gauge p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hw
    (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ))
    (constantLinkC fun ν ↦ (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) ν /
      ((L ^ k * J : ℕ) : ℂ))
    (twistBlockPhase L k J θ) g κ hη (fun x i ↦ bondPhaseC_twist_add_two_pi p hp θ ν₀ x i)
  have hcurve : ∀ x i, bondPhaseC p (fun l ↦ constantLinkC (fun ν ↦
        (θ + Pi.single ν₀ (2 * Real.pi : ℂ) : Fin (n + 1) → ℂ) ν /
          ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l)) x i =
      (((g x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p (fun l ↦ constantLinkC (fun ν ↦ θ ν /
        ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l)) x i * g (chamberNeighbor p x i).1 :=
    fun x i ↦ by
      rw [bondPhaseC_mul_exp, bondPhaseC_mul_exp, bondPhaseC_twist_add_two_pi p hp θ ν₀ x i]
      simp only [hg]
      ring
  have hg1 := coarseOperatorC_gauge p γ w ρ (torusBlockIndex (L ^ k) J) η b μ hw _ _
    (twistBlockPhase L k J θ * V) g κ hη hcurve
  have hAB : diagonal (fun a : (Fin (n + 1) → ZMod J) × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a : (Fin (n + 1) → ZMod J) × s ↦ (κ a.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  unfold twistCoarseOperatorC
  rw [hψV, hψ0, hg1, hg0]
  simp only [Matrix.trace_pow_conj_inv_mul_sub hAB]

open scoped Matrix.Norms.L2Operator in
/-- **The logarithmic series of the insertion is holomorphic in the twist** (QED3.tex 31a47c5
l.18369: "The function is holomorphic there"; eq:interacting-free-coarse-log l.18169–18172), on
every open set `S` of twists where the fine block operators at the base `c_θ` and at the insertion
point `(c_θ e^{T c}, ψ_θ V)` are invertible, `D(c_θ)` is invertible, and `‖D(c_θ)⁻¹ (D(c_θ e^{T c},
ψ_θ V) - D(c_θ))‖ < 1` (`L²` operator norm): the entries are analytic in `θ`
(`analyticOnNhd_twistCoarseOperatorC_apply`, `analyticOnNhd_coarseOperatorC_apply`,
`Matrix.analyticOnNhd_ringInverse_apply`) and the trace of the logarithmic series of an analytic
family of norm below one is analytic (`Matrix.analyticOnNhd_tsum_trace_log_comp`). Label RV149-d.
HOLOMORPHY FOR A VARIABLE OPEN SET UNDER FOUR HYPOTHESES. `S` is any open set of twists on which the
two fine block operators and `D(c_θ)` are invertible and `‖X(θ)‖ < 1`. The print's "holomorphic
there" (l.18369) is on its larger open strip (l.18366); the instance at a strip, with the four
hypotheses derived from the strip statements, is not stated in this file. -/
theorem analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve {S : Set (Fin (n + 1) → ℂ)}
    (hS : IsOpen S) (c : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → ℂ)
    (V : (Fin (n + 1) → ZMod (L ^ k * J)) → ℂˣ) (T : ℂ)
    (hF : ∀ θ ∈ S, (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det ≠ 0)
    (hF' : ∀ θ ∈ S, (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l))
      (twistBlockPhase L k J θ * V)).det ≠ 0)
    (hD : ∀ θ ∈ S, IsUnit (twistCoarseOperatorC p γ w ρ η b μ θ).det)
    (hX : ∀ θ ∈ S, ‖(twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
          Complex.exp (T * c l)) (twistBlockPhase L k J θ * V) -
        twistCoarseOperatorC p γ w ρ η b μ θ)‖ < 1) :
    AnalyticOnNhd ℂ (fun θ ↦ ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * c l)) (twistBlockPhase L k J θ * V) -
          twistCoarseOperatorC p γ w ρ η b μ θ)) ^ i).trace / i) S := by
  have hD0 : ∀ a a', AnalyticOnNhd ℂ (fun θ ↦ twistCoarseOperatorC p γ w ρ η b μ θ a a') S :=
    fun a a' ↦ analyticOnNhd_twistCoarseOperatorC_apply p γ w ρ η b μ hF a a'
  have hD1 : ∀ a a', AnalyticOnNhd ℂ (fun θ ↦ coarseOperatorC p γ w ρ
      (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l))
      (twistBlockPhase L k J θ * V) a a') S := fun a a' ↦
    analyticOnNhd_coarseOperatorC_apply p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
      (fun l ↦ (analyticOnNhd_constantLinkC_twist S l).mul analyticOnNhd_const)
      (fun _ _ l ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (fun v ↦ by
        simp only [Pi.mul_apply, Units.val_mul]
        exact (analyticOnNhd_twistBlockPhase S v).mul analyticOnNhd_const) hF' a a'
  have hDi : ∀ a a', AnalyticOnNhd ℂ
      (fun θ ↦ (twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ a a') S := fun a a' ↦ by
    simp only [nonsing_inv_eq_ringInverse]
    exact Matrix.analyticOnNhd_ringInverse_apply hD0
      (fun θ hθ ↦ (isUnit_iff_isUnit_det _).2 (hD θ hθ)) a a'
  have hXe : ∀ a a', AnalyticOnNhd ℂ (fun θ ↦ ((twistCoarseOperatorC p γ w ρ η b μ θ)⁻¹ *
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
          Complex.exp (T * c l)) (twistBlockPhase L k J θ * V) -
        twistCoarseOperatorC p γ w ρ η b μ θ)) a a') S := fun a a' ↦
    Matrix.analyticOnNhd_mul_apply hDi (fun i j ↦ by
      simp only [Matrix.sub_apply]
      exact (hD1 i j).sub (hD0 i j)) a a'
  exact Matrix.analyticOnNhd_tsum_trace_log_comp hS hXe hX

end Periodic

end AffineSignedPerm
