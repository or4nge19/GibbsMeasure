/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistStrip

/-!
# The enlarged inverse on the insertion curve at a complex twist, from the real twisted base

In the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18353–18368) the connections
`c_θ + s t ĉ_c` of the insertion curve at a complex twist lie in the enlarged set `𝒲⁺`
(l.17676–17679), where the fine inverse is at most `2𝒮` (eq:interacting-enlarged-inverse,
l.17687–17696). The print reaches them by ONE enlargement of a point of `𝒲`, a domain that
carries the complex external connection (l.17416–17421, l.14748–14750). Here the terminal input
is at the REAL twists, and the curve point is reached by ONE Neumann enlargement of the real
twisted base `c_{Re θ}` along the imaginary twist and the insertion together. NARROWER THAN THE
PRINT, said first: the strip is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`, `ε` the charge of
the insertion, against the print's `c_τ = min{1/8, μ₋/48, (292𝒮)⁻¹}` (l.17676) with
`146 c_τ 𝒮 ≤ 1/2`; also `c + ε ≤ 1/4` and `e^{c+ε} h ≤ 8`. The constant of the bound of the
logarithmic series is the print's `C_K' = 1328 𝒮²` (l.17678).

* `AffineSignedPerm.bondChargeC_add`: the bond charge is additive in the link direction.
* `AffineSignedPerm.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le`: the
  fine inverse at every point of the insertion curve from the twisted base is at most `2𝒮`.
* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_le_of_realTwistInput`: the bound
  `16 g_1 C_K' p x` of the logarithmic series at a complex twist, a REDUCTION on the coarse
  covariance at the twist only (the terminal input at the real twists is a hypothesis).
* `AffineSignedPerm.isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip`: the coarse
  covariance at the twist, `‖D(c_θ)⁻¹‖ ≤ b⁻¹ + 4/μ` on the strip, by accretivity (no terminal
  input).
* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`: the bound
  `|g_D^θ| ≤ 16 g_1 C_K' p x` at a complex twist whose only input beyond the data is the terminal
  input at the real twists.

Label RV149-a. THE PRINT'S `B_1` FORM AT PARAMETERS, ON A CLOSED STRIP NARROWER THAN THE PRINT'S,
FROM THE TERMINAL INPUT AT THE REAL CONSTANT TWISTS. `𝒮`, `g₁`, `p₀`, `x` are universally bound: `𝒮
≥ 1` is any bound of `‖F(c_θ)⁻¹‖_ω` over the real constant twists `θ ∈ ℝ³`, for any weight `ω` with
the four listed properties (`ω ≡ 1` is one); `g₁ ≥ b⁻¹ + 4/μ`, `p₀ ≥ |P|`, `x ≥ ε`. The print's `𝒮 =
C^F(24/γ^F)³` (l.17438–17442) bounds `S_*` on all of `𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}`
(l.17416–17421); the hypothesis here is that bound at the real constants only (l.14746–14747), so
the least admissible `𝒮` is at most the print's and may be smaller. The bound is the print's `B_1`
(l.18180) when `𝒮 = C^F(24/γ^F)³`, `g₁ = b₋⁻¹ + 4/μ₋` (l.17784), `p₀ = p_β`, `x = e_*^{2ε}` are
supplied; this file supplies none of them. The strip `|Im θ_μ| ≤ cJ` is closed and at most `εJ`
narrower than the print's `τ_s = c_τ ℓ_*` (l.17676, l.18192); the print asserts the bound on a
LARGER OPEN strip (margin `ℓ_*(e_*^{2ε} − e_*^{3ε})`, l.18359–18368), which is not reached. Not
stated: `‖X‖ ≤ 1/2` and the convergence of the series (l.18224–18230), holomorphy and periodicity in
`θ`. (On the last two statements.)

## References

* QED3.tex 31a47c5: l.14744–14756, l.17409–17421, l.17676–17714, l.18169–18193,
  l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

/-- **The bond charge is additive in the link direction.** -/
theorem bondChargeC_add {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (c c' : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondChargeC p (c + c') x i = bondChargeC p c x i + bondChargeC p c' x i := by
  simp only [bondChargeC, Pi.add_apply]
  split_ifs <;> ring

open CubicalCell LatticeGauge AbelianGauge

section TwistCurve

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

/-- **eq:interacting-enlarged-inverse on the insertion curve at a complex twist, from the real
twisted base** (QED3.tex 31a47c5 l.18354–18357 with l.17687–17696 and l.14748–14750). NARROWER THAN
THE PRINT, said first: the strip is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`, `c + ε ≤ 1/4`,
`e^{c+ε} h ≤ 8`, where `(L^k)⁻¹ ε` bounds the photon charges of the insertion `c` and `(3/2) ε` its
phase direction `d`; the print's strip has `146 c_τ 𝒮 ≤ 1/2` (l.17676). HYPOTHESES: the terminal
input at every REAL twist (the fine block operator invertible with `‖F⁻¹‖_ω ≤ 𝒮`; the source's
`‖S_*(A)‖ ≤ 𝒮` on `𝒲`, the bound `𝒮` of l.17438–17450), `0 ≤ b ≤ 1`, odd `L` and the unit-block
geometry of `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`. CONCLUSION: at every
point `(c_θ e^{t c}, ψ_θ e^{t d})`, `t ∈ [0, 1]`, of the insertion curve from the twisted base, `F`
is invertible with `‖F⁻¹‖_ω ≤ 2𝒮`. PROOF: ONE Neumann enlargement
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`) of the real base `c_{Re θ}`
along `u ↦ (c_{Re θ} e^{u (c_i + t c)}, ψ_{Re θ} e^{u (d_i + t d)})`, `c_i`, `d_i` the imaginary
twist directions, with charges at most `(L^k)⁻¹ (c + ε)`. -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le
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
    (h𝒮 : 0 ≤ 𝒮) (hsmall : 146 * (cs + ε) * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cs * J)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε) :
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
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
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
  have hcε' : ∀ x, ‖bondChargeC p (ci + (t : ℂ) • c) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (cs + ε) := fun x ↦ by
    rw [bondChargeC_add, bondChargeC_smul]
    have h1 : ‖bondChargeC p ci x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * cs := by
      rw [← hJN, hci]
      exact norm_bondChargeC_twist_le p hθin x _
    have h2 : ‖(t : ℂ) * bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hcε x)
    calc _ ≤ ‖bondChargeC p ci x (Fin.last 3)‖ + ‖(t : ℂ) * bondChargeC p c x (Fin.last 3)‖ :=
          norm_add_le _ _
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * cs + ((L ^ k : ℕ) : ℝ)⁻¹ * ε := add_le_add h1 h2
      _ = _ := by ring
  have hdib : ∀ x, ‖di x‖ ≤ 3 * cs / 2 := fun x ↦ by
    have hb := norm_twistPhaseCharge_le (k := k) (J := J) hL hθin x
    rw [hph] at hb
    rw [hdidef]
    exact hb
  have hdd : ∀ x, ‖di x + (t : ℂ) * d x‖ ≤ 3 / 2 * (cs + ε) := fun x ↦ by
    have h2 : ‖(t : ℂ) * d x‖ ≤ 3 / 2 * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hd x)
    calc _ ≤ ‖di x‖ + ‖(t : ℂ) * d x‖ := norm_add_le _ _
      _ ≤ 3 * cs / 2 + 3 / 2 * ε := add_le_add (hdib x) h2
      _ = _ := by ring
  have hd' : ∀ x, ((L ^ k : ℕ) : ℝ)⁻¹ * ‖di x + (t : ℂ) * d x‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * (cs + ε)) := fun x ↦ by
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * (cs + ε)) :=
          mul_le_mul_of_nonneg_left (hdd x) hη.le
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
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ
    (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd
    hwm hwn (z := constantLinkC fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ))
    (c := ci + (t : ℂ) • c) (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * (cs + ε)) (θ := Real.exp (cs + ε))
    (𝔦 := cs + ε) (mul_nonneg hη.le (add_nonneg hcs hε)) (Real.exp_pos _).le hh hθh h4 hcε'
    hhop (twistBlockPhase L k J θr)
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (di x + (t : ℂ) * d x)))
      (Complex.exp_ne_zero _))
    (fun x ↦ di x + (t : ℂ) * d x) (fun r x ↦ rfl) hd' (fun u hu x _ ↦ ?_) (fun u hu x ↦ ?_)
    (fun u hu x ↦ ?_) h𝒮 (hF₀ fun μ ↦ (θ μ).re) (hS₀ fun μ ↦ (θ μ).re) ?_ (T := 1)
    ⟨zero_le_one, le_rfl⟩
  · simp only [Complex.ofReal_one] at hseg
    have hlink : (fun l ↦ (constantLinkC fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ)) l *
        Complex.exp (1 * (ci + (t : ℂ) • c) l)) =
        fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
          Complex.exp (t * c l) := by
      funext l
      have e := congrFun (constantLinkC_add_smul (X := Fin 3 → ZMod (L ^ k * J))
        ((L ^ k * J : ℕ) : ℂ) θr θi 1) l
      rw [hθ1] at e
      rw [e, hci]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Complex.exp_add]
      ring
    have hphase : (twistBlockPhase L k J θr * fun x ↦
        Units.mk0 (Complex.exp (1 * (di x + (t : ℂ) * d x))) (Complex.exp_ne_zero _)) =
        twistBlockPhase L k J θ * U t := by
      have e := twistBlockPhase_add_smul (L := L) (k := k) (J := J) θr θi 1
      rw [hθ1] at e
      rw [e]
      funext x
      apply Units.ext
      simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0, hU, hdidef, one_mul,
        Complex.exp_add]
      ring
    rw [hlink, hphase] at hseg
    exact hseg
  · rw [bondPhaseC_mul_exp, norm_mul]
    calc _ ≤ 1 * Real.exp ‖bondChargeC p (ci + (t : ℂ) • c) x (Fin.last 3)‖ :=
          mul_le_mul (hzr x) (hexp u hu _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * Real.exp (cs + ε) := by
          gcongr
          exact (hcε' x).trans (mul_le_of_le_one_left (add_nonneg hcs hε) hη1)
      _ = _ := one_mul _
  · simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0, norm_mul]
    calc _ ≤ 1 * Real.exp ‖di x + (t : ℂ) * d x‖ :=
          mul_le_mul (hψr x).1 (hexp u hu _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * Real.exp (3 * (cs + ε) / 2) := by
          gcongr
          exact (hdd x).trans_eq (by ring)
      _ = _ := one_mul _
  · rw [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul]
    have h2 : ‖(((Units.mk0 (Complex.exp (u * (di x + (t : ℂ) * d x)))
        (Complex.exp_ne_zero _))⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp ‖di x + (t : ℂ) * d x‖ := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact hexp' u hu _
    calc _ ≤ 1 * Real.exp ‖di x + (t : ℂ) * d x‖ :=
          mul_le_mul (hψr x).2 h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * Real.exp (3 * (cs + ε) / 2) := by
          gcongr
          exact (hdd x).trans_eq (by ring)
      _ = _ := one_mul _
  · calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * (cs + ε)) * 𝒮 =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * (cs + ε) * 𝒮) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hη.le
      _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^θ| ≤ B_1` at a complex twist with the print's `B_1` form at the `𝒮` of the hypothesis,
from the terminal input at the REAL twists: a REDUCTION on the coarse covariance at the twist**
(QED3.tex 31a47c5 prop:interacting-one-cell, proof l.18353–18368, with
eq:interacting-free-coarse-log l.18169–18172, `B_1` l.18180 and l.18220–18235). Label RV149-a. THE
PRINT'S `B_1` FORM AT PARAMETERS, ON A CLOSED STRIP NARROWER THAN THE PRINT'S, FROM THE TERMINAL
INPUT AT THE REAL CONSTANT TWISTS. `𝒮`, `g₁`, `p₀`, `x` are universally bound: `𝒮 ≥ 1` is any bound
of `‖F(c_θ)⁻¹‖_ω` over the real constant twists `θ ∈ ℝ³`, for any weight `ω` with the four listed
properties (`ω ≡ 1` is one); `g₁ ≥ b⁻¹ + 4/μ`, `p₀ ≥ |P|`, `x ≥ ε`. The print's `𝒮 = C^F(24/γ^F)³`
(l.17438–17442) bounds `S_*` on all of `𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}` (l.17416–17421);
the hypothesis here is that bound at the real constants only (l.14746–14747), so the least
admissible `𝒮` is at most the print's and may be smaller. The bound is the print's `B_1` (l.18180)
when `𝒮 = C^F(24/γ^F)³`, `g₁ = b₋⁻¹ + 4/μ₋` (l.17784), `p₀ = p_β`, `x = e_*^{2ε}` are supplied; this
file supplies none of them. The strip `|Im θ_μ| ≤ cJ` is closed and at most `εJ` narrower than the
print's `τ_s = c_τ ℓ_*` (l.17676, l.18192); the print asserts the bound on a LARGER OPEN strip
(margin `ℓ_*(e_*^{2ε} − e_*^{3ε})`, l.18359–18368), which is not reached. Not stated: `‖X‖ ≤ 1/2`
and the convergence of the series (l.18224–18230), holomorphy and periodicity in `θ`. NARROWER THAN
THE PRINT, said first: the strip is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`, `c + ε ≤ 1/4` and
`e^{c+ε} h ≤ 8` (`ε` the charge of the insertion), against the print's `|Im θ_μ| ≤ τ_s = c_τ ℓ_*`
with `c_τ = min{1/8, μ₋/48, (292𝒮)⁻¹}` (l.17676, l.18192). THE CONSTANT: the print's `B_1` form `16
g_1 C_K' p x`, `C_K' = 1328 𝒮²` (l.17678), the same on the strip as at the real twists (l.18368).
PREMISE, named first: the coarse covariance at the twist, `D(c_θ)` invertible with `‖D(c_θ)⁻¹‖ ≤
g_1` (eq:interacting-complex-covariance l.17807–17824). HYPOTHESIS (not a premise of the print's
step: its terminal input, l.17409–17421): the fine block operator at every REAL twist invertible
with `‖F⁻¹‖_ω ≤ 𝒮`. DISCHARGED: the enlarged inverse on the insertion curve
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le`, ONE enlargement of the real
twisted base) and the phase bounds of the curve at `θ_ph = e^{c+ε}`, `𝔦 = c + ε`. WEAKER than the
print, besides: the base is the pure twist `c_θ` (no seam), the insertion a general curve with the
data of `insertionBounds_coarseOperatorC_of_enlargedInverse`, one `θ` (holomorphy in `θ` and the
periodicity l.18369–18374 are not stated). Then with `|P| ≤ p`, `ε ≤ x` and `2 g_1 C_K' x ≤ 1/2`
(l.18190): the trace of the logarithmic series of `X(T) = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) -
D(c_θ))` has modulus at most `16 g_1 C_K' p x` and exponential `det D(c_θ e^{T c}, ψ_θ e^{T d}) /
det D(c_θ)`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_le_of_realTwistInput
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
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1) (hs : Fintype.card s ≤ 4) {h : ℝ}
    (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    {cs ε 𝒮 : ℝ} (hcs : 0 ≤ cs) (hε : 0 ≤ ε) (h4 : cs + ε ≤ 1 / 4)
    (hθh : Real.exp (cs + ε) * h ≤ 8) (h𝒮 : 1 ≤ 𝒮) (hsmall : 146 * (cs + ε) * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (θ : Fin 3 → ℂ) (hθ : ∀ μ, |(θ μ).im| ≤ cs * J) {g₁ : ℝ}
    (hDu : IsUnit (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det)
    (hD : ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹‖ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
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
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le p γ w ρ b μ
    hw hb0 hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcs hε h4 hθh (by linarith) hsmall
    hF₀ hS₀ hθ hcε d hU hd'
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
          exact mul_le_of_le_one_left hcs hη1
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
  exact norm_tsum_trace_log_twistCoarseOperatorC_le_of_enlargedInverse p γ w ρ b μ hw hb0 hb1
    hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hhop θ hDu hD (θph := Real.exp (cs + ε))
    (𝔦 := cs + ε) hε (Real.exp_pos _).le hθh h4 hcP hcε d hU hd hz hψ hψ' h𝒮 hseg hT hP hεx
    hcond

open scoped Matrix.Norms.L2Operator in
/-- **eq:interacting-complex-covariance at the coarse twisted operator on the strip** (QED3.tex
31a47c5 l.17807–17824; at `D_k(c_θ)`, l.14748–14752: "`c_θ = c_{Re θ} + A_1` with `e_*|A_1|_∞ ≤ c_τ
≤ μ₋/48`"). Label RV149-b. eq:interacting-complex-covariance AT THE CONSTANT TWISTS ONLY, WITH A
SMALLNESS STRONGER THAN THE DISPLAY'S. `A_r = c_{Re θ}` and `A_1` the constant imaginary twist;
`F_*` is invertible by accretivity, with no terminal input (the print takes the invertibility from
eq:interacting-enlarged-inverse, l.14751–14753). The hypothesis `c(2√(hh′)+6) ≤ μ/2` is `c ≤ μ/30`
at the chamber rows `h = h′ = 9/2`; the display asks `e_*|A_1|_∞ ≤ μ_*/24` (l.17810, from `‖D_A −
D_{A_r}‖ ≤ 12 e_*|A_1|_∞`, l.17812). The print's use `c_τ ≤ μ₋/48` (l.14750) satisfies it; twists
with `μ/30 < |Im θ_ν|/J ≤ μ/24` are in the display's range and not in this statement's. The bound
`b⁻¹ + 4/μ` is at the statement's own `b`, `μ`; it is at most the print's `g_1 = b₋⁻¹ + 4/μ₋`
(l.17784) when `b ≥ b₋`, `μ ≥ μ₋`. For Hermitian `γ`, `ρ ≥ 0`, nonnegative balanced weights, odd
`L`, `0 < b ≤ 1`, `μ > 0`, hop row sums `h`, `h'` of the last bond blocks of `γ` and `-γᵀ`, and a
twist with `|Im θ_ν| ≤ c J`, `0 < c ≤ 1/8`, `c (2 √(h h') + 6) ≤ μ/2`: `D(c_θ)` is invertible and
`‖D(c_θ)⁻¹‖ ≤ b⁻¹ + 4/μ` (`≤ g_1 = b₋⁻¹ + 4/μ₋`, l.17784, for `b ≥ b₋`, `μ ≥ μ₋`). No terminal
input: the fine operator is invertible by accretivity (`isUnit_det_blockedOperatorC_twist`), the
closeness to the real twist `Re θ` is `l2_opNorm_fineOperatorC_twist_sub_le`, the smallness
`twistSmallness_of_le`, and the covariance `isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le`.
Against the print: its `c_τ ≤ min{1/8, μ₋/48}` (l.17676) meets both conditions at the chamber rows
`h = h' = 9/2` (`15 c_τ ≤ 15 μ₋/48 < μ/2`). -/
theorem isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hL : Odd L) (hb : 0 < b) (hb1 : b ≤ 1)
    (hμ : 0 < μ) {h h' cs : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin 3)) (α : s),
      ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h')
    (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (hcsμ : cs * (2 * √(h * h') + 6) ≤ μ / 2)
    (θ : Fin 3 → ℂ) (hθ : ∀ ν, |(θ ν).im| ≤ cs * J) :
    IsUnit (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det ∧
      ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹‖ ≤ b⁻¹ + 4 / μ := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  obtain ⟨hsR, hsm, hphase⟩ := twistSmallness_of_le (M := ((L ^ k : ℕ) : ℝ))
    (H := √(h * h')) hLk1 hb.le hb1 (Real.sqrt_nonneg _) hμ hcs hcs8 hcsμ
  have ht1 : cs * J / ((L ^ k * J : ℕ) : ℝ) = cs / (L ^ k : ℕ) := by
    push_cast
    field_simp
  have ht2 : ((2 : ℕ) + 1 : ℝ) * (cs * J) / J = 3 * cs := by
    field_simp
    ring
  have ht3 : ((2 : ℕ) + 1 : ℝ) * (cs * J) / (2 * J) = 3 * cs / 2 := by
    field_simp
    ring
  have hηinv : (((L ^ k : ℕ) : ℝ)⁻¹)⁻¹ = ((L ^ k : ℕ) : ℝ) := inv_inv _
  have hF := isUnit_det_blockedOperatorC_twist p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ hγ hρ hw0 hw hη
    hb.le hL hθ hh hh' hhop hhop' (by rw [hηinv, ht1, ht2]; exact hsm)
  have hph : Real.exp (((2 : ℕ) + 1 : ℝ) * (cs * J) / (2 * J)) ≤ √2 := by
    rw [ht3]
    exact hphase
  refine isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
    hγ hρ hw0 hw hη hb hμ θ (fun x ↦ (norm_twistBlockPhase_le hL hθ x).1.trans hph)
    (fun x ↦ (norm_twistBlockPhase_le hL hθ x).2.trans hph) hF
    (constantLink fun ν ↦ (θ ν).re / (L ^ k * J : ℕ)) ?_
  refine (l2_opNorm_fineOperatorC_twist_sub_le p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ μ hw hη hθ hh hh'
    hhop hhop').trans ?_
  rw [hηinv, ht1]
  exact hsR

open scoped Matrix.Norms.L2Operator in
/-- **`|g_D^θ| ≤ B_1` at a complex twist, the print's `B_1` form at the `𝒮` of the hypothesis, with
the terminal input at the REAL twists as the only input beyond the data** (QED3.tex 31a47c5
prop:interacting-one-cell, proof l.18353–18368, with eq:interacting-free-coarse-log l.18169–18172,
`B_1` l.18180, l.18190 and l.18220–18235). Label RV149-a. THE PRINT'S `B_1` FORM AT PARAMETERS, ON A
CLOSED STRIP NARROWER THAN THE PRINT'S, FROM THE TERMINAL INPUT AT THE REAL CONSTANT TWISTS. `𝒮`,
`g₁`, `p₀`, `x` are universally bound: `𝒮 ≥ 1` is any bound of `‖F(c_θ)⁻¹‖_ω` over the real constant
twists `θ ∈ ℝ³`, for any weight `ω` with the four listed properties (`ω ≡ 1` is one); `g₁ ≥ b⁻¹ +
4/μ`, `p₀ ≥ |P|`, `x ≥ ε`. The print's `𝒮 = C^F(24/γ^F)³` (l.17438–17442) bounds `S_*` on all of `𝒲
= {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}` (l.17416–17421); the hypothesis here is that bound at the
real constants only (l.14746–14747), so the least admissible `𝒮` is at most the print's and may be
smaller. The bound is the print's `B_1` (l.18180) when `𝒮 = C^F(24/γ^F)³`, `g₁ = b₋⁻¹ + 4/μ₋`
(l.17784), `p₀ = p_β`, `x = e_*^{2ε}` are supplied; this file supplies none of them. The strip `|Im
θ_μ| ≤ cJ` is closed and at most `εJ` narrower than the print's `τ_s = c_τ ℓ_*` (l.17676, l.18192);
the print asserts the bound on a LARGER OPEN strip (margin `ℓ_*(e_*^{2ε} − e_*^{3ε})`,
l.18359–18368), which is not reached. Not stated: `‖X‖ ≤ 1/2` and the convergence of the series
(l.18224–18230), holomorphy and periodicity in `θ`. NARROWER THAN THE PRINT, said first: the strip
is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2` (`ε` the charge of the insertion), against the
print's `τ_s = c_τ ℓ_*`, `c_τ = min{1/8, μ₋/48, (292𝒮)⁻¹}` (l.17676, l.18192), and the print asserts
its bound on a larger open strip (l.18359–18368), which is not reached. THE PRINT'S LINES, token by
token: "For `|Im θ_μ| ≤ τ_s`" (l.18354–18355): `|Im θ_μ| ≤ c J` (`J = ℓ_*`) with `0 < c ≤ 1/8`, `c
(2 √(h h') + 6) ≤ μ/2`, `c + ε ≤ 1/4`, `e^{c+ε} h ≤ 8`, `146 (c + ε) 𝒮 ≤ 1/2`; "the connections
`c_θ + s t ĉ_c` lie in `𝒲⁺`" (l.18355–18357): DISCHARGED, one enlargement of the real twisted base
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le`) from the HYPOTHESIS that at
every real twist the fine block operator is invertible with `‖F⁻¹‖_ω ≤ 𝒮` (the print's terminal
input on `𝒲`, which contains the real constants, l.14746–14747, l.17409–17421); "and
`‖D_*(c_θ)⁻¹‖_op ≤ g_1`" (l.18357–18358): DISCHARGED
(`isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip`), with `b⁻¹ + 4/μ ≤ g_1`; "There is
a positive strip margin ... absorbed into `𝔛_*`" (l.18359–18366): not used (the strip is closed);
"On this larger open strip, eq:interacting-enlarged-derivative gives the same matrix power-series
bound `|g_D^θ| ≤ B_1`" (l.18366–18368): the conclusion `16 g_1 C_K' p x` on the closed strip of the
first token; the print's sentence is about its larger open strip, which is not reached; `C_K' = 1328
𝒮²`, with `2 g_1 C_K' x ≤ 1/2` (l.18190), `|P| ≤ p` (`p_β`) and `ε ≤ x` (`e_*^{2ε}`); "The function
is holomorphic there and `2π`-periodic" (l.18369–18370): not stated here. WEAKER than the print,
besides: the base is the pure twist `c_θ` (no seam), the insertion a general curve with the data of
`insertionBounds_coarseOperatorC_of_enlargedInverse`, one `θ`. The exponential of the series is `det
D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip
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
    (hsmall : 146 * (cs + ε) * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (θ : Fin 3 → ℂ) (hθ : ∀ μ, |(θ μ).im| ≤ cs * J) {g₁ : ℝ} (hg₁ : b⁻¹ + 4 / μ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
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
  exact norm_tsum_trace_log_twistCoarseOperatorC_le_of_realTwistInput p γ w ρ b μ hw hb.le hb1
    hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hhop hcs.le hε h4 hθh h𝒮 hsmall hF₀ hS₀ θ hθ hDu
    (hD.trans hg₁) hcP hcε d hU hd hT hP hεx hcond

end TwistCurve

end AffineSignedPerm
