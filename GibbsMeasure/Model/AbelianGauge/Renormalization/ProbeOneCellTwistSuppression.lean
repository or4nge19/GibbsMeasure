/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistPrintRoute
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripOscillation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSupply

/-!
# The coarse logarithm on the carrier strip: holomorphy and the twist suppression

In the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18353–18392) the logarithmic
series `g_D^θ(t)` of the insertion is bounded by `B_1` on a strip in the twist, holomorphic and
`2π`-periodic there, and its Fourier coefficients give the suppression
`|g_D^θ(t) - g_D^0(t)| ≤ 52 B_1 e^{-τ_s}` (eq:interacting-twist-suppression). Here the strip is
the carrier's `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2` (one enlargement of the real twisted
base by the imaginary twist and the insertion together), NARROWER than the print's
`τ_s = c_τ ℓ_*` (l.17676, l.18192) by the charge `ε` of the insertion; the exponent of the
suppression is `c J`, not `τ_s`. The terminal input at the real twists is a hypothesis of the
first three statements; the last supplies it at existential constants `C^F`, `γ^F`.

* `AffineSignedPerm.isUnit_det_and_norm_twistCurveInsertion_le_of_strip`: at one twist of the
  strip, the fine operators at the base and at the insertion point and `D(c_θ)` are invertible,
  and `‖D(c_θ)⁻¹ (D(insertion) - D(c_θ))‖ ≤ 2 g_1 C_K' ε`.
* `AffineSignedPerm.analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip`: the series is
  analytic on the open carrier strip.
* `AffineSignedPerm.norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip`: for real twists,
  `|g_D^θ(T) - g_D^{θ'}(T)| ≤ 50 B e^{-c J}`, and `≤ 50 e B e^{-(c + ε) J}` when `ε J ≤ 1`.
* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip`: the same
  with the terminal input at the real twists supplied (existential `C^F`, `γ^F`; no premise on the
  fine inverse).

## References

* QED3.tex 31a47c5: l.17676–17696, l.18169–18193, l.18353–18392.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section StripSuppression

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

open scoped Matrix.Norms.L2Operator in
/-- **The four conditions of the holomorphy at one twist of the carrier strip** (QED3.tex 31a47c5
l.18354–18358 and l.18366–18369; eq:interacting-enlarged-inverse l.17687–17696 on the insertion
curve; eq:interacting-complex-covariance l.17805–17823). NARROWER THAN THE PRINT, said first: the
strip is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`, against `146 c_τ 𝒮 ≤ 1/2` for the print's
`c_τ` (l.17676); the terminal input at the real twists is a HYPOTHESIS (the fine block operator
invertible with `‖F⁻¹‖_ω ≤ 𝒮` at every real twist). With the data of
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` at `T ∈ [0, 1]`: the fine block operators
at the twisted base `c_θ` and at the insertion point `(c_θ e^{T c}, ψ_θ e^{T d})` are
invertible, `D(c_θ)` is invertible, and
`‖D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))‖ ≤ 2 g_1 C_K' ε`, `C_K' = 1328 𝒮²`: the first
bound of `insertionBounds_coarseOperatorC_of_enlargedInverse` at the enlarged inverse
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le`, with the covariance
`isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip`. -/
theorem isUnit_det_and_norm_twistCurveInsertion_le_of_strip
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
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det ≠ 0 ∧
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l * Complex.exp (T * c l))
        (twistBlockPhase L k J θ * U T)).det ≠ 0 ∧
      IsUnit (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det ∧
      ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)‖ ≤
        2 * g₁ * (1328 * 𝒮 ^ 2) * ε := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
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
    hw hb.le hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcs.le hε h4 hθh (by linarith)
    hsmall hF₀ hS₀ hθ hcε d hU hd'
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
  obtain ⟨hDu, hD⟩ := isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip p γ w ρ b μ
    hγ hρ hw0 hw hL hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ θ hθ
  have hbase : (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
      Complex.exp (((0 : ℝ) : ℂ) * c l)) = constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) := by
    funext l
    simp
  have hbase' : twistBlockPhase L k J θ * U ((0 : ℝ) : ℂ) = twistBlockPhase L k J θ := by
    funext y
    refine Units.ext ?_
    simp [hU]
  have hF0 : IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det := by
    rw [← hbase, ← hbase']
    exact (hseg 0 ⟨le_rfl, zero_le_one⟩).1
  have hFT := (hseg T hT).1
  unfold twistCoarseOperatorC at hDu hD ⊢
  obtain ⟨hop, -⟩ := insertionBounds_coarseOperatorC_of_enlargedInverse p γ w ρ
    (torusBlockIndex (L ^ k) J) hw hη hb.le hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hε
    (Real.exp_pos _).le hh hθh h4 hcP hcε hhop (twistBlockPhase L k J θ) d hU hd hz hψ hψ' h𝒮
    hseg (hD.trans hg₁) hT
  exact ⟨hF0.ne_zero, hFT.ne_zero, hDu, hop⟩

open scoped Matrix.Norms.L2Operator in
/-- **The logarithmic series of the insertion is holomorphic on the open carrier strip**
(QED3.tex 31a47c5 l.18369: "The function is holomorphic there"; eq:interacting-free-coarse-log
l.18169–18172). NARROWER THAN THE PRINT, said first: the open strip `|Im θ_μ| < c J` with
`146 (c + ε) 𝒮 ≤ 1/2`, not the print's larger open strip around `|Im θ_μ| ≤ τ_s`
(l.18359–18368); the terminal input at the real twists is a HYPOTHESIS. The four conditions of
`analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve` hold at every twist of the open strip
(`isUnit_det_and_norm_twistCurveInsertion_le_of_strip`; `‖X‖ ≤ 2 g_1 C_K' x ≤ 1/2 < 1` from
`ε ≤ x` and `2 g_1 C_K' x ≤ 1/2`, l.18190). -/
theorem analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip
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
    {g₁ : ℝ} (hg₁ : b⁻¹ + 4 / μ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) :
    AnalyticOnNhd ℂ (fun θ ↦ ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i)
      {θ | ∀ ν, |(θ ν).im| < cs * J} := by
  have hg0 : 0 ≤ g₁ := (add_pos (inv_pos.2 hb) (div_pos four_pos hμ)).le.trans hg₁
  have hC : 0 ≤ 2 * g₁ * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_two hg0) (by positivity)
  have hS : IsOpen {θ : Fin 3 → ℂ | ∀ ν, |(θ ν).im| < cs * J} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun ν ↦ isOpen_lt
      (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply ν))) continuous_const
  have key := fun (θ : Fin 3 → ℂ) (hθ : ∀ ν, |(θ ν).im| < cs * J) ↦
    isUnit_det_and_norm_twistCurveInsertion_le_of_strip p γ w ρ b μ hγ hρ hw0 hw hb hb1 hμ hL
      hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮 hsmall
      hF₀ hS₀ θ (fun ν ↦ (hθ ν).le) hg₁ hcP hcε d hU hd hT
  refine analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_curve p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
    hS c (U T) T (fun θ hθ ↦ (key θ hθ).1) (fun θ hθ ↦ (key θ hθ).2.1)
    (fun θ hθ ↦ (key θ hθ).2.2.1) fun θ hθ ↦ ?_
  exact ((key θ hθ).2.2.2.trans (mul_le_mul_of_nonneg_left hεx hC)).trans_lt
    (hcond.trans_lt (by norm_num))

open scoped Matrix.Norms.L2Operator in
/-- **The twist suppression on the carrier strip, at the exponent `c ℓ_*`, which is not the
print's `τ_s`** (compare QED3.tex 31a47c5 eq:interacting-twist-suppression, l.18375–18392). SAID
FIRST: the exponent is `c J` (`J = ℓ_*`) for the carrier's strip `|Im θ_μ| ≤ c J` with
`146 (c + ε) 𝒮 ≤ 1/2`, NOT the print's `τ_s = c_τ ℓ_*` with `146 c_τ 𝒮 ≤ 1/2` (l.17676,
l.18192). OF THE TWO CONDITIONS OF l.18192–18193 IT REPLACES BOTH: `τ_s ≥ 1` by `c J ≥ 1` at the
compiled width (`hτ`); the fourth one-cell condition `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` is not
closed as printed: with `c' = c + ε`, which meets `146 c' 𝒮 ≤ 1/2`, the bound is
`50 B e^{ε J} e^{-c' J}`, the print's form at `c'` times the factor `e^{ε J}`, at most `e` under
`ε J ≤ 1` (a HYPOTHESIS of the second conjunct; no stop condition of the print is used). The
terminal input at the real twists is a HYPOTHESIS. The print has `52` (l.18388); here `50`
(`Complex.norm_sub_le_of_two_pi_polystrip_three`: a
`2π`-periodic function holomorphic and bounded by `B` on the open strip of width `τ ≥ 1`). With
`B = 16 g_1 C_K' p x`, `C_K' = 1328 𝒮²` (`norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`
on the open strip), the periodicity `tsum_trace_log_twistCoarseOperatorC_curve_add_two_pi` and
the holomorphy `analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip`: for `c J ≥ 1` and
real twists `θ`, `θ'`, `|g_D^θ(T) - g_D^{θ'}(T)| ≤ 50 B e^{-c J}`. -/
theorem norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ)
    (hL : Odd L) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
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
    {g₁ : ℝ} (hg₁ : b⁻¹ + 4 / μ ≤ g₁)
    {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ} {P : Finset (Fin 3 → ZMod J)}
    (hcP : ∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) J x.1 ∈ P ∧
        torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε)
    {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ)
    (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0))
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) {p₀ x : ℝ} (hP : (#P : ℝ) ≤ p₀) (hεx : ε ≤ x)
    (hcond : 2 * g₁ * (1328 * 𝒮 ^ 2) * x ≤ 1 / 2) (hτ : 1 ≤ cs * J) (θ θ' : Fin 3 → ℝ) :
    ‖∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U T) -
            twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^ i).trace /
          i -
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ' i : ℂ)) * U T) -
            twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))) ^ i).trace /
          i‖ ≤
        50 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) * Real.exp (-(cs * J)) ∧
      (ε * J ≤ 1 →
        ‖∑' i : ℕ, (-1) ^ (i + 1) *
            (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
              (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U T) -
                twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                  i).trace / i -
          ∑' i : ℕ, (-1) ^ (i + 1) *
            (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))⁻¹ *
              (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ' i : ℂ)) * U T) -
                twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))) ^
                  i).trace / i‖ ≤
          50 * Real.exp 1 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) *
            Real.exp (-((cs + ε) * J))) := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  let G : (Fin 3 → ℂ) → ℂ := fun ϑ ↦ ∑' i : ℕ, (-1) ^ (i + 1) *
    (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ ϑ)⁻¹ *
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (fun l ↦ constantLinkC (fun ν ↦ ϑ ν / ((L ^ k * J : ℕ) : ℂ)) l *
          Complex.exp (T * c l)) (twistBlockPhase L k J ϑ * U T) -
        twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ ϑ)) ^ i).trace / i
  have hper : ∀ (ν₀ : Fin 3) (ϑ : Fin 3 → ℂ),
      G (ϑ + Pi.single ν₀ (2 * Real.pi : ℂ)) = G ϑ := fun ν₀ ϑ ↦
    tsum_trace_log_twistCoarseOperatorC_curve_add_two_pi p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw
      (inv_ne_zero hLk.ne') hp ϑ ν₀ c (U T) T
  have hd₁ : DifferentiableOn ℂ G {ϑ | ∀ ν, |(ϑ ν).im| < cs * J} :=
    (analyticOnNhd_tsum_trace_log_twistCoarseOperatorC_of_strip p γ w ρ b μ hγ hρ hw0 hw hb hb1
      hμ hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮
      hsmall hF₀ hS₀ hg₁ hcP hcε d hU hd hT hεx hcond).differentiableOn
  have hB : ∀ ϑ : Fin 3 → ℂ, (∀ ν, |(ϑ ν).im| < cs * J) →
      ‖G ϑ‖ ≤ 16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x := fun ϑ hϑ ↦
    (norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip p γ w ρ b μ hγ hρ hw0 hw hb hb1 hμ hL
      hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮 hsmall
      hF₀ hS₀ ϑ (fun ν ↦ (hϑ ν).le) hg₁ hcP hcε d hU hd hT hP hεx hcond).1
  have key : ‖G (fun i ↦ (θ i : ℂ)) - G (fun i ↦ (θ' i : ℂ))‖ ≤
      50 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) * Real.exp (-(cs * J)) :=
    Complex.norm_sub_le_of_two_pi_polystrip_three hτ hper hd₁ hB θ θ'
  have hB0 : 0 ≤ 16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x :=
    (norm_nonneg _).trans (hB 0 fun ν ↦ by simpa using mul_pos hcs hJ)
  refine ⟨key, fun hεJ ↦ key.trans ?_⟩
  have he : Real.exp (-(cs * J)) = Real.exp (ε * J) * Real.exp (-((cs + ε) * J)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (ε * J) ≤ Real.exp 1 := Real.exp_le_exp.2 hεJ
  have h50 : 0 ≤ 50 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) := by linarith
  rw [he]
  calc 50 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) *
        (Real.exp (ε * J) * Real.exp (-((cs + ε) * J)))
      ≤ 50 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) *
        (Real.exp 1 * Real.exp (-((cs + ε) * J))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h50
    _ = 50 * Real.exp 1 * (16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x) * Real.exp (-((cs + ε) * J)) := by
        ring

end StripSuppression

open scoped Matrix.Norms.L2Operator in
/-- **The twist suppression on the carrier strip with no premise on the fine inverse, at the
exponent `c ℓ_*`, which is not the print's `τ_s`** (compare QED3.tex 31a47c5
eq:interacting-twist-suppression, l.18375–18392). SAID FIRST: the exponent is `c J` (`J = ℓ_*`)
for the carrier's strip `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`, NOT the print's
`τ_s = c_τ ℓ_*` with `146 c_τ 𝒮 ≤ 1/2` (l.17676, l.18192); of the two conditions of
l.18192–18193 it replaces `τ_s ≥ 1` by `c J ≥ 1`, and the fourth one-cell condition is not closed
as printed (the factor `e^{ε J}`; the second bound needs `ε J ≤ 1` as a HYPOTHESIS);
`𝒮 = C^F (24/γ^F)³` is the print's formula (l.17440) at EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1`
(the block torus operator), chosen before the lattice data, not the calibrated `C^F` of
l.17382–17384; the penalty is in `[b₋, 1]`, the mass in `(0, 1]`, `|s| ≤ 4`; `50` where the print
has `52` (l.18388). The terminal input at the real twists is
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`, at the weight
`e^{(γ^F/2) d}` and the face neighbours of the unit blocks; the rest is
`norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip`. For doubled Hermitian Clifford spins,
positive balanced weights, `ρ > 0` and `b₋ > 0`: with `B = 16 g_1 C_K' p x`, `C_K' = 1328 𝒮²`,
`|P| ≤ p`, `ε ≤ x`, `2 g_1 C_K' x ≤ 1/2` and `c J ≥ 1`, for real twists `θ`, `θ'`,
`|g_D^θ(T) - g_D^{θ'}(T)| ≤ 50 B e^{-c J}`, and `≤ 50 e B e^{-(c + ε) J}` when `ε J ≤ 1`. -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip {s : Type*}
    [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hs : Fintype.card s ≤ 4) {bl : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
        {P : Finset (Fin 3 → ZMod J)},
      (∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) J x.1 ∈ P ∧
          torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P) →
      (∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      ∀ {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) →
      (∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0)) →
      ∀ {T : ℝ}, T ∈ Set.Icc (0 : ℝ) 1 → ∀ {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 → 1 ≤ cs * J →
      ∀ θ θ' : Fin 3 → ℝ,
      ‖∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                i).trace / i -
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ' i : ℂ)) * U T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))) ^
                i).trace / i‖ ≤
          50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
            Real.exp (-(cs * J)) ∧
        (ε * J ≤ 1 →
          ‖∑' i : ℕ, (-1) ^ (i + 1) *
              (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
                (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                  (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                    Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U T) -
                  twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                    i).trace / i -
            ∑' i : ℕ, (-1) ^ (i + 1) *
              (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))⁻¹ *
                (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                  (fun l ↦ constantLinkC (fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                    Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ' i : ℂ)) * U T) -
                  twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))) ^
                    i).trace / i‖ ≤
            50 * Real.exp 1 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
              Real.exp (-((cs + ε) * J))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hγ hγγ hw hρ hw0
      (bl := bl) (bu := 1) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hp hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall g₁ hg₁ c P hcP hcε U d hU hd T hT' p₀ x hP hεx hcond hτ θ θ'
  have hw1 : ∀ y y' : Fin 3 → ZMod J,
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ i j l : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i l ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i j *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) j l :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod J, (∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' hz ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour hz
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  exact norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip p γ w ρ b μ hγ hρ.le
    (fun i ↦ (hw0 i).le) hw (hbl.trans_le hb) hb1 hμ hL hp
    (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    h𝒮 hsmall (fun θ'' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ'').1)
    (fun θ'' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ'').2) hg₁ hcP hcε d hU hd hT' hP hεx
    hcond hτ θ θ'

end AffineSignedPerm
