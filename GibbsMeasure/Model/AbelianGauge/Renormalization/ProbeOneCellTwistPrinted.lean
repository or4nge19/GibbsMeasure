/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLogSummable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSuppression
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBound

/-!
# The coarse logarithm at a complex twist at the print's formulas, on its convergent branch

WEAKER AND NARROWER THAN THE PRINT, first: the constants `C^F ≥ 1`, `0 < γ^F ≤ 1` are EXISTENTIAL
(the block torus operator), not the calibrated `C^F` of QED3.tex 31a47c5 l.17382–17384; the strip
`|Im θ_μ| ≤ c ℓ_*` with `c + ε ≤ c_τ` is closed and at most `ε ℓ_*` narrower than
`τ_s = c_τ ℓ_*` (l.18192), and the print's larger open strip (l.18359–18368) is not reached; the
base is the pure twist `c_θ`, one `θ`, the insertion a general curve; the operator norm bound
carries `C_K' = 1328 𝒮²` (l.17678, as in the condition l.18190), not the `C_K` of l.18225.

In the proof of prop:interacting-one-cell (l.18220–18231, with l.18353–18368) the logarithmic
series `g_D^θ` of the insertion at a complex twist converges and is bounded by
`B_1 = 16 g_1 C_K' p_β e_*^{2ε}` (l.18180), its matrix `X = D_*(c_θ)⁻¹ K` having operator norm at
most `1/2` (l.18224–18225; the condition `2 g_1 C_K' e_*^{2ε} ≤ 1/2` is l.18190). Here, in the
frame of `exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_pauli`, at the print's
formulas `𝒮 = C^F (24/γ^F)³` (l.17440), `c_τ = min{1/8, μ₋/48, (292 𝒮)⁻¹}`, `C_K' = 1328 𝒮²`
(l.17677–17678), `g_1 = b₋⁻¹ + 4/μ₋`, `b₋ = 1 - L⁻¹` (l.17784, l.14724) at existential `C^F`,
`γ^F`: the bound on `‖X‖`, the summability of the series (the sum in the conclusion is the sum of
a convergent series), the bound on its sum and its exponential.

* `AffineSignedPerm.norm_le_and_summable_tsum_trace_log_twistCoarseOperatorC_of_strip`: a
  REDUCTION on the terminal input at the real twists.
* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli`: the same at the
  print's formulas at existential `C^F`, `γ^F`, the terminal input supplied.

The summability step is `Matrix.summable_trace_log_of_norm_lt_one`.

## References

* QED3.tex 31a47c5: l.732–734, l.949–951, l.14724, l.17382–17384, l.17440, l.17677–17678,
  l.17784, l.18180–18193, l.18220–18231, l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section StripBranch

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

open scoped Matrix.Norms.L2Operator in
/-- A REDUCTION on the terminal input at the real twists, first: `hF₀`, `hS₀` (the fine block
operator invertible with `‖F⁻¹‖_ω ≤ 𝒮` at every real constant twist) are premises; `𝒮`, `g_1`,
`p`, `x` are universally bound (the print's `B_1` form at parameters, not its calibrated
constants); the strip is the closed strip of `norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`
and the print's larger open strip (QED3.tex 31a47c5 l.18359–18368) is not reached; the bound on
`‖X‖` carries `C_K' = 1328 𝒮²` (l.17678, as in the condition l.18190), not the `C_K` of l.18225.
**The logarithmic series of the insertion at a complex twist on its convergent branch**
(prop:interacting-one-cell, proof l.18220–18231 and l.18353–18368; l.18180, l.18190). With the
data of `norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`: the matrix
`X = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))` has `‖X‖ ≤ 2 g_1 C_K' x` (`L²` operator
norm), the logarithmic series of its traces is summable, its sum has modulus at most
`16 g_1 C_K' p x` and exponential `det D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem norm_le_and_summable_tsum_trace_log_twistCoarseOperatorC_of_strip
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
    ‖(twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
        (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
              Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
          twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)‖ ≤
      2 * g₁ * (1328 * 𝒮 ^ 2) * x ∧
    Summable (fun i : ℕ ↦ (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
            twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i) ∧
    ‖∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
            twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i‖ ≤
      16 * g₁ * (1328 * 𝒮 ^ 2) * p₀ * x ∧
    Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
          (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
            twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i) =
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T)).det /
        (twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ).det := by
  have hB := norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip p γ w ρ b μ hγ hρ hw0 hw hb hb1
    hμ hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮
    hsmall hF₀ hS₀ θ hθ hg₁ hcP hcε d hU hd hT hP hεx hcond
  have hXε := (isUnit_det_and_norm_twistCurveInsertion_le_of_strip p γ w ρ b μ hγ hρ hw0 hw hb
    hb1 hμ hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮
    hsmall hF₀ hS₀ θ hθ hg₁ hcP hcε d hU hd hT).2.2.2
  have hg0 : 0 ≤ g₁ := (add_pos (inv_pos.2 hb) (div_pos four_pos hμ)).le.trans hg₁
  have hX := hXε.trans (mul_le_mul_of_nonneg_left hεx
    (mul_nonneg (mul_nonneg zero_le_two hg0) (by positivity)))
  have hX1 := hX.trans_lt (hcond.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  exact ⟨hX, Matrix.summable_trace_log_of_norm_lt_one hX1, hB.1, hB.2⟩

end StripBranch

open scoped Matrix.Norms.L2Operator in
/-- WEAKER AND NARROWER THAN THE PRINT, first: `C^F ≥ 1`, `0 < γ^F ≤ 1` are EXISTENTIAL (the block
torus operator, `exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli`), chosen before the
lattice data, not the calibrated `C^F` of QED3.tex 31a47c5 l.17382–17384; the strip
`|Im θ_μ| ≤ c J` (`J = ℓ_*`) with `0 < c`, `c + ε ≤ c_τ` is closed and at most `ε J` narrower
than the print's `τ_s = c_τ ℓ_*` (l.17677, l.18192), and the print's larger open strip
(l.18359–18368) is not reached; the base is the pure twist `c_θ` (no seam), the insertion a
general curve with the data of `insertionBounds_coarseOperatorC_of_enlargedInverse`, one `θ`; the
bound on `‖X‖` carries `C_K'` (l.17678), not the `C_K` of l.18225.
**The logarithmic series of the insertion at a complex twist at the print's formulas at
existential `C^F`, `γ^F`, with its convergent branch** (prop:interacting-one-cell, proof
l.18220–18231 and l.18353–18368; l.18180, l.18190). At the doubled Pauli spins, the standard
weights, `ρ = 1/2` (l.732–734, l.949–951), odd `L > 1`, `k ≥ 1`, the running penalty
`b = (1 - L⁻¹)/(1 - L⁻ᵏ)`, `0 < μ₋ ≤ μ ≤ 1`, with `𝒮 = C^F (24/γ^F)³` (l.17440),
`c_τ = enlargedRadiusConst μ₋ 𝒮` (l.17677), `g_1 = (1 - L⁻¹)⁻¹ + 4/μ₋` (l.17784, l.14724),
`C_K' = 1328 𝒮²` (l.17678), `|P| ≤ p`, `ε ≤ x` and `2 g_1 C_K' x ≤ 1/2` (l.18190): the matrix
`X = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))` has `‖X‖ ≤ 2 g_1 C_K' x` (`L²` operator
norm), the logarithmic series of its traces is summable, its sum has modulus at most
`16 g_1 C_K' p x` and exponential `det D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_le_pauli :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      1 < L → Odd L → 1 ≤ k → (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ {μ μm : ℝ}, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ {cs ε : ℝ}, 0 < cs → 0 ≤ ε →
      cs + ε ≤ enlargedRadiusConst μm (responseScaleConst CF γF) →
      ∀ θ : Fin 3 → ℂ, (∀ ν, |(θ ν).im| ≤ cs * J) →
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
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      ‖(twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
            ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)⁻¹ *
          (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
              ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
            twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)‖ ≤
          2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) * x ∧
        Summable (fun i : ℕ ↦ (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)) ^ i).trace / i) ∧
        ‖∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)) ^ i).trace / i‖ ≤
          16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x ∧
        Complex.exp (∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)⁻¹ *
            (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
                ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
              twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
                (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
                ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ)) ^ i).trace / i) =
          (coarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
              ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
              (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T)).det /
            (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ θ).det := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hL hLodd hk hp μ μm hμm hμmμ hμ1 cs ε hcs hε hcsτ θ hθ c P hcP hcε U d hU
    hd T hT' p₀ x hP hεx hcond
  have h𝒮0 : 0 < responseScaleConst CF γF := by linarith
  obtain ⟨-, hcτ8, hcτμ, hcτ𝒮⟩ := enlargedRadiusConst_bounds hμm h𝒮0
  have hμ : 0 < μ := hμm.trans_le hμmμ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL3 : (3 : ℝ) ≤ L := by
    have h3 : 3 ≤ L := by
      rcases hLodd with ⟨m, hm⟩
      omega
    exact_mod_cast h3
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hinv3 : (L : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL3
  have hpow1 : ((L : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hinv.le hinv1 (by omega)
  have hpow0 : 0 ≤ ((L : ℝ)⁻¹) ^ k := pow_nonneg hinv.le k
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := pow_le_of_le_one hinv.le hinv1.le (by omega)
  have hb1 : (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hbm : 1 - (L : ℝ)⁻¹ ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hb12 : 1 / 2 ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := by linarith
  have hb : 0 < (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := by linarith
  have hΓh : ∀ ν, (fromBlocks (pauli ν) 0 0 (-pauli ν)).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 *
      (|(1 / 2 : ℝ)| + 1) = 9 / 2 := by
    norm_num [Fin.last]
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ -(fromBlocks (pauli ν) 0 0 (-pauli ν))ᵀ)
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hg1 : ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k))⁻¹ + 4 / μ ≤
      (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_le_add (inv_anti₀ (by linarith) hbm) (div_le_div_of_nonneg_left (by norm_num) hμm hμmμ)
  have hcs8 : cs ≤ 1 / 8 := by linarith
  have hH : √((9 / 2 : ℝ) * (9 / 2)) = 9 / 2 := Real.sqrt_mul_self (by norm_num)
  have hcsμ : cs * (2 * √(9 / 2 * (9 / 2)) + 6) ≤ μ / 2 := by
    rw [hH]
    linarith
  have h4 : cs + ε ≤ 1 / 4 := by linarith
  have hθh : Real.exp (cs + ε) * (9 / 2) ≤ 8 := by
    have hpos : (0 : ℝ) < cs + ε := by linarith
    have h := Real.abs_exp_sub_one_le (x := cs + ε) (by rw [abs_of_pos hpos]; linarith)
    rw [abs_of_pos hpos] at h
    have h' := le_abs_self (Real.exp (cs + ε) - 1)
    linarith
  have hsmall : 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcsτ h𝒮0.le]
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
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
  exact norm_le_and_summable_tsum_trace_log_twistCoarseOperatorC_of_strip p
    (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
    ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ hΓh (by norm_num)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hb hb1 hμ hLodd
    (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs (by norm_num : (0 : ℝ) ≤ 9 / 2)
    (by norm_num : (0 : ℝ) ≤ 9 / 2) hhop hhop' hcs hcs8 hcsμ hε h4 hθh h𝒮 hsmall
    (fun θ' ↦ (hT L k J p hp μ _ hμ.le hμ1 hb12 hb1 θ').1)
    (fun θ' ↦ blockMajorantNorm_le_responseScaleConst hγF (by linarith) (by linarith)
      (hT L k J p hp μ _ hμ.le hμ1 hb12 hb1 θ').2) θ hθ hg1 hcP hcε d hU hd hT' hP hεx hcond

end AffineSignedPerm
