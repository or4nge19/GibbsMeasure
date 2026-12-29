/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistCurve
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwist

/-!
# The coarse logarithm at a complex twist with the terminal input at the real twists supplied

In the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18353–18368) the bound of the
logarithmic series at a complex twist rests on the terminal input `‖S_*‖ ≤ 𝒮`
(eq:interacting-terminal-input l.17409–17413, `𝒮 = C^F (24/γ^F)³` l.17440). On the carrier the
strip statement `norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` takes that input at the
REAL twists as a hypothesis; here it is supplied by the block torus operator at every real
constant connection (`exists_blockMajorant_inv_blockedOperatorC_twist_le`) in the weighted form
of `blockMajorantNorm_le_responseScaleConst`. WEAKER than the print, first: `C^F ≥ 1`,
`0 < γ^F ≤ 1` are EXISTENTIAL, chosen before the lattice data (not the calibrated `C^F` of
l.17382–17384); the strip is the carrier's `146 (c + ε) 𝒮 ≤ 1/2`, narrower than `c_τ` (l.17676).

* `AffineSignedPerm.exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`: the
  terminal input at the real twists, `‖F(c_θ)⁻¹‖_ω ≤ C^F (24/γ^F)³` at `ω = e^{(γ^F/2) d}`.
* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`: the bound
  `16 g_1 C_K' p x` of the logarithmic series at a complex twist on the carrier strip, with no
  premise on the fine inverse.

## References

* QED3.tex 31a47c5: l.14746–14748, l.17382–17447, l.17676–17678, l.18169–18193,
  l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

/-- **The terminal input at the real twists, in the weighted block-majorant form** (QED3.tex
31a47c5 eq:interacting-terminal-input l.17409–17413 at the real constant connections `c_θ` of
l.14746–14748, with `𝒮 = C^F (24/γ^F)³` of l.17440–17447). WEAKER than the print, first: `C^F ≥ 1`
and `0 < γ^F ≤ 1` are EXISTENTIAL (the block torus operator,
`exists_blockMajorant_inv_blockedOperatorC_twist_le`; not the calibrated `C^F` of
l.17382–17384), the entry `S_*` only, real constant twists only. For doubled Hermitian Clifford
spins in dimension three, positive balanced weights, `ρ > 0` and a penalty interval
`0 < b₋ ≤ b ≤ b₊`: for every `L`, `k`, `J`, every `p` sending unit vectors to unit vectors, every
mass `0 ≤ μ ≤ 1` and every real twist `θ`, the fine block operator `F(c_θ)` at mesh `L⁻ᵏ` is
invertible and `‖F(c_θ)⁻¹‖_ω ≤ C^F (24/γ^F)³` at the weight `ω = e^{(γ^F/2) d}`, `d` the periodic
sup distance of the unit blocks (`blockMajorantNorm_le_responseScaleConst`). -/
theorem exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le {s : Type*} [Fintype s]
    [DecidableEq s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu → ∀ θ : Fin 3 → ℝ,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det ∧
      (blockMajorantNorm
        (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ responseScaleConst CF γF := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le (n := 2) (by norm_num) hγ hγγ hw hρ hw0
      (bl := bl) (bu := bu) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ k J _ p hp μ b hμ hμ1 hb hb' θ ↦ ?_⟩
  obtain ⟨hu, hS⟩ := hT L k J p hp μ b hμ hμ1 hb hb' θ
  exact ⟨hu, blockMajorantNorm_le_responseScaleConst hγF (by linarith) (by linarith) hS⟩

open scoped Matrix.Norms.L2Operator in
/-- **The bound of the logarithmic series at a complex twist on the carrier strip, with no
premise on the fine inverse** (QED3.tex 31a47c5 prop:interacting-one-cell, proof
l.18353–18368; eq:interacting-free-coarse-log l.18169–18172; l.18180, l.18190). NARROWER AND
WEAKER THAN THE PRINT, said first: the strip is `|Im θ_μ| ≤ c J` with `146 (c + ε) 𝒮 ≤ 1/2`
(`ε` the charge of the insertion), narrower than the print's `τ_s = c_τ ℓ_*`,
`c_τ = min{1/8, μ₋/48, (292𝒮)⁻¹}` (l.17676, l.18192), by `ε` when `c_τ = (292𝒮)⁻¹`;
`𝒮 = C^F (24/γ^F)³` has the form of l.17440 at EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1` (the block
torus operator), chosen before the lattice data, not the calibrated `C^F` of l.17382–17384; the
penalty is in `[b₋, 1]` and the mass in `(0, 1]`; the base is the pure twist `c_θ` (no seam), the
insertion a general curve, one `θ`, `|s| ≤ 4`. The terminal input at the real twists (the real
constants lie in `𝒲`, l.14746–14747) is
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`, at the weight `e^{(γ^F/2) d}`
and the face neighbours of the unit blocks; the rest is
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip`. For doubled Hermitian Clifford spins,
positive balanced weights, `ρ > 0` and `b₋ > 0`: on the strip, with `C_K' = 1328 𝒮²`, `|P| ≤ p`,
`ε ≤ x` and `2 g_1 C_K' x ≤ 1/2`, the trace of the logarithmic series of
`X(T) = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))` has modulus at most `16 g_1 C_K' p x`
and exponential `det D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip {s : Type*} [DecidableEq s]
    [Fintype s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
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
      ∀ θ : Fin 3 → ℂ, (∀ ν, |(θ ν).im| ≤ cs * J) → ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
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
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      ‖∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
                (fun l ↦ constantLinkC (fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) l *
                  Complex.exp (T * c l)) (twistBlockPhase L k J θ * U T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ θ)) ^ i).trace / i‖ ≤
          16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x ∧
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
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hγ hγγ hw hρ hw0
      (bl := bl) (bu := 1) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hp hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall θ hθ g₁ hg₁ c P hcP hcε U d hU hd T hT' p₀ x hP hεx hcond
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
  exact norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip p γ w ρ b μ hγ hρ.le
    (fun i ↦ (hw0 i).le) hw (hbl.trans_le hb) hb1 hμ hL
    (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    h𝒮 hsmall (fun θ' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ').1)
    (fun θ' ↦ (hT L k J p hp μ b hμ.le hμ1 hb hb1 θ').2) θ hθ hg₁ hcP hcε d hU hd hT' hP hεx
    hcond

end AffineSignedPerm
