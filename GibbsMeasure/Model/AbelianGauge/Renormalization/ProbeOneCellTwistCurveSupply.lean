/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistPrintRoute
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSupply

/-!
# The terminal input at the curve points of the real twists, and the print's strip

In the proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18353–18368) the curves
`c_θ + s t ĉ_c` lie in `𝒲⁺` and the bound `𝒮` of the fine inverse is the terminal input on
`𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}` (eq:interacting-terminal-input l.17409–17413,
l.17416–17421, `𝒮 = C^F (24/γ^F)³` l.17440). The print's route on the carrier,
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput`, reads that input at the points
`(c_θ e^{t c}, ψ_θ e^{t d})` of every real twist `θ` and `t ∈ [0, 1]`, entry `S_*` only. Those
points have a constant real part; the input there follows from the bound at the real constant
connections by one Neumann enlargement along the insertion.

WEAKER than the print, first: `C^F ≥ 1` and `0 < γ^F ≤ 1` are EXISTENTIAL, chosen before the
lattice data (not the calibrated `C^F` of l.17382–17384); the entry `S_*` only; the bound at the
curve points comes from the bound at the real twists by one Neumann enlargement (the constant
doubles), not from the print's walk expansion on `𝒲`.

* `AffineSignedPerm.exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_insertion_le`:
  `‖F(c_θ e^{t c}, ψ_θ e^{t d})⁻¹‖_ω ≤ 𝒮` at every real twist and `t ∈ [0, 1]`.
* `AffineSignedPerm.exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_printedStrip`: the
  bound `16 g_1 C_K' p x` of the logarithmic series at a complex twist on the strip
  `146 c 𝒮 ≤ 1/2` of the print's form, with no premise on the fine inverse.

## References

* QED3.tex 31a47c5: l.17382–17447, l.17676–17678, l.18169–18193, l.18353–18368.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

/-- **The entry `S_*` of eq:interacting-terminal-input at the curve points of the real twists**
(QED3.tex 31a47c5 l.17409–17413 at the points `c_θ + t ĉ` of `𝒲`, l.17416–17421, read in the
proof of prop:interacting-one-cell, l.18354–18357; `𝒮 = C^F (24/γ^F)³`, l.17440). WEAKER than
the print, first: `C^F ≥ 1`, `0 < γ^F ≤ 1` EXISTENTIAL, chosen before the lattice data (twice the
constant of the real twists, `exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le`);
the entry `S_*` only; the insertion is small against `𝒮`, `146 ε 𝒮 ≤ 1`, with `ε ≤ 1/4` and
`e^ε h ≤ 8`, where `(L^k)⁻¹ ε` bounds its photon charges and `(3/2) ε` its phase direction; one
Neumann enlargement (`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`) in
place of the print's walk expansion on `𝒲`. It does not ask that `t c` lie in `𝔛_*` nor that `d`
be read off `c`. For doubled Hermitian Clifford spins in dimension three, positive balanced
weights, `ρ > 0` and `b₋ > 0`: for every `L`, `k`, `J`, every `p` sending unit vectors to unit
vectors, penalty `b₋ ≤ b ≤ 1`, mass `0 ≤ μ ≤ 1`, insertion `c` and direction `d` as above, real
twist `θ` and `t ∈ [0, 1]`, the fine block operator `F(c_θ e^{t c}, ψ_θ e^{t d})` at mesh `L⁻ᵏ` is
invertible and `‖F⁻¹‖_ω ≤ 𝒮` at the weight `ω = e^{(γ^F/2) d}` of the unit blocks. This is the
premise `hW` of `norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput` and of
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_curve_le_of_curveInput` at that
weight and the face neighbours. -/
theorem exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_insertion_le
    {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ {b μ h ε : ℝ}, bl ≤ b → b ≤ 1 → 0 ≤ μ → μ ≤ 1 → 0 ≤ h →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h) →
      0 ≤ ε → ε ≤ 1 / 4 → Real.exp ε * h ≤ 8 → 146 * ε * responseScaleConst CF γF ≤ 1 →
      ∀ {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ},
      (∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      ∀ {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) → (∀ x, ‖d x‖ ≤ 3 / 2 * ε) →
      ∀ θ : Fin 3 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t)).det ∧
      (blockMajorantNorm
        (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
            Complex.exp (t * c l)) (twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) * U t))⁻¹ :
              ℝ) ≤ responseScaleConst CF γF := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hγ hγγ hw hρ hw0
      (bl := bl) (bu := 1) hbl
  have h2 : responseScaleConst (2 * CF) γF = 2 * responseScaleConst CF γF := by
    unfold responseScaleConst
    ring
  refine ⟨2 * CF, by linarith, γF, hγF, hγF1, by rw [h2]; linarith, ?_⟩
  intro L k J _ _ p hp b μ h ε hb hb1 hμ hμ1 hh hhop hε h4 hθh hsmall c hcε U d hU hd θ t ht
  rw [h2] at hsmall ⊢
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (NeZero.pos L) k).ne'
  have hη1 : ((L ^ k : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLk1
  have h𝒮0 : 0 ≤ responseScaleConst CF γF := zero_le_one.trans h𝒮
  have hexp : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖Complex.exp (u * a)‖ ≤ Real.exp ‖a‖ := fun u hu a ↦
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2))
  have hexp' : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ a : ℂ,
      ‖(Complex.exp (u * a))⁻¹‖ ≤ Real.exp ‖a‖ := fun u hu a ↦ by
    rw [← Complex.exp_neg, ← mul_neg]
    exact (hexp u hu (-a)).trans_eq (by rw [norm_neg])
  have hθ0 : ∀ ν, |((θ ν : ℂ)).im| ≤ 0 := fun ν ↦ by simp
  have hzr : ∀ x, ‖bondPhaseC p (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) x
      (Fin.last 3)‖ ≤ 1 := fun x ↦ by
    have hb' := norm_bondPhaseC_constantLinkC_le p (N := L ^ k * J) hθ0 x (Fin.last 3)
    simpa only [zero_div, Real.exp_zero] using hb'
  have hψr : ∀ x, ‖((twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) x : ℂˣ) : ℂ)‖ = 1 ∧
      ‖(((twistBlockPhase L k J (fun ν ↦ (θ ν : ℂ)) x)⁻¹ : ℂˣ) : ℂ)‖ = 1 := fun x ↦ by
    rw [twistBlockPhase_ofReal (n := 2) p θ]
    simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0, norm_inv,
      Circle.norm_coe, inv_one, and_self]
  have hct : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ∀ x,
      ‖Complex.exp (u * bondChargeC p c x (Fin.last 3))‖ ≤ Real.exp ε := fun u hu x ↦
    (hexp u hu _).trans (Real.exp_le_exp.2 ((hcε x).trans (mul_le_of_le_one_left hε hη1)))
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
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ
    (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw hη (hbl.trans_le hb).le hb1
    (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn
    (z := constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) (c := c)
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ε) (θ := Real.exp ε) (𝔦 := ε) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le hh hθh h4 hcε hhop (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)) d hU
    (fun x ↦ ?_) (fun u hu x _ ↦ ?_) (fun u hu x ↦ ?_) (fun u hu x ↦ ?_) h𝒮0
    (hT L k J p hp μ b hμ hμ1 hb hb1 θ).1 (hT L k J p hp μ b hμ hμ1 hb hb1 θ).2 ?_ ht
  · exact hseg
  · calc ((L ^ k : ℕ) : ℝ)⁻¹ * ‖d x‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * ε) :=
          mul_le_mul_of_nonneg_left (hd x) hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ε) := by ring
  · rw [bondPhaseC_mul_exp, norm_mul]
    calc _ ≤ 1 * Real.exp ε := mul_le_mul (hzr x) (hct u hu x) (norm_nonneg _) zero_le_one
      _ = Real.exp ε := one_mul _
  · rw [Pi.mul_apply, Units.val_mul, norm_mul, (hψr x).1, one_mul, hU]
    exact (hexp u hu _).trans (Real.exp_le_exp.2 ((hd x).trans_eq (by ring)))
  · rw [Pi.mul_apply, mul_inv, Units.val_mul, norm_mul, (hψr x).2, one_mul,
      Units.val_inv_eq_inv_val, hU]
    exact (hexp' u hu _).trans (Real.exp_le_exp.2 ((hd x).trans_eq (by ring)))
  · calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ε) * responseScaleConst CF γF =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * ε * responseScaleConst CF γF) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The bound of the logarithmic series at a complex twist on a strip of the print's form,
with no premise on the fine inverse** (QED3.tex 31a47c5 prop:interacting-one-cell, proof
l.18353–18368; eq:interacting-free-coarse-log l.18169–18172; l.18180, l.18190; the strip
l.17676). WEAKER than the print, first: `𝒮 = C^F (24/γ^F)³` has the form of l.17440 at
EXISTENTIAL `C^F ≥ 1`, `0 < γ^F ≤ 1`, chosen before the lattice data, not the calibrated `C^F` of
l.17382–17384; the strip is the closed strip `|Im θ_μ| ≤ c J` with `146 c 𝒮 ≤ 1/2` (the print's
form, l.17676) together with `c ≤ 1/8`, `c (2√(hh′) + 6) ≤ μ/2` (in place of `c_τ ≤ μ₋/48`),
`c + ε ≤ 1/4` and `e^{c+ε} h ≤ 8`; the print's larger open strip (l.18359–18368) is not reached;
the penalty is in `[b₋, 1]` and the mass in `(0, 1]`; the base is the pure twist `c_θ` (no seam),
the insertion a general curve, one `θ`, `|s| ≤ 4`. The terminal input at the curve points of the
real twists is `exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_insertion_le`;
its smallness `146 ε 𝒮 ≤ 1` follows from the print's `2 g_1 C_K' x ≤ 1/2` (l.18190) and
`g_1 ≥ b⁻¹ ≥ 1`, so no hypothesis is added; the rest is
`norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput`. Beside
`exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` (strip `146 (c + ε) 𝒮 ≤ 1/2` at
half this `C^F`), the strip here does not depend on the insertion. For doubled Hermitian Clifford
spins, positive balanced weights, `ρ > 0` and `b₋ > 0`: on the strip, with `C_K' = 1328 𝒮²`,
`|P| ≤ p`, `ε ≤ x` and `2 g_1 C_K' x ≤ 1/2`, the trace of the logarithmic series of
`X(T) = D(c_θ)⁻¹ (D(c_θ e^{T c}, ψ_θ e^{T d}) - D(c_θ))` has modulus at most `16 g_1 C_K' p x`
and exponential `det D(c_θ e^{T c}, ψ_θ e^{T d}) / det D(c_θ)`. -/
theorem exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_printedStrip {s : Type*}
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
      Real.exp (cs + ε) * h ≤ 8 → 146 * cs * responseScaleConst CF γF ≤ 1 / 2 →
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
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_insertion_le hγ hγγ hw hρ
      hw0 hbl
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
  have hg1 : 1 ≤ g₁ := by
    have h1 : 1 ≤ b⁻¹ := (one_le_inv₀ (hbl.trans_le hb)).2 hb1
    have h2 : 0 ≤ 4 / μ := by positivity
    linarith
  have hx0 : 0 ≤ x := hε.trans hεx
  have hS0 : 0 ≤ responseScaleConst CF γF := zero_le_one.trans h𝒮
  have hgS : 1 ≤ g₁ * responseScaleConst CF γF := one_le_mul_of_one_le_of_one_le hg1 h𝒮
  have hsmallε : 146 * ε * responseScaleConst CF γF ≤ 1 := by
    calc 146 * ε * responseScaleConst CF γF ≤ 146 * x * responseScaleConst CF γF :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεx (by norm_num)) hS0
      _ = 146 * (x * responseScaleConst CF γF) := by ring
      _ ≤ 2 * 1328 * (g₁ * responseScaleConst CF γF) * (x * responseScaleConst CF γF) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx0 hS0)
      _ = 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x := by ring
      _ ≤ 1 / 2 := hcond
      _ ≤ 1 := by norm_num
  have hd' : ∀ y, ‖d y‖ ≤ 3 / 2 * ε := fun y ↦ (hd y).trans (by split_ifs <;> linarith)
  have h4' : ε ≤ 1 / 4 := by linarith
  have hθh' : Real.exp ε * h ≤ 8 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hh).trans hθh
  exact norm_tsum_trace_log_twistCoarseOperatorC_le_of_curveInput p γ w ρ b μ hγ hρ.le
    (fun i ↦ (hw0 i).le) hw (hbl.trans_le hb) hb1 hμ hL
    (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    h𝒮 hsmall hcP hcε d hU hd
    (fun θ' t ht ↦ hT p hp hb hb1 hμ.le hμ1 hh hhop hε h4' hθh' hsmallε hcε d hU hd' θ' t ht)
    θ hθ hg₁ hT' hP hεx hcond

end AffineSignedPerm
