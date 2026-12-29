/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPerturbationStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses
public import GibbsMeasure.Model.ChamberDirac.DeterminantBound

/-!
# The curve from the twist to the field, from the photon bound

The segment `s ↦ s 𝒜⁰ + c_θ + C` of the proof of lem:terminal-common-perturbation (QED3.tex
31a47c5 eq:terminal-common-gauge l.14871–14882, l.14924–14926), in the link variables of the
carrier (the photon field carries the mesh, `chamberPhotonField = η_k H_k^ph A`): for a real
photon field `𝒜⁰` and a real twist `B_t` (the print's `c_θ + C` with the seam `A_χ`), the curve
`t ↦ (e^{i q B_t} e^{t c}, e^{i q τ_k B_t} e^{t d})` with `c = i q 𝒜⁰`, `d = i q τ_k 𝒜⁰` ends at
`B = 𝒜⁰ + B_t`, and the photon bound `|q 𝒜⁰| ≤ η_k ε_B` (`ε_B = e_* |𝒜⁰|_∞`, l.14711, l.17351)
gives its local data.

* `AbelianGauge.linkPhaseC_ofReal_add_eq_circle_mul_exp`, `chamberSitePhase_ofReal_add`: the
  end-point identities (an exponential of a sum; `τ_k` complex linear).
* `AbelianGauge.norm_bondChargeC_I_mul_ofReal_le`: the charges `|c| ≤ η_k ε_B`.
* `AbelianGauge.norm_I_mul_nestedPhaseMap_ofReal_le`: the phase direction `|d| ≤ (3/2) ε_B` for odd
  `L` (the path count of l.17340–17342).
* `AbelianGauge.norm_bondPhaseC_circle_mul_exp_le_one`,
  `norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one`: the curve stays unimodular (`θ = 1`,
  `𝔦 = 0`).
* `AbelianGauge.sum_norm_bondHopping_chamberGamma_standard_last_le`: `h = 3(ρ + 1)`.
* `AbelianGauge.mul_mul_le_half_of_photonBound`: `146 ε_B 𝒮 ≤ 1/2` from `ε_B ≤ e^{1-ε}/2`,
  `1328 𝒮² ≤ C₀²` and the second stop condition; `1328 𝒮² ≤ C₀²` is `C_K' ≤ C₀²`; the print
  has `C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442, l.21036) and does not give this.
* `weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon`
  (namespace `AbelianGauge`): the step-data reduction of lem:terminal-common-perturbation
  restated without its curve hypotheses and with the twist invertibility discharged.

## References

* QED3.tex 31a47c5: l.10242–10244, l.14711, l.14831–14836, l.14871–14882, l.14899–14953,
  l.17340–17351.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The link end-point identity of the curve** (QED3.tex 31a47c5 eq:terminal-common-gauge
l.14871–14874): for real link fields `𝒜⁰` and `B_t`, `e^{i q (𝒜⁰ + B_t)} = e^{i q B_t} e^{c}` with
`c = i q 𝒜⁰`, the first factor a `U(1)` link field. -/
theorem linkPhaseC_ofReal_add_eq_circle_mul_exp {T : ℕ} (q : ℝ)
    (A0 Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    linkPhaseC q ((fun l ↦ (A0 l : ℂ)) + fun l ↦ (Rt l : ℂ)) = fun b ↦
      ((Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) *
        Complex.exp (Complex.I * q * (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) := by
  have h := linkPhaseC_smul_add q (fun l ↦ (A0 l : ℂ)) (fun l ↦ (Rt l : ℂ)) 1
  rw [one_smul, linkPhaseC_ofReal_eq_circle] at h
  simpa only [one_mul] using h

/-- **The phase end-point identity of the curve** (QED3.tex 31a47c5 l.14871–14874 with the block
phases `e^{i q τ_k B}` of l.7640–7643): `e^{i q τ_k (𝒜⁰ + B_t)} = e^{i q τ_k B_t} e^{1 · d}` with
`d = i q τ_k 𝒜⁰`, `τ_k` complex linear. -/
theorem chamberSitePhase_ofReal_add (L k : ℕ) {T : ℕ} (q : ℝ)
    (A0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (Bt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberSitePhase L k q ((fun l ↦ (A0 l : ℂ)) + Bt) = chamberSitePhase L k q Bt * fun x ↦
      Units.mk0 (Complex.exp (1 * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
        (Complex.exp_ne_zero _) := by
  have h := chamberSitePhase_smul_add L k q (fun l ↦ (A0 l : ℂ)) Bt 1
  rwa [one_smul] at h

/-- **The charges of the curve from the photon bound** (QED3.tex 31a47c5 l.14876–14877, l.14926
in link variables, `ε_B = e_* |𝒜⁰|_∞` l.14711): if `|q 𝒜⁰| ≤ M` on every link, every bond charge
of `c = i q 𝒜⁰` has modulus at most `M`. -/
theorem norm_bondChargeC_I_mul_ofReal_le {T : ℕ} (q : ℝ)
    (A0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) {M : ℝ} (hA0 : ∀ l, |q * A0 l| ≤ M)
    (x : (Fin 3 → ZMod T) × SignedPerm (Fin 3)) :
    ‖bondChargeC (ZMod.torusCast T)
      (fun b ↦ Complex.I * q * (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) x
      (Fin.last 3)‖ ≤ M := by
  have hcb : ∀ b, ‖Complex.I * q * (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)‖ ≤ M :=
    fun b ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      rw [← abs_mul]
      exact hA0 _
  unfold bondChargeC
  split_ifs with h1 h2
  · exact hcb _
  · rw [norm_neg]
    exact hcb _
  · exact absurd rfl h1

/-- **The phase direction of the curve from the photon bound** (QED3.tex 31a47c5 l.17340–17342:
the nested paths at block scales add up to `3/2` in the print's units; odd `L`, l.10242): if
`|q 𝒜⁰| ≤ L^{-k} ε_B` on every link, `|i q τ_k 𝒜⁰| ≤ (3/2) ε_B` at every site. -/
theorem norm_I_mul_nestedPhaseMap_ofReal_le {L : ℕ} (hL : Odd L) (k : ℕ) {T : ℕ} (q : ℝ)
    (A0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) {εB : ℝ} (hεB : 0 ≤ εB)
    (hA0 : ∀ l, |q * A0 l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (x : Fin 3 → ZMod T) :
    ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
      (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1)‖ ≤ 3 / 2 * εB := by
  rw [show nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
      (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1) =
      ((nestedContourSumₗ (ZMod.torusCast T) L k (ZMod.torusLift x) fun l ↦
        A0 (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (l.site, l.dir))) : ℝ) : ℂ)
    from nestedPhaseMap_ofReal _ _ _ _ _ _]
  have h := norm_nestedContourSumₗ_le_of_le_div_pow (ZMod.torusCast T) hL k (ZMod.torusLift x)
    (A := fun l ↦ q *
      A0 (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (l.site, l.dir)))) hεB
    (fun l ↦ by
      rw [Real.norm_eq_abs, div_eq_inv_mul]
      exact (hA0 _).trans_eq (by rw [Nat.cast_pow]))
  have hlin : (nestedContourSumₗ (ZMod.torusCast T) L k (ZMod.torusLift x) fun l ↦
        q * A0 (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (l.site, l.dir)))) =
      q * nestedContourSumₗ (ZMod.torusCast T) L k (ZMod.torusLift x) fun l ↦
        A0 (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (l.site, l.dir))) := by
    rw [← smul_eq_mul, ← map_smul]
    rfl
  rw [hlin, Real.norm_eq_abs, Fintype.card_fin] at h
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  rw [← abs_mul]
  simpa using h

/-- `‖e^{t (i q a)}‖ = 1` for real `t`, `q`, `a`. -/
theorem norm_exp_ofReal_mul_I_mul_ofReal (t q a : ℝ) :
    ‖Complex.exp ((t : ℂ) * (Complex.I * q * (a : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  have h : ((t : ℂ) * (Complex.I * q * (a : ℂ))).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h, Real.exp_zero]

/-- **The bond phases along the curve stay unimodular** (QED3.tex 31a47c5 l.14878–14882 at a real
photon field and a real twist): for a `U(1)` link field `u`, real `a`, `q` and real `t`, every bond
phase of `u e^{t (i q a)}` has modulus at most one. -/
theorem norm_bondPhaseC_circle_mul_exp_le_one {T : ℕ}
    (u : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → Circle)
    (a : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℝ) (q t : ℝ)
    (x : (Fin 3 → ZMod T) × SignedPerm (Fin 3)) :
    ‖bondPhaseC (ZMod.torusCast T)
      (fun l ↦ (u l : ℂ) * Complex.exp ((t : ℂ) * (Complex.I * q * (a l : ℂ)))) x
      (Fin.last 3)‖ ≤ 1 := by
  refine norm_bondPhaseC_le (ZMod.torusCast T) le_rfl (fun b ↦ ?_) x _
  have h1 : ‖(u b : ℂ) * Complex.exp ((t : ℂ) * (Complex.I * q * (a b : ℂ)))‖ = 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_exp_ofReal_mul_I_mul_ofReal]
  exact ⟨h1.le, by rw [norm_inv, h1, inv_one]⟩

/-- **The block phases along the curve stay unimodular** (QED3.tex 31a47c5 l.10289–10291 at a
real twist and a real photon field): `‖e^{i q τ_k B_t} e^{t (i q τ_k 𝒜⁰)}‖ = 1` for real `t`. -/
theorem norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one (L k : ℕ) {T : ℕ} (q : ℝ)
    (Rt A0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (t : ℝ) (x : Fin 3 → ZMod T) :
    ‖(chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) x : ℂ) *
      Complex.exp ((t : ℂ) * (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
        ZMod.torusLift (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1)))‖ =
      1 := by
  rw [norm_mul, norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _) x,
    one_mul, show nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
      (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1) =
      ((nestedContourSumₗ (ZMod.torusCast T) L k (ZMod.torusLift x) fun l ↦
        A0 (LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (l.site, l.dir))) : ℝ) : ℂ)
    from nestedPhaseMap_ofReal _ _ _ _ _ _]
  exact norm_exp_ofReal_mul_I_mul_ofReal _ _ _

/-- **The hopping row sum of the last bond type at the chamber data** (QED3.tex 31a47c5
l.11129–11133, per row): `∑_{α'} |w(x, x^{(3)})_{α α'}| ≤ 3(ρ + 1)` at the standard weights and
`ρ ≥ 0`. -/
theorem sum_norm_bondHopping_chamberGamma_standard_last_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) :
    ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤
      3 * (ρ + 1) := by
  refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
    (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans (le_of_eq ?_)
  norm_num [Fin.last, abs_of_nonneg hρ]

/-- **The smallness of the segment from the photon bound and the stop conditions** (QED3.tex
31a47c5 l.14926 and the second stop condition l.14835–14836): if `0 < e ≤ 1`,
`ε ≤ 1/2`, `4 (2C₀ + c_κ + 5 c_fl + 6) ℓ³ ≤ e^{-ε}` with `c_κ, c_fl ≥ 0`, `ℓ³ ≥ 1`,
`1328 𝒮² ≤ C₀²` with `C₀ ≥ 0`, `𝒮 ≥ 1`, and `ε_B ≤ e^{1-ε}/2`, then `146 ε_B 𝒮 ≤ 1/2`.
`1328 𝒮² ≤ C₀²` is `C_K' ≤ C₀²`; the print has `C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442,
l.21036) and does not give this. -/
theorem mul_mul_le_half_of_photonBound {e ε C₀ cκ cfl ℓ3 εB 𝒮 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε : ε ≤ 1 / 2) (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hℓ : 1 ≤ ℓ3)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ3 ≤ e ^ (-ε)) (hC₀ : 0 ≤ C₀) (h𝒮 : 1 ≤ 𝒮)
    (hCK : 1328 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hεB : εB ≤ e ^ (1 - ε) / 2) :
    146 * εB * 𝒮 ≤ 1 / 2 := by
  have h8 : 8 * C₀ ≤ e ^ (-ε) := by
    have h2 : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * 1 ≤ 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ3 :=
      mul_le_mul_of_nonneg_left hℓ (by linarith)
    linarith
  have h36 : 36 * 𝒮 ≤ C₀ := by
    by_contra hcon'
    have hcon := not_le.1 hcon'
    have h1 : 0 < C₀ - 36 * 𝒮 + 72 * 𝒮 := by linarith
    nlinarith [mul_pos (sub_pos.2 hcon) h1, sq_nonneg 𝒮]
  have hp1 : 0 ≤ e ^ (1 - ε) := (Real.rpow_pos_of_pos he0 _).le
  have hexp : e ^ (1 - ε) * e ^ (-ε) ≤ 1 := by
    rw [← Real.rpow_add he0]
    exact Real.rpow_le_one he0.le he1 (by linarith)
  calc 146 * εB * 𝒮 ≤ 146 * (e ^ (1 - ε) / 2) * (C₀ / 36) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hεB (by norm_num)) (by linarith)
          (by linarith) (mul_nonneg (by norm_num) (div_nonneg hp1 (by norm_num)))
    _ = 73 / 288 * (e ^ (1 - ε) * (8 * C₀)) := by ring
    _ ≤ 73 / 288 * (e ^ (1 - ε) * e ^ (-ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hp1) (by norm_num)
    _ ≤ 73 / 288 * 1 := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- Label RV130-z. REDUCTION, not lem:terminal-common-perturbation. At a REAL total connection
only: 𝒜 + C + A_χ = 𝒜⁰ + B_t with 𝒜⁰, B_t real (the print's lemma has C ∈ 𝔛_k complex and is used
at C = 𝒞(t), l.18110–18117; this form serves prop:term-remainder, C = 0). PREMISES: the activity
bound with (𝒜, C) in its domain and the mass bound (l.14901–14902); the field rows of both
substitutions at B, C^F ≤ C₀ (l.17424–17427); the terminal input at the twist, unweighted, 𝒮 ≥ 1
(l.17409–17413). Hypotheses: the photon bound |q𝒜⁰| ≤ η_kε_B, ε_B ≤ e^{1−ε}/2 (l.14876–14877,
l.14926); 1328𝒮² ≤ C₀², which is C_K′ ≤ C₀² and NOT the printed C₀² ≥ C_K = 226𝒮² (l.14900,
l.17442, l.21036) — it enters the smallness 146ε_B𝒮 ≤ 1/2 and the first row, and both hold at the
printed 226 with the third stop condition (stated alongside when compiled); 0 ≤ ρ ≤ 1; odd L > 1;
μ_k > 0; the second stop condition and ε ≤ 1/2; h ≥ e^{−1/4+ε} on every leg; nonempty polymers, the
cube count c_κ, |cubes| ≤ N³; k ≥ 1. Discharged: the curve data (end points, charges, the phase
direction with 3/2, θ = 1, 𝔦 = 0, h = 3(ρ+1)) and the invertibility at the real twist.

**lem:terminal-common-perturbation at the step data from the photon bound** (QED3.tex 31a47c5,
the first line of eq:term-terminal-interaction-bound l.14947–14953 from the table l.14929–14946,
along the segment of l.14871–14882): REDUCTION, NOT the source statement. PREMISES, named first:
the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` with `(𝒜, C)` in its domain and the mass bound
`|m| ≤ e^{3/4-8ε}` (l.14901–14902; of the controlled trajectory, prop:rgfl-continuation); the field
rows of both substitutions at `B = 𝒜 + C + A_χ` (eq:interacting-global-field-rows
l.17424–17427, `C^F ≤ C₀`); the bound of the terminal input at the twist, unweighted
(eq:interacting-terminal-input l.17409–17413). Weaker than the print, first: the premises; the
photon bound `|q 𝒜⁰| ≤ η_k ε_B` with `ε_B ≤ e^{1-ε}/2` (l.14876–14877, l.14926) is a hypothesis;
`1328 𝒮² ≤ C₀²` is `C_K' ≤ C₀²`; the print has `C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442,
l.21036) and does not give this; `0 ≤ ρ ≤ 1` (the print:
`0 < ρ < 1`, l.10244); the second stop condition (l.14835–14836) and `ε ≤ 1/2` enter the
smallness of the segment; `h ≥ C₀ a_2 = e^{-1/4+ε}` on every leg (l.17861–17863), the cube count
and `|cubes| ≤ N³` are hypotheses; `k ≥ 1`. Discharged, against
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le`: the curve from the
twist `B_t` to `B = 𝒜⁰ + B_t` (`𝒜 + C + A_χ = 𝒜⁰ + B_t`, both real), its end-point identities, its
charges and phase direction, its unimodular phases (`θ = 1`, `𝔦 = 0`), the hopping row sum
`3(ρ + 1)`, `146 ε_B 𝒮 ≤ 1/2`, and the invertibility of the twist's blocked operator (`B_t` real,
prop:rg-step-real-inverses l.10297–10302). Conclusion, at the weight `a_2 = C₀⁻¹ e^{-1/4+ε}`
(l.14918) and for every even `V` whose value is `I_k^x[m, 𝓔](𝒜, C)`: the coefficient norm of
`⟨Ψ̄, (D_k(B) - D_k(B_t)) Ψ⟩` plus `‖V‖_{a_2}` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} N³`. -/
theorem weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon
    (ρ μk : ℝ) (L : ℕ) [NeZero L] (hL1 : 1 < L) (hLo : Odd L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (A0 Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hB : 𝒜 + C + chamberSeamField T αχ = (fun l ↦ (A0 l : ℂ)) + fun l ↦ (Rt l : ℂ))
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) (hζ : (𝒜, C) ∈ dom)
    (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ))) i j‖ ≤ C₀)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μk) {εB : ℝ}
    (hA0 : ∀ l, |q * A0 l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (hεB : εB ≤ e ^ (1 - ε) / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hC₀ : 1 ≤ C₀)
    (hCK : 1328 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hcfl : 0 ≤ cfl)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g) (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hVal : WeightedEven.val _ 1 V =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C) :
    weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (N : ℝ) ^ 3 := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hεB0 : 0 ≤ εB := (mul_nonneg_iff_of_pos_left hLk).1 ((abs_nonneg _).trans (hA0 ⟨0, 0⟩))
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL1 k hk hT hμ q
    (fun l ↦ (Rt l : ℂ)) (fun l ↦ Complex.ofReal_im _)).1
  have hz := linkPhaseC_ofReal_eq_circle q Rt
  rw [hz] at hF hS ⊢
  exact weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le ρ μk L hL1
    k hk N sc hT cube q α αχ m Pol 𝓔 𝒜 C hE hζ hm hH hHb
    (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) h𝒮 hF hS
    (c := fun b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 ↦
      Complex.I * q * (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ))
    (U := fun (r : ℂ) (x : Fin 3 → ZMod T) ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
        (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
      (Complex.exp_ne_zero _))
    (fun x : Fin 3 → ZMod T ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
      ZMod.torusLift (fun b ↦ (A0 (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))
    (by rw [hB]; exact linkPhaseC_ofReal_add_eq_circle_mul_exp q A0 Rt)
    (by rw [hB]; exact chamberSitePhase_ofReal_add L k q A0 _)
    (P := Finset.univ) (θ := 1) (hop := 3 * (ρ + 1)) (𝔦 := 0) hεB0 zero_le_one
    (by linarith) (by linarith) (by norm_num) (fun x _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x ↦ norm_bondChargeC_I_mul_ofReal_le q A0 hA0 x)
    (fun r α ↦ sum_norm_bondHopping_chamberGamma_standard_last_le hρ r α) (fun r x ↦ rfl)
    (fun x ↦ by
      simp only [Finset.mem_univ, ↓reduceIte, mul_one]
      exact norm_I_mul_nestedPhaseMap_ofReal_le hLo k q A0 hεB0 hA0 x)
    (fun t _ x _ ↦ norm_bondPhaseC_circle_mul_exp_le_one
      (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
      (fun b ↦ A0 (LatticeLink.equivCubicalCell.symm b)) q t x)
    (fun t _ x ↦ by
      simp only [Pi.mul_apply, Units.val_mul, Units.val_mk0]
      exact (norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one L k q Rt A0 t x).le.trans
        (by norm_num))
    (fun t _ x ↦ by
      simp only [Pi.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, norm_inv]
      rw [norm_chamberSitePhase_mul_exp_nestedPhaseMap_eq_one L k q Rt A0 t x]
      norm_num)
    (mul_mul_le_half_of_photonBound he0 he1 hε hcκ0 hcfl hN3 hs₂ (by linarith) h𝒮 hCK hεB)
    he0 he1 hε0 hC₀ hCK hεB hh hne hcκ0 hcκ hCb hwt V hVal

/-- Every complex matrix has a common bound of its column sums of norms. -/
theorem exists_forall_sum_norm_apply_le {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix ι κ ℂ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ j, ∑ i, ‖A i j‖ ≤ R := by
  let := Fintype.ofFinite κ
  exact ⟨∑ j, ∑ i, ‖A i j‖, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun j ↦ Finset.single_le_sum (f := fun j ↦ ∑ i, ‖A i j‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)⟩

/-- `e = (K²)⁻¹` has `e^{-1/2} = K` for `K ≥ 0`. -/
theorem rpow_neg_half_inv_sq {K : ℝ} (hK : 0 ≤ K) : ((K ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = K := by
  rw [Real.rpow_neg (inv_nonneg.2 (sq_nonneg K)), Real.inv_rpow (sq_nonneg K), inv_inv,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hK]

/-- Label RV130-aa. WITNESS at 𝒜 = C = 0 (zero photon field; the twist is the seam alone), one cube,
the constant activity 1, mass 0, ε = 1/2, with C₀, 𝒮, e chosen after the datum: the hypotheses of
the step-data reduction are jointly satisfiable with a non-zero interaction. It does NOT show: a
non-zero photon field; the print's calibrated constants; the stop scales; any ε in the range of the
remainder statement — at ε = 1/2 the activity bound e^{1/4−7ε} is at least 1 and the third stop
condition e^{1/4−9ε} ≤ 1/8 cannot hold.

**The hypotheses of the step-data reduction at every step datum with zero photon field and a
non-zero interaction** (a WITNESS; QED3.tex 31a47c5 lem:terminal-common-perturbation
l.14899–14953 at `𝒜 = C = 0`, so `𝒜⁰ = 0` and the twist is the seam `A_χ` alone): for every
level-`k` chamber datum (`0 ≤ ρ ≤ 1`, `μ_k > 0`, odd `L > 1`, `k ≥ 1`, any `N`, charge `q`,
exponent `α`, character `α_χ` and window `sc`), with one cube (`Cb = Unit`), the single polymer
of all cubes, the constant activity `1`, mass `0`, `ε = 1/2`, `c_κ = 1`, `c_fl = 0`, leg weights
`1`, `κ = 0`, `d = 0` and `ε_B = 0`, there are `C₀ ≥ 1`, `𝒮 ≥ 1` and `0 < e ≤ 1` at which the
hypotheses of the reduction
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon`
with content hold (the activity bound, the field rows of both substitutions, the terminal input
at the twist, `1328 𝒮² ≤ C₀²`, the second stop condition), the evaluated interaction is
`1 ≠ 0`, and the statement applies: its conclusion holds for every weight `a_2` and every even
`V` with that value. It does NOT show: a non-zero photon field; the print's calibrated
constants (`C₀` and `𝒮` are read off the datum, not `C^F` and `𝒮 = C^F (24/γ^F)³`, l.17440); the
stop scales (`e` is chosen after `C₀`). -/
theorem exists_photonCurve_hypotheses_seam {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (μk : ℝ)
    (hμ : 0 < μk) (L : ℕ) [NeZero L] (hL1 : 1 < L) (hLo : Odd L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] (hT : T = L ^ k * N) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∃ C₀ 𝒮 e : ℝ, 1 ≤ C₀ ∧ 1 ≤ 𝒮 ∧ 0 < e ∧ e ≤ 1 ∧
      activityNorm (fun _ : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (1 : ℝ)) 0
          (fun _ : Finset Unit ↦ (0 : ℝ)) Set.univ
          (fun (_ : Finset Unit) (_ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
            (1 : ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 7 * (1 / 2 : ℝ))) ∧
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (0 + 0 + chamberSeamField T αχ)) i j‖ ≤ C₀) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (-(0 + 0 + chamberSeamField T αχ))) i j‖ ≤ C₀) ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
          (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      1328 * 𝒮 ^ 2 ≤ C₀ ^ 2 ∧
      4 * (2 * C₀ + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 ≤ e ^ (-(1 / 2 : ℝ)) ∧
      chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ}
        (fun _ _ ↦ 1) 0 0 ≠ 0 ∧
      ∀ {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)],
        (∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + (1 / 2 : ℝ))) →
        ∀ V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
        WeightedEven.val _ 1 V = chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0
          {Finset.univ} (fun _ _ ↦ 1) 0 0 →
        weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) wt
            (gaussianForm (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
              (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)) -
            coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ)))) +
            ‖WeightedEven.reweight _ 1 wt V‖ ≤
          (2 * C₀ + 1 + 4) * e ^ (1 / 4 - 8 * (1 / 2 : ℝ)) * (N : ℝ) ^ 3 := by
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  obtain ⟨RH, hRH0, hRH⟩ := exists_forall_sum_norm_apply_le (evalMatrix (meanFieldC (n := 2)
    (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
    (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
    (chamberPairQuotient L k sc q α (0 + 0 + chamberSeamField T αχ)))
  obtain ⟨RHb, hRHb0, hRHb⟩ := exists_forall_sum_norm_apply_le (evalMatrix
    (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk (linkPhaseC q (0 + 0 + chamberSeamField T αχ))
    (chamberSitePhase L k q (0 + 0 + chamberSeamField T αχ)))
    (chamberPairQuotient L k sc q α (-(0 + 0 + chamberSeamField T αχ))))
  obtain ⟨𝒮, h𝒮, hS⟩ : ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberSeamField T αχ)))⁻¹ : ℝ) ≤ 𝒮 :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  have h37 : 37 * 𝒮 ≤ max (37 * 𝒮) (max RH RHb) := le_max_left _ _
  have hC₀ : 1 ≤ max (37 * 𝒮) (max RH RHb) := by linarith
  have hK : 0 ≤ 4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 := by
    positivity
  have hK1 : 1 ≤ 4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 := by
    nlinarith
  have he0 : 0 < ((4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3) ^ 2)⁻¹ :=
    inv_pos.2 (by positivity)
  have he1 : ((4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
  have hE : activityNorm (fun _ : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (1 : ℝ)) 0
      (fun _ : Finset Unit ↦ (0 : ℝ)) Set.univ
      (fun (_ : Finset Unit) (_ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) ↦
        (1 : ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) ≤
      ENNReal.ofReal (((4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) *
        (N : ℝ) ^ 3) ^ 2)⁻¹ ^ (1 / 4 - 7 * (1 / 2 : ℝ))) := by
    rw [activityNorm_le_iff (Real.rpow_pos_of_pos he0 _).le]
    intro X ζ _
    simp only [weightedCoeffNorm_one, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos he0 he1 (by norm_num)
  have hCK : 1328 * 𝒮 ^ 2 ≤ max (37 * 𝒮) (max RH RHb) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by linarith) h37 2
    nlinarith [sq_nonneg 𝒮]
  have hs₂ : 4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3 ≤
      ((4 * (2 * max (37 * 𝒮) (max RH RHb) + 1 + 5 * 0 + 6) * (N : ℝ) ^ 3) ^ 2)⁻¹ ^
        (-(1 / 2 : ℝ)) := (rpow_neg_half_inv_sq hK).ge
  have hI : chamberStepInteraction ρ μk L k N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ}
      (fun _ _ ↦ 1) 0 0 = 1 := by
    simp only [chamberStepInteraction_zero_eq_sum_map, Finset.sum_singleton, map_one]
  refine ⟨max (37 * 𝒮) (max RH RHb), 𝒮, _, hC₀, h𝒮, he0, he1, hE,
    fun j ↦ (hRH j).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j ↦ (hRHb j).trans ((le_max_right _ _).trans (le_max_right _ _)), hS, hCK, hs₂, ?_,
    fun {wt} _ hwt V hVal ↦ ?_⟩
  · rw [hI, ← map_one (algebraMap ℂ (ExteriorAlgebra ℂ
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))), Ne,
      ExteriorAlgebra.algebraMap_eq_zero_iff]
    exact one_ne_zero
  · exact weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon
      ρ μk L hL1 hLo k hk N sc hT (fun _ ↦ ()) q α αχ 0 {Finset.univ} (fun _ _ ↦ 1) 0 0
      (fun _ ↦ 0) (fun l ↦ (CubicalCochain.seam (n := fun _ ↦ T) αχ
        (LatticeLink.equivCubicalCell l) : ℝ))
      (by funext l; simp [chamberSeamField]) hE (Set.mem_univ _)
      (by rw [norm_zero]; exact (Real.rpow_pos_of_pos he0 _).le)
      (fun j ↦ (hRH j).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun j ↦ (hRHb j).trans ((le_max_right _ _).trans (le_max_right _ _))) h𝒮 hS hρ hρ1 hμ
      (fun l ↦ by simp) (div_nonneg (Real.rpow_pos_of_pos he0 _).le zero_le_two) he0 he1
      (by norm_num) (by norm_num) hC₀ hCK le_rfl hs₂
      (fun _ ↦ Real.rpow_le_one he0.le he1 (by norm_num))
      (fun Z hZ ↦ by rw [Finset.mem_singleton.1 hZ]; exact Finset.univ_nonempty)
      zero_le_one (fun y ↦ by
        simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le)
      (by rw [Fintype.card_unit, Nat.cast_one]; exact hN3) hwt V hVal

end AbelianGauge
