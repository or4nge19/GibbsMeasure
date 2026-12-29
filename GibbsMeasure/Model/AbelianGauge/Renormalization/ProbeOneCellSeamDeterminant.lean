/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamLogAnalytic
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# The coarse determinant ratio at the antiperiodic seam with the probe inserted

QED3.tex 31a47c5 eq:interacting-free-coarse-log (l.18168–18172) with the proof of
prop:interacting-one-cell (l.18220–18229): "`‖D_*(c_θ)⁻¹ K‖_op ≤ 2 g_1 C_K e_*^{2ε} ≤ 1/2` …
Thus the series … converges … Triangularizing the matrix identifies its exponential with" the
ratio of determinants. The carrier's seam statement
`exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe` has these facts inside its proof at
its existential `C^F`, `γ^F` and does not state them; here they are stated beside its conclusion,
at the same constants.

* `AbelianGauge.det_coarseOperatorC_seam_insertion_eq_curve`: the coarse determinant at the seam
  with an inserted field is that of the shifted pure-twist curve (the determinant form of
  `tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve`).
* `AbelianGauge.exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe`: the seam
  statement, and at every point of the disc the fine invertibility on the curve, `‖X(t)‖ ≤ 1/2`,
  `det D_k(c_θ + A_χ) ≠ 0` and `e^{g_D^θ(t)} = det D_k(t ĉ + c_θ + A_χ) / det D_k(c_θ + A_χ)`.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.14732–14734, l.18168–18172, l.18190–18193,
  l.18210–18229, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The coarse determinant at the antiperiodic seam with an inserted field is that of the
shifted pure-twist curve** (QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18168–18172, the
determinant `det D_*(c_θ + t ĉ_c)` at the real twist `c_θ` of l.14732–14734, the seam
l.6428–6431). A FORM of the printed determinant, said first: the print's antiperiodic
`D_*(c_θ + X)` is the carrier's periodic coarse operator at `X + θ/(q T) + A_χ`, `α_χ = π/q` in
every direction; `θ` is real. On `(ℤ/T)³`, `T = L^k (L N)`, with the blocks of side `L^k`, at the
chamber data and every `ρ`, mesh `η ≠ 0`, penalty `b`, mass `μ` and charge `q ≠ 0`: for
`R = θ/(q T) + A_χ`, a complex link field `X` and `u ∈ ℂ`,
`det D(u X + R) = det D(c_{θ+π} e^{u c}, ψ_{θ+π} e^{u d})`, `c = i q X`, `d = i q τ_k X`, the
twist `θ + π𝟙` written as any `θc` equal to it. The series identity
`tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve` in determinant form: the same route with
`det_coarseOperatorC_sub_gradient` for the gauge. -/
theorem det_coarseOperatorC_seam_insertion_eq_curve (ρ : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] (η b μ : ℝ) (hη : η ≠ 0) {q : ℝ} (hq : q ≠ 0) (θ : Fin 3 → ℝ) (θc : Fin 3 → ℂ)
    (hθc : θc = fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))
    (R X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) (u : ℂ) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        η b μ (linkPhaseC q (u • X + R)) (chamberSitePhase L k q (u • X + R))).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θc ν / ((L ^ k * (L * N) : ℕ) : ℂ)) l *
          Complex.exp (u * (Complex.I * q * X (LatticeLink.equivCubicalCell.symm l))))
        (twistBlockPhase L k (L * N) θc * fun x ↦
          Units.mk0 (Complex.exp (u * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
              (fun b ↦ X (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _))).det := by
  subst hθc
  have hθπ : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * N)) (fun _ ↦ Real.pi / q)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = R := by
    rw [hR]
    funext l
    simp [chamberSeamField]
  have hR' : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      (((θ l.dir + Real.pi) / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) - fun l ↦
        (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod (L ^ k * (L * N)) ↦
          Real.pi / q * ∑ μ, ((y μ).val : ℝ) / ((L ^ k * (L * N) : ℕ) : ℝ)) l : ℂ) := by
    rw [← hθπ]
    exact linkField_twist_add_seam_eq_sub_gradient hq θ
  rw [hR', ← add_sub_assoc]
  simp only [siteCast_rfl]
  rw [det_coarseOperatorC_sub_gradient L k (L * N) ρ η b μ q hη, linkPhaseC_smul_add q X _ u,
    linkPhaseC_twist_eq_constantLinkC (L ^ k * (L * N)) hq (fun ν ↦ θ ν + Real.pi),
    chamberSitePhase_smul_add L k q X _ u,
    chamberSitePhase_const_eq_twistBlockPhase L k (L * N) hq (fun ν ↦ θ ν + Real.pi)]

/-- **eq:interacting-one-cell-error at the antiperiodic seam with the determinant ratio of `g_D^θ`
stated** (QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216, proof l.18220–18233 and
l.18353–18408; eq:interacting-free-coarse-log l.18168–18172). THE CONSTANTS: `C^F ≥ 1` and
`0 < γ^F ≤ 1` are EXISTENTIAL, bound after `ρ` and `b₋` only, before `L`, `k`, `N`, the penalty,
the mass, the charge, the probe `ĉ`, the disc and the twist `θ` (those of the proof of
`exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe`, from
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le` at `b₊ = 1`); every conjunct
below holds at the same `C^F`, `γ^F`. WEAKER than the print, said first: everything said first
in `exists_oneCellError_analyticOnNhd_and_norm_le_of_seam_probe` (a reduction on `G`, `f` and the
identity `exp G = exp 𝔓 · f/f(0) · exp g_D^θ`; the open carrier strip narrower than `τ_s`; one
real twist; the antiperiodic character); the fine invertibility and `X(t)` are stated in the
pure-twist form at `θ + π𝟙` (the print's `D_*(c_θ)` is the carrier's `D^tw(θ + π𝟙)`,
`tsum_trace_log_seam_probe_eq_twist_curve`), not at the seam form `F_k(t ĉ + c_θ + A_χ)`.
Conclusion: the conclusion of that statement and, for every real twist `θ` and every `t` of the
disc, with `C_θ = θ/(q T) + A_χ` and `D(C) = D_k(C)`: the fine block operator on the curve
`(c_{θ+π} e^{i q t ĉ}, ψ_{θ+π} e^{i q τ_k(t ĉ)})` is invertible;
`‖X(t)‖ ≤ 1/2` (`L²` operator norm, l.18220–18222) for
`X(t) = D^tw(θ + π𝟙)⁻¹ (D(c_{θ+π} e^{i q t ĉ}, ψ_{θ+π} e^{i q τ_k(t ĉ)}) - D^tw(θ + π𝟙))`;
`det D(C_θ) ≠ 0`; and `e^{g_D^θ(t)} = det D(t ĉ + C_θ) / det D(C_θ)` (l.18231–18233:
`Matrix.exp_tsum_trace_log_inv_mul` at `‖X(t)‖ ≤ 1/2`, with
`det_coarseOperatorC_seam_insertion_eq_curve` and `det_coarseOperatorC_twist_add_seam`). -/
theorem exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe {ρ : ℝ} (hρ : 0 < ρ) {bl : ℝ}
    (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k N : ℕ} [NeZero L] [NeZero N], Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {P : Finset (Fin 3 → ZMod (L * N))} {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      1 ≤ cs * ((L * N : ℕ) : ℝ) →
      ∀ {q : ℝ}, q ≠ 0 →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ) {r : ℝ}, 0 < r →
      ∀ {M : ℝ}, (∀ l, |ĉ l| ≤ M) →
      (∀ (y : Fin 3 → ZMod (L ^ k * (L * N))) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
        torusBlockIndex (L ^ k) (L * N) y ∈ P ∧
          torusBlockIndex (L ^ k) (L * N) (y + Pi.single ν 1) ∈ P) →
      (L : ℝ) ^ k * |q| * r * M ≤ ε →
      let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ → ℂ :=
        fun C₀ t ↦
        ∑' i : ℕ, (-1) ^ (i + 1) *
          (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀)) -
            coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))) ^ i).trace / i
      let Cθ := fun θ : Fin 3 → ℝ ↦
        (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q
      let D := fun C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ ↦
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ (linkPhaseC q C) (chamberSitePhase L k q C)
      (∀ (θ : Fin 3 → ℝ), ∀ t ∈ Metric.ball (0 : ℂ) r,
        (blockedOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ constantLinkC (fun ν ↦
              ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                ((L ^ k * (L * N) : ℕ) : ℂ)) l *
              Complex.exp (((1 : ℝ) : ℂ) *
                (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
            (twistBlockPhase L k (L * N)
              ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
              Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                  (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                (Complex.exp_ne_zero _))).det ≠ 0 ∧
        ‖(twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))⁻¹ *
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦
                ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                  ((L ^ k * (L * N) : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) *
                  (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
              (twistBlockPhase L k (L * N)
                ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
                Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                  nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                    (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                  (Complex.exp_ne_zero _)) -
            twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)))‖ ≤ 1 / 2 ∧
        (D (Cθ θ)).det ≠ 0 ∧
        Complex.exp (gD (Cθ θ) t) = (D ((fun l ↦ t * (ĉ l : ℂ)) + Cθ θ)).det / (D (Cθ θ)).det) ∧
      ∀ (θ : Fin 3 → ℝ) {G 𝔓 f : ℂ → ℂ} {δ : ℝ}, δ ≤ 1 →
      52 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-(cs * ((L * N : ℕ) : ℝ))) ≤ δ →
      AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) → AnalyticOnNhd ℂ 𝔓 (Metric.ball (0 : ℂ) r) →
      ContinuousOn f (Metric.ball (0 : ℂ) r) →
      (∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ δ / 2) → G 0 = 0 → 𝔓 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (G t) = Complex.exp (𝔓 t) * (f t / f 0) *
        Complex.exp (gD ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) t)) →
      AnalyticOnNhd ℂ (fun t ↦ G t - (𝔓 t + gD (chamberSeamField (L ^ k * (L * N))
          fun _ ↦ Real.pi / q) t)) (Metric.ball (0 : ℂ) r) ∧
        G 0 - (𝔓 0 + gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) 0) = 0 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r,
          ‖G t - (𝔓 t + gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q) t)‖ ≤
            3 * δ := by
  have hΓh : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hΓγ : ∀ ν ξ, chamberGamma ν * chamberGamma ξ + chamberGamma ξ * chamberGamma ν =
      if ν = ξ then 2 else 0 :=
    Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_twist_le hΓh hΓγ
      sum_smul_bondDirection_standard hρ standardWeights_pos (bl := bl) (bu := 1) hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k N _ _ hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall g₁ hg₁ P p₀ x hP hεx hcond hτ q hq ĉ r hr M hM hĉP hrM gD Cθ D
  have hp : ∀ ν : Fin 3, ZMod.torusCast (L ^ k * (L * N)) (Pi.single ν 1) = Pi.single ν 1 :=
    fun ν ↦ ZMod.torusCast_single _ ν
  have hF₀ := fun θ' ↦
    (hT L k (L * N) (ZMod.torusCast (L ^ k * (L * N))) hp μ b hμ.le hμ1 hb hb1 θ').1
  have hS₀ := fun θ' ↦
    (hT L k (L * N) (ZMod.torusCast (L ^ k * (L * N))) hp μ b hμ.le hμ1 hb hb1 θ').2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have hins := fun (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) r) ↦
    insertionData_chamberProbe_of_abs_le L hL k N q ĉ hĉP hM t
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ht).le
        (by positivity)) hM0).trans hrM)
  refine ⟨fun θ t ht ↦ ?_, ?_⟩
  · have hθs : ∀ ν,
        |(((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν).im| ≤
          cs * ((L * N : ℕ) : ℝ) := fun ν ↦ by
      simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero, abs_zero]
      exact mul_nonneg hcs.le (Nat.cast_nonneg _)
    obtain ⟨hw1, hwd, hwm, hwn⟩ := expWeight_torusSupDist_frame (J := L * N) hγF hγF1
    have hs : Fintype.card (Fin 2 ⊕ Fin 2) ≤ 4 := by simp
    have hg0 : 0 ≤ g₁ :=
      (add_pos (inv_pos.2 (hbl.trans_le hb)) (div_pos four_pos hμ)).le.trans hg₁
    have hC : 0 ≤ 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two hg0) (by positivity)
    obtain ⟨-, hFc, hDt, hX⟩ := isUnit_det_and_norm_twistCurveInsertion_le_of_strip
      (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b μ hΓh hρ.le
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (hbl.trans_le hb) hb1
      hμ hL (nbr := fun z z' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
      (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
      card_filter_faceNeighbour_le' hw1 hwd hwm hwn hs hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
      h𝒮 hsmall hF₀ hS₀ ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) hθs hg₁
      (hins t ht).1 (hins t ht).2.1
      (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
          (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
        (Complex.exp_ne_zero _))
      (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k
        ZMod.torusLift (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))
      (fun _ _ ↦ rfl) (hins t ht).2.2 (T := 1) ⟨zero_le_one, le_rfl⟩
    have hX1 := (hX.trans (mul_le_mul_of_nonneg_left hεx hC)).trans hcond
    have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)).ne'
    have h1 : ((1 : ℝ) : ℂ) • (fun l ↦ t * (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := by
      rw [Complex.ofReal_one, one_smul]
    have h2 : ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) =
        fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ) := by
      funext ν
      simp
    have hcurve := det_coarseOperatorC_seam_insertion_eq_curve ρ L k N ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      hη hq θ _ h2 _ (fun l ↦ t * (ĉ l : ℂ)) rfl ((1 : ℝ) : ℂ)
    rw [h1] at hcurve
    have hθπ : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) +
          CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * N)) (fun _ ↦ Real.pi / q)
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
        (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q := by
      funext l
      simp [chamberSeamField]
    have hden : (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
        (chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
          ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
          chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))).det =
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ))).det := by
      rw [← hθπ, h2]
      simp only [siteCast_rfl]
      exact det_coarseOperatorC_twist_add_seam L k (L * N) ρ _ b μ hη hq θ
    refine ⟨hFc, hX1, ?_, ?_⟩
    · simp only [D, Cθ]
      rw [hden]
      exact hDt.ne_zero
    · simp only [gD, D, Cθ]
      rw [tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl t,
        exp_tsum_trace_log_inv_mul hDt
          (spectralRadius_lt_one_of_norm_lt_one (hX1.trans_lt (by norm_num))),
        add_sub_cancel, hcurve, hden]
  intro θ G 𝔓 f δ hδ1 hcδ hGa h𝔓a hfc hf hG0 h𝔓0 hexp
  have hz : ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ, gD C₀ 0 = 0 := by
    intro C₀
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ l : ℂ)) + C₀ = C₀ := by
      funext l
      simp
    simp only [gD]
    rw [h0, sub_self, mul_zero]
    exact tsum_trace_log_zero
  have hR0 : chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q) =
      (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        (((0 : Fin 3 → ℝ) l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q) := by
    funext l
    simp
  have h00 : (fun i ↦ ((0 : Fin 3 → ℝ) i : ℂ)) = 0 := by
    funext i
    simp
  have hg₀a : AnalyticOnNhd ℂ (gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
      (Metric.ball (0 : ℂ) r) :=
    analyticOnNhd_tsum_trace_log_seam_probe hρ hL hbl hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ
      hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond hq ĉ 0 _ hR0 hins
  have hgθ : ContinuousOn (gD ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q)) (Metric.ball (0 : ℂ) r) :=
    (analyticOnNhd_tsum_trace_log_seam_probe hρ hL hbl hb hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ
      hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond hq ĉ θ _ rfl hins).continuousOn
  exact TerminalLog.analyticOnNhd_sub_and_norm_sub_le_of_polystrip (x₀ := (0 : ℂ)) (r := r)
    (G := G) (𝔓 := 𝔓) (f := f) (g₀ := gD (chamberSeamField (L ^ k * (L * N)) fun _ ↦ Real.pi / q))
    (g := fun w t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))⁻¹ *
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (torusBlockIndex (L ^ k) (L * N)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦
                (w + fun _ ↦ ((Real.pi : ℝ) : ℂ) : Fin 3 → ℂ) ν /
                  ((L ^ k * (L * N) : ℕ) : ℂ)) l *
                Complex.exp (((1 : ℝ) : ℂ) *
                  (Complex.I * q * (t * (ĉ (LatticeLink.equivCubicalCell.symm l) : ℂ)))))
              (twistBlockPhase L k (L * N)
                (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)) * fun y ↦
                Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) * (Complex.I * q *
                  nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                    (fun z ↦ t * (ĉ (LatticeLink.equivCubicalCell.symm z) : ℂ)) (y, 1))))
                  (Complex.exp_ne_zero _)) -
            twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (w + fun _ ↦ ((Real.pi : ℝ) : ℂ)))) ^ i).trace / i)
    θ (τ := cs * ((L * N : ℕ) : ℝ))
    (B := 16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) (δ := δ) hr hτ hδ1 hGa h𝔓a
    hg₀a (hgθ.congr fun t _ ↦ (tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl
      t).symm) hfc hf hG0 h𝔓0
    (by
      rw [← tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl 0]
      exact hz _)
    (hz _)
    (fun t ht ↦ by
      rw [← tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ θ _ rfl t]
      exact hexp t ht)
    (fun t _ ↦ (tsum_trace_log_seam_probe_eq_twist_curve ρ L k N b μ hq ĉ 0 _ hR0 t).trans
      (by rw [h00]))
    (fun t _ ν₀ w ↦ tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_add_two_pi ρ L k N b μ q ĉ
      t ν₀ w)
    (fun t ht ↦ differentiableOn_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi hρ hL hbl hb
      hb1 hμ hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond ĉ
      t (hins t ht).1 (hins t ht).2.1 (hins t ht).2.2)
    (fun t ht w hw ↦ norm_tsum_trace_log_twistCoarseOperatorC_chamber_add_pi_le hρ hL hbl hb hb1
      hμ hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh hγF hγF1 h𝒮 hsmall hF₀ hS₀ hg₁ hεx hcond ĉ
      t (hins t ht).1 (hins t ht).2.1 (hins t ht).2.2 hP w hw)
    hcδ

end AbelianGauge
