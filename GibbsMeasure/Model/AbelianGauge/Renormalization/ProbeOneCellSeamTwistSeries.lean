/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCoarseTranslate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseProbeInsertion

/-!
# The coarse logarithm at the antiperiodic seam is the pure-twist curve series at `θ + π𝟙`

QED3.tex 31a47c5 eq:interacting-free-coarse-log (l.18168–18172):
`g_D^θ(t) = tr log(1 + D_*(c_θ)⁻¹ [D_*(c_θ + t ĉ_c) - D_*(c_θ)])`, with the antiperiodic coarse
operator `D_*` at the real twist `c_θ` (l.14732–14734). The carrier's coarse operator is periodic,
with the character carried by the seam `A_χ` (l.6428–6431), and its twisted coarse operator
`twistCoarseOperatorC` has no seam. This file shows that the carrier's series at the base
`R_θ = θ/(q T) + A_χ` (`α_χ = π/q` in every direction) with an inserted field `u X` IS the series
of the pure twist `θ + π𝟙` along the curve `(c_{θ+π} e^{u c}, ψ_{θ+π} e^{u d})`, `c = i q X`,
`d = i q τ_k X`: the form in which the twist family is holomorphic, periodic and bounded on the
strip (l.18353–18374). It is the series form, with the inserted field, of the determinant identity
`det_coarseOperatorC_twist_add_seam`.

Route: `R_θ = (θ + π)/(q T) - ∇ω` (`linkField_twist_add_seam_eq_sub_gradient`), the series is
gauge invariant term by term (`tsum_trace_log_coarseOperatorC_chamber_sub_gradient`,
l.10788–10792), at the constant connection the coarse operator is the twisted one
(`coarseOperatorC_const_eq_twistCoarseOperatorC`), and the inserted field splits off the link and
block phases (`linkPhaseC_smul_add`, `chamberSitePhase_smul_add`,
`chamberSitePhase_const_eq_twistBlockPhase`).

* `AbelianGauge.linkPhaseC_twist_eq_constantLinkC`: the link phases of a constant connection.
* `AbelianGauge.tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve`: the series identity.

## References

* QED3.tex 31a47c5: l.6428–6431, l.10788–10792, l.14732–14734, l.18168–18172, l.18353–18374.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction

namespace AbelianGauge

/-- **The link phases of a constant connection** (QED3.tex 31a47c5 l.14732–14734, the constant
connection `c_θ`): on `(ℤ/T)³`, for `q ≠ 0` and a real twist `θ`, the link phases of the
connection `θ/(q T)` are the constant link field `constantLinkC (θ/T)`. -/
theorem linkPhaseC_twist_eq_constantLinkC (T : ℕ) [NeZero T] {q : ℝ} (hq : q ≠ 0)
    (θ : Fin 3 → ℝ) :
    linkPhaseC q (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
        ((θ l.dir / (q * T) : ℝ) : ℂ)) =
      constantLinkC (X := Fin 3 → ZMod T) fun ν ↦ (θ ν : ℂ) / (T : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hT' : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  funext c
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
  rw [linkPhaseC_linkEquiv, constantLinkC_linkEquiv]
  congr 1
  push_cast
  field_simp

/-- **The coarse logarithm at the antiperiodic seam is the pure-twist curve series at
`θ + π𝟙`** (QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18168–18172 at the real twist `c_θ`
of l.14732–14734, with the seam l.6428–6431). A FORM of the printed series, said first: the
print's antiperiodic `D_*(c_θ)` is the carrier's periodic coarse operator `D` at the seam
connection `A_χ` with `α_χ = π/q` in every direction plus the constant connection `θ/(q T)` per
link; the twist `θ` is REAL; the inserted field is any complex link field `X` with a complex
factor `u` (the print's `t ĉ_c` is `X = t ĉ`, `u = 1`). On `(ℤ/T)³`, `T = L^k (L N)`, with the
blocks of side `L^k`, at the chamber data and every `ρ`, mesh `η ≠ 0`, penalty `b`, mass `μ` and
charge `q ≠ 0`: for `R = θ/(q T) + A_χ`,
`∑_i (-1)^{i+1} tr((D(R)⁻¹ (D(u X + R) - D(R)))^i)/i` equals the same series for the pure twist
`D^tw(θ + π𝟙)` and the curve operator `D(c_{θ+π} e^{u c}, ψ_{θ+π} e^{u d})`, `c = i q X`,
`d = i q τ_k X` (`τ_k` the nested phase map), the form of
`exists_norm_tsum_trace_log_twistCoarseOperatorC_le_of_strip` at the twist `θ + π𝟙`. -/
theorem tsum_trace_log_coarseOperatorC_twist_add_seam_eq_curve (ρ : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] (η b μ : ℝ) (hη : η ≠ 0) {q : ℝ} (hq : q ≠ 0) (θ : Fin 3 → ℝ)
    (R X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) (u : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q R) (chamberSitePhase L k q R))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (u • X + R)) (chamberSitePhase L k q (u • X + R)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q R) (chamberSitePhase L k q R))) ^ i).trace / i =
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ η b μ (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
            (fun l ↦ constantLinkC (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ) /
              ((L ^ k * (L * N) : ℕ) : ℂ)) l *
                Complex.exp (u * (Complex.I * q * X (LatticeLink.equivCubicalCell.symm l))))
            (twistBlockPhase L k (L * N) (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ)) * fun x ↦
              Units.mk0 (Complex.exp (u * (Complex.I * q *
                nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
                  (fun b ↦ X (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
                (Complex.exp_ne_zero _)) -
          twistCoarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ η b μ (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ)))) ^ i).trace /
        i := by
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
  have h1 := tsum_trace_log_coarseOperatorC_chamber_sub_gradient ρ L k N η b μ q hη
    (fun l ↦ (((θ l.dir + Real.pi) / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ))
    (u • X + fun l ↦ (((θ l.dir + Real.pi) / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ))
    (fun y : Fin 3 → ZMod (L ^ k * (L * N)) ↦
      Real.pi / q * ∑ μ, ((y μ).val : ℝ) / ((L ^ k * (L * N) : ℕ) : ℝ))
  rw [add_sub_assoc, ← hR'] at h1
  refine h1.trans ?_
  simp only [siteCast_rfl]
  rw [coarseOperatorC_const_eq_twistCoarseOperatorC L k (L * N) ρ η b μ hq
      (fun ν ↦ θ ν + Real.pi), linkPhaseC_smul_add q X _ u,
    linkPhaseC_twist_eq_constantLinkC (L ^ k * (L * N)) hq (fun ν ↦ θ ν + Real.pi),
    chamberSitePhase_smul_add L k q X _ u,
    chamberSitePhase_const_eq_twistBlockPhase L k (L * N) hq (fun ν ↦ θ ν + Real.pi)]

end AbelianGauge
