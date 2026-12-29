/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FineWeight
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFreePartition

/-!
# The seam and the constant antiperiodic link have the same chamber determinant

QED3.tex 31a47c5 puts the fermions on antiperiodic boundary conditions (l.948–949). The carrier
represents the antiperiodic operator in two ways: by the periodic chamber operator at the seam
field `A_χ` of the character `π/q` (`chamberSeamField`; the normalisation of `chamberInputDensity`
and of `eq_div_mul_fineWeight_add_chamberSeamField`), and by the constant link `e^{iπ/T}` on every
link (`constantLink`; the reference of `exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop`
and of `exists_matterDefect_matterPartition_le_of_remainder_twist`). The two connections differ by
a real gradient (`linkField_twist_add_seam_eq_sub_gradient`), which the determinant does not see
(`det_chamberDiracC_mul_gaugeLinkField`).

* `AbelianGauge.det_chamberDiracC_linkPhaseC_add_gradient`:
  `det 𝒟_M[e^{iq(B + ∇χ)}] = det 𝒟_M[e^{iqB}]`.
* `AbelianGauge.det_chamberDiracC_linkPhaseC_chamberSeamField_eq_const`: the seam against the
  constant connection `π/(qT)`.
* `AbelianGauge.det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink`: the seam against
  `constantLink (π/T)`.

## References

* QED3.tex 31a47c5: l.948–949, l.6428–6431, l.14097–14100, l.14732–14733.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCell LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

section Gradient

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The chamber determinant sees a complex connection only up to a real gradient** (QED3.tex
31a47c5 l.14097–14100: "multiplication by `exp(-iqλ(c))` cancels `dλ` in the external hop"): for
every complex connection `B` and real potential `χ`, `det 𝒟_M[e^{iq(B + ∇χ)}] = det 𝒟_M[e^{iqB}]`,
every diagonal `M` and charge `q`. -/
theorem det_chamberDiracC_linkPhaseC_add_gradient (M q : ℝ)
    (B : LatticeLink X (Fin (n + 1)) → ℂ) (χ : X → ℝ) :
    det (chamberDiracC p γ w ρ M
        (linkPhaseC q (B + fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) χ l : ℂ)))) =
      det (chamberDiracC p γ w ρ M (linkPhaseC q B)) := by
  have h : (B + fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) χ l : ℂ)) =
      B - fun l ↦ (gradient (fun ν ↦ p (Pi.single ν 1)) (-χ) l : ℂ) := by
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, map_neg, Pi.neg_apply, Complex.ofReal_neg,
      sub_neg_eq_add]
  rw [h, linkPhaseC_sub_gradient, det_chamberDiracC_mul_gaugeLinkField]

end Gradient

section Seam

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The seam and the constant antiperiodic connection have the same chamber determinant**
(QED3.tex 31a47c5 l.948–949, the antiperiodic fermions; the character `π/q` of l.6428–6431): on
`(ℤ/T)³`, for `q ≠ 0`, every `γ`, `w`, `ρ` and diagonal `M`,
`det 𝒟_M[e^{iqA_χ}] = det 𝒟_M[e^{iq π/(qT)}]`, `A_χ = chamberSeamField T (π/q)` the seam field of
the character `π/q` in every direction. The constant connection `π/(qT)` is `A_χ` plus the real
gradient of the seam potential (`linkField_twist_add_seam_eq_sub_gradient` at `θ = 0`). -/
theorem det_chamberDiracC_linkPhaseC_chamberSeamField_eq_const (T : ℕ) [NeZero T]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ) {q : ℝ} (hq : q ≠ 0) :
    det (chamberDiracC (ZMod.torusCast T) γ w ρ M
        (linkPhaseC q (chamberSeamField T fun _ ↦ Real.pi / q))) =
      det (chamberDiracC (ZMod.torusCast T) γ w ρ M
        (linkPhaseC q fun _ ↦ ((Real.pi / (q * T) : ℝ) : ℂ))) := by
  have hω0 : (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
      ((((0 : Fin 3 → ℝ) l.dir + Real.pi) / (q * T) : ℝ) : ℂ)) =
      ((fun l ↦ (((0 : Fin 3 → ℝ) l.dir / (q * T) : ℝ) : ℂ)) +
          chamberSeamField T (fun _ ↦ Real.pi / q)) +
        fun l ↦ (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod T ↦
          Real.pi / q * ∑ μ, ((y μ).val : ℝ) / T) l : ℂ) := by
    rw [← sub_eq_iff_eq_add, ← linkField_twist_add_seam_eq_sub_gradient hq 0]
    funext l
    simp only [Pi.add_apply, chamberSeamField, Complex.ofReal_add]
  have h1 : (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
      ((((0 : Fin 3 → ℝ) l.dir + Real.pi) / (q * T) : ℝ) : ℂ)) =
      fun _ ↦ ((Real.pi / (q * T) : ℝ) : ℂ) := by
    funext l
    simp only [Pi.zero_apply, zero_add]
  have h2 : (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
      (((0 : Fin 3 → ℝ) l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T (fun _ ↦ Real.pi / q) =
      chamberSeamField T (fun _ ↦ Real.pi / q) := by
    funext l
    simp only [Pi.add_apply, Pi.zero_apply, zero_div, Complex.ofReal_zero, zero_add]
  rw [h1, h2] at hω0
  have hd : ∀ (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (χ : (Fin 3 → ZMod T) → ℝ),
      det (chamberDiracC (ZMod.torusCast T) γ w ρ M
          (linkPhaseC q (B + fun l ↦ (gradient (Pi.single · 1) χ l : ℂ)))) =
        det (chamberDiracC (ZMod.torusCast T) γ w ρ M (linkPhaseC q B)) := by
    intro B χ
    have h := det_chamberDiracC_linkPhaseC_add_gradient (ZMod.torusCast T) γ w ρ M q B χ
    rwa [show (fun ν : Fin 3 ↦ ZMod.torusCast T (Pi.single ν 1)) = (Pi.single · 1) from
      funext fun ν ↦ ZMod.torusCast_single _ ν] at h
  rw [hω0, hd]

/-- **The seam and the constant antiperiodic link have the same chamber determinant** (QED3.tex
31a47c5 l.948–949, l.6428–6431, l.14732–14733): on `(ℤ/T)³`, for `q ≠ 0`, every `γ`, `w`, `ρ` and
diagonal `M`, `det 𝒟_M[e^{iqA_χ}] = det 𝒟_M[constantLink (π/T)]`, the right side the `U(1)` link
field `e^{iπ/T}` on every link (`chamberDirac`; the reference of
`exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop` and of
`exists_matterDefect_matterPartition_le_of_remainder_twist` at the chamber gammas), the left side
the normalisation at the seam (`chamberInputDensity`, `eq_div_mul_fineWeight_add_chamberSeamField`).
Proof: `det_chamberDiracC_linkPhaseC_chamberSeamField_eq_const`,
`linkPhaseC_twist_eq_constantLink` and `chamberDiracC_coe`. -/
theorem det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink (T : ℕ) [NeZero T]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ) {q : ℝ} (hq : q ≠ 0) :
    det (chamberDiracC (ZMod.torusCast T) γ w ρ M
        (linkPhaseC q (chamberSeamField T fun _ ↦ Real.pi / q))) =
      det (chamberDirac (ZMod.torusCast T) γ w ρ M (constantLink fun _ ↦ Real.pi / T)) := by
  have hc : linkPhaseC (X := Fin 3 → ZMod T) q (fun _ ↦ ((Real.pi / (q * T) : ℝ) : ℂ)) =
      fun b ↦ ((constantLink (fun _ : Fin 3 ↦ Real.pi / T) b : Circle) : ℂ) :=
    linkPhaseC_twist_eq_constantLink hq T (fun _ ↦ Real.pi)
  rw [det_chamberDiracC_linkPhaseC_chamberSeamField_eq_const T γ w ρ M hq, hc, chamberDiracC_coe]

end Seam

end AbelianGauge
