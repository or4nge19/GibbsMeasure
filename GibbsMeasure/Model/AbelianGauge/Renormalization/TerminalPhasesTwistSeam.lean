/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhasesComplexReference

/-!
# The phase and charge premises of the one-cell statement at a real background with the seam

QED3.tex 31a47c5 prop:interacting-one-cell (l.18184–18216) is used along the real segment
`s W`, `W = H_k^ph A_θ - c_θ`, at the reference `t ĉ + C₀`, `C₀ = c_θ + A_χ` (l.14879–14882,
l.17416–17423). Both `W` and `C₀` are real, so the bond and block phases see `Im t ĉ` only, and
the charges of `i q W` are bounded by the sup norm of `q W`.

* `AbelianGauge.norm_phases_chamberProbe_seam_chamberPhotonField_segment_le`: the three phase
  bounds, in the shape in which the one-cell statement asks them.
* `AbelianGauge.norm_charges_chamberPhotonField_sub_ofReal_le`: the support clause, the bond
  charge bound and the nested phase bound of `i q W`, in that shape, at the whole block lattice.

## References

* QED3.tex 31a47c5: l.14711, l.14876–14882, l.14926, l.17340–17342, l.17416–17423,
  l.18184–18216.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The phases of the probe insertion at a real background with the seam, along the photon
segment** (QED3.tex 31a47c5 l.14879–14882, l.17416–17423, at the one-cell data of
l.18184–18216; odd `L`). WEAKER than the print, said first: the bounds are `e^{|q| τ M}` and
`e^{3 L^k |q| τ M / 2}` at a sup bound `M` of the probe and a radius `τ` of the mark, not
calibrated to the print's constants. For a real link field `a` (the twist `c_θ`), any real
character `α_χ`, a block field `A`, a real probe `ĉ` with `|ĉ| ≤ M` and a radius `τ`: with
`C₀ = a + A_χ` and `W = H_k^ph A - a`, at every mark `|t| < τ`, every `s ∈ [0, 1]` and every site,
the bond phase of the last bond type of `e^{i q (t ĉ + C₀)} e^{s i q W}` has modulus at most
`e^{|q| τ M}`, and the block phase `e^{i q τ_k (t ĉ + C₀)} e^{s i q τ_k W}` and its inverse at
most `e^{3 L^k |q| τ M / 2}`. These are the three phase premises of
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop` at `ϑ = e^{|q| τ M}` and
`𝔦 = L^k |q| τ M` (`norm_phases_chamberProbe_real_segment_le`; the photon field and the seam are
casts of real fields). -/
theorem norm_phases_chamberProbe_seam_chamberPhotonField_segment_le {L : ℕ} [NeZero L]
    (hL : Odd L) (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    {ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ} {M : ℝ} (hĉ : ∀ l, |ĉ l| ≤ M) (τ : ℝ) :
    (∀ t ∈ Metric.ball (0 : ℂ) τ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC (ZMod.torusCast T)
        (fun l ↦ linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
            ((fun l ↦ ((a l : ℝ) : ℂ)) + chamberSeamField T αχ)) l *
          Complex.exp (s * (Complex.I * q * (chamberPhotonField L k N hT A -
            fun l ↦ ((a l : ℝ) : ℂ)) (LatticeLink.equivCubicalCell.symm l)))) x
        (Fin.last 3)‖ ≤ Real.exp (|q| * (τ * M))) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) τ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((a l : ℝ) : ℂ)) + chamberSeamField T αχ)) * fun y ↦
        Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
          ZMod.torusLift (fun b ↦ (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
          (Complex.exp_ne_zero _)) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (τ * M)) / 2)) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) τ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((a l : ℝ) : ℂ)) + chamberSeamField T αχ)) * fun y ↦
        Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
          ZMod.torusLift (fun b ↦ (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
          (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (τ * M)) / 2) := by
  have hW : ∀ l, ((chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ)) l).im = 0 :=
    fun l ↦ by simp [chamberPhotonField]
  have hC₀ : ∀ l, (((fun l ↦ ((a l : ℝ) : ℂ)) + chamberSeamField T αχ) l).im = 0 :=
    fun l ↦ by simp [chamberSeamField]
  refine ⟨fun t ht s _ x _ ↦ ?_, fun t ht s _ x ↦ ?_, fun t ht s _ x ↦ ?_⟩
  · exact (norm_phases_chamberProbe_real_segment_le hL k q hW hĉ hC₀
      (mem_ball_zero_iff.1 ht).le s).1 x (Fin.last 3)
  · exact ((norm_phases_chamberProbe_real_segment_le hL k q hW hĉ hC₀
      (mem_ball_zero_iff.1 ht).le s).2 x).1
  · exact ((norm_phases_chamberProbe_real_segment_le hL k q hW hĉ hC₀
      (mem_ball_zero_iff.1 ht).le s).2 x).2

/-- **The charges of the photon field minus a real background** (QED3.tex 31a47c5
l.14876–14877, l.14926 in link variables, `ε_B = e_* |𝒜⁰|_∞` l.14711; the nested paths
l.17340–17342; odd `L`). WEAKER than the print, said first: the support set of the charges is
the whole block lattice, so the support clause carries no locality. For a real link field `a`
(the twist `c_θ`) and `W = H_k^ph A - a`: if `|q W| ≤ L^{-k} ε_B` on every link, then the bond
charges of the last bond type of `i q W` have modulus at most `L^{-k} ε_B` and
`|i q τ_k W| ≤ (3/2) ε_B` at every site; the blocks of the sites of a nonzero charge lie in the
whole block lattice. These are the support, bond-charge and nested-phase premises of
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop` at `P_c` the whole block lattice
(`norm_bondChargeC_I_mul_ofReal_le`, `norm_I_mul_nestedPhaseMap_ofReal_le`; `W` is the cast of
`Re H_k^ph A - a`). -/
theorem norm_charges_chamberPhotonField_sub_ofReal_le {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (q : ℝ)
    (a : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {εB : ℝ} (hεB : 0 ≤ εB)
    (hqW : ∀ l, |q * ((chamberPhotonField L k N hT A l).re - a l)| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * εB) :
    (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ (Finset.univ : Finset (Fin 3 → ZMod N)) ∧
        torusBlockIndex (L ^ k) N
          (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈
            (Finset.univ : Finset (Fin 3 → ZMod N))) ∧
    (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
    ∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
        (fun b ↦ (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈
        (Finset.univ : Finset (Fin 3 → ZMod N)) then 1 else 0) := by
  have hWeq : (chamberPhotonField L k N hT A - fun l ↦ ((a l : ℝ) : ℂ)) =
      fun l ↦ (((chamberPhotonField L k N hT A l).re - a l : ℝ) : ℂ) := by
    funext l
    apply Complex.ext <;> simp [chamberPhotonField]
  rw [hWeq]
  refine ⟨fun x _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact norm_bondChargeC_I_mul_ofReal_le q
      (fun l ↦ (chamberPhotonField L k N hT A l).re - a l) hqW x
  · simp only [Finset.mem_univ, ↓reduceIte, mul_one]
    exact norm_I_mul_nestedPhaseMap_ofReal_le hL k q
      (fun l ↦ (chamberPhotonField L k N hT A l).re - a l) hεB hqW x

end AbelianGauge
