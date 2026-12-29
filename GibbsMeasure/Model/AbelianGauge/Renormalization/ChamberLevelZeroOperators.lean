/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The level-zero operators of the step

The objects of the level-zero case of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12730–12741:
"At level zero this formula integrates all `192 n_0` incoming pairs of generators, with chamber
measure `1/48`, and leaves `4 n_1` outgoing pairs") that need no new definition:

* `AbelianGauge.blockAverageUnits_chamberSite_eq_mul`: the level-zero averaging operator
  `𝒜_0(B) = Q(B) J*` (l.10252–10258) is the block average of the chamber generators: averaging
  over the `48 L³` chamber sites of a block with the phases of their photon sites is the one-step
  average after the cluster mean `J*` (the block average over the signed permutations with trivial
  phases). So `stepTransform` at the chamber generators is the printed `T_0^x`.
* `AbelianGauge.isUnit_det_levelZero_chamberSeamField`: the reference operators of the level-zero
  density are invertible at every real character: `𝒟_0(A_χ) = D_{A_χ} + μ` and
  `K_0(A_χ) = F_0(A_χ)` (prop:rg-step-real-inverses l.10297–10302, "including the determinants on
  the chamber space `𝒱_0`").

## References

* QED3.tex 31a47c5: the averaging operators l.10252–10258; prop:rg-step-real-inverses
  l.10297–10302; thm:rgnl-current-step l.12730–12741.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **`𝒜_0(B) = Q(B) J*`** (QED3.tex 31a47c5 l.10252–10258: the one-step averaging operator at
level zero is `Q(B) J*`; l.10283–10284: "At level zero the additional cluster mean contributes
`48/48 = 1`"): on the chamber sites `(ℤ/T)³ × SignedPerm (Fin 3)`, the block average of a block map
`π` and phases `χ` of the photon sites equals the block average `Q(χ)` of the photon sites after the
cluster mean `J* = blockAverageUnits Prod.fst 1` (the average over the `48` signed permutations of
a photon site; `blockAverageUnits_mul_blockAverageUnits`). -/
theorem blockAverageUnits_chamberSite_eq_mul (T : ℕ) [NeZero T] {B' : Type*} [DecidableEq B']
    (π : (Fin 3 → ZMod T) → B') (χ : (Fin 3 → ZMod T) → ℂˣ) :
    blockAverageUnits (s := s) (fun v : ChamberSite T ↦ π v.1) (fun v ↦ χ v.1) =
      blockAverageUnits (s := s) π χ *
        blockAverageUnits (s := s) (Prod.fst : ChamberSite T → Fin 3 → ZMod T) 1 := by
  have hN : ∀ e : Fin 3 → ZMod T,
      #{v : ChamberSite T | v.1 = e} = Fintype.card (SignedPerm (Fin 3)) := fun e ↦ by
    simpa [Finset.filter_eq'] using card_filter_fst_eq_mul (C := SignedPerm (Fin 3))
      (fun a : Fin 3 → ZMod T ↦ a = e)
  rw [blockAverageUnits_mul_blockAverageUnits (s := s)
    (β := (Prod.fst : ChamberSite T → Fin 3 → ZMod T)) 1 hN π χ]
  simp only [Pi.one_apply, mul_one, Function.comp_def]

/-- **The reference operators of the level-zero density are invertible** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10297–10302 at `k = 0` and the boundary character: "including the
determinants on the chamber space `𝒱_0`"): for every real character `α_χ`, charge `q` and mass
`μ > 0`, `𝒟_0(A_χ) = D_{A_χ} + μ` and `K_0(A_χ) = F_0(A_χ)` (unit mesh, penalty `1/L`, the
one-step average with the cluster mean) are invertible on the level-zero torus `(ℤ/L N)³`. -/
theorem isUnit_det_levelZero_chamberSeamField {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (N : ℕ) [NeZero N] {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsUnit (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) γ w ρ
        (linkPhaseC q (chamberSeamField (L * N) αχ)) i + (μ : ℂ) • 1).det ∧
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L * N)) γ w ρ (torusBlockIndex L N) 1
        (1 / (L : ℝ)) μ (linkPhaseC q (chamberSeamField (L * N) αχ))
        (chamberBlockPhase L 0 N q (chamberSeamField (L * N) αχ))).det :=
  isUnit_det_chamberOperators_levelZero_of_im_eq_zero hγ hw0 hwb hρ L N hμ q _
    fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]

end AbelianGauge
