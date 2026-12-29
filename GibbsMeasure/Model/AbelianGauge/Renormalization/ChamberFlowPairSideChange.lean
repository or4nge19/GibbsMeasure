/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep

/-!
# The side change of the step output: the density congruence

QED3.tex 31a47c5 thm:term-density, proof l.14182-14186: the output of the integrated step at level
`j` is the next datum of the trajectory ("its coupling maps are the actual trajectory maps, and its
vacuum includes the box normalization"). On the carrier the output of the step lives on the torus
data `(L L^j, M K'_j, K'_j, L^{1/2} e_j)` of the step
(`eventually_chamberTerminalDensity_succ_eq_setIntegral`), the next level of the trajectory on its
native data `(L^{j+1}, L (M K'_{j+1}), L K'_{j+1}, e_{j+1})`; the activity is moved by
`chamberRealActivitySpace.castSide` (no printed object: the print identifies the two tori without
a map, l.13420-13421). This file proves that the integrated density does not see the move.

* `chamberTerminalDensity_congr_of_apply_eq`: the integrated density at the zero external
  connection depends on the activity only through its values at the photon pair `(H_k A, C)` and on
  the external family only through `∑_{X ∈ 𝒫} 𝔓(X, C)`.
* `chamberTerminalDensity_castSide`: across equal torus data, the density at the activity moved by
  `castSide` and at the field moved by `linkTransport` equals the density at the original activity
  and field.

## References

* QED3.tex (31a47c5): l.10650-10658 (the input density), l.12709-12715, l.13420-13421,
  l.14182-14186.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

/-- **The integrated density reads the activity at the photon pair only** (QED3.tex 31a47c5
eq:rg-step-input-density l.10650-10658: the input density contains the activities only through
`I_k^x[m, 𝓔](𝒜, C)`, `𝒜 = H_k^ph A`, eq:rg-step-interaction-action l.10636-10639, and the external
family only through `∑_{X ∈ 𝒫} 𝔓_k(X, C)`): two activities that agree at `(H_k A, C)` on every
polymer and two external families with the same sum over `𝒫` give the same `y_k^x(A; C)`. -/
theorem chamberTerminalDensity_congr_of_apply_eq (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 𝔓' : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 𝓔' : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔' : ∀ X ζ, 𝓔' X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (h𝔓 : ∑ X ∈ Pol, 𝔓 X C = ∑ X ∈ Pol, 𝔓' X C)
    (hE : ∀ X, 𝓔 X (chamberPhotonField L k N hT A, C) = 𝓔' X (chamberPhotonField L k N hT A, C)) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓' 𝓔' h𝓔' A C := by
  have hI : chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
      (chamberPhotonField L k N hT A) C =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔'
        (chamberPhotonField L k N hT A) C := by
    unfold chamberStepInteraction
    simp only [hE]
  rw [chamberTerminalDensity_eq_terminalDensityAt, chamberTerminalDensity_eq_terminalDensityAt, h𝔓]
  congr 1
  exact Subtype.ext hI

/-- **The side change of the step output** (QED3.tex 31a47c5 l.14182-14186 with l.13420-13421: the
output torus of a step is the torus of the next level): for equal torus data `n = n'`, `N = N'`,
`K = K'`, `e = e'`, the integrated density at the zero external connection on the side `N'`, at the
activity `chamberRealActivitySpace.castSide … F` and the field `linkTransport A`, with the canonical
cube map and polymers of `K'` and an external family `𝔓'`, equals the density on the side `N` at
`F` and `A` with an external family `𝔓` of the same sum `∑_{X ∈ 𝒫} 𝔓(X, 0)`. The level `k`, the
reference mass, the charge, the Hölder exponent, the character, the vacuum and the mass are the same
on both sides. At the trajectory (`k = j + 1`) the two data are
`(L L^j, L^m K'_j, K'_j, L^{1/2} e_j)` (the output of the integrated step) and
`(L^{j+1}, L (L^m K'_{j+1}), L K'_{j+1}, e_{j+1})` (the native level `j + 1`), equal by
`chamberFlowSide_eq_mul_succ` and
`exp_neg_depthLogCharge_succ_mul_sqrt`. -/
theorem chamberTerminalDensity_castSide (ρ μk : ℝ) (L k : ℕ) [NeZero L] {n N M K n' N' K' : ℕ}
    [NeZero n] [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K']
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {e e' ε α κ R₀ : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e') (hT : n * N = L ^ k * N)
    (hT' : n' * N' = L ^ k * N') (F : chamberRealActivitySpace n N M K e ε α κ R₀)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) → ℂ)
    (𝔓' : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (n' * N')) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∑ X ∈ connectedPolymers K', 𝔓' X 0 = ∑ X ∈ connectedPolymers K, 𝔓 X 0)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberTerminalDensity ρ μk L k N' (n' * M) hT' (fun x ↦ cubeIndex (n' * M) K' x.1) e' α αχ
        εv m (connectedPolymers K') 𝔓'
        (extendFamily _ (chamberRealActivitySpace.castSide hn hN hK he F).1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) (linkTransport hN A) 0 =
      chamberTerminalDensity ρ μk L k N (n * M) hT (fun x ↦ cubeIndex (n * M) K x.1) e α αχ εv m
        (connectedPolymers K) 𝔓 (extendFamily _ F.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A 0 := by
  subst hn hN hK he
  exact chamberTerminalDensity_congr_of_apply_eq ρ μk L k N (n * M) hT _ e α αχ εv m _ 𝔓' 𝔓 _ _
    _ _ A 0 h𝔓 fun _ ↦ rfl

end AbelianGauge
