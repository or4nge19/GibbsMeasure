/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservableUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The gauge clause and the fine weight of the terminal density

QED3.tex 31a47c5 thm:term-density: the gauge clause (l.14151–14152, "If `A, A + dλ ∈ Dom_k`, with
`λ` real, their terminal functions agree"; proof l.14196–14198) and the start of the iteration
(l.14193, "Starting from `y_0^x(A_0; a) = w_N(A_0 + a)`").

* `towerDensity_add_gradient_of_integratedStep_of_sideTransport`: REDUCTION, the gauge clause at
  the terminal density of the integrated chain, on the premises of
  `towerFineDensity_eq_of_integratedStep_of_sideTransport`.
* `berezin_chamberLevelZeroDensity_eq_mul_fineWeight`: the level-zero integrated density is
  `e^{Σ_X 𝔓(X, C)}` times the fine weight at `A + C + A_χ` times the constant ratio
  `det 𝒟[1] / det 𝒟[A_χ]` of the two references (the fine weight is normalised at the periodic
  `1`, the density at the boundary character `A_χ`).

## References

* QED3.tex (31a47c5): l.10650–10658, l.14140–14152, l.14190–14198.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **REDUCTION of the gauge clause of QED3.tex 31a47c5 thm:term-density (l.14151–14152; proof
l.14196–14198) at the terminal density of the integrated chain.** PREMISES, named first: those
of `towerFineDensity_eq_of_integratedStep_of_sideTransport` (`hS`, `hIN`, `hW`, `hIN₀`, `hY₀`,
`hP`), and odd `L` (l.13355). NOT the source statement: `Z`, `W`, `V` are abstract, and the print
states the clause for `Y_*^x` itself. STRONGER: every real `φ` on the terminal torus, with `A` and
`A + ∇φ` in `Dom 0` and no other condition. CONCLUSION: for `t > 0`,
`Z_0(A + ∇φ) = Z_0(A)`. Proof as printed: both sides are the iterated box density at
`(L^t)^{1/2}` times the field (eq:term-iterated-density along the chain), the scalar moves inside
the gradient, and the iterated density is gauge invariant (`towerFineDensity_add_gradient`). -/
theorem towerDensity_add_gradient_of_integratedStep_of_sideTransport {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (hL : Odd L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (t N : ℕ) [NeZero N] (Sf : ℕ → ℕ) [∀ d, NeZero (Sf d)]
    (hS : ∀ d, d < t → towerSize L N d = Sf d)
    (Z : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (Sf d)) (Fin 3) → ℝ) → ℂ)
    (W : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (L * Sf d)) (Fin 3) → ℝ) → ℂ)
    (V : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N t)) (Fin 3) → ℂ)
    (hIN : ∀ d (hd : d < t), d + 1 < t → ∀ A' ∈ Dom d,
      Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        W d (chamberBlockField L (Sf d) (t - 1 - d) bE (linkTransport (hS d hd) A') ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hW : ∀ d (hd : d < t) (hd' : d + 1 < t)
      (X : LatticeLink (Fin 3 → ZMod (towerSize L N (d + 1))) (Fin 3) → ℝ),
      W d (linkTransport (congrArg (fun x ↦ L * x) (hS d hd)) X) =
        Z (d + 1) (linkTransport (hS (d + 1) hd') X))
    (hIN₀ : ∀ d (hd : d < t), d + 1 = t → ∀ A' ∈ Dom d,
      Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        V (d + 1) (chamberBlockField L (towerSize L N d) 0 bE A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hY₀ : ∀ B ∈ Dom t, V t B =
      fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a))
    (hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (t - 1 - d) bE A' ζ ∈ Dom (d + 1)) :
    ∀ h0 : 0 < t, ∀ A ∈ Dom 0, ∀ φ : (Fin 3 → ZMod (towerSize L N 0)) → ℝ,
      A + gradient (Pi.single · 1) φ ∈ Dom 0 →
      Z 0 (linkTransport (hS 0 h0) (A + gradient (Pi.single · 1) φ)) =
        Z 0 (linkTransport (hS 0 h0) A) := by
  intro h0 A hA φ hAφ
  have H := towerFineDensity_eq_of_integratedStep_of_sideTransport γ w ρ L bE t N Sf hS Z W V
    Dom r εv q M m a hIN hW hIN₀ hY₀ hP h0
  have hsm : ((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • (A + gradient (Pi.single · 1) φ) =
      ((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A +
        gradient (Pi.single · 1) (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • φ) := by
    rw [smul_add, map_smul]
  rw [H _ hAφ, H A hA, hsm]
  exact towerFineDensity_add_gradient hL t N γ w ρ bE (fun j ↦ r j) εv q M m a _ _

/-- **The level-zero density is the fine weight up to the two references** (QED3.tex 31a47c5
l.14193, `y_0^x(A_0; a) = w_N(A_0 + a)`, with eq:rg-step-input-density l.10650–10658 at `k = 0`
and the fine weight of [TP1, eq:term-fine-weight]). WEAKER than the print, said first: the
identity carries the factor `e^{Σ_{X ∈ 𝒫} 𝔓(X, C)}` and the constant ratio
`det 𝒟_M[1] / det 𝒟_M[A_χ]` of the two references (the carrier's `fineWeight` is normalised at the
periodic link field `1`, the print's `w_N` at `𝒟[0]` of the antiperiodic spinors, which the
carrier represents at the seam `A_χ`); the periodic determinant is a hypothesis `h1` (WITNESS:
`det_chamberDiracC_one_pos` at `σ = pauli`, `0 ≤ ρ`, `0 < μ`). At the printed weights
`(6, 6√2, 6√2, 6)` and `M = ρ/2 Σ w + μ` (the diagonal of `𝒟_0 = D_B + μ`, l.10265–10271): the
counting Berezin integral of `chamberLevelZeroDensity` at `(A, C)` with real `ε^v`, `m` equals
`e^{Σ_X 𝔓(X, C)} w_N(A + C + A_χ) det 𝒟_M[1] / det 𝒟_M[A_χ]`. -/
theorem berezin_chamberLevelZeroDensity_eq_mul_fineWeight (ρ μ : ℝ) (T : ℕ) [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℝ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (h1 : (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det ≠ 0) :
    berezin (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C)) =
      Complex.exp (∑ X ∈ Pol, 𝔓 X C) *
        (fineWeight (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv q
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
            ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ) *
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField T αχ))).det) := by
  have hD : ∀ (ν : ℝ) (z : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ),
      ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ z i +
          (ν : ℂ) • 1 =
        chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + ν) z := fun ν z ↦
    (chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2) (ZMod.torusCast T) chamberGamma _ ρ ν
      z sum_smul_bondDirection_standard).symm
  have hcard : Fintype.card (Fin 3 → ZMod T) = T ^ 3 := by
    simp [ZMod.card]
  have key : ∀ a b D DA D1 : ℂ, D1 ≠ 0 →
      Complex.exp (a + b) * D / DA = Complex.exp b * (Complex.exp a * D / D1 * D1 / DA) := by
    intro a b D DA D1 h
    rw [Complex.exp_add, div_mul_cancel₀ _ h]
    ring
  rw [berezin_val_chamberLevelZeroDensity, ← Complex.ofReal_add, hD, hD, fineWeight, hcard,
    show ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + (μ + m) =
      ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ + m from
      (add_assoc _ _ _).symm, Complex.ofReal_exp]
  push_cast
  exact key _ _ _ _ _ h1

end AbelianGauge
