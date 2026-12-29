/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverInsertion
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional

/-!
# The functional of covering kernel insertions

The native chamber functional of an ordered product of covering insertions is
the raw Maxwell–Berezin integral of the existing quotient insertions. The
identity preserves the configuration measure, fermion background, scalar
multiplier and order of the factors. It is the generator and functional
identification needed to connect the source insertion with a slice integral;
it makes no change of the covering time representatives or background.
-/

@[expose] public section

noncomputable section

open MeasureTheory ExteriorAlgebra AffineSignedPerm CubicalCell

namespace AbelianGauge

variable {n : ℕ} {X spin α : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [Fintype spin] [DecidableEq spin]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × spin)]
  {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
  [∀ a, LinearOrder (J a × Fin 2 × spin)]

/-- The functional of the constructed covering insertions, with its exact
Maxwell and Berezin normalization. Any scalar configuration multiplier is
allowed, including curvature characters. The background in each insertion
is retained separately from the action's link-field background. -/
theorem chamberFunctional_quotRead_coverLatticeInsKernel
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix spin spin ℂ)
    (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (r q : ℝ)
    (l : List α)
    (x : ∀ a, J a → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : ∀ a, J a → Fin (n + 2)) (V : α → Matrix spin spin ℂ)
    (ε : α → spin → ℤˣ) (time : α → ℤ)
    (L : ∀ a, S a → (Fin n → ℤ) × Fin n) (yJ : ∀ a, J a → Fin n → ℤ)
    (k : ∀ a, (S a → ℝ) → (S a → ℝ) → Matrix (Finset (J a × Fin 2 × spin))
      (Finset (J a × Fin 2 × spin)) ℂ)
    (η : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (ζ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ mass u r (fun c ↦ ζ c • quotRead p r
      (fun Â ↦ (l.map fun a ↦ coverLatticeInsKernel (x a) (b a) (V a) (ε a)
        w ρ q (time a) (L a) (yJ a) (k a) Â).prod) (c + η)) =
      ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        (Real.exp (-(∑ σ, fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c σ ^ 2) / 2) : ℂ) *
          ζ c * berezin (Pi.basisFun ℂ _)
            (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ mass (u * linkField c))) *
              (l.map fun a ↦ liftRead p
                (latticeInsKernel p (fun j ↦ (p (x a j).1, (x a j).2))
                  (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (k a)) (c + η)).prod) := by
  rw [chamberFunctional_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with c
  have hprod := quotRead_list_prod p r
    (l.map fun a ↦ coverLatticeInsKernel (x a) (b a) (V a) (ε a)
      w ρ q (time a) (L a) (yJ a) (k a)) (c + η)
  simp only [List.map_map, Function.comp_def, quotRead_coverLatticeInsKernel] at hprod
  rw [hprod]
  simp only [Algebra.mul_smul_comm,
    map_smul, smul_eq_mul, mul_assoc]

end AbelianGauge
