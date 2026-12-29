/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockMarginalScaled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepMap

/-!
# The marginal of the block transformation of the step

eq:rg-step-block-marginal (QED3.tex 31a47c5 l.10688–10701) for the carrier's step transformation
`AffineSignedPerm.stepTransform` (eq:rg-step-block-transformation, l.10666–10682), at its scaled,
phased outgoing fields `Φ_z = L⁻¹ ω_z e(z, 0)`, `Φ̄_z = L⁻¹ ω_z⁻¹ e(z, 1)` with the weight
`b_L L³` (the pairing of the `L`-blocks has measure `L³`):

* `berezin_val_stepTransform`: `∫ DΨ' T F = c_k (b_L L)^{|B' × s|} ∫_{Box} dμ_I ∫ DΨ F` for every
  `c_k`, `b_L`, `L` and every unit phase `ω`. The phases cancel (`ω_z ω_z⁻¹ = 1`) and the scaling
  gives `(L⁻²)^{|B' × s|} (b_L L³)^{|B' × s|} = (b_L L)^{|B' × s|}` — the print's "the remaining
  exponent is `-b_L⟨Ψ̄'_L, Ψ'_L⟩_L = -b⟨Ψ̄', Ψ'⟩_1`" (l.10696–10697) with `b = L b_L`.
* `berezin_val_stepTransform_inv_pow`: the print's normalisation — `b ≠ 0` kept as a letter
  (`b = 1`, l.10245–10246), `b_L = b/L`, `c_k = b^{-|B' × s|}` (eq:rg-step-zero-normalization,
  l.10521): `∫ DΨ' T F = ∫_{Box} dμ_I ∫ DΨ F`, eq:rg-step-block-marginal as printed.
* `berezin_val_stepTransform_one`: the carrier's data `b = 1`, `b_L = 1/L`, `c_k = 1`.
* `card_fun_zmod_prod_sum`, `berezin_val_stepTransform_fin_three`: at the chamber
  (`B' = (ℤ/N)³`, four spin components) `|B' × s| = 4 n_{k+1}`, `n_{k+1} = N³` (l.10698).
* `integrableOn_const_box`: the integrability hypothesis holds for constant families.

**The phases.** The print takes `e^{± i e_k ω_k}` with the real periodic gauge `ω_k` of
eq:photon-background-one-step evaluated at the `L`-spaced sites (l.10673–10682);
`stepTransform` takes a free unit phase `ω_z` per coarse site. The marginal holds for every `ω`, in
particular the printed one; its instance (`ω_z = e^{i e_k ω_k}` at the `L`-spaced site of `z`)
needs `ω_k` as a function of `A'` (the background identity, D4).

## References

* [NL1] QED3.tex 31a47c5 §RG step: l.10666–10701.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory ExteriorAlgebra

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s] {B : Type*} [Fintype B] [LinearOrder (B × s)]
  {B' : Type*} [DecidableEq B'] [Fintype B'] [LinearOrder (B' × s)] {Λ : Type*} [Fintype Λ]

/-- **The marginal of the step's block transformation** (QED3.tex 31a47c5 l.10688–10701): at the
scaled phased outgoing fields `Φ_z = L⁻¹ ω_z e(z, 0)`, `Φ̄_z = L⁻¹ ω_z⁻¹ e(z, 1)` and the weight
`b_L L³`, `∫ DΨ' T F = c_k (b_L L)^{|B' × s|} ∫_{Box} dμ_I(ζ) ∫ DΨ F(ζ)`, for every unit phase
`ω`. -/
theorem berezin_val_stepTransform (ck : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ) (L : ℕ)
    (ω : B' → ℂˣ) {F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hF : IntegrableOn F (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : Λ ↦ gaussianReal 0 1)) :
    berezin (Pi.basisFun ℂ ((B' × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (stepTransform ck p₀ π χ bL L ω F)) =
      ck * ((bL : ℂ) * L) ^ Fintype.card (B' × s) *
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (WeightedEven.val _ 1 (F ζ))
          ∂(Measure.pi fun _ : Λ ↦ gaussianReal 0 1) := by
  have hω (z : B' × s) : (L : ℂ)⁻¹ * ω z.1 * ((L : ℂ)⁻¹ * ((ω z.1)⁻¹ : ℂˣ)) = (L : ℂ)⁻¹ ^ 2 := by
    rw [mul_mul_mul_comm, Units.mul_inv, mul_one, sq]
  have hL : (L : ℂ)⁻¹ ^ 2 * ((bL : ℂ) * (L : ℂ) ^ 3) = (bL : ℂ) * L := by
    rcases eq_or_ne (L : ℂ) 0 with h | h
    · simp [h]
    · field_simp
  have key := WeightedEven.berezin_val_blockTransform_smul (1 : (B × s) ×ₗ Fin 2 → ℝ)
    (1 : (B' × s) ×ₗ Fin 2 → ℝ) ck (Measure.pi fun _ : Λ ↦ gaussianReal 0 1)
    (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) (blockAverageUnits (s := s) π χ)
    (blockAverageUnits (s := s) π fun e ↦ (χ e)⁻¹) ((bL : ℂ) * (L : ℂ) ^ 3)
    (fun z : B' × s ↦ (L : ℂ)⁻¹ * ω z.1) (fun z : B' × s ↦ (L : ℂ)⁻¹ * ((ω z.1)⁻¹ : ℂˣ)) hF
  rw [← prod_mul_distrib] at key
  simp only [hω, prod_const, card_univ] at key
  rw [← mul_pow, hL] at key
  rw [stepTransform]
  convert key

/-- **The block marginal in the print's normalisation** (eq:rg-step-block-marginal, QED3.tex
31a47c5 l.10688–10691, with `b_L = b/L`, l.10245–10246, and `c_k = b^{-4 n_{k+1}}`, l.10521): for
`b ≠ 0`, `c_k = b^{-|B' × s|}` and `b_L = b/L`, `∫ DΨ' T F = ∫_{Box} dμ_I(ζ) ∫ DΨ F(ζ)`. -/
theorem berezin_val_stepTransform_inv_pow {b : ℝ} (hb : b ≠ 0) (p₀ : ℝ) (π : B → B')
    (χ : B → ℂˣ) (L : ℕ) [NeZero L] (ω : B' → ℂˣ)
    {F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hF : IntegrableOn F (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : Λ ↦ gaussianReal 0 1)) :
    berezin (Pi.basisFun ℂ ((B' × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1
          (stepTransform ((b : ℂ) ^ Fintype.card (B' × s))⁻¹ p₀ π χ (b / L) L ω F)) =
      ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (WeightedEven.val _ 1 (F ζ))
        ∂(Measure.pi fun _ : Λ ↦ gaussianReal 0 1) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hbL : ((b / L : ℝ) : ℂ) * L = b := by
    push_cast
    field_simp
  rw [berezin_val_stepTransform _ _ _ _ _ _ _ hF, hbL,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hb)), one_mul]

/-- **The block marginal at the carrier's data** `b = 1`, `b_L = 1/L`, `c_k = 1`:
`∫ DΨ' T F = ∫_{Box} dμ_I(ζ) ∫ DΨ F(ζ)`. -/
theorem berezin_val_stepTransform_one (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (L : ℕ) [NeZero L]
    (ω : B' → ℂˣ) {F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hF : IntegrableOn F (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : Λ ↦ gaussianReal 0 1)) :
    berezin (Pi.basisFun ℂ ((B' × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (stepTransform 1 p₀ π χ (1 / L) L ω F)) =
      ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (WeightedEven.val _ 1 (F ζ))
        ∂(Measure.pi fun _ : Λ ↦ gaussianReal 0 1) := by
  have h := berezin_val_stepTransform_inv_pow (b := 1) one_ne_zero p₀ π χ L ω hF
  simp only [Complex.ofReal_one, one_pow, inv_one] at h
  exact h

/-- **The chamber count** `|B' × s| = 4 n_{k+1}`, `n_{k+1} = N³` (QED3.tex 31a47c5 l.10698,
l.10519): four spin components over the block lattice `(ℤ/N)³`. -/
theorem card_fun_zmod_prod_sum (N : ℕ) [NeZero N] :
    Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) = 4 * N ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, prod_const, card_univ,
    Fintype.card_fin, Fintype.card_sum]
  ring

/-- **The block marginal at the chamber with the printed exponent** (QED3.tex 31a47c5
l.10688–10701): for the outgoing block lattice `(ℤ/N)³` with four spin components,
`∫ DΨ' T F = c_k (b_L L)^{4 n_{k+1}} ∫_{Box} dμ_I(ζ) ∫ DΨ F(ζ)`, `n_{k+1} = N³`. -/
theorem berezin_val_stepTransform_fin_three {N : ℕ} [NeZero N]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {B : Type*} [Fintype B]
    [LinearOrder (B × (Fin 2 ⊕ Fin 2))] (ck : ℂ) (p₀ : ℝ) (π : B → (Fin 3 → ZMod N))
    (χ : B → ℂˣ) (bL : ℝ) (L : ℕ) (ω : (Fin 3 → ZMod N) → ℂˣ)
    {F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hF : IntegrableOn F (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : Λ ↦ gaussianReal 0 1)) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (stepTransform ck p₀ π χ bL L ω F)) =
      ck * ((bL : ℂ) * L) ^ (4 * N ^ 3) *
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          berezin (Pi.basisFun ℂ ((B × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (F ζ))
          ∂(Measure.pi fun _ : Λ ↦ gaussianReal 0 1) := by
  rw [berezin_val_stepTransform _ _ _ _ _ _ _ hF, card_fun_zmod_prod_sum]

omit [DecidableEq s] in
/-- **Constant families are integrable on the photon box** (witness of the hypothesis `hF`): the
Gaussian of the coordinates is a probability measure. -/
theorem integrableOn_const_box (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) (p₀ : ℝ) :
    IntegrableOn (fun _ : Λ → ℝ ↦ V) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : Λ ↦ gaussianReal 0 1) :=
  integrableOn_const (measure_ne_top _ _)

end AffineSignedPerm
