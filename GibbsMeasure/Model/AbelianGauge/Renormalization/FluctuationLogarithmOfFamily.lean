/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithm

/-!
# The connected logarithm and the scaled correction at a photon fluctuation family

REVIEWED (review RV222, ruling 224): the definitions of this file are new and stand alongside the
existing objects (nothing existing is edited or redefined). NOTHING IS COUNTED: none of them is a
step of the print's proof until the agreement theorem between the top torus's flow and the flow
at the projected sequence of families exists.

The step of QED3.tex 31a47c5 §RGNL reads the photon fluctuation only through the composite field
`Z(s')ζ = H_k^ph(s') C C_k^{1/2}(s') ζ` of the box coordinates (eq:rgnl-weakened-photon,
l.11271–11273; the diagonal family at `k = 0`, l.11275–11276). The carrier's objects fix that
field to the torus's own `weakenedBasisFluctuation`; here the same objects take the field family
`Z` (box coordinates to photon parameters to link fields) as an argument:

* `levelZeroFluctuationLogarithmOf`, `chamberFluctuationLogarithmOf`: `E_0^#` and `E_k^#`
  (eq:rgnl-log-activity, l.12012–12015);
* `chamberActivityLogarithmOf`: `E_k^#(m, 𝓔)` at the activity legs;
* `chamberScaledCorrectionOf`, `levelZeroScaledCorrectionOf`: `E_k^*` and `E_0^*`
  (eq:rgnl-scaled-correction, l.12511–12515).

Each comes with the theorem that at the torus's own family it IS the existing object (`rfl`); the
two logarithms and the two scaled corrections with the statement that they read the family only on
the box. Nothing here is a
step of the print's proof: the family is an argument and no property of it is assumed or used.

## References

* QED3.tex 31a47c5: l.11269–11276, l.12005–12020, l.12505–12516.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section LevelZeroLogarithmOf

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm Extraction Polymer SimpleGraph
  EuclideanSpace MeasureTheory

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **The level-zero connected logarithm at a photon fluctuation family**
`E_0^#(X; 𝒜, 𝒞)`
(QED3.tex 31a47c5 eq:rgnl-log-activity l.12012–12015 at `k = 0`, its local terms read at the
field `Z(s')ζ` of eq:rgnl-weakened-photon l.11271–11273, the diagonal family at `k = 0`,
l.11275–11276): the body of `levelZeroFluctuationLogarithm` (LevelZeroFluctuationLogarithm.lean:298)
with the family `Z` of box coordinates and photon parameters in the place of the torus's own
`weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b` (its line 316). At that family it IS the
existing object (`levelZeroFluctuationLogarithmOf_weakenedBasisFluctuation`, `rfl`). At a family
that is not a weakened fluctuation family the value is the same formula at that family; no
statement is made about it. The predicate `IsWeakenedFluctuationFamily` types the family at the
cube count `K = L K'`; at another `K` the object is the formula only, as its source is. The local
terms are the level-zero finite activity at `Z` only where its continuous even lift
(`WeightedEven.liftContinuous`, `0` when there is none) has that value: at the torus's own family
this is `val_liftContinuous_levelZeroFiniteActivity`, from continuity in the box coordinates; at
every family that is continuous in a topological parameter it is
`val_liftContinuous_levelZeroFiniteActivity_of_continuous`
(`LevelZeroScaledCorrectionNonconstant`), and at the projected top family
`val_liftContinuous_levelZeroFiniteActivity_projectedFluctuationFamily`
(`LevelZeroCommonLiftLocalTerm`). That every family of the predicate is continuous in the box
coordinates (linear by `map_add`, `map_smul`) is not a lemma. -/
def levelZeroFluctuationLogarithmOf [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) :=
  fluctuationActivity (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) wl
    (Real.sqrt 48)
    (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀) (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) Λ X ζ

/-- **At the torus's own photon family, `levelZeroFluctuationLogarithmOf` is
the level-zero connected logarithm**
(the existing object at `weakenedBasisFluctuation`), by definition. -/
theorem levelZeroFluctuationLogarithmOf_weakenedBasisFluctuation
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳
        (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b) p₀ wl 𝒴 Λ X ζ =
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ :=
  rfl

/-- **`levelZeroFluctuationLogarithmOf` reads the family only on the box**: two families that agree
at every box point `|z| ≤ p₀` (at every photon parameter) give the same value; the
local terms of the logarithm are read at `z ∈ ∏ [-p₀, p₀]` only (QED3.tex 31a47c5
eq:rg-step-box-normalization l.10585, the law of the box coordinates). That the value
is not constant in the family is NOT shown. -/
theorem levelZeroFluctuationLogarithmOf_congr
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    {Z Z' : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (h : ∀ z, (∀ c, |z c| ≤ p₀) → Z z = Z' z) :
    levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ =
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z' p₀ wl 𝒴 Λ X ζ := by
  have hZ : ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), Z (fun c ↦ (z c : ℝ)) = Z' (fun c ↦ (z c : ℝ)) :=
    fun z ↦ h _ fun c ↦ abs_le.2 (Set.mem_Icc.1 (z c).2)
  simp only [levelZeroFluctuationLogarithmOf, hZ]

end LevelZeroLogarithmOf

section ChamberLogarithmOf

open Finset Matrix MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven
  EuclideanSpace LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **The connected logarithm of the fluctuation integral at a photon fluctuation
family** `E_k^#(X; 𝒜, 𝒞)` (QED3.tex 31a47c5 eq:rgnl-log-activity l.12012–12015, its local
terms `F(Y)`
read at the field `Z(s')ζ = H_k^ph(s') C C_k^{1/2}(s') ζ` of eq:rgnl-weakened-photon
l.11271–11273): the body of `chamberFluctuationLogarithm` (FluctuationField.lean:855) with the
family `Z` of box coordinates and photon parameters in the place of the torus's own
`weakenedBasisFluctuation (L ^ k) L M K M K' k b` (its line 886). At that family it IS the existing
object (`chamberFluctuationLogarithmOf_weakenedBasisFluctuation`, `rfl`). At a family that is not
a weakened fluctuation family the value is the same formula at that family; no statement is made
about it. The predicate `IsWeakenedFluctuationFamily` types the family at the cube count
`K = L K'`; at another `K` the object is the formula only, as its source is. The local terms are
the finite activity `F` at `Z` only where its continuous even lift
(`WeightedEven.liftContinuous`, `0` when there is none) has that value: at the torus's own family
this is `val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`, from continuity in
the box coordinates; every family of the predicate is continuous in them (linear by `map_add`,
`map_smul`; not yet a lemma), and the statement at such a family is OWED. -/
def chamberFluctuationLogarithmOf
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℂ) :=
  fluctuationActivity (Pi.basisFun ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2)) wl wW (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
        Set.Icc (-p₀) p₀) (fun _ ↦ 1) (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (Z fun c ↦ (z c : ℝ)) ζ Y) Λ X ζ

/-- **At the torus's own photon family, `chamberFluctuationLogarithmOf` is
the connected logarithm**
(the existing object at `weakenedBasisFluctuation`), by definition. -/
theorem chamberFluctuationLogarithmOf_weakenedBasisFluctuation
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b) p₀ wW wl 𝒴 Λ X ζ =
      chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        𝒳 b p₀ wW wl 𝒴 Λ X ζ :=
  rfl

/-- **`chamberFluctuationLogarithmOf` reads the family only on the box**: two families that agree
at every box point `|z| ≤ p₀` (at every photon parameter) give the same value; the
local terms of the logarithm are read at `z ∈ ∏ [-p₀, p₀]` only (QED3.tex 31a47c5
eq:rg-step-box-normalization l.10585, the law of the box coordinates). That the value
is not constant in the family is NOT shown. -/
theorem chamberFluctuationLogarithmOf_congr
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
    (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    {Z Z' : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (h : ∀ z, (∀ c, |z c| ≤ p₀) → Z z = Z' z) :
    chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        𝒳 Z p₀ wW wl 𝒴 Λ X ζ =
      chamberFluctuationLogarithmOf γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
        𝒳 Z' p₀ wW wl 𝒴 Λ X ζ := by
  have hZ : ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), Z (fun c ↦ (z c : ℝ)) = Z' (fun c ↦ (z c : ℝ)) :=
    fun z ↦ h _ fun c ↦ abs_le.2 (Set.mem_Icc.1 (z c).2)
  simp only [chamberFluctuationLogarithmOf, hZ]

end ChamberLogarithmOf

section ScaledCorrectionOf

open Finset Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac
  AffineSignedPerm Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **`E_k^#(m, 𝓔)` at the activity legs, at a photon fluctuation family**
(QED3.tex 31a47c5
eq:rgnl-log-activity l.12012–12015 at the field of eq:rgnl-weakened-photon l.11271–11273): the
body of `chamberActivityLogarithm` (ChamberScaledCorrectionMap.lean:486) with
`chamberFluctuationLogarithmOf` at the family `Z` (photon parameters on the `M`-cubes `(ℤ/L K')³`
and the `L M`-cubes `(ℤ/K')³`) in the place of `chamberFluctuationLogarithm` at the basis `bE`.
At the torus's own family `weakenedBasisFluctuation (L ^ k) L M (L K') M K' k bE` it IS the
existing object (`chamberActivityLogarithmOf_weakenedBasisFluctuation`, `rfl`). At a family that
is not a weakened fluctuation family the value is the same formula at that family; no statement
is made about it. -/
def chamberActivityLogarithmOf (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K']
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 → ℂ) :=
  map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
      (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
    (chamberFluctuationLogarithmOf chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
      τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
      (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
      (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
      ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
      (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ)) X
        (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
      𝒳 Z p₀ wW wl 𝒴 Λp X
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))

/-- **At the torus's own photon family, `chamberActivityLogarithmOf` is
the activity logarithm**
(the existing object at `weakenedBasisFluctuation`), by definition. -/
theorem chamberActivityLogarithmOf_weakenedBasisFluctuation
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberActivityLogarithmOf w ρ L α M k K'
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE) m q αχ ν' 𝒳 p₀ wW wl τf τc
        𝒴 Λp mₖ 𝓔 X ζ =
      chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔 X ζ :=
  rfl

/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **The scaled correction `E_k^*(m, 𝓔)` at a photon fluctuation family**
(QED3.tex 31a47c5
eq:rgnl-scaled-correction l.12511–12515, `E_k^#` read at the field of eq:rgnl-weakened-photon
l.11271–11273): the body of `chamberScaledCorrection` (ChamberScaledCorrectionMap.lean:555) with
`chamberFluctuationLogarithmOf` at the family `Z` in the place of `chamberFluctuationLogarithm` at
the basis `bE` (its line 593). At the torus's own family
`weakenedBasisFluctuation (L ^ k) L M (L K') M K' k bE` it IS the existing object
(`chamberScaledCorrectionOf_weakenedBasisFluctuation`, `rfl`). At a family that is not a weakened
fluctuation family the value is the same formula at that family; no statement is made about it. -/
def chamberScaledCorrectionOf (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K']
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    Finset (Fin 3 → ZMod K') →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
    (chamberLegScaling
      (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
      LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
        (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
    (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
      chamberFluctuationLogarithmOf chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
      τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
      (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
      (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
      ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
      (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ)) X
        (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
      𝒳 Z p₀ wW wl 𝒴 Λp X
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))

/-- **At the torus's own photon family, `chamberScaledCorrectionOf` is
the scaled correction**
(the existing object at `weakenedBasisFluctuation`), by definition. -/
theorem chamberScaledCorrectionOf_weakenedBasisFluctuation
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberScaledCorrectionOf w ρ L α M k K'
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE) m q αχ ν' 𝒳 p₀ wW wl τf τc
        𝒴 Λp 𝒳' mₖ 𝓔 =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 :=
  rfl

/-- **`chamberScaledCorrectionOf` reads the family only on the box**: two families that agree at
every box point `|z| ≤ p₀` (at every photon parameter) give the same scaled correction, as the
logarithm does (`chamberFluctuationLogarithmOf_congr`). The data are implicit and the three
positivity facts are implicit arguments, not instances, so that the statement rewrites inside the
step maps, where they are local proofs. That the value is not constant in the family is NOT
shown. -/
theorem chamberScaledCorrectionOf_congr_box {w : Fin 4 → ℝ} {ρ : ℝ} {L : ℕ} [NeZero L] {α : ℝ}
    {κb : Type*} [Fintype κb] {M : ℕ} [NeZero M] {k K' : ℕ} [NeZero K']
    {Z Z' : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    {m q : ℝ} {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    {ν' : ℝ} {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))} {p₀ : ℝ} {_ : Fact (0 < p₀)}
    {wW : ℝ}
    {wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ}
    {_ : Fact (∀ j, 0 < wl j)}
    {_ : Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))}
    {τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)}
    {τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ)}
    {𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))} {mₖ : ℂ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h : ∀ z, (∀ c, |z c| ≤ p₀) → Z z = Z' z) :
    chamberScaledCorrectionOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 =
      chamberScaledCorrectionOf w ρ L α M k K' Z' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 := by
  have hZ : ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), Z (fun c ↦ (z c : ℝ)) = Z' (fun c ↦ (z c : ℝ)) :=
    fun z ↦ h _ fun c ↦ abs_le.2 (Set.mem_Icc.1 (z c).2)
  simp only [chamberScaledCorrectionOf, chamberFluctuationLogarithmOf, hZ]

end ScaledCorrectionOf

section LevelZeroScaledOf

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm Extraction Polymer SimpleGraph
  EuclideanSpace MeasureTheory

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- REVIEWED DEFINITION (RV222; data only; a function of the family and of the data of the
existing object). **The level-zero scaled correction `E_0^*` at a photon fluctuation family**
(QED3.tex
31a47c5 eq:rgnl-scaled-correction l.12511–12515 at `k = 0`, `E_0^#` read at the field of
eq:rgnl-weakened-photon l.11271–11276, diagonal at `k = 0`): the body of
`levelZeroScaledCorrection` (LevelZeroFluctuationLogarithm.lean:725) with
`levelZeroFluctuationLogarithmOf` at the family `Z` in the place of
`levelZeroFluctuationLogarithm` at the basis `b` (its line 752). At the torus's own family
`weakenedBasisFluctuation (L ^ 0) L M (L K') M K' 0 b` it IS the existing object
(`levelZeroScaledCorrectionOf_weakenedBasisFluctuation`, `rfl`). At a family that is not a
weakened fluctuation family the value is the same formula at that family; no statement is made
about it. -/
def levelZeroScaledCorrectionOf
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
    (chamberLegScaling (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
      (show L ^ 0 * M ≤ L * L ^ 0 * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectionScale L (L ^ 0) (M * K')) fun X ζ ↦
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)

/-- **At the torus's own photon family, `levelZeroScaledCorrectionOf` is
the level-zero scaled correction**
(the existing object at `weakenedBasisFluctuation`), by definition. -/
theorem levelZeroScaledCorrectionOf_weakenedBasisFluctuation
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳
        (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b) p₀ wl 𝒴 Λ 𝒳' =
      levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' :=
  rfl

/-- **`levelZeroScaledCorrectionOf` reads the family only on the box**: two families that agree at
every box point `|z| ≤ p₀` (at every photon parameter) give the same level-zero scaled correction,
as the logarithm does (`levelZeroFluctuationLogarithmOf_congr`). The data are implicit and the
three positivity facts are implicit arguments, not instances, so that the statement rewrites
inside the step maps, where they are local proofs. That the value is not constant in the family
is NOT shown. -/
theorem levelZeroScaledCorrectionOf_congr_box
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))}
    {B : Type*} [DecidableEq B] {β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B} {ℓ : ℕ}
    [NeZero ℓ] {m : ℝ} {Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {bL : ℝ}
    {τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)}
    {q α : ℝ} {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))} {κb : Type*} [Fintype κb]
    {Z Z' : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}
    {p₀ : ℝ} {_ : Fact (0 < p₀)}
    {wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ}
    {_ : Fact (∀ j, 0 < wl j)}
    {_ : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))}
    {𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h : ∀ z, (∀ c, |z c| ≤ p₀) → Z z = Z' z) :
    levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳' =
      levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z' p₀ wl 𝒴 Λ 𝒳' := by
  have hZ : ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀), Z (fun c ↦ (z c : ℝ)) = Z' (fun c ↦ (z c : ℝ)) :=
    fun z ↦ h _ fun c ↦ abs_le.2 (Set.mem_Icc.1 (z c).2)
  simp only [levelZeroScaledCorrectionOf, levelZeroFluctuationLogarithmOf, hZ]

end LevelZeroScaledOf

end AbelianGauge
