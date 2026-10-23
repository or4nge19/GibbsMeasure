/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local renormalization data on finite covers

This file owns the cover-independent algebra behind [CV1, Propositions 4.1, 4.2, 5.1, 5.2 and
Theorem B] (`CVM1.tex`, lines 1074--1935).

The two torus-local Grassmann algebras are represented by their common covering generators, so
their canonical local isomorphism is literally the identity (`commonLiftEquiv`).  This avoids a
second carrier for the same free algebra.  `projectedRow_eq_of_supported` says that a signed image
kernel has only its identity image on a common nonwrapping lift.
`PrimitiveSystem.project_isPrimitive` specializes finite-fibre periodization to the factor `64`
in [CV1, equation
`eq:rgcov-exponential-image-sum`].  Finally, `renormalizationStep_agree_of_agree` packages the
one-step comparison: equality of the two scalar extractions, box normalization and local output
implies equality of the outgoing couplings and preservation of local agreement.
-/

@[expose] public section

open ExteriorAlgebra

namespace AbelianGauge

section CommonLift

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical algebra isomorphism on a common lift.  Both local algebras use the same covering
generators, hence no relabelled or quotient Grassmann carrier is needed. -/
def commonLiftEquiv : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M :=
  AlgEquiv.refl

@[simp]
theorem commonLiftEquiv_apply (x : ExteriorAlgebra R M) : commonLiftEquiv R M x = x :=
  rfl

@[simp]
theorem commonLiftEquiv_symm : (commonLiftEquiv R M).symm = commonLiftEquiv R M :=
  rfl

end CommonLift

section CommonLiftNorm

variable {R M : Type*} [NormedCommRing R] [AddCommGroup M] [Module R M]

/-- The common-lift isomorphism preserves every weighted coefficient norm because the covering
basis and its weights are literally the same on both sides. -/
theorem weightedCoeffNorm_commonLiftEquiv {I : Type*} [Fintype I] [LinearOrder I]
    {b : Module.Basis I R M} (w : I → ℝ) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (commonLiftEquiv R M x) = weightedCoeffNorm b w x :=
  rfl

end CommonLiftNorm

section UniqueLift

variable {α β : Type*}

/-- A point in the image of a set on which the covering projection is injective has exactly one
lift in that set.  This is the set-theoretic content of [CV1, Proposition 5.1]. -/
theorem existsUnique_lift_of_injOn (p : α → β) (s : Set α) (hinj : Set.InjOn p s)
    {y : β} (hy : y ∈ p '' s) : ∃! x, x ∈ s ∧ p x = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, ⟨hx, rfl⟩, fun z hz ↦ hinj hz.1 hx hz.2⟩

end UniqueLift

section SupportedRows

variable {R ι ι' κ κ' : Type*} [Fintype κ'] [DecidableEq κ] [Semiring R]

/-- On a common nonwrapping lift, a local row of the signed image kernel equals the covering row:
all nonidentity images vanish and the identity character is one. -/
theorem projectedRow_eq_of_supported (rowLift : ι → ι') (colProj : κ' → κ)
    (weight : κ' → R) (A : Matrix ι' κ' R) (i : ι) (j : κ) (t : κ')
    (ht : colProj t = j) (hweight : weight t = 1)
    (hsupp : ∀ u, colProj u = j → u ≠ t → A (rowLift i) u = 0) :
    Matrix.periodize rowLift colProj weight A i j = A (rowLift i) t := by
  rw [Matrix.periodize_eq_single_of_support rowLift colProj weight A i j t ht hsupp, hweight,
    one_mul]

end SupportedRows

namespace PrimitiveSystem

variable {R ι ι' κ κ' : Type*} [Fintype κ'] [DecidableEq κ] [NormedRing R]

/-- The deck-image exponential sum in three dimensions is at most `64` once the dimensionless
decay between neighboring images is at least one. -/
theorem deckImageSum_le_sixtyFour {J : ℕ} [NeZero J] (x : Fin 3 → ZMod J) {δ : ℝ}
    (hδ : 1 ≤ δ) :
    ∑ y, Real.exp (-(δ * LatticeGauge.torusDist x y)) ≤ 64 := by
  have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_one hδ
  have he : Real.exp (-δ) ≤ 1 / 2 := by
    have h1 : Real.exp (-δ) ≤ Real.exp (-1) := Real.exp_le_exp.2 (neg_le_neg hδ)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
    exact h1.trans h2.le
  have hden : 0 < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ0)
    linarith
  have hfrac : 2 / (1 - Real.exp (-δ)) ≤ 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  calc
    ∑ y, Real.exp (-(δ * LatticeGauge.torusDist x y)) ≤
        (2 / (1 - Real.exp (-δ))) ^ Fintype.card (Fin 3) :=
      LatticeGauge.sum_exp_neg_mul_torusDist_le x hδ0
    _ = (2 / (1 - Real.exp (-δ))) ^ 3 := by norm_num
    _ ≤ 4 ^ 3 := pow_le_pow_left₀ (by positivity) hfrac 3
    _ = 64 := by norm_num

/-- The uniform projection estimate of [CV1, Proposition 4.2]: if the covering kernel has
constant `C` and the exponential image sum costs at most `64`, the projected kernel has constant
`64 C`.  Polymer summation can subsequently multiply this by its independent factor `K₀`. -/
theorem project_isPrimitive (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (d₂ : ι → κ' → ℝ) (d₁ : ι → κ → ℝ) (C γ : ℝ)
    (hweight : ∀ t, ‖weight t‖ ≤ 1)
    (hA : ∀ i t, ‖A (rowLift i) t‖ ≤ C * Real.exp (-γ * d₂ i t))
    (himage : ∀ i j, ∑ t with colProj t = j, Real.exp (-γ * d₂ i t) ≤
      64 * Real.exp (-γ * d₁ i j)) (hC : 0 ≤ C) (i : ι) (j : κ) :
    ‖Matrix.periodize rowLift colProj weight A i j‖ ≤
      (64 * C) * Real.exp (-γ * d₁ i j) := by
  have h := Matrix.norm_periodize_apply_le_exp rowLift colProj weight A d₂ d₁ C γ 64
    hweight hA himage hC i j
  nlinarith

/-- Adding the polymer-image factor `K₀` gives the common primitive constant
`C_w = 64 K₀ C_w⁽¹⁾` of [CV1, equation `eq:rgcov-common-constant`]. -/
theorem project_isPrimitive_polymer {C K₀ a : ℝ} (hK₀ : 0 ≤ K₀)
    (h : a ≤ 64 * C) : K₀ * a ≤ 64 * K₀ * C := by
  calc
    K₀ * a ≤ K₀ * (64 * C) := mul_le_mul_of_nonneg_left h hK₀
    _ = 64 * K₀ * C := by ring

end PrimitiveSystem

section StepAgreement

variable {A₁ A₂ : Type*}

/-- **One-step cover comparison** ([CV1, Theorem B], algebraic form).  The hypotheses are the
three genuinely local inputs furnished by common lifts: the mass and vacuum extractions agree,
the box normalization is common, and the outgoing activity maps preserve local agreement.
The displayed RG scalar recursions and outgoing local agreement then agree exactly. -/
theorem renormalizationStep_agree_of_agree (Agree : A₁ → A₂ → Prop)
    (mass₁ : A₁ → ℝ) (mass₂ : A₂ → ℝ) (vacuum₁ : A₁ → ℝ)
    (vacuum₂ : A₂ → ℝ)
    (step₁ : ℝ → A₁ → A₁) (step₂ : ℝ → A₂ → A₂)
    {E₁ : A₁} {E₂ : A₂} {m₁ m₂ ε₁ ε₂ δε₁ δε₂ L : ℝ}
    (hE : Agree E₁ E₂) (hm : m₁ = m₂) (hε : ε₁ = ε₂) (hδε : δε₁ = δε₂)
    (hmass : ∀ {F₁ F₂}, Agree F₁ F₂ → mass₁ F₁ = mass₂ F₂)
    (hvacuum : ∀ {F₁ F₂}, Agree F₁ F₂ → vacuum₁ F₁ = vacuum₂ F₂)
    (hstep : ∀ {F₁ F₂ m}, Agree F₁ F₂ → Agree (step₁ m F₁) (step₂ m F₂)) :
    L * (m₁ + mass₁ E₁) = L * (m₂ + mass₂ E₂) ∧
      L ^ 3 * (ε₁ + vacuum₁ E₁ + δε₁) =
        L ^ 3 * (ε₂ + vacuum₂ E₂ + δε₂) ∧
      Agree (step₁ m₁ E₁) (step₂ m₂ E₂) := by
  subst m₂
  subst ε₂
  subst δε₂
  rw [hmass hE, hvacuum hE]
  exact ⟨rfl, rfl, hstep hE⟩

end StepAgreement

end AbelianGauge
