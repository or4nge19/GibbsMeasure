/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauGauge
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient

/-!
# The pointwise regularity of the Landau chart

T. Bałaban, CMP 99 (1985), 75, Theorem 2, (1.36): the Landau representative `U₁ = e^{iηA}` of an
axial configuration has, on the domains `Ω_j` of the nested sequence,

  `|A| < B₁ (α₀ + α₁) (L^j η)⁻¹`,  `|∇_{U₀} A| < B₁ (α₀ + α₁) (L^j η)⁻²`,

`∇_{U₀}` the lattice covariant derivative (1.1) of the components of `A` at the background `U₀`,
`R(U) = Ad U`.

* `Multiscale.oneFormGradient U₀ A ν`: the covariant differences (1.1), in lattice units, of the
  component `x ↦ A(x, ν)`, at the adjoint background (`adjointField`), as a colour 1-form. It is
  `torusDiffMatrix (adjointField U₀)` applied to the component; the lattice covariant coboundary
  of Codex CX1 (`CubicalCochain`, pending) is its bridge target.
* `Multiscale.IsChartRegular η L Ω K c U₀ A`: the two pointwise bounds of (1.36) with the constant
  `c = B₁ (α₀ + α₁)`, on every bond with an end point in `Ω_j` (the convention after CMP 99a (1.4)),
  `j ≤ K`. Witness `A = 0` (`Multiscale.isChartRegular_zero`, `c ≥ 0`); the bounds force
  `‖A b‖ ≤ c (L^j η)⁻¹` (`Multiscale.IsChartRegular.norm_le`).

* `Multiscale.IsHolderGradientBounded η α c fst Γ U₀ A`: the Hölder bound `‖A‖_{1,α} ≤ c` of
  CMP 99 (1985), 389, (3.40), the third bound of (1.36): along pairs `q` from `x = fst q` by a
  contour `Γ q` to `x′`, the transported quotient
  `(η |Γ q|)^{-α} (R(U₀(Γ_{x,x′})) (D_μ A_ν)(x′) - (D_μ A_ν)(x))` is at most `c` in matrix norm,
  with `R(U) = Ad U` (`conjUnitary`) and `D_μ A_ν = η⁻¹ ∇_μ A_ν`. It is the operator-phase Hölder
  quotient `Matrix.holderQuotient` (`Multiscale.isHolderGradientBounded_iff`: the source form);
  witness `A = 0` (`Multiscale.isHolderGradientBounded_zero`).

**Reading.** Bałaban takes `Γ_{x,x′}` a shortest contour and `|x′ - x| ≤ 1` (η-scale). The pairs
and contours are data here; with `Γ q` an axial (shortest) word, `η |Γ q|` is the `ℓ¹` distance,
which bounds the Euclidean one by `√d`: a change of the constant only.

The second-order bounds (1.39) (`D*D A`, `Δ A`, which need the covariant coboundary on 1-forms)
are not in this file.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
  [DecidableEq m]

/-- **The covariant gradient of a matrix-valued 1-form** (CMP 99 (1985), 75, (1.1) on each
component, lattice units): the colour covariant differences `R(U₀(x, x + e_μ)) A(x + e_μ, ν) -
A(x, ν)` of the component `ν` at the adjoint background. -/
def oneFormGradient (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (ν : ι) :
    ((ι → ZMod n) × ι) × (m × m) → ℂ :=
  torusDiffMatrix (adjointField U₀) *ᵥ fun y ↦ A ⟨y.1, ν⟩ y.2.1 y.2.2

/-- The gradient of the component `ν` along `μ` at `x`, as a matrix. -/
def oneFormGradientAt (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (x : ι → ZMod n) (μ ν : ι) : Matrix m m ℂ :=
  of fun i i' ↦ oneFormGradient U₀ A ν ((x, μ), (i, i'))

/-- **The gradient is Bałaban's covariant derivative** (CMP 99 (1985), 75, (1.1)):
`(∇_μ A_ν)(x) = U₀(x, μ) A(x + e_μ, ν) U₀(x, μ)ᴴ - A(x, ν)`. -/
theorem oneFormGradientAt_eq (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (x : ι → ZMod n) (μ ν : ι) :
    oneFormGradientAt U₀ A x μ ν =
      (U₀ ⟨x, μ⟩ : Matrix m m ℂ) * A ⟨x + Pi.single μ 1, ν⟩ * star (U₀ ⟨x, μ⟩ : Matrix m m ℂ) -
        A ⟨x, ν⟩ := by
  ext i i'
  exact torusDiffMatrix_adjointField_mulVec U₀ (fun y ↦ A ⟨y, ν⟩) ((x, μ), (i, i'))

/-- **The pointwise regularity of the Landau chart** (CMP 99 (1985), 75, (1.36), the first two
bounds, with `c = B₁ (α₀ + α₁)`): on every bond with an end point in `Ω_j`, `j ≤ K`, the 1-form
`A` (physical units, `U₁ = e^{iηA}`) and its covariant gradient obey `‖A b‖ ≤ c (L^j η)⁻¹` and
`η⁻¹ ‖∇_μ A_ν‖ ≤ c (L^j η)⁻²`. -/
def IsChartRegular (η : ℝ) (L : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (K : ℕ) (c : ℝ)
    (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) : Prop :=
  ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod n) ι,
    (b.site ∈ Ω j ∨ b.site + Pi.single b.dir 1 ∈ Ω j) →
      ‖A b‖ ≤ c * ((L : ℝ) ^ j * η)⁻¹ ∧
        ∀ ν, η⁻¹ * ‖oneFormGradientAt U₀ A b.site b.dir ν‖ ≤ c * ((L : ℝ) ^ j * η)⁻¹ ^ 2

variable {η : ℝ} {L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {K : ℕ} {c : ℝ}
  {U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ}

/-- **Witness**: the zero 1-form is regular for every `c ≥ 0` and `η > 0`. -/
theorem isChartRegular_zero (hc : 0 ≤ c) (hη : 0 < η) :
    IsChartRegular η L Ω K c U₀ (fun _ ↦ 0) := by
  intro j _ b _
  have hz : ∀ ν, oneFormGradientAt U₀ (fun _ ↦ 0) b.site b.dir ν = 0 := fun ν ↦ by
    rw [oneFormGradientAt_eq]
    simp
  refine ⟨by rw [norm_zero]; positivity, fun ν ↦ ?_⟩
  rw [hz, norm_zero, mul_zero]
  positivity

/-- **The regularity bounds the field**: `‖A b‖ ≤ c (L^j η)⁻¹` on the bonds meeting `Ω_j`. -/
theorem IsChartRegular.norm_le {A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ}
    (h : IsChartRegular η L Ω K c U₀ A) {j : ℕ} (hj : j ≤ K) {b : LatticeLink (ι → ZMod n) ι}
    (hb : b.site ∈ Ω j ∨ b.site + Pi.single b.dir 1 ∈ Ω j) :
    ‖A b‖ ≤ c * ((L : ℝ) ^ j * η)⁻¹ :=
  (h j hj b hb).1

/-! ### The Hölder norm of CMP 99b (3.40) -/

/-- **The Hölder quotient with the adjoint transports**: for matrix-valued fields `F`, the entry
`(i, j)` of the quotient along `q` with the phases `R(W q) = conjUnitary (W q)` is
`((W q F(snd q) (W q)ᴴ) i j - F(fst q) i j) / D q`. -/
theorem holderQuotient_conjUnitary_mulVec_apply {V Q : Type*} [Fintype V] [DecidableEq V]
    (fst snd : Q → V) (D : Q → ℝ) (W : Q → unitaryGroup m ℂ) (F : V → Matrix m m ℂ) (q : Q)
    (i j : m) :
    (holderQuotient (s := m × m) fst snd D (fun q ↦ conjUnitary (W q)) *ᵥ
        fun y ↦ F y.1 y.2.1 y.2.2) (q, (i, j)) =
      (((W q : Matrix m m ℂ) * F (snd q) * star (W q : Matrix m m ℂ)) i j - F (fst q) i j) /
        (D q : ℂ) := by
  rw [holderQuotient_mulVec_apply_toMatrix, HolderPhase.toMatrix_unitaryEuclidean,
    HolderPhase.toMatrix_euclidean_mulVec, conjUnitary_apply]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- **The Hölder bound of the covariant gradient** (T. Bałaban, CMP 99 (1985), 389, (3.40),
`‖A‖_{1,α} ≤ c` at the η-scale): along the pairs `q`, from `x = fst q` by the contour `Γ q` to
`x′ = pathEnd x (Γ q)`, the transported quotient `(η |Γ q|)^{-α} (R(U₀(Γ q)) (D_μ A_ν)(x′) -
(D_μ A_ν)(x))`, `R(U) = Ad U`, `D_μ A_ν = η⁻¹ ∇_μ A_ν`, has matrix norm at most `c`; the quotient
is `Matrix.holderQuotient` with the operator phases `conjUnitary (U₀(Γ q))`. -/
def IsHolderGradientBounded {Q : Type*} (η α c : ℝ) (fst : Q → ι → ZMod n)
    (Γ : Q → List (ι × Bool)) (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ)
    (A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) : Prop :=
  ∀ q μ ν, ‖(of fun i j ↦ (holderQuotient (s := m × m) fst
      (fun q ↦ pathEnd (Pi.single · 1) (fst q) (Γ q)) (fun q ↦ (η * (Γ q).length) ^ α)
      (fun q ↦ conjUnitary (pathHolonomy (Pi.single · 1) U₀ (fst q) (Γ q))) *ᵥ
        fun y ↦ ((η : ℂ)⁻¹ • oneFormGradientAt U₀ A y.1 μ ν) y.2.1 y.2.2) (q, (i, j)) :
      Matrix m m ℂ)‖ ≤ c

open scoped Matrix.Norms.L2Operator in
/-- **The source form of (3.40)**: the bound reads
`‖(η |Γ q|)^{-α} (W (D_μ A_ν)(x′) Wᴴ - (D_μ A_ν)(x))‖ ≤ c`, `W = U₀(Γ q)`. -/
theorem isHolderGradientBounded_iff {Q : Type*} {η α c : ℝ} {fst : Q → ι → ZMod n}
    {Γ : Q → List (ι × Bool)} {U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ}
    {A : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ} :
    IsHolderGradientBounded η α c fst Γ U₀ A ↔ ∀ q μ ν,
      ‖((((η * (Γ q).length) ^ α : ℝ) : ℂ))⁻¹ •
        (((pathHolonomy (Pi.single · 1) U₀ (fst q) (Γ q) : unitaryGroup m ℂ) : Matrix m m ℂ) *
            ((η : ℂ)⁻¹ • oneFormGradientAt U₀ A (pathEnd (Pi.single · 1) (fst q) (Γ q)) μ ν) *
            star ((pathHolonomy (Pi.single · 1) U₀ (fst q) (Γ q) : unitaryGroup m ℂ) :
              Matrix m m ℂ) -
          (η : ℂ)⁻¹ • oneFormGradientAt U₀ A (fst q) μ ν)‖ ≤ c := by
  refine forall_congr' fun q ↦ forall_congr' fun μ ↦ forall_congr' fun ν ↦ ?_
  refine iff_of_eq (congrArg (fun X : Matrix m m ℂ ↦ ‖X‖ ≤ c) ?_)
  ext i j
  rw [of_apply, holderQuotient_conjUnitary_mulVec_apply (F := fun x ↦
    (η : ℂ)⁻¹ • oneFormGradientAt U₀ A x μ ν)]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_inv_mul]

/-- **Witness**: the zero 1-form satisfies the Hölder bound for every `c ≥ 0`. -/
theorem isHolderGradientBounded_zero {Q : Type*} {η α c : ℝ} (hc : 0 ≤ c) (fst : Q → ι → ZMod n)
    (Γ : Q → List (ι × Bool)) (U₀ : LatticeLink (ι → ZMod n) ι → unitaryGroup m ℂ) :
    IsHolderGradientBounded η α c fst Γ U₀ (fun _ ↦ 0) := by
  intro q μ ν
  have h0 : ∀ y μ ν, oneFormGradientAt U₀ (fun _ ↦ 0) y μ ν = 0 := fun y μ ν ↦ by
    rw [oneFormGradientAt_eq]
    simp
  have hz : (fun y : (ι → ZMod n) × (m × m) ↦
      ((η : ℂ)⁻¹ • oneFormGradientAt U₀ (fun _ ↦ 0) y.1 μ ν) y.2.1 y.2.2) = 0 := by
    funext y
    simp [h0]
  rw [hz, mulVec_zero]
  have h1 : (of fun i j ↦ (0 : Q × (m × m) → ℂ) (q, (i, j)) : Matrix m m ℂ) = 0 := by
    ext
    rfl
  rw [h1, norm_zero]
  exact hc

end LatticeGauge.Multiscale
