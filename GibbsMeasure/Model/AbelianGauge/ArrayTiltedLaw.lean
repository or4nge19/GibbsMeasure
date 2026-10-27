/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberReduction
public import GibbsMeasure.Specification.RandomField.ArrayTilt

/-!
# The tilted law of the folded array

The tilted functional `μ^t(G) = Z[e^{tV} G] / Z[e^{tV}]` (`tiltedValue`) of a real character
expression `V` agrees on bosonic integrands with integration against the tilted curvature law
([LP1, eq:slab-tilted-law]: "on bosonic integrands it agrees with integration against the tilted
probability law"): for the Pauli doubling `γ = diag(σ, -σ)`,

`μ^t(g ∘ F) = ∫ g d((𝒫 ∘ F⁻¹).tilted (t V))`,

`𝒫` the chamber law and `F` the field strength (`tiltedValue_algebraMap_eq_integral_tilted`). For
the whole-torus array tilt of a rectangular torus carrying a cell structure, `V` is the folded
array `torusFold O` (`tiltedValue_arrayTilt_eq_integral_tilted`), the tilt of the comparison
`integral_le_integral_tilted_add_log_div_foldMap`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays, eq:slab-tilted-law), §8.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {t : Type*}
  [DecidableEq t] [Fintype t] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))]
  (p : (Fin (n + 1) → ℤ) →+ X) {σ : Fin (n + 1) → Matrix t t ℂ} (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The tilted functional on bosonic integrands is the tilted curvature law**
([LP1, eq:slab-tilted-law]): for a real character expression `V`,
`μ^s(g ∘ F) = ∫ g d((𝒫 ∘ F⁻¹).tilted (s V))`. -/
theorem tiltedValue_algebraMap_eq_integral_tilted (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) (s : ℝ)
    {g : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ} (hg : Measurable g) :
    tiltedValue p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r cV s
        (fun c ↦ algebraMap ℂ _ (g (fieldStrength _ r 1 c) : ℂ)) =
      ((∫ F, g F ∂(((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted
        fun F ↦ s * V F) : ℝ) : ℂ) := by
  set ν := (chamberLaw p σ w ρ M τ r).map (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
  have hVc : Continuous V := by
    have h : V = fun F ↦ (AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F).re :=
      funext fun F ↦ by rw [hV, Complex.ofReal_re]
    rw [h]
    exact Complex.continuous_re.comp (BoundedContinuousFunction.continuous _)
  have hE : ∀ F, NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) F = (Real.exp (s * V F) : ℂ) := fun F ↦ by
    rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.smul_apply, hV,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hZ1 : chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 ≠ 0 := by
    have h : (1 : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ)) =
        fun _ ↦ algebraMap ℂ _ 1 := funext fun _ ↦ (map_one _).symm
    rw [h, chamberFunctional_algebraMap_fromBlocks p w ρ M τ r hσ]
    simp only [mul_one]
    exact_mod_cast (integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ).ne'
  have hint : ∀ h : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ, Measurable h →
      chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
        (fun c ↦ algebraMap ℂ _ (h (fieldStrength _ r 1 c) : ℂ)) =
      ((∫ F, h F ∂ν : ℝ) : ℂ) *
        chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 := fun h hh ↦ by
    have e := integral_chamberLaw_eq_chamberFunctional_div p w ρ M τ r hσ
      (fun c ↦ (h (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) : ℂ))
    rw [integral_complex_ofReal, ← integral_map measurable_fieldStrength.aemeasurable
      hh.aestronglyMeasurable] at e
    rw [e, div_mul_cancel₀ _ hZ1]
  have hnum : (fun c ↦ NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        algebraMap ℂ (ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ))
          (g (fieldStrength _ r 1 c) : ℂ)) = fun c ↦ algebraMap ℂ _
            ((Real.exp (s * V (fieldStrength _ r 1 c)) * g (fieldStrength _ r 1 c) : ℝ) : ℂ) :=
    funext fun c ↦ by rw [hE, Algebra.smul_def, ← map_mul, Complex.ofReal_mul]
  have hden : (fun c ↦ NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ))) =
      fun c ↦ algebraMap ℂ _ ((Real.exp (s * V (fieldStrength _ r 1 c)) : ℝ) : ℂ) :=
    funext fun c ↦ by rw [hE, Algebra.smul_def, mul_one]
  have hmE : Measurable fun F ↦ Real.exp (s * V F) :=
    Real.measurable_exp.comp (measurable_const.mul hVc.measurable)
  have h1 := hint (fun F ↦ Real.exp (s * V F) * g F) (hmE.mul hg)
  have h2 := hint (fun F ↦ Real.exp (s * V F)) hmE
  beta_reduce at h1 h2
  rw [tiltedValue, hnum, hden, h1, h2, mul_div_mul_right _ _ hZ1, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div, Complex.ofReal_div]

/-- **The tilted law of the folded array** ([LP1, eq:slab-tilted-law]): on a rectangular torus
carrying a cell structure, the tilted functional of the whole-torus array tilt of a real
polynomial `O` on bosonic integrands is integration against the curvature law tilted by the
folded array `torusFold O`. -/
theorem tiltedValue_arrayTilt_eq_integral_tilted {α : Type*} {nf : α → Fin (n + 1) → ℤ}
    {A : α → ℤ} {W : ℤ} {per : α → ℤ} [Fintype (torusWallGroup nf A W per)]
    [Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) × SignedPerm (Fin (n + 1))) ×
      (t ⊕ t))]
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 1 → Circle)
    (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    {O : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F) (s : ℝ)
    {g : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hg : Measurable g) :
    tiltedValue (QuotientAddGroup.mk' (frameLattice nf per)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ M τ r (arrayTilt nf A W per 2 cO) s
        (fun c ↦ algebraMap ℂ _ (g (fieldStrength _ r 1 c) : ℂ)) =
      ((∫ F, g F ∂(((chamberLaw (QuotientAddGroup.mk' (frameLattice nf per)) σ w ρ M τ r).map
        (fieldStrength _ r 1)).tilted fun F ↦ s * torusFold A W 2 O F) : ℝ) : ℂ) :=
  tiltedValue_algebraMap_eq_integral_tilted _ w ρ M τ hσ hr hσσ hw hρ _
    (lift_arrayTilt_eq_torusFold 2 cO hO) s hg

end AbelianGauge
