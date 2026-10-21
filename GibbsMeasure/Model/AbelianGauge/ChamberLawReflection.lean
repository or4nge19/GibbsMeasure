/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Model.AbelianGauge.Reflection
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Gauge and reflection covariance of the photon–chamber-fermion law

The finite-volume law `chamberLaw p σ w ρ M τ r` depends on the background link field `τ` only up
to gauge transformations of the photon sites (`chamberLaw_mul_gaugeLinkField`), and a lattice
reflection `θ` whose linear part is the orthogonal reflection in an integer normal carries the law
of the reflected background `θ* τ` to the law of `τ` (`map_reflect_chamberLaw`, [Q] §2.4,
`μ_{g𝕋} = ((g⁻¹)^*)_* μ_𝕋` for a reflection `g`). Hence the law is invariant under the reflection
whenever `θ* τ` is gauge equivalent to `τ` (`measurePreserving_reflect_chamberLaw`), and so is its
field-strength law under the oriented pullback of `θ`
(`measurePreserving_pullback_map_fieldStrength_chamberLaw`).

## Main results

* `linkField_reflect`: the link field of the reflected configuration is the reflected link field.
* `photonFermionWeight_mul_gaugeLinkField`, `chamberLaw_mul_gaugeLinkField`: gauge invariance in the
  background.
* `photonFermionWeight_reflect`, `map_reflect_chamberLaw`: reflection covariance.
* `measurePreserving_reflect_chamberLaw`,
  `measurePreserving_pullback_map_fieldStrength_chamberLaw`: reflection invariance for a
  background with `θ* τ = τ · dg`.

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §2.4.
* [M] the QED₃ manuscript, Proposition 2.18.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **The link field of the reflected configuration** is the reflected link field. -/
theorem linkField_reflect (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    linkField (reflect θ r 1 c) = reflectLinkField θ (linkField c) := by
  funext b
  rw [linkField, phase_reflect, AddCircle.toCircle_zsmul]
  rfl

variable [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
  (σ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-! ### Gauge invariance in the background -/

theorem photonFermionWeight_mul_gaugeLinkField (g : X → Circle)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M (τ * gaugeLinkField p g) c =
      photonFermionWeight p σ w ρ M τ c := by
  rw [photonFermionWeight, photonFermionWeight, mul_right_comm,
    det_chamberDirac_mul_gaugeLinkField]

/-- **Gauge invariance of the law in the background**: `τ` and `τ · dg` give the same law. -/
theorem chamberLaw_mul_gaugeLinkField (g : X → Circle) :
    chamberLaw p σ w ρ M (τ * gaugeLinkField p g) r = chamberLaw p σ w ρ M τ r := by
  simp only [chamberLaw, photonFermionWeight_mul_gaugeLinkField]

/-! ### Reflections -/

variable {σ} (hσ : ∀ μ, (σ μ).IsHermitian)
  (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
  (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
  (hθ : θ.signedPerm = SignedPerm.reflection m hm)

include hσ hσσ hθ in
/-- **Reflection covariance of the weight**: the weight of the reflected configuration in the
background `τ` is the weight of the configuration in the reflected background `θ* τ`. -/
theorem photonFermionWeight_reflect (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p σ w ρ M τ (reflect θ r 1 c) =
      photonFermionWeight p σ w ρ M (reflectLinkField θ τ) c := by
  rw [photonFermionWeight, photonFermionWeight, sum_sq_fieldStrength_reflect, linkField_reflect]
  congr 1
  conv_lhs => rw [← reflectLinkField_reflectLinkField p θ τ, ← reflectLinkField_mul]
  rw [det_chamberDirac_reflectLinkField p hσ hσσ θ hm hθ, Complex.star_def, Complex.normSq_conj]

include hσ hσσ hθ in
/-- **Reflection covariance of the law** ([Q] §2.4): the reflection carries the law of the
reflected background `θ* τ` to the law of `τ`. -/
theorem map_reflect_chamberLaw (hr : 0 < r) :
    (chamberLaw p σ w ρ M (reflectLinkField θ τ) r).map (reflect θ r 1) =
      chamberLaw p σ w ρ M τ r :=
  map_chamberLaw_of_measurePreserving p σ w ρ M τ (measurePreserving_reflect θ hr)
    (photonFermionWeight_reflect w ρ M τ hσ hσσ θ hm hθ)

include hσ hσσ hθ in
/-- **Reflection invariance of the law**: if the reflected background is gauge equivalent to the
background, `θ* τ = τ · dg`, the reflection preserves the law. -/
theorem measurePreserving_reflect_chamberLaw (hr : 0 < r) {g : X → Circle}
    (hτ : reflectLinkField θ τ = τ * gaugeLinkField p g) :
    MeasurePreserving (reflect θ r 1) (chamberLaw p σ w ρ M τ r) (chamberLaw p σ w ρ M τ r) := by
  refine ⟨(measurePreserving_reflect θ hr).measurable, ?_⟩
  conv_lhs => rw [← chamberLaw_mul_gaugeLinkField σ w ρ M τ g, ← hτ]
  exact map_reflect_chamberLaw w ρ M τ hσ hσσ θ hm hθ hr

include hσ hσσ hθ in
/-- **Reflection invariance of the field-strength law**: if `θ* τ = τ · dg`, the oriented pullback
of `θ` preserves the law of the field strength. -/
theorem measurePreserving_pullback_map_fieldStrength_chamberLaw (hr : 0 < r) {g : X → Circle}
    (hτ : reflectLinkField θ τ = τ * gaugeLinkField p g) :
    MeasurePreserving
      (pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) (1 + 1))
      ((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1))
      ((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)) := by
  have h := measurePreserving_reflect_chamberLaw w ρ M τ hσ hσσ θ hm hθ hr hτ
  have hF : Measurable (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1) := measurable_fieldStrength
  have hP : Measurable (pullback (R := ℝ) θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1))
      (1 + 1)) :=
    (pullback (R := ℝ) θ.toFun θ.dirs θ.sign _ (1 + 1)).continuous_of_finiteDimensional.measurable
  refine ⟨hP, ?_⟩
  rw [Measure.map_map hP hF]
  have hc : (pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) ∘
      fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 =
        fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 ∘ reflect θ r 1 := by
    funext c
    exact (fieldStrength_reflect θ c).symm
  rw [hc, ← Measure.map_map hF h.measurable, h.map_eq]

end AbelianGauge
