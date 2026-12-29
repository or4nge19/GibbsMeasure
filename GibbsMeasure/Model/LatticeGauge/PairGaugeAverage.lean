/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexGauge

/-!
# Parallel gauges in the two-background gauge average

The pair average fixes a gauge that is parallel along every contour read by the
background. The cancellation holds for complex units, on the conjugation branch of
the logarithm. The branch radius is chosen before the lattice and its block size.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- A gauge parallel for the background conjugates the relative logarithmic average
by its value at the centre. This is the zero-oscillation case of the pair average in
Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105). -/
theorem relativeLogAverageUnits_gaugeTransform_eq_conj_of_parallel
    {ι X : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup X] (e : ι → X) {r : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < r → ∀ u : Aˣ,
      ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < r →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (V₀ V : LatticeLink X ι → Aˣ) (h : X → Aˣ) (y : X)
    (hparallel : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      pathHolonomy e V₀ y Γ * h (pathEnd e y Γ) = h y * pathHolonomy e V₀ y Γ)
    (hrel : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < r ∧
      ‖(h y : A)‖ * ‖(((h y)⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < r) :
    relativeLogAverageUnits e F L V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target e) h V) y =
      (h y : A) * relativeLogAverageUnits e F L V₀ V y * (((h y)⁻¹ : Aˣ) : A) := by
  rw [relativeLogAverageUnits, relativeLogAverageUnits, contourAverage_conj]
  refine contourAverage_congr fun q hq Γ hΓ ↦ ?_
  have hend : h (pathEnd e y Γ) =
      (pathHolonomy e V₀ y Γ)⁻¹ * h y * pathHolonomy e V₀ y Γ := by
    calc h (pathEnd e y Γ) = (pathHolonomy e V₀ y Γ)⁻¹ *
          (pathHolonomy e V₀ y Γ * h (pathEnd e y Γ)) := by group
      _ = _ := by rw [hparallel q hq Γ hΓ]; group
  have hpath : pathHolonomy e
      (gaugeTransform LatticeLink.site (LatticeLink.target e) h V) y Γ *
        (pathHolonomy e V₀ y Γ)⁻¹ =
      h y * (pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹) * (h y)⁻¹ := by
    rw [pathHolonomy_gaugeTransform, hend]
    group
  rw [hpath, Units.val_mul, Units.val_mul]
  exact hlog _ (hrel q hq Γ hΓ).1 (h y) (hrel q hq Γ hΓ).2

/-- The two-background gauge average fixes every gauge parallel along its background
contours, including complex gauges. A common logarithm radius is chosen before `L`
and the lattice. This is the exact zero-oscillation cancellation in Bałaban,
CMP 98 (1985), pp. 31–32, (89)–(91), (105). -/
theorem exists_expUnit_relativeLogAverageUnits_gaugeTransform_mul_eq_of_parallel : ∃ r > 0,
    ∀ {ι X : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup X] (e : ι → X)
      (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
      (V₀ V : LatticeLink X ι → Aˣ) (h : X → Aˣ) (y : X),
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        pathHolonomy e V₀ y Γ * h (pathEnd e y Γ) = h y * pathHolonomy e V₀ y Γ) →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
        ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < r ∧
        ‖(h y : A)‖ * ‖(((h y)⁻¹ : Aˣ) : A)‖ *
          ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < r) →
      expUnit (-relativeLogAverageUnits e F L V₀
          (gaugeTransform LatticeLink.site (LatticeLink.target e) h V) y) * h y *
        expUnit (relativeLogAverageUnits e F L V₀ V y) = h y := by
  obtain ⟨r, hr, C, -, hlog⟩ := exists_localLog_conj (A := A)
  refine ⟨r, hr, ?_⟩
  intro ι X _ _ _ e F L V₀ V h y hp hs
  have hR := relativeLogAverageUnits_gaugeTransform_eq_conj_of_parallel e
    (fun a ha u hu ↦ (hlog a ha).2.2 u hu) F L V₀ V h y hp hs
  rw [hR, neg_units_conj, expUnit_units_conj, expUnit_neg]
  group

end LatticeGauge

/-- info:
'LatticeGauge.relativeLogAverageUnits_gaugeTransform_eq_conj_of_parallel' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.relativeLogAverageUnits_gaugeTransform_eq_conj_of_parallel

/-- info:
'LatticeGauge.exists_expUnit_relativeLogAverageUnits_gaugeTransform_mul_eq_of_parallel' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_expUnit_relativeLogAverageUnits_gaugeTransform_mul_eq_of_parallel
