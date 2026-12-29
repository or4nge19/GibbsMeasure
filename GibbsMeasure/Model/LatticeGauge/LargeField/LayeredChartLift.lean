/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart

/-!
# A right inverse of the derivative of a chart from a lift on the reduced rows

T. Bałaban, CMP 102 (1985) 277, (45) (PDF p. 285): `L^j η Q_j H B = B`, the operator `H` a right
inverse of the linearised averages of the retained rows. A lift is built on fewer rows than the
retained ones: the reduced rows, with fields on the inner bonds of the first domain. The
retained rows split into the reduced rows and the bare rows; the bare rows leave the first
domain, where the chart is the identity. Said first: a REDUCTION, every piece of the split is a
premise, and the lift `H₀` of the reduced rows is abstract (its premise `Q H₀ = 1` named first).

For continuous linear maps `T : V → W` (the derivative at `0` of the chart), `E : F → V` (the
extension by zero from the inner bonds), `r : W → R` (the restriction to the reduced rows, with
the row factor of each level: CMP 99b PDF p. 417, "the factor `L^jη` is unessential because it
may be included into the configuration `B`"), `H₀ : R → F` (the lift), `b : W → B` (the
restriction to the bare rows) and `J : B → V` (the bare datum placed on the link of its row):

* `apply_comp_lift_add_comp_eq_self`: if `r T E H₀ = 1`, `b T J = 1`, `r T J = 0`, `b T E = 0` and
  `r`, `b` separate the rows, then `T (E H₀ r + J b) = 1`. Every normed field space `V` is
  allowed: the flat layered space `ScaledSup (layerCurlScaling …)` and the covariant one
  `ScaledSup (covariantCurlScaling …)` at a background are both instances.
* `IsLayeredChart.of_lift`: on the flat layered space, with the fields of the chart itself and the
  norm premise `‖E H₀ r + J b‖ ≤ η`, `IsLayeredChart Φ (E H₀ r + J b) ρ M η`.

The central part of the matrix algebra is not split here: `H₀` acts on reduced rows with values
in the algebra. At `M_n(ℂ)` the pair (traceless part, trace) of each row is a separating pair of
the kind `apply_comp_lift_add_comp_eq_self` takes; that instance is not compiled here.
-/

@[expose] public section

open Metric

namespace LatticeGauge

/-- Said first: a REDUCTION, the lift premise `r T E H₀ = 1` named first (CMP 102b (45), PDF
p. 285, on the reduced rows). **A right inverse assembled from a lift on the reduced rows and the
bare rows**: for continuous linear maps `T : V → W`, `E : F → V`, `r : W → R`, `H₀ : R → F`,
`b : W → B`, `J : B → V` with `r T E H₀ = 1`, `b T J = 1`, `r T J = 0`, `b T E = 0`, and `r`, `b`
separating the points of `W`, `T (E H₀ r + J b) w = w` for every `w`. -/
theorem apply_comp_lift_add_comp_eq_self {V W F R B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup R] [NormedSpace ℂ R]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : V →L[ℂ] W) (E : F →L[ℂ] V) (r : W →L[ℂ] R) (H₀ : R →L[ℂ] F)
    (hQ : ∀ u, r (T (E (H₀ u))) = u) (b : W →L[ℂ] B) (J : B →L[ℂ] V)
    (hJ : ∀ v, b (T (J v)) = v) (hrJ : ∀ v, r (T (J v)) = 0) (hbE : ∀ f, b (T (E f)) = 0)
    (hrb : ∀ w, r w = 0 → b w = 0 → w = 0) (w : W) :
    T ((E ∘L H₀ ∘L r + J ∘L b) w) = w := by
  have hinj : Function.Injective fun w : W ↦ (r w, b w) := by
    intro w₁ w₂ h
    simp only [Prod.mk.injEq] at h
    have h₁ : r (w₁ - w₂) = 0 := by rw [map_sub, h.1, sub_self]
    have h₂ : b (w₁ - w₂) = 0 := by rw [map_sub, h.2, sub_self]
    exact sub_eq_zero.1 (hrb _ h₁ h₂)
  have hleft : Function.LeftInverse (fun w : W ↦ (r w, b w))
      (fun x : R × B ↦ T (E (H₀ x.1) + J x.2)) := by
    intro x
    simp only [map_add, hQ, hJ, hrJ, hbE, add_zero, zero_add, Prod.mk.eta]
  change T (E (H₀ (r w)) + J (b w)) = w
  exact hleft.rightInverse_of_injective hinj w

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- Said first: a REDUCTION, the lift premise named first; the chart's own fields and the norm of
the assembled operator are premises. **A chart from a lift on the reduced rows** (CMP 102b (45),
(46), PDF p. 285): with `T = Φ′(0)`, the pieces of `apply_comp_lift_add_comp_eq_self`, `Φ`
holomorphic and bounded by `M` on the layered ball of radius `ρ > 0`, `Φ 0 = 0`, and
`‖E H₀ r + J b‖ ≤ η`, the pair `(Φ, E H₀ r + J b)` is a chart of the retained rows. -/
theorem IsLayeredChart.of_lift {K N : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {F R B : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup R]
    [NormedSpace ℂ R] [NormedAddCommGroup B] [NormedSpace ℂ B] {ρ M η : ℝ}
    (E : F →L[ℂ] ScaledSup (layerCurlScaling A L K N Ω))
    (r : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] R) (H₀ : R →L[ℂ] F)
    (hQ : ∀ u, r (fderiv ℂ Φ 0 (E (H₀ u))) = u)
    (b : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] B)
    (J : B →L[ℂ] ScaledSup (layerCurlScaling A L K N Ω))
    (hJ : ∀ v, b (fderiv ℂ Φ 0 (J v)) = v) (hrJ : ∀ v, r (fderiv ℂ Φ 0 (J v)) = 0)
    (hbE : ∀ f, b (fderiv ℂ Φ 0 (E f)) = 0) (hrb : ∀ w, r w = 0 → b w = 0 → w = 0)
    (hη : ‖E ∘L H₀ ∘L r + J ∘L b‖ ≤ η) (hρ : 0 < ρ) (han : AnalyticOnNhd ℂ Φ (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ, ‖Φ z‖ ≤ M)
    (h0 : Φ 0 = 0) :
    IsLayeredChart Φ (E ∘L H₀ ∘L r + J ∘L b) ρ M η :=
  ⟨hρ, han, hM, h0,
    apply_comp_lift_add_comp_eq_self (fderiv ℂ Φ 0) E r H₀ hQ b J hJ hrJ hbE hrb, hη⟩

end LatticeGauge
