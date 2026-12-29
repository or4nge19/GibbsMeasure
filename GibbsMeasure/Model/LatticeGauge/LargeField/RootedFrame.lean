/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LevelDomain
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth gauge fixing with prescribed roots

Choose the root separately at each site. Using the adjoint on reverse edges
extends the rooted representative smoothly to ambient link variables.
-/

@[expose] public section

namespace LatticeGauge

variable {ι G A : Type*} [Group G] [CStarAlgebra A]

/-- Path transport in a unitary representation is the restriction of a smooth map
of the ambient link variables, including for paths with repeated reverse steps. -/
theorem exists_contDiff_pathHolonomy {X : Type*} [AddGroup X] [Fintype X] [Fintype ι]
    (e : ι → X) (ρ : G →* unitary A) (x : X) (w : List (ι × Bool)) :
    ∃ P : (LatticeLink X ι → A) → A, ContDiff ℝ ⊤ P ∧ ∀ U : LatticeLink X ι → G,
      P (fun l ↦ (ρ (U l) : A)) = (ρ (pathHolonomy e U x w) : A) := by
  induction w generalizing x with
  | nil => exact ⟨fun _ ↦ 1, contDiff_const, by simp⟩
  | cons s w ih =>
    obtain ⟨P, hP, he⟩ := ih (stepTarget e x s)
    obtain ⟨μ, _ | _⟩ := s
    · refine ⟨fun V ↦ star (V ⟨x - e μ, μ⟩) * P V, ?_, ?_⟩
      · exact ((starL' ℝ : A ≃L[ℝ] A).contDiff.comp (contDiff_apply ℝ (fun _ ↦ A) _)).mul hP
      · intro U
        simp [he, stepTransport, ← Unitary.star_eq_inv]
    · refine ⟨fun V ↦ V ⟨x, μ⟩ * P V, (contDiff_apply ℝ (fun _ ↦ A) _).mul hP, ?_⟩
      intro U
      simp [he, stepTransport]

variable [Fintype ι] [LinearOrder ι] {N : ℕ} [NeZero N]
local notation "X" => ι → ZMod N
local notation "E" => LatticeLink (ι → ZMod N) ι
local notation "T" => gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))

omit [NeZero N] in
/-- The axial representative for an arbitrary set of roots is constant on rooted orbits. -/
theorem gaugeTransform_baseFrame_of_eq_one (r : (X) → X) (u : (X) → G)
    (hu : ∀ x, u (r x) = 1) (U : E → G) :
    T (fun x ↦ baseFrame (T u U) (r x) x) (T u U) =
      T (fun x ↦ baseFrame U (r x) x) U := by
  rw [← gaugeTransform_mul]
  congr 1
  funext x
  simp [baseFrame_gaugeTransform, hu]

/-- A smooth extension of the axial representative. Each site can have its own root. -/
theorem exists_contDiff_gaugeTransform_baseFrame (ρ : G →* unitary A) (r : (X) → X) :
    ∃ P : (E → A) → E → A, ContDiff ℝ ⊤ P ∧ ∀ U : E → G,
      P (fun l ↦ (ρ (U l) : A)) =
        fun l ↦ (ρ (T (fun x ↦ baseFrame U (r x) x) U l) : A) := by
  have H (x : X) : ∃ P : (E → A) → A, ContDiff ℝ ⊤ P ∧ ∀ U : E → G,
      P (fun l ↦ (ρ (U l) : A)) = (ρ (baseFrame U (r x) x) : A) :=
    exists_contDiff_pathHolonomy (Pi.single · 1) ρ (r x)
      (axialWord (Finset.univ : Finset ι).toList (Abelian.torusOffset (r x) x))
  choose P hP he using H
  refine ⟨fun V l ↦ P l.site V * V l * star (P (l.target (Pi.single · 1)) V),
    contDiff_pi.mpr fun l ↦ ((hP _).mul (contDiff_apply ℝ (fun _ ↦ A) l)).mul
      ((starL' ℝ : A ≃L[ℝ] A).contDiff.comp (hP _)), fun U ↦ ?_⟩
  funext l
  simp [he, ← Unitary.star_eq_inv]

end LatticeGauge
