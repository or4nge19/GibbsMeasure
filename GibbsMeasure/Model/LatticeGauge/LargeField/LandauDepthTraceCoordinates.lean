/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage

/-!
# Trace coordinates for the Landau step

The trace pairing reads the coordinates in an orthogonal traceless basis.
The common squared length divides out, including for the Pauli basis.
The same coordinate maps on all matrices respect the involution and read
the conjugation action of every ambient unitary on the basis.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

local notation "A" => Matrix n n ℂ
local notation "E" => EuclideanSpace ℂ κ

/-- Trace coordinates satisfy the reality, duality and intertwining conditions
for the traceless adjoint representation with its global operator bound. -/
theorem tracelessAdjointColour_trace_coordinates (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    {c : ℂ} (hβ : ∀ i j, ((b i : A) * b j).trace = if i = j then c else 0) (hc : c ≠ 0) :
    let p := fun i ↦ c⁻¹ •
      ((traceLinearMap n ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := tracelessAdjointColour b hβ hc
    let C := 4 * ∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(b i : A)‖ * ‖(b j : A)‖
    0 ≤ C ∧ (∀ i y, p i (star y) = star (p i y)) ∧
      (∀ i j, p i (b j : A) = if i = j then 1 else 0) ∧
      (∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ C * ‖(u : A) - 1‖) ∧
      ∀ u i j, (σ u : E →L[ℂ] E) (EuclideanSpace.single j 1) i =
        p i (unitaryConj u (b j : A)) := by
  intro p σ C
  have he (i y) : p i y = c⁻¹ * ((b i : A) * y).trace := rfl
  refine ⟨by unfold C; positivity, ?_, ?_,
    norm_tracelessAdjointColour_sub_one_le_mul_norm hβ hc, ?_⟩
  · intro i y
    have hs : star (b i : A) = (b i : A) := (b i).2.1
    have hc' : star c = c := by
      have ht : ((b i : A) * b i).trace = c := by simpa using hβ i i
      rw [← ht, ← trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hs]
    rw [he, he, star_mul, ← trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
      star_mul, hs, trace_mul_comm, star_inv₀, hc', mul_comm]
  · intro i j
    rw [he, hβ]
    split <;> simp [hc]
  · intro u i j
    unfold σ
    rw [tracelessAdjointColour_apply_single, LinearMap.toMatrix_apply, he]
    have h := trace_basis_mul_eq_mul_repr b hβ (tracelessUnitaryConj u (b j)) i
    rw [unitaryConj_apply, ← coe_tracelessUnitaryConj_apply, h, inv_mul_cancel_left₀ hc]

end LatticeGauge
