/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PairGaugeAverage
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# Nonconstant parallel gauges at a curved background

A background with one Pauli-Z link has nonidentity plaquette holonomy. Conjugating it
at the origin by Pauli X makes its parallel Pauli-Z gauge nonconstant.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Exercises: (iii) the parallel pair-average cancellation on a nonflat background
with a nonconstant gauge. The background and gauge are actual complex matrix units;
parallelism holds along every path, and the pair formula fixes the gauge at every site. -/
theorem exists_nonconstant_parallel_gauge_nonflat :
    ∃ (V₀ : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
      (h : (Fin 2 → ZMod 3) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
      (∃ x y, h x ≠ h y) ∧
      (∃ p : LatticePlaquette (Fin 2 → ZMod 3) (Fin 2),
        plaquetteHolonomy (Pi.single · 1) V₀ p ≠ 1) ∧
      (∀ y Γ, pathHolonomy (Pi.single · 1) V₀ y Γ * h (pathEnd (Pi.single · 1) y Γ) =
        h y * pathHolonomy (Pi.single · 1) V₀ y Γ) ∧
      ∀ (F : (Fin 2 → ℤ) → Finset (List (Fin 2 × Bool))) L y,
        expUnit (-relativeLogAverageUnits (Pi.single · 1) F L V₀
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀) y) *
          h y * expUnit (relativeLogAverageUnits (Pi.single · 1) F L V₀ V₀ y) = h y := by
  let a : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨Matrix.pauli 0, Matrix.pauli 0, Matrix.pauli_mul_self 0, Matrix.pauli_mul_self 0⟩
  let c : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨Matrix.pauli 2, Matrix.pauli 2, Matrix.pauli_mul_self 2, Matrix.pauli_mul_self 2⟩
  have hnc : a * c ≠ c * a := by
    intro he
    have := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ ↦ (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1) he
    norm_num [a, c, Matrix.pauli, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hc : c ≠ 1 := by intro he; exact hnc (by rw [he, mul_one, one_mul])
  let B : LatticeLink (Fin 2 → ZMod 3) (Fin 2) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    fun l ↦ if l = ⟨0, 0⟩ then c else 1
  let g : (Fin 2 → ZMod 3) → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    fun x ↦ if x = 0 then a else 1
  let V₀ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g B
  let h := fun x ↦ g x * c * (g x)⁻¹
  have hcomm (y : Fin 2 → ZMod 3) (Γ : List (Fin 2 × Bool)) :
      Commute (pathHolonomy (Pi.single · 1) B y Γ) c := by
    have hlink (l : LatticeLink (Fin 2 → ZMod 3) (Fin 2)) : Commute (B l) c := by
      dsimp only [B]
      split_ifs
      · exact Commute.refl _
      · exact Commute.one_left _
    induction Γ generalizing y with
    | nil => exact Commute.one_left _
    | cons s Γ ih =>
      change Commute (stepTransport (Pi.single · 1) B y s * _) c
      apply Commute.mul_left _ (ih _)
      obtain ⟨μ, _ | _⟩ := s
      · exact (hlink _).inv_left
      · exact hlink _
  have hp (y : Fin 2 → ZMod 3) (Γ : List (Fin 2 × Bool)) :
      pathHolonomy (Pi.single · 1) V₀ y Γ * h (pathEnd (Pi.single · 1) y Γ) =
        h y * pathHolonomy (Pi.single · 1) V₀ y Γ := by
    dsimp only [V₀, h]
    rw [pathHolonomy_gaugeTransform]
    calc _ = g y * (pathHolonomy (Pi.single · 1) B y Γ * c) *
          (g (pathEnd (Pi.single · 1) y Γ))⁻¹ := by group
      _ = g y * (c * pathHolonomy (Pi.single · 1) B y Γ) *
          (g (pathEnd (Pi.single · 1) y Γ))⁻¹ := by rw [(hcomm y Γ).eq]
      _ = _ := by group
  have hfix : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ =
      V₀ := by
    funext l
    have he := hp l.site [(l.dir, true)]
    simp only [pathHolonomy_cons, pathHolonomy_nil, mul_one, stepTransport, ↓reduceIte,
      pathEnd_cons, pathEnd_nil, stepTarget] at he
    change h l.site * V₀ l * (h (l.site + Pi.single l.dir 1))⁻¹ = V₀ l
    rw [← he, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨V₀, h, ?_, ?_, hp, ?_⟩
  · refine ⟨0, Pi.single 1 1, ?_⟩
    have he : (Pi.single 1 1 : Fin 2 → ZMod 3) ≠ 0 := by decide
    simp only [h, g, he, ↓reduceIte, inv_one, one_mul, mul_one]
    intro ht
    apply hnc
    have := congrArg (· * a) ht
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using this
  · refine ⟨⟨0, 0, 1, by decide⟩, ?_⟩
    have he : (Pi.single 1 1 : Fin 2 → ZMod 3) ≠ 0 := by decide
    have hB : plaquetteHolonomy (Pi.single · 1) B ⟨0, 0, 1, by decide⟩ = c := by
      simp [plaquetteHolonomy, squareHolonomy, B, he]
    dsimp only [V₀]
    rw [plaquetteHolonomy_gaugeTransform, hB]
    simp only [g, ↓reduceIte]
    intro ht
    apply hc
    calc c = a⁻¹ * (a * c * a⁻¹) * a := by group
      _ = 1 := by rw [ht]; group
  · intro F L y
    rw [hfix, relativeLogAverageUnits_self, neg_zero, expUnit_zero, one_mul, mul_one]

end LatticeGauge

/-- info:
'LatticeGauge.exists_nonconstant_parallel_gauge_nonflat' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_nonconstant_parallel_gauge_nonflat
