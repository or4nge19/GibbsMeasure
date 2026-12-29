/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Star.UnitaryConjRep
public import GibbsMeasure.Mathlib.RepresentationTheory.OrthogonalColour
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A subspace stable along `SO(3) ⊂ U(3)` that is not invariant under every unitary

The stability hypothesis along a homomorphism `ρ : G →* unitary A`,
`𝔤 ≤ 𝔤.comap (((Unitary.conjRep ℝ A).comp ρ) g)` for every `g`, is strictly weaker than invariance
under the conjugation by every unitary (`Submodule.IsUnitaryConjInvariant`):
`Matrix.exists_le_comap_conjRep_specialOrthogonalGroup` exhibits the real subspace `i · 𝔰𝔬(3)` of
the `3 × 3` complex matrices, self-adjoint and stable under every rotation, which the conjugation
by the unitary `diag(i, 1, 1)` does not preserve.
-/

@[expose] public section

namespace Matrix

/-- The conjugation by a real matrix `g`, with complex entries, of `i` times a real matrix `S` is
`i` times `g S gᵀ`. -/
theorem map_mul_smul_map_mul_star_map {n : Type*} [Fintype n]
    (g S : Matrix n n ℝ) :
    g.map (algebraMap ℝ ℂ) * (Complex.I • S.map (algebraMap ℝ ℂ)) *
        star (g.map (algebraMap ℝ ℂ)) =
      Complex.I • (g * S * gᵀ).map (algebraMap ℝ ℂ) := by
  have hs : star (g.map (algebraMap ℝ ℂ)) = gᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul]


/-- **`SO(3) ⊂ U(3)`: stability along `ρ` without invariance under every unitary.** Exercises:
(iii) NON-DEGENERACY. `𝔤 = i · 𝔰𝔬(3)` is a self-adjoint real subspace, stable under the
conjugation by every rotation (`ρ g` is `g` with complex entries), and the unitary
`diag(i, 1, 1)` moves its element `i (E₀₁ - E₁₀)` outside it. -/
theorem exists_le_comap_conjRep_specialOrthogonalGroup :
    ∃ (𝔤 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ))
      (ρ : specialOrthogonalGroup (Fin 3) ℝ →* unitary (Matrix (Fin 3) (Fin 3) ℂ)),
      (∀ g, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) =
        (g : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) ∧
      (∀ Y, Y ∈ 𝔤 ↔ ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = -S ∧
        Y = Complex.I • S.map (algebraMap ℝ ℂ)) ∧
      𝔤 ≤ selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) ∧
      (∀ g, 𝔤 ≤ 𝔤.comap (((Unitary.conjRep ℝ (Matrix (Fin 3) (Fin 3) ℂ)).comp ρ) g)) ∧
      ∃ u : unitary (Matrix (Fin 3) (Fin 3) ℂ), ∃ x ∈ 𝔤,
        Unitary.conjRep ℝ (Matrix (Fin 3) (Fin 3) ℂ) u x ∉ 𝔤 := by
  have hg (g : specialOrthogonalGroup (Fin 3) ℝ) : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * g = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 g.2).1
  refine ⟨{ carrier := {Y | ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = -S ∧
              Y = Complex.I • S.map (algebraMap ℝ ℂ)}
            add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ },
    { toFun := fun g ↦ ⟨(g : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ),
        map_mem_unitary_of_transpose_mul_self (hg g)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h ↦ Subtype.ext (by
        change ((g * h : Matrix (Fin 3) (Fin 3) ℝ)).map (algebraMap ℝ ℂ) =
          (g : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) *
            (h : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)
        exact Matrix.map_mul) },
    fun _ ↦ rfl, fun _ ↦ Iff.rfl, ?_, ?_, ?_⟩
  · rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact ⟨S + T, by rw [transpose_add, hS, hT, neg_add], by ext i j; simp [mul_add]⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro c _ ⟨S, hS, rfl⟩
    refine ⟨c • S, by rw [transpose_smul, hS, smul_neg], ?_⟩
    ext i j
    simp
    ring
  · rintro _ ⟨S, hS, rfl⟩
    have hS' (i j : Fin 3) : S j i = -S i j := by
      simpa using congrFun (congrFun hS i) j
    change star (Complex.I • S.map (algebraMap ℝ ℂ)) = Complex.I • S.map (algebraMap ℝ ℂ)
    ext i j
    simp [hS' i j]
  · intro g
    rintro _ ⟨S, hS, rfl⟩
    change ∃ S' : Matrix (Fin 3) (Fin 3) ℝ, S'ᵀ = -S' ∧ _ = Complex.I • S'.map (algebraMap ℝ ℂ)
    refine ⟨(g : Matrix (Fin 3) (Fin 3) ℝ) * S * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ, ?_,
      map_mul_smul_map_mul_star_map (g : Matrix (Fin 3) (Fin 3) ℝ) S⟩
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  · have hd : (diagonal ![Complex.I, 1, 1] : Matrix (Fin 3) (Fin 3) ℂ) ∈
        unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
        diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp
    have hS₀ : (!![0, 1, 0; -1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
        -!![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨⟨_, hd⟩, Complex.I • (!![0, 1, 0; -1, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ), ⟨_, hS₀, rfl⟩, ?_⟩
    rintro ⟨S, -, hS⟩
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 1).re) hS
    simp [star_eq_conjTranspose, diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at h01
end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.map_mul_smul_map_mul_star_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_mul_smul_map_mul_star_map
/-- info:
'Matrix.exists_le_comap_conjRep_specialOrthogonalGroup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_le_comap_conjRep_specialOrthogonalGroup
