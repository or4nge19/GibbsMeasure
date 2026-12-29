/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.SlabDirac
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutBlockCyclic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# The chamber Berezin integral with insertions on the half-slab cycle

On the photon lattice `T × Y` with times `e i` decreasing by `τ`, the Berezin integral of the
chamber Gaussian `e^{G(𝒟)}` times **any** Grassmann element `x` of the chamber fields equals the
Berezin integral, on the generators of the `2 (k + 2)` half-slabs, of the block-cyclic Gaussian of
`submatrix_slabTwist_mul_chamberDirac` times the transported element: `x` substituted by the
twist `γ₀ = diag(ev)` of the upper half-slabs (`pairMap`, determinant `±1` twice) and relabelled
along the half-slab enumeration (`relabel`, `slabEquiv` after `pairEquiv`)
(`berezin_exp_gaussianForm_chamberDirac_mul_eq`). This is the first step of the Grassmann part
of [LP1, eq:diag-mixed-trace]: the kernel insertions at the link planes become cut elements of
the half-slab cycle (`berezin_cutMatrix_pairBlocks_conjTranspose_mul`). For `x = 1` it is the
determinant identity behind `det_chamberDirac_eq_trace`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 (proof of eq:slab-slice-determinant), §7.3 (proof of
  prop:diag-coordinate-insertions).
-/

@[expose] public section

open Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] (τ : T) (e' : Fin n → Y) {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle) {k : ℕ} (e : Fin (k + 2) ≃ T)
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

/-- **The chamber Berezin integral on the half-slab cycle** ([LP1, §5.1]): for `γ₀ = diag(ev)`,
`ev = ±1`, a Hermitian Clifford family `γ` and times `e i` decreasing by `τ`, for every Grassmann
element `x` of the chamber fields,
`∫ e^{G(𝒟)} x = ∫ e^{G(M)} Ψ(x)`, `M` the block-cyclic matrix of the half-slabs of
`submatrix_slabTwist_mul_chamberDirac` and `Ψ` the twist of the upper half-slabs followed by the
relabelling along the half-slab enumeration. -/
theorem berezin_exp_gaussianForm_chamberDirac_mul_eq
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (x : ExteriorAlgebra ℂ ((((T × Y) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M u)) * x) =
      berezin (Pi.basisFun ℂ ((Fin (2 * k + 2 + 2) ×ₗ SlabIndex s n Y) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm
            (blockMatrix (pairBlocks
              (fun i ↦ (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)
              (fun i ↦ lowerBlock τ e' γ w ρ M u (e i))) +
            ∑ j, crossMatrix j (pairBlocks
              (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
              (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) j))) *
          map (relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm).toLinearMap
            (map (pairMap (slabTwist ev) (slabTwist ev)) x)) := by
  set S := slabTwist (T := T) (Y := Y) (n := n) ev
  set D := chamberDirac (timeHom τ e') γ w ρ M u
  set E := (pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)
  have hS2 : S * S = 1 := by
    change slabTwist ev * slabTwist ev = 1
    rw [slabTwist, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext y
    split_ifs
    · exact one_mul 1
    · rcases hev y.2 with h | h <;> simp [h]
  have hdet : S.det * S.det = 1 := by rw [← det_mul, hS2, det_one]
  have hSt : Sᵀ = S := diagonal_transpose _
  have hN (A : Matrix (((T × Y) × SignedPerm (Fin (n + 1))) × s)
      (((T × Y) × SignedPerm (Fin (n + 1))) × s) ℂ) : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hM : (S * D * S).submatrix E E =
      blockMatrix (pairBlocks
          (fun i ↦ (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)
          (fun i ↦ lowerBlock τ e' γ w ρ M u (e i))) +
        ∑ j, crossMatrix j (pairBlocks
          (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
          (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) j) := by
    have h := submatrix_slabTwist_mul_chamberDirac τ e' γ w ρ M u e he hγ hγγ hγ0 hev
    rw [pairedMatrix] at h
    have h' := congrArg (fun A ↦ A.submatrix (pairEquiv k (SlabIndex s n Y))
      (pairEquiv k (SlabIndex s n Y))) h
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h'
    exact h'
  calc berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm D) * x)
      = berezin (Pi.basisFun ℂ _)
          (ExteriorAlgebra.map (pairMap S S) (IsNilpotent.exp (gaussianForm D) * x)) := by
        rw [berezin_map_pairMap]
        convert (one_mul _).symm using 2
        convert hdet
    _ = berezin (Pi.basisFun ℂ _)
          (IsNilpotent.exp (gaussianForm (S * D * S)) * ExteriorAlgebra.map (pairMap S S) x) := by
        rw [map_mul, IsNilpotent.map_exp (hN D), map_pairMap_gaussianForm, hSt]
    _ = _ := by
        rw [← berezin_map_relabel E.symm, map_mul,
          IsNilpotent.map_exp (hN (S * D * S)), map_relabel_gaussianForm, reindex_apply,
          Equiv.symm_symm, hM]

end AffineSignedPerm
