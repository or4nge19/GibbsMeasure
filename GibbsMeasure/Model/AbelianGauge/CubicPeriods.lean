/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus
public import GibbsMeasure.Specification.RandomField.CompatibleTori

/-!
# The period lattices of the rectangular cubic tori

The rectangular cubic torus `∀ i, ZMod (N i)` (the coordinate torus `C(N₀, …, N_d)`, projection
`cubicProjHom N`) is the quotient of `ℤᵈ` by its period lattice, the rectangular frame lattice
`frameLattice coordFrame (fun i ↦ N i)` `= {γ | ∀ i, N i ∣ γ i}` of `Specification`
(`ker_cubicProjHom`); the projection is surjective, so it induces the identification
`(Fin d → ℤ) ⧸ Γ ≃+ ∀ i, ZMod (N i)` for every presentation `Γ` of that period lattice
(`cubicQuotientEquiv`, at `Γ = frameLattice coordFrame N` through `ker_cubicProjHom`), compatible
with the projections (`cubicQuotientEquiv_mk`). For the equal-side torus in three dimensions the
period lattice is `cubicTorus n` (`ker_cubicProjHom_const`). This is the bridge between the cubic
tori of the chamber law and the period lattices `Γ ≤ ℤ³` of the comparison arguments, as
`MirrorHeight.diagonalOf` is for the diagonal tori `diagTorus a b c`.
-/

@[expose] public section

open CubicalCochain

namespace CubicalCochain

variable {d : ℕ}

/-- **The period lattice of the rectangular cubic torus**: the kernel of the projection is the
rectangular frame lattice `{γ | ∀ i, N i ∣ γ i}`. -/
theorem ker_cubicProjHom (N : Fin d → ℕ) :
    (cubicProjHom N).ker = frameLattice coordFrame fun i ↦ (N i : ℤ) := by
  ext γ
  rw [AddMonoidHom.mem_ker, mem_frameLattice, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [dotInt_coordFrame, cubicProjHom_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem cubicProjHom_surjective (N : Fin d → ℕ) : Function.Surjective (cubicProjHom N) := by
  intro x
  choose v hv using fun i ↦ ZMod.intCast_surjective (x i)
  exact ⟨v, funext fun i ↦ by rw [cubicProjHom_apply, hv]⟩

/-- **The rectangular cubic torus is the quotient by its period lattice** `Γ`, the kernel of the
projection (`ker_cubicProjHom`: `Γ = frameLattice coordFrame N`; `ker_cubicProjHom_const`:
`Γ = cubicTorus n`). -/
noncomputable def cubicQuotientEquiv (N : Fin d → ℕ) {Γ : AddSubgroup (Fin d → ℤ)}
    (hΓ : (cubicProjHom N).ker = Γ) : ((Fin d → ℤ) ⧸ Γ) ≃+ ∀ i, ZMod (N i) :=
  (QuotientAddGroup.quotientAddEquivOfEq hΓ.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (cubicProjHom_surjective N))

@[simp]
theorem cubicQuotientEquiv_mk (N : Fin d → ℕ) {Γ : AddSubgroup (Fin d → ℤ)}
    (hΓ : (cubicProjHom N).ker = Γ) (v : Fin d → ℤ) :
    cubicQuotientEquiv N hΓ (v : (Fin d → ℤ) ⧸ Γ) = cubicProjHom N v :=
  rfl

/-- **The equal-side torus**: in three dimensions the period lattice of `(ℤ/n)³` is
`cubicTorus n`. -/
theorem ker_cubicProjHom_const (n : ℕ) :
    (cubicProjHom fun _ : Fin 3 ↦ n).ker = cubicTorus n := by
  rw [ker_cubicProjHom, cubicTorus]
  congr 1
  funext i
  fin_cases i <;> rfl


/-- **A torus of `ℤ³` with a cubic sublattice of periods is finite**: `cubicTorus L ≤ Γ`,
`L ≠ 0`. -/
theorem finite_quotient_of_cubicTorus_le {L : ℕ} [NeZero L] {Γ : AddSubgroup (Fin 3 → ℤ)}
    (h : cubicTorus (L : ℤ) ≤ Γ) : Finite ((Fin 3 → ℤ) ⧸ Γ) := by
  have : Finite ((Fin 3 → ℤ) ⧸ cubicTorus (L : ℤ)) :=
    Finite.of_equiv _ (cubicQuotientEquiv _ (ker_cubicProjHom_const L)).toEquiv.symm
  have : (cubicTorus (L : ℤ)).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have := AddSubgroup.finiteIndex_of_le h
  exact AddSubgroup.finite_quotient_of_finiteIndex

end CubicalCochain
