/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHMinimizer

/-!
# The flat `H` of the retained rows has Hermitian, traceless values on Hermitian, traceless data

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, §C (extract C l.7–11): the operator `H` gives the minimum of
`½ ⟨A, Δ A⟩` under `L^j η Q_j A = B` on `Λ_j` and `R D* A = 0`, on Lie-algebra valued fields. The
carrier's `towerFlatVariationalH`, the minimiser of `exists_isLeast_towerFlatVariationalH`, is
`w ↦ (l ↦ ∑_{rows} m_c^d H(l, c) w(c))` with a REAL kernel
(`Multiscale.map_starRingEnd_flatVariationalH`, `towerFlatVariationalH_star`). So it maps
self-adjoint data to self-adjoint fields, data in a complex subspace to fields in that subspace,
and, for the colour matrices, Hermitian traceless data (the print's Lie algebra, as Hermitian
matrices) to Hermitian traceless fields.

* `star_towerFlatVariationalH_apply_of_star_eq` — self-adjoint values.
* `towerFlatVariationalH_apply_mem` — values in a complex subspace.
* `isHermitian_and_trace_towerFlatVariationalH_apply` — the colour matrices.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The flat `H` maps self-adjoint data to self-adjoint fields** (at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; CMP 102b §C, extract C
l.7–11): on a domain sequence, if every datum `w(j, b)` of the retained rows is self-adjoint,
every value `(H w)(l)` is self-adjoint (`towerFlatVariationalH_star`: the kernel is real). -/
theorem star_towerFlatVariationalH_apply_of_star_eq [FiniteDimensional ℂ A] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (hw : ∀ j b, star (w j b) = w j b)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    star (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l) =
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l := by
  have hs : star w = w := funext fun j ↦ funext fun b ↦ hw j b
  have h := congrFun (towerFlatVariationalH_star hΩ o w) l
  rw [hs, Pi.star_apply] at h
  exact h.symm

/-- **The flat `H` maps data in a complex subspace to fields in it** (at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed; CMP 102b §C, extract C
l.7–11): on a domain sequence, if every datum `w(j, b)` lies in a `ℂ`-submodule `S` of `A`, so
does every value `(H w)(l)`, a finite `ℂ`-linear combination of the data
(`towerFlatVariationalH_apply`). -/
theorem towerFlatVariationalH_apply_mem [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) (S : Submodule ℂ A) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (hw : ∀ j b, w j b ∈ S) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l ∈ S := by
  rw [towerFlatVariationalH_apply hΩ o w l]
  exact S.sum_mem fun j _ ↦ S.sum_mem fun b _ ↦ S.smul_mem _ (hw j b)

open scoped Matrix.Norms.L2Operator in
/-- **Hermitian traceless data give Hermitian traceless fields** (at the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed; CMP 102b §C, extract C l.7–11, whose
fields are Lie-algebra valued): for the colour matrices `Mat_κ(ℂ)` (the `L²` operator norm) on a
domain sequence, if every datum `w(j, b)` of the retained rows is Hermitian with trace `0`, every
value of the minimiser `H w` of `exists_isLeast_towerFlatVariationalH` is Hermitian with trace
`0`. -/
theorem isHermitian_and_trace_towerFlatVariationalH_apply {κ : Type*} [Fintype κ]
    [DecidableEq κ] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix κ κ ℂ)
    (hw : ∀ j b, (w j b).IsHermitian ∧ (w j b).trace = 0)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (ScaledSup.toFun (towerFlatVariationalH (Matrix κ κ ℂ) L K N Ω o w) l).IsHermitian ∧
      (ScaledSup.toFun (towerFlatVariationalH (Matrix κ κ ℂ) L K N Ω o w) l).trace = 0 := by
  refine ⟨?_, ?_⟩
  · have h := star_towerFlatVariationalH_apply_of_star_eq hΩ o w
      (fun j b ↦ (Matrix.star_eq_conjTranspose (w j b)).trans (hw j b).1) l
    exact (Matrix.star_eq_conjTranspose _).symm.trans h
  · rw [towerFlatVariationalH_apply hΩ o w l, Matrix.trace_sum]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.trace_sum]
    refine sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.trace_smul, (hw j b).2, smul_zero]

end LatticeGauge
