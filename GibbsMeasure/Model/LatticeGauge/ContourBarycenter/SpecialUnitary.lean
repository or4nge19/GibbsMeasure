/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Matrix.Quaternion
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.MapStar

/-!
# Faithful tolerances of the contour barycenter and the `SU(n)` fallback

T. Bałaban, CMP 109 (1987) (0.9)–(0.11): the averaged contour variable of a block offset is the
mean of the transports along the contours of the offset. The carrier totalises it
(`contourBarycenter r ε`) by the unitary barycenter within the chart radius `r` of families of
diameter `< ε`, and by the axial transport elsewhere (`contourBarycenter_of_not_mem`).

* `IsFaithfulTolerance ι n L r ε`: at every offset of a block of side `L`, every family of
  unitaries of diameter `< ε` has `unitaryExpBarycenter r ε` as an exponential barycenter within
  `r`, and as the only one. Witness: all small `r`, then all small `ε`
  (`eventually_isFaithfulTolerance`).
* `IsSpecialUnitaryTolerance ι n L r ε`: the averaged contour variable of every special unitary
  field is special unitary, so the `SU(n)` contour variable never takes the fallback `1`
  (`IsSpecialUnitaryTolerance.toUnitary_specialUnitaryContourBarycenter`). Witnesses: every
  faithful pair of small chart radius (`eventually_isFaithfulTolerance_isSpecialUnitaryTolerance`,
  the determinant argument); for `SU(2)` EVERY faithful pair
  (`IsFaithfulTolerance.isSpecialUnitaryTolerance_two`, the quaternionic structure
  `M ↦ J M̄ J⋆ = (adj M)⋆`: `Matrix.fin_two_mul_map_star_mul_eq_star_adjugate`,
  `Matrix.star_adjugate_of_mem_unitaryGroup`, `Matrix.l2_opNorm_map_star`,
  `NormedSpace.IsExpBarycenter.map`).

Moved from lgt `ToGibbsMeasure/Model/LatticeGauge/LargeField/ExtendedBlockAverage.lean`
(SPEC-YM r34) at the same names and statements.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section OffTolerance

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [AddCommGroup X]

/-- **Off its tolerance the averaged contour variable is the axial transport**: where the
transports along the contours of `contourFamily m` from `y` are not pairwise within `ε`, the
carrier's totalisation `contourBarycenter` of CMP 109 (0.11) reads its default, the transport along
the axial contour in the order of `Finset.univ.toList`. -/
theorem contourBarycenter_of_not_mem {r ε : ℝ} {e : ι → X} {U : LatticeLink X ι → unitary A}
    {y : X} {m : ι → ℤ} (hU : U ∉ smallContourSet ε e y m) :
    contourBarycenter r ε e U y m =
      pathHolonomy e U y (axialWord (Finset.univ : Finset ι).toList m) :=
  NormedSpace.unitaryExpBarycenter_of_not _ fun h ↦ hU fun Γ hΓ Γ' hΓ' ↦ h ⟨Γ, hΓ⟩ ⟨Γ', hΓ'⟩

end OffTolerance

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (ι n) in
/-- **Faithful formalization tolerances** of CMP 109's inner mean (0.10) on blocks of side `L`:
for every offset `m` of a block and every family of unitaries indexed by the contour family of
`m` whose members are pairwise within `ε`, the carrier's barycenter `unitaryExpBarycenter r ε` is
an exponential barycenter within `r` of the family, and the only one. So at a faithful pair the
inner mean is the barycenter of the family, not a choice among several (for a large `r` the
family `(1, 1)` in `U(1)` has the barycenters `1` and `-1` within `r`) and not the default.
Witness: all small `r`, then all small `ε` (`eventually_isFaithfulTolerance`). -/
def IsFaithfulTolerance (L : ℕ) (r ε : ℝ) : Prop :=
  ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
    ∀ (U : contourFamily m → unitary (Matrix n n ℂ)) (d : unitary (Matrix n n ℂ)),
      (∀ j k, ‖(U j : Matrix n n ℂ) - U k‖ < ε) →
        NormedSpace.IsExpBarycenter r (fun j ↦ (U j : Matrix n n ℂ))
            (NormedSpace.unitaryExpBarycenter r ε U d) ∧
          ∀ V, NormedSpace.IsExpBarycenter r (fun j ↦ (U j : Matrix n n ℂ)) V →
            V = NormedSpace.unitaryExpBarycenter r ε U d

/-- **Small tolerances are faithful**: for all small `r`, then all small `ε`
(`NormedSpace.eventually_unitaryExpBarycenter` on each of the finitely many contour families). -/
theorem eventually_isFaithfulTolerance (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsFaithfulTolerance ι n L r ε := by
  unfold IsFaithfulTolerance
  refine eventually_eventually_all_finset (blockOffsets (ι := ι) L) fun m _ ↦ ?_
  filter_upwards [NormedSpace.eventually_unitaryExpBarycenter (A := Matrix n n ℂ)
    (ι := contourFamily m)] with r hr
  filter_upwards [hr] with ε hε U d hU
  exact ⟨(hε U d hU).1, (hε U d hU).2.1⟩

variable (ι n) in
/-- **Tolerances without the `SU(n)` fallback** on blocks of side `L`: on every torus and at every
offset of a block, the averaged contour variable `contourBarycenter r ε` of every special unitary
field is special unitary, so `specialUnitaryContourBarycenter r ε` is that variable and never the
fallback `1` (`IsSpecialUnitaryTolerance.toUnitary_specialUnitaryContourBarycenter`). Witness:
every faithful pair of small chart radius, at every tolerance of the pair
(`eventually_isFaithfulTolerance_isSpecialUnitaryTolerance`); for `n = 2` every faithful pair
(`IsFaithfulTolerance.isSpecialUnitaryTolerance_two`). -/
def IsSpecialUnitaryTolerance (L : ℕ) (r ε : ℝ) : Prop :=
  ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ (N : ℕ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)), contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q ∈
      Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n))

/-- **At tolerances without the fallback the `SU(n)` contour variable is the `U(n)` mean**: at
every offset of a block, on every torus, for every special unitary field. -/
theorem IsSpecialUnitaryTolerance.toUnitary_specialUnitaryContourBarycenter {L : ℕ} {r ε : ℝ}
    (h : IsSpecialUnitaryTolerance ι n L r ε) {q : ι → ℤ}
    (hq : q ∈ (blockOffsets L : Finset (ι → ℤ))) {N : ℕ}
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) :
    Matrix.specialUnitaryGroup.toUnitary (specialUnitaryContourBarycenter r ε U y q) =
      contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q :=
  toUnitary_specialUnitaryContourBarycenter_of_mem (h q hq N U y)

/-- **At a faithful pair of small chart radius there is no `SU(n)` fallback**, at EVERY contour
tolerance of the pair (CMP 109 (0.9) for `SU(n)`, the determinant argument
`Matrix.eventually_isExpBarycenter_mem_specialUnitaryGroup`): for every sufficiently small chart
radius `r` and every `ε` at which `(r, ε)` is faithful, `IsSpecialUnitaryTolerance` holds. Where
the contours carry transports within `ε` the averaged contour variable is an exponential barycenter
within `r` of special unitary transports (faithfulness), special unitary for small `r`; elsewhere
it is the axial transport (`contourBarycenter_of_not_mem`). The radius bound is that of the
determinant argument; for `SU(2)` no bound is needed
(`IsFaithfulTolerance.isSpecialUnitaryTolerance_two`); for `n ≥ 3` at a faithful pair of larger
radius the exclusion is not proved. -/
theorem eventually_isFaithfulTolerance_isSpecialUnitaryTolerance (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, IsFaithfulTolerance ι n L r ε →
      IsSpecialUnitaryTolerance ι n L r ε := by
  have h := (Filter.eventually_all_finset (blockOffsets (ι := ι) L)).2 fun q _ ↦
    Matrix.eventually_isExpBarycenter_mem_specialUnitaryGroup (n := n) (ι := contourFamily q)
  filter_upwards [h] with r hr ε hf q hq N U y
  have hhol (w : List (ι × Bool)) : ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  have hmem : ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    by_cases hd : toUnitaryField U ∈ smallContourSet ε (Pi.single · 1) y q
    · unfold contourBarycenter
      exact hr q hq _ _ (fun Γ ↦ hhol Γ) (hf q hq
        (fun Γ : contourFamily q ↦ pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
        (pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          (axialWord (Finset.univ : Finset ι).toList q)) fun j k ↦ hd j j.2 k k.2).1
    · rw [contourBarycenter_of_not_mem hd]
      exact hhol _
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- **For `SU(2)` there is no fallback at ANY faithful pair**, of any chart radius, at every
contour tolerance of the pair (SPEC-YM r34). Where the contours carry transports within `ε`, the
averaged contour variable `V` is the only exponential barycenter within `r` of `SU(2)` transports
(faithfulness); the quaternionic structure `M ↦ J M̄ J⋆` fixes the transports and carries `V` to
a barycenter within `r` (`NormedSpace.IsExpBarycenter.map`, `Matrix.l2_opNorm_map_star`), so it
fixes `V`; on a unitary it is `conj (det V) • V`
(`Matrix.fin_two_mul_map_star_mul_eq_star_adjugate`, `Matrix.star_adjugate_of_mem_unitaryGroup`),
so `det V = 1`. Elsewhere the variable is the axial
transport (`contourBarycenter_of_not_mem`). No radius bound: this replaces the determinant
argument of `eventually_isFaithfulTolerance_isSpecialUnitaryTolerance` at rank `2`. -/
theorem IsFaithfulTolerance.isSpecialUnitaryTolerance_two {L : ℕ} {r ε : ℝ}
    (hf : IsFaithfulTolerance ι (Fin 2) L r ε) : IsSpecialUnitaryTolerance ι (Fin 2) L r ε := by
  set J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0] with hJdef
  have hJs : star J = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.star_apply]
  have hJ : J ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff, hJs]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hJJ : star J * J = 1 := (Unitary.mem_iff.1 hJ).1
  let φ : Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun M ↦ J * M.map (starRingEnd ℂ) * star J
      map_one' := by
        rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
        exact (Unitary.mem_iff.1 hJ).2
      map_mul' := fun M M' ↦ by
        change J * (M * M').map (starRingEnd ℂ) * star J =
          J * M.map (starRingEnd ℂ) * star J * (J * M'.map (starRingEnd ℂ) * star J)
        rw [Matrix.map_mul]
        calc J * (M.map (starRingEnd ℂ) * M'.map (starRingEnd ℂ)) * star J
            = J * M.map (starRingEnd ℂ) * (star J * J) * M'.map (starRingEnd ℂ) * star J := by
              rw [hJJ, mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun M M' ↦ by
        rw [Matrix.map_add _ (map_add _), mul_add, add_mul] }
  have hφ (M : Matrix (Fin 2) (Fin 2) ℂ) : φ M = star M.adjugate := by
    change J * M.map (starRingEnd ℂ) * star J = _
    rw [hJs]
    exact Matrix.fin_two_mul_map_star_mul_eq_star_adjugate M
  have hφn (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖φ M‖ ≤ ‖M‖ := by
    change ‖J * M.map (starRingEnd ℂ) * star J‖ ≤ ‖M‖
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hJ),
      CStarRing.norm_mem_unitary_mul _ hJ]
    exact (Matrix.l2_opNorm_map_star M).le
  have hfix (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      φ W = W := by
    rw [hφ, Matrix.star_adjugate_of_mem_unitaryGroup (Matrix.mem_specialUnitaryGroup_iff.1 hW).1,
      (Matrix.mem_specialUnitaryGroup_iff.1 hW).2, star_one, one_smul]
  intro q hq N U y
  have hhol (w : List (ι × Bool)) : ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y w :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  have hmem : ((contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    by_cases hd : toUnitaryField U ∈ smallContourSet ε (Pi.single · 1) y q
    · unfold contourBarycenter
      obtain ⟨hb, hu⟩ := hf q hq
        (fun Γ : contourFamily q ↦ pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
        (pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          (axialWord (Finset.univ : Finset ι).toList q)) fun j k ↦ hd j j.2 k k.2
      set V := NormedSpace.unitaryExpBarycenter r ε
        (fun Γ : contourFamily q ↦ pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
        (pathHolonomy (Pi.single · 1) (toUnitaryField U) y
          (axialWord (Finset.univ : Finset ι).toList q)) with hV
      let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
      have h2 := hb.map φ hφn
      simp only [hfix _ (hhol _)] at h2
      have h3 : φ (V : Matrix (Fin 2) (Fin 2) ℂ) = V := hu _ h2
      rw [hφ, Matrix.star_adjugate_of_mem_unitaryGroup V.2] at h3
      have h4 := congrArg (· * star (V : Matrix (Fin 2) (Fin 2) ℂ)) h3
      simp only [smul_mul_assoc, (Unitary.mem_iff.1 V.2).2] at h4
      have h5 : star (V : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
        simpa using congrFun (congrFun h4 0) 0
      have h6 := congrArg star h5
      rw [star_star, star_one] at h6
      exact Matrix.mem_specialUnitaryGroup_iff.2 ⟨V.2, h6⟩
    · rw [contourBarycenter_of_not_mem hd]
      exact hhol _
  exact ⟨⟨_, hmem⟩, rfl⟩

end LatticeGauge
