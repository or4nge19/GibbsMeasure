/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceSupport

/-!
# The local determinant along a common lift

[CV1, §5.4]: the determinant term `δE^{det}` of the outgoing activity is
`E^d(X, A) = -i a b² ∫_0^∞ Tr[S 𝓑_r Q G_r Q♯ 𝓑_r] dr` (`AffineSignedPerm.localDeterminant`, FBM1
Proposition 6.1, with `G_r = S_{k,r}(X, A)` the polymer propagator). On two tori its agreement on
flat polymers is the agreement of the restrictions of the factors to the lift: a finite index set
`T` of covering unit sites with injections `e`, `e'` into the unit sites of the two tori.

* `trace_localDeterminant_integrand_eq` (**[CV1, eq:rgcov-local-determinant-trace]**): the integrand
  is `Tr(O₂ O₁)` with `O₂ = Q G_r Q♯` (`Q J^* S_{k,r} J Q^T` on the unit lattice) and
  `O₁ = 𝓑_r S 𝓑_r` (`B_{k,r} γ₅ B_{k,r}`).
* `localDeterminant_eq_of_submatrix` (**[CV1, eq:rgcov-determinant-agreement]**, the trace identity
  integrated in `r`): if for every `r > 0` both `O₂` are supported on `e(T)`, `e'(T)` and the
  restrictions of `O₂`, `O₁` along `e`, `e'` are conjugates `D K D⁻¹`, `D O D⁻¹` and
  `D' K D'⁻¹`, `D' O D'⁻¹` of one covering pair (`D`, `D'` the antiperiodic signs of the two
  tori, which cancel in the trace), the local determinants are equal.
* **The rows of `𝓑_r` stay in their `L`-block**: if the rows of `S` and `P` at `e(T)` lie in
  `e(T)` (`T` closed under the blocks of `P`, `mem_range_of_apply_ne_zero_of_block`), so do those of
  `𝓑_r` (`mem_range_of_coarsePenaltyInverse_apply_ne_zero`), and
  `submatrix_coarsePenaltyInverse_mul_mul`: `(𝓑 S 𝓑)|_e = 𝓑(S|_e, P|_e) S|_e 𝓑(S|_e, P|_e)`, so
  `O₁` along the lift is read off `S|_e`, `P|_e` alone; `commute_coarsePenaltyInverse_mul_mul`:
  a matrix commuting with `S|_e`, `P|_e` (block-constant signs) commutes with it.
* **The block maps along a lift** (`blockAverageUnits_submatrix`, `blockLiftUnits_submatrix`): for
  maps of the sites and the blocks that respect the partitions and the block sizes, the
  restrictions of `Q`, `Q♯` are the block maps of the lift; their rows at the lifted blocks lie
  over the lifted sites (`mem_range_of_blockAverageUnits_apply_ne_zero`,
  `mem_range_of_blockLiftUnits_apply_ne_zero`), so `(Q G Q♯)|_e = Q|_{e,f} G|_f Q♯|_{f,e}`
  (`submatrix_mul_mul_of_support`); the block of a lifted site is a lifted block
  (`mem_range_of_blockAverageUnits_apply_ne_zero'`, `mem_range_of_blockLiftUnits_apply_ne_zero'`),
  so a kernel `G` supported over the lifted sites gives `Q G Q♯` supported on `e(T) × e(T)`
  (`mem_range_of_mul_mul_apply_ne_zero`).

The remaining input is the finite-row comparison of [CV1, Proposition 5.2,
eq:rgcov-local-polymer-kernel] for `G_r`: `G_r|_f` on the two tori are conjugates of one covering
kernel by the antiperiodic signs. For the polymer propagators `S'(Z)` of
`Model/ChamberDirac/BlockedPerturbation` (local inverses on the auxiliary torus of a corner, FBM1
§3.3) with data agreeing along the charts, `submatrix_perturbedPolymerKernel_eq_of_chart`
(`Model/ChamberDirac/BlockedPerturbationVolume`) gives it with `D = D' = 1`, and
`submatrix_blockedPropagatorC_eq_of_chart` there gives it for `G_r = blockedPropagatorC` (complex
link fields and fine means agreeing along the charts). With the gauges `h_i` of the two tori (the
antiperiodic signs among them) `blockedPropagatorC_gauge_apply_eq_of_chart` there gives
`G_{r,2}(f₂ t, f₂ t') = e(t) G_{r,1}(f₁ t, f₁ t') ē(t')`, `e(t) = h̄₂(f₂ t) h₁(f₁ t)`: both
restrictions are conjugates of the ungauged one by `diag(h̄_i ∘ f_i)`. The covering pair of a
covering polymer `X ⊆ ℤ^(n+1)` on two tori (corner bijection, cube map, covering spinors, chart
compatibility, cutoff support) is `Model/ChamberDirac/CoverChart`, and
`submatrix_blockedPropagatorC_eq_of_cover` there is the comparison at that pair (the local
inverses are folded charts of the operator, so no reference data enter). Owed for `hK`: the data
agreement along the charts at the carrier step data (W111, S18.c; lgt `docs/ym/Divergences.md`,
row `renormalizationStep_agree_of_agree`: CV1 Thm B owed).

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §5.4, eq:rgcov-local-determinant-trace
  (line 1978) and eq:rgcov-determinant-agreement (line 2050); Proposition 5.2 (line 1651).
* [FB1] *Fermion bounds* (`FBM1.tex`), §3.3 (the local inverses, line 1061) and Proposition 6.1.
-/

@[expose] public section

open Finset Matrix Complex MeasureTheory Set Function

namespace AffineSignedPerm

/-! ### The trace layer -/

section Trace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]

/-- **The trace of the local determinant integrand** ([CV1, eq:rgcov-local-determinant-trace]):
`Tr[S 𝓑 Q G Q♯ 𝓑] = Tr[(Q G Q♯)(𝓑 S 𝓑)]`. -/
theorem trace_localDeterminant_integrand_eq (S P : Matrix ι ι ℂ) (b c y : ℝ) (Q : Matrix ι V ℂ)
    (Q' : Matrix V ι ℂ) (G : Matrix V V ℂ) :
    (S * (coarsePenaltyInverse S P b c y * Q * G * Q' * coarsePenaltyInverse S P b c y)).trace =
      (Q * G * Q' *
        (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y)).trace := by
  set 𝓑 := coarsePenaltyInverse S P b c y
  calc (S * (𝓑 * Q * G * Q' * 𝓑)).trace = ((S * 𝓑 * (Q * G * Q')) * 𝓑).trace := by
        simp only [Matrix.mul_assoc]
    _ = (𝓑 * (S * 𝓑 * (Q * G * Q'))).trace := trace_mul_comm _ _
    _ = ((𝓑 * S * 𝓑) * (Q * G * Q')).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * G * Q' * (𝓑 * S * 𝓑)).trace := trace_mul_comm _ _

/-- **The local determinants agree along a common lift** ([CV1, eq:rgcov-determinant-agreement]):
if for every `r > 0` the unit-lattice kernels `O₂ = Q G_r Q♯` of the two sides are supported on
`e(T)`, `e'(T)`, and the restrictions of `O₂` and of `O₁ = 𝓑_r S 𝓑_r` along `e`, `e'` are the
conjugates `D K_r D⁻¹`, `D O_r D⁻¹` and `D' K_r D'⁻¹`, `D' O_r D'⁻¹` of one covering pair, then
the local determinants are equal. -/
theorem localDeterminant_eq_of_submatrix {ι' V' T : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype V'] [Fintype T] [DecidableEq T] {e : T → ι} {e' : T → ι'} (he : Injective e)
    (he' : Injective e') {S P : Matrix ι ι ℂ} {S' P' : Matrix ι' ι' ℂ} {b c ab2 : ℝ}
    {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ} {G : ℝ → Matrix V V ℂ} {R : Matrix ι' V' ℂ}
    {R' : Matrix V' ι' ℂ} {G' : ℝ → Matrix V' V' ℂ} (K O : ℝ → Matrix T T ℂ)
    (D D' : (Matrix T T ℂ)ˣ)
    (hsupp : ∀ y > 0, ∀ a a', (Q * G y * Q') a a' ≠ 0 → a ∈ range e ∧ a' ∈ range e)
    (hsupp' : ∀ y > 0, ∀ a a', (R * G' y * R') a a' ≠ 0 → a ∈ range e' ∧ a' ∈ range e')
    (hK : ∀ y > 0, (Q * G y * Q').submatrix e e =
      (D : Matrix T T ℂ) * K y * (↑D⁻¹ : Matrix T T ℂ))
    (hK' : ∀ y > 0, (R * G' y * R').submatrix e' e' =
      (D' : Matrix T T ℂ) * K y * (↑D'⁻¹ : Matrix T T ℂ))
    (hO : ∀ y > 0, (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y).submatrix
      e e = (D : Matrix T T ℂ) * O y * (↑D⁻¹ : Matrix T T ℂ))
    (hO' : ∀ y > 0, (coarsePenaltyInverse S' P' b c y * S' *
      coarsePenaltyInverse S' P' b c y).submatrix e' e' =
        (D' : Matrix T T ℂ) * O y * (↑D'⁻¹ : Matrix T T ℂ)) :
    localDeterminant S P b c ab2 Q Q' G = localDeterminant S' P' b c ab2 R R' G' := by
  unfold localDeterminant
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [trace_localDeterminant_integrand_eq, trace_localDeterminant_integrand_eq]
  exact trace_mul_eq_of_submatrix he he' D D' (hsupp y hy) (hsupp' y hy) (hK y hy) (hO y hy)
    (hK' y hy) (hO' y hy)

end Trace

/-! ### The coarse penalty along a block-closed lift -/

section Penalty

variable {ι T κ : Type*} {e : T → ι} {S P A B : Matrix ι ι ℂ}

/-- **Rows in a block-closed set**: if `P` does not connect different blocks of `β` and `e(T)`
contains the block of each of its points, the rows of `P` at `e(T)` lie in `e(T)`. -/
theorem mem_range_of_apply_ne_zero_of_block {β : ι → κ} (hP : ∀ i j, P i j ≠ 0 → β i = β j)
    (hT : ∀ t j, β j = β (e t) → j ∈ range e) {t : T} {j : ι} (h : P (e t) j ≠ 0) :
    j ∈ range e :=
  hT t j (hP _ _ h).symm

variable [Fintype ι]

/-- Rows at `e(T)` lying in `e(T)` are closed under products. -/
theorem mem_range_of_mul_apply_ne_zero (hA : ∀ t j, A (e t) j ≠ 0 → j ∈ range e)
    (hB : ∀ t j, B (e t) j ≠ 0 → j ∈ range e) {t : T} {j : ι} (h : (A * B) (e t) j ≠ 0) :
    j ∈ range e := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at h)
  obtain ⟨t', rfl⟩ := hA t k (left_ne_zero_of_mul hk)
  exact hB t' j (right_ne_zero_of_mul hk)

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The rows of `E_σ = (1 ± S)/2` at `e(T)` lie in `e(T)` with those of `S`. -/
theorem mem_range_of_halfSpinProj_apply_ne_zero (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e)
    (σ : ℂ) {t : T} {j : ι} (h : ((1 / 2 : ℂ) • (1 + σ • S)) (e t) j ≠ 0) : j ∈ range e := by
  by_contra hj
  have h1 : (1 : Matrix ι ι ℂ) (e t) j = 0 := one_apply_ne fun h' ↦ hj ⟨t, h'⟩
  have h2 : S (e t) j = 0 := by_contra fun h' ↦ hj (hS t j h')
  exact h (by simp [h1, h2])

theorem mem_range_of_penaltyPiece_apply_ne_zero (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e)
    (hP : ∀ t j, P (e t) j ≠ 0 → j ∈ range e) (x : Bool × Bool) {t : T} {j : ι}
    (h : penaltyPiece S 1 P x (e t) j ≠ 0) : j ∈ range e := by
  refine mem_range_of_mul_apply_ne_zero (fun t j h ↦
    mem_range_of_halfSpinProj_apply_ne_zero hS _ h) (fun t j h ↦ ?_) h
  by_contra hj
  have h1 : (1 : Matrix ι ι ℂ) (e t) j = 0 := one_apply_ne fun h' ↦ hj ⟨t, h'⟩
  have h2 : P (e t) j = 0 := by_contra fun h' ↦ hj (hP t j h')
  split_ifs at h <;> simp [h1, h2] at h

/-- **The rows of `𝓑_y` stay in their block** ([CV1, §5.4]): if the rows of `S` and `P` at `e(T)`
lie in `e(T)`, so do those of `coarsePenaltyInverse S P b c y`. -/
theorem mem_range_of_coarsePenaltyInverse_apply_ne_zero
    (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e) (hP : ∀ t j, P (e t) j ≠ 0 → j ∈ range e)
    (b c y : ℝ) {t : T} {j : ι} (h : coarsePenaltyInverse S P b c y (e t) j ≠ 0) :
    j ∈ range e := by
  by_contra hj
  refine h ?_
  simp only [coarsePenaltyInverse, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [by_contra fun h' ↦ hj (mem_range_of_penaltyPiece_apply_ne_zero hS hP x h'), mul_zero]

variable [Fintype T] [DecidableEq T]

/-- **A penalty piece along a block-closed lift** is the penalty piece of the restrictions. -/
theorem submatrix_penaltyPiece (he : Injective e) (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e)
    (x : Bool × Bool) :
    (penaltyPiece S 1 P x).submatrix e e =
      penaltyPiece (S.submatrix e e) 1 (P.submatrix e e) x := by
  unfold penaltyPiece
  rw [submatrix_mul_of_row_support _ _ e he fun t j h ↦
    mem_range_of_halfSpinProj_apply_ne_zero hS _ h]
  congr 1
  · conv_rhs => rw [← submatrix_one e he]
    rfl
  · split_ifs
    · rfl
    · conv_rhs => rw [← submatrix_one e he]
      rfl

/-- **The coarse penalty inverse along a block-closed lift** is the coarse penalty inverse of the
restrictions. -/
theorem submatrix_coarsePenaltyInverse (he : Injective e)
    (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e) (b c y : ℝ) :
    (coarsePenaltyInverse S P b c y).submatrix e e =
      coarsePenaltyInverse (S.submatrix e e) (P.submatrix e e) b c y := by
  ext t t'
  simp only [coarsePenaltyInverse, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← submatrix_penaltyPiece he hS x, submatrix_apply]

/-- **`O₁ = 𝓑 S 𝓑` along a block-closed lift** ([CV1, §5.4]: "the rows of `B_{k,r}` stay in their
own `L`-block, so the intermediate sum in `O₁(z₂, z₁)` also stays in `X_i`"): if the rows of `S`
and `P` at `e(T)` lie in `e(T)`, the restriction of `𝓑 S 𝓑` is computed from `S|_e`, `P|_e`. -/
theorem submatrix_coarsePenaltyInverse_mul_mul (he : Injective e)
    (hS : ∀ t j, S (e t) j ≠ 0 → j ∈ range e) (hP : ∀ t j, P (e t) j ≠ 0 → j ∈ range e)
    (b c y : ℝ) :
    (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y).submatrix e e =
      coarsePenaltyInverse (S.submatrix e e) (P.submatrix e e) b c y * S.submatrix e e *
        coarsePenaltyInverse (S.submatrix e e) (P.submatrix e e) b c y := by
  have h𝓑 : ∀ t j, coarsePenaltyInverse S P b c y (e t) j ≠ 0 → j ∈ range e := fun t j h ↦
    mem_range_of_coarsePenaltyInverse_apply_ne_zero hS hP b c y h
  rw [submatrix_mul_of_row_support _ _ e he fun t j h ↦ mem_range_of_mul_apply_ne_zero h𝓑 hS h,
    submatrix_mul_of_row_support _ _ e he h𝓑, submatrix_coarsePenaltyInverse he hS]

end Penalty

/-- A matrix commuting with `S` and `P` (block-constant signs) commutes with `𝓑 S 𝓑`. -/
theorem commute_coarsePenaltyInverse_mul_mul {T : Type*} [Fintype T] [DecidableEq T]
    {S P D : Matrix T T ℂ} (hS : Commute D S) (hP : Commute D P) (b c y : ℝ) :
    Commute D (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y) := by
  have h𝓑 : Commute D (coarsePenaltyInverse S P b c y) := by
    refine Commute.sum_right _ _ _ fun x _ ↦ (Commute.mul_right ?_ ?_).smul_right _
    · exact ((Commute.one_right D).add_right (hS.smul_right _)).smul_right _
    · split_ifs
      · exact hP
      · exact (Commute.one_right D).sub_right hP
  exact (h𝓑.mul_right hS).mul_right h𝓑

/-! ### The block maps along a lift -/

section BlockMaps

variable {V B Vc Bc s : Type*} [Fintype V] [Fintype Vc] [DecidableEq B] [DecidableEq Bc]
  [DecidableEq s] {β : V → B} {βc : Vc → Bc} {fV : Vc → V} {fB : Bc → B}

/-- **The block average along a lift** of the sites and the blocks that respects the partitions
and the block sizes: `Q|_{fB × fV}` is the block average of the lift with the phases `φ ∘ fV`. -/
theorem blockAverageUnits_submatrix (hfB : Injective fB) (hβ : ∀ v, β (fV v) = fB (βc v))
    (hcard : ∀ b, #{v | β v = fB b} = #{v | βc v = b}) (φ : V → ℂˣ) :
    (blockAverageUnits (s := s) β φ).submatrix (Prod.map fB id) (Prod.map fV id) =
      blockAverageUnits βc (φ ∘ fV) := by
  ext a v
  simp only [submatrix_apply, blockAverageUnits_apply, Prod.map_fst, Prod.map_snd, id_eq, hβ,
    hfB.eq_iff, hcard, Function.comp_apply]

omit [Fintype V] [Fintype Vc] in
/-- **The block lift along a lift** of the sites and the blocks: `Q♯|_{fV × fB}` is the block lift
of the lift with the phases `φ ∘ fV`. -/
theorem blockLiftUnits_submatrix (hfB : Injective fB) (hβ : ∀ v, β (fV v) = fB (βc v))
    (φ : V → ℂˣ) :
    (blockLiftUnits (s := s) β φ).submatrix (Prod.map fV id) (Prod.map fB id) =
      blockLiftUnits βc (φ ∘ fV) := by
  ext v a
  simp only [submatrix_apply, blockLiftUnits_apply, Prod.map_fst, Prod.map_snd, id_eq, hβ,
    hfB.eq_iff, Function.comp_apply]

omit [Fintype Vc] [DecidableEq Bc] in
/-- **The rows of the block average at a lifted block lie over lifted sites** when the lift of the
sites covers the blocks over the lifted blocks. -/
theorem mem_range_of_blockAverageUnits_apply_ne_zero
    (hcov : ∀ v b, β v = fB b → v ∈ range fV) (φ : V → ℂˣ) {a : Bc × s} {v : V × s}
    (h : blockAverageUnits β φ (Prod.map fB id a) v ≠ 0) : v ∈ range (Prod.map fV id) := by
  rw [blockAverageUnits_apply] at h
  by_cases hv : β v.1 = fB a.1
  · obtain ⟨w, hw⟩ := hcov v.1 a.1 hv
    exact ⟨(w, v.2), Prod.ext hw rfl⟩
  · simp [hv] at h

omit [Fintype V] [Fintype Vc] [DecidableEq Bc] in
/-- **The columns of the block lift at a lifted block lie over lifted sites.** -/
theorem mem_range_of_blockLiftUnits_apply_ne_zero
    (hcov : ∀ v b, β v = fB b → v ∈ range fV) (φ : V → ℂˣ) {a : Bc × s} {v : V × s}
    (h : blockLiftUnits β φ v (Prod.map fB id a) ≠ 0) : v ∈ range (Prod.map fV id) := by
  rw [blockLiftUnits_apply] at h
  by_cases hv : β v.1 = fB a.1
  · obtain ⟨w, hw⟩ := hcov v.1 a.1 hv
    exact ⟨(w, v.2), Prod.ext hw rfl⟩
  · simp [hv] at h

omit [Fintype Vc] [DecidableEq Bc] in
/-- **The block of a lifted site is a lifted block** (the rows of `Q` meeting lifted sites). -/
theorem mem_range_of_blockAverageUnits_apply_ne_zero' (hβ : ∀ v, β (fV v) = fB (βc v))
    (φ : V → ℂˣ) {a : B × s} {u : Vc × s}
    (h : blockAverageUnits β φ a (Prod.map fV id u) ≠ 0) : a ∈ range (Prod.map fB id) := by
  rw [blockAverageUnits_apply] at h
  by_cases ha : β (fV u.1) = a.1 ∧ u.2 = a.2
  · exact ⟨(βc u.1, a.2), Prod.ext ((hβ u.1).symm.trans ha.1) rfl⟩
  · simp [ha] at h

omit [Fintype V] [Fintype Vc] [DecidableEq Bc] in
/-- **The block of a lifted site is a lifted block** (the columns of `Q♯` meeting lifted sites). -/
theorem mem_range_of_blockLiftUnits_apply_ne_zero' (hβ : ∀ v, β (fV v) = fB (βc v))
    (φ : V → ℂˣ) {a : B × s} {u : Vc × s}
    (h : blockLiftUnits β φ (Prod.map fV id u) a ≠ 0) : a ∈ range (Prod.map fB id) := by
  rw [blockLiftUnits_apply] at h
  by_cases ha : β (fV u.1) = a.1 ∧ u.2 = a.2
  · exact ⟨(βc u.1, a.2), Prod.ext ((hβ u.1).symm.trans ha.1) rfl⟩
  · simp [ha] at h

end BlockMaps

/-! ### The unit-lattice kernel along a lift -/

/-- **The unit-lattice kernel `Q G Q♯` along a lift** ([CV1, §5.4]: "local polymer support confines
`x, x'` to `X_i`, and `Δ_z` lies in the `M`-cube of `z`"): if the rows of `Q` at `e(T)` and the
columns of `Q♯` at `e(T)` lie over `f(U)`, then `(Q G Q♯)|_e = Q|_{e,f} G|_f Q♯|_{f,e}`. -/
theorem submatrix_mul_mul_of_support {ι V T U : Type*} [Fintype V] [Fintype U] {e : T → ι}
    {f : U → V} (hf : Injective f) {Q : Matrix ι V ℂ} {G : Matrix V V ℂ} {Q' : Matrix V ι ℂ}
    (hQ : ∀ t v, Q (e t) v ≠ 0 → v ∈ range f) (hQ' : ∀ v t, Q' v (e t) ≠ 0 → v ∈ range f) :
    (Q * G * Q').submatrix e e = Q.submatrix e f * G.submatrix f f * Q'.submatrix f e := by
  rw [submatrix_mul_of_col_support _ _ e hf hQ', submatrix_mul_of_row_support _ _ f hf hQ]

/-- **The support of `Q G Q♯` on the lifted unit sites** ([CV1, §5.4]: "both unit sites in this
trace lie in `X_i`"): if `G` is supported on `f(U) × f(U)` and the rows of `Q` and the columns of
`Q♯` meeting `f(U)` are at `e(T)`, then `Q G Q♯` is supported on `e(T) × e(T)`. -/
theorem mem_range_of_mul_mul_apply_ne_zero {ι V T U : Type*} [Fintype V] {e : T → ι}
    {f : U → V} {Q : Matrix ι V ℂ} {G : Matrix V V ℂ} {Q' : Matrix V ι ℂ}
    (hG : ∀ v v', G v v' ≠ 0 → v ∈ range f ∧ v' ∈ range f)
    (hQ : ∀ a u, Q a (f u) ≠ 0 → a ∈ range e) (hQ' : ∀ u a, Q' (f u) a ≠ 0 → a ∈ range e)
    {a a' : ι} (h : (Q * G * Q') a a' ≠ 0) : a ∈ range e ∧ a' ∈ range e := by
  rw [Matrix.mul_assoc, Matrix.mul_apply] at h
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply] at hv
  obtain ⟨v', -, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hv)
  obtain ⟨⟨u, rfl⟩, ⟨u', rfl⟩⟩ := hG v v' (left_ne_zero_of_mul hv')
  exact ⟨hQ a u (left_ne_zero_of_mul hv), hQ' u' a' (right_ne_zero_of_mul hv')⟩

end AffineSignedPerm
