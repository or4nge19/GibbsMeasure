/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace

/-!
# The cube gauge condition of an `SU(n)` field: traceless potentials

The cube gauge condition `HasCubeGauge` (CMP 109 (1.12), [CA] Def. 4.4 (I:4614–4620)) asks, on
every box, for a `G`-valued gauge transformation `u` and a potential `Y` with values in the Lie
algebra of `G` (`I • Y ∈ Unitary.lieAlgebra G hG`) with `U^u = exp (i ξ Y)` and `|Y|, |∇^ξ Y| < b`.
For `G = SU(n)` the Lie algebra is the skew traceless matrices
(`Matrix.mem_lieAlgebra_range_toUnitary_iff`):

* `HasCubeGauge.exists_traceless`: the potentials of the cube gauge condition of `SU(n)` are
  traceless Hermitian matrices;
* `hasCubeGauge_specialUnitarySubgroup_iff`: under the fixed-rank ceiling `n |ξ| b ≤ 2π` the Lie
  algebra clause is automatic: a gauge-transformed `SU(n)` link `exp (i ξ Y)` has determinant `1`,
  and `n ‖ξ Y‖ < 2π`, so `tr Y = 0` (`Matrix.trace_eq_zero_of_det_exp_eq_one`); `HasCubeGauge` is
  then the condition with self-adjoint potentials;
* `det_coe_of_mem_specialUnitarySubgroup`: the elements of `SU(n)` have determinant `1`.

No rank-uniform form of the second item holds: the central element `exp (2π i / n)` is not a
product of exponentials of traceless Hermitian matrices of total norm below `2`
(`Matrix.coe_list_ofFn_prod_expUnitary_ne_smul_one`), while its plaquette defect `≤ 2π / n` is
arbitrarily small. The ceiling is admissible since the rank `n` is fixed before the coupling.

## Source

Codex research note rs19 (`solution-r2.md` §5.3, (R9)); harvest rs19–rs20 row K1.
-/

@[expose] public section

open Complex
open scoped Real Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] (e : ι → X)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The elements of `SU(n)` in `U(n)` have determinant `1`.** -/
theorem det_coe_of_mem_specialUnitarySubgroup {g : unitary (Matrix n n ℂ)}
    (hg : g ∈ specialUnitarySubgroup n) : (g : Matrix n n ℂ).det = 1 := by
  obtain ⟨v, rfl⟩ := hg
  exact (Matrix.mem_specialUnitaryGroup_iff.1 v.2).2

/-- A self-adjoint `Y` has `i Y ∈ 𝔰𝔲(n)` iff `tr Y = 0`. -/
theorem smul_I_mem_lieAlgebra_specialUnitarySubgroup_iff (Y : selfAdjoint (Matrix n n ℂ)) :
    I • (Y : Matrix n n ℂ) ∈
        Unitary.lieAlgebra (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) ↔
      (Y : Matrix n n ℂ).trace = 0 := by
  have hskew : star (I • (Y : Matrix n n ℂ)) = -(I • (Y : Matrix n n ℂ)) := by
    rw [star_smul, Y.2.star_eq, Complex.star_def, Complex.conj_I, neg_smul]
  refine (Matrix.mem_lieAlgebra_range_toUnitary_iff (x := I • (Y : Matrix n n ℂ))).trans ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  exact ⟨fun h ↦ (mul_eq_zero.1 h.2).resolve_left I_ne_zero, fun h ↦ ⟨hskew, by rw [h, mul_zero]⟩⟩

variable {e} in
/-- **The cube-gauge potentials of an `SU(n)` field are traceless**: on every box the witnesses of
`HasCubeGauge` satisfy `tr Y = 0` on the links meeting the box. -/
theorem HasCubeGauge.exists_traceless {Ξ : Set X} {ξ : ℝ} {side : ℕ} {b : ℝ}
    {U : LatticeLink X ι → unitary (Matrix n n ℂ)}
    (h : HasCubeGauge e (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) Ξ ξ side b
      U) (x₀ : X) (s : ℕ) (hs : s ≤ side) (hbox : latticeBox e x₀ s ⊆ Ξ) :
    ∃ (u : X → unitary (Matrix n n ℂ)) (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)),
      (∀ x, u x ∈ specialUnitarySubgroup n) ∧
      (∀ l, l.Meets e (latticeBox e x₀ s) →
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
          selfAdjoint.expUnitary (ξ • Y l) ∧ ‖Y l‖ < b ∧ (Y l : Matrix n n ℂ).trace = 0) ∧
      ∀ l ν, GradCellOn e (latticeBox e x₀ s) l ν →
        ‖latticeGrad e ξ (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖ < b := by
  obtain ⟨u, Y, hu, hY, hgrad⟩ := h x₀ s hs hbox
  exact ⟨u, Y, hu, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2.1,
    (smul_I_mem_lieAlgebra_specialUnitarySubgroup_iff _).1 (hY l hl).2.2⟩, hgrad⟩

variable {e} in
/-- **Below the fixed-rank ceiling `n |ξ| b ≤ 2π` the Lie algebra clause of the `SU(n)` cube
gauge condition is automatic**: `HasCubeGauge` holds iff on every box there are an `SU(n)`-valued
gauge and self-adjoint potentials with `U^u = exp (i ξ Y)` and `|Y|, |∇^ξ Y| < b`. -/
theorem hasCubeGauge_specialUnitarySubgroup_iff {Ξ : Set X} {ξ : ℝ} {side : ℕ} {b : ℝ}
    {U : LatticeLink X ι → unitary (Matrix n n ℂ)} (hU : ∀ l, U l ∈ specialUnitarySubgroup n)
    (hξ : ξ ≠ 0) (hb : Fintype.card n * |ξ| * b ≤ 2 * π) :
    HasCubeGauge e (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) Ξ ξ side b U ↔
      ∀ (x₀ : X) (s : ℕ), s ≤ side → latticeBox e x₀ s ⊆ Ξ →
        ∃ (u : X → unitary (Matrix n n ℂ)) (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)),
          (∀ x, u x ∈ specialUnitarySubgroup n) ∧
          (∀ l, l.Meets e (latticeBox e x₀ s) →
            gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
              selfAdjoint.expUnitary (ξ • Y l) ∧ ‖Y l‖ < b) ∧
          ∀ l ν, GradCellOn e (latticeBox e x₀ s) l ν →
            ‖latticeGrad e ξ (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖ < b := by
  refine ⟨fun h x₀ s hs hbox ↦ ?_, fun h x₀ s hs hbox ↦ ?_⟩
  · obtain ⟨u, Y, hu, hY, hgrad⟩ := h x₀ s hs hbox
    exact ⟨u, Y, hu, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2.1⟩, hgrad⟩
  obtain ⟨u, Y, hu, hY, hgrad⟩ := h x₀ s hs hbox
  refine ⟨u, Y, hu, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2, ?_⟩, hgrad⟩
  obtain ⟨heq, hYb⟩ := hY l hl
  refine (smul_I_mem_lieAlgebra_specialUnitarySubgroup_iff _).2 ?_
  have hmem : gaugeTransform LatticeLink.site (LatticeLink.target e) u U l ∈
      specialUnitarySubgroup n := by
    rw [gaugeTransform_apply]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hu _) (hU l)) (Subgroup.inv_mem _ (hu _))
  have hdet := det_coe_of_mem_specialUnitarySubgroup hmem
  rw [heq, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul] at hdet
  have hnorm : Fintype.card n * ‖ξ • (Y l : Matrix n n ℂ)‖ < 2 * π := by
    have e1 : Fintype.card n * ‖ξ • (Y l : Matrix n n ℂ)‖ =
        (Fintype.card n * |ξ|) * ‖Y l‖ := by
      rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
      rfl
    rw [e1]
    have hc : (0 : ℝ) ≤ Fintype.card n * |ξ| := by positivity
    rcases hc.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · exact (mul_lt_mul_of_pos_left hYb hpos).trans_le hb
  have htr := Matrix.trace_eq_zero_of_det_exp_eq_one hdet hnorm
  rw [Matrix.trace_smul] at htr
  exact (smul_eq_zero.1 htr).resolve_left hξ

end LatticeGauge
