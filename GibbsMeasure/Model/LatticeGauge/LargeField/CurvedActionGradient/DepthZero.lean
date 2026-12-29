/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.ResidualLift

/-!
# The lift at depth zero; the flat-form cubic in a commutative algebra

At depth zero the chart of the new averages is the field itself near `0`, so the linearising map
vanishes on a ball (`χ = A′`, `δ_l u - H D′(A′) δ_l u = δ_l u`); in a commutative C⋆-algebra the
flat-form cubic of the split (39) of CMP 102 vanishes at every cut.
-/

@[expose] public section

open Complex Metric Filter Topology NormedSpace

/-- **The linearising map vanishes where its map does**: if `C B = 0`, every successive
approximation of `X ↦ C (B - h X)` from `0` is `0`, so `linearizingMap C h B = 0`. -/
theorem linearizingMap_eq_zero_of_apply_eq_zero {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {C : E → Y} (h : Y →L[ℂ] E)
    {B : E} (hB : C B = 0) : linearizingMap C h B = 0 := by
  have hit : ∀ n : ℕ, (fun X ↦ C (B - h X))^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero, sub_zero, hB]
  unfold linearizingMap
  simp only [hit]
  exact tendsto_const_nhds.limUnder_eq

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **At depth zero the linearising map vanishes near `0`**: for every background `W`, rows `R`,
scaled space `S` and operator `H`, `linearizingMap (Φ - Φ′(0)) H = 0` on a ball, `Φ` the chart
`structureNewCoordC` of the new averages. -/
theorem exists_linearizingMap_structureNewCoordC_depth_zero_eq_zero [FiniteDimensional ℂ A]
    {L N : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary A)
    (R : (j : Fin (0 + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    {κ' : Type*} [Fintype κ']
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 0)) ι) κ' A)
    (H : ((j : Fin (0 + 1)) → R j → A) →L[ℂ] ScaledSup S) :
    ∃ ρ > 0, ∀ A' ∈ ball (0 : ScaledSup S) ρ,
      linearizingMap (fun z : ScaledSup S ↦ structureNewCoordC F W R (ScaledSup.toFun z) -
        fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F W R (ScaledSup.toFun Z)) 0 z)
          H A' = 0 := by
  obtain ⟨-, -, -, hleft, -⟩ := NormedSpace.localLog_spec ℂ A
  have hev : ∀ᶠ Z in 𝓝 (0 : ScaledSup S), ∀ l,
      localLog ℂ A (exp (I • ScaledSup.toFun Z l)) = I • ScaledSup.toFun Z l := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    have hc : Continuous fun Z : ScaledSup S ↦ I • ScaledSup.toFun Z l :=
      ((continuous_apply l).comp (ScaledSup.equiv S).continuous).const_smul I
    exact (hc.tendsto' 0 0 (by
      show I • ScaledSup.toFun (0 : ScaledSup S) l = 0
      exact smul_eq_zero_of_right I rfl)).eventually hleft
  obtain ⟨T, hT⟩ : ∃ T : ScaledSup S →L[ℂ] ((j : Fin (0 + 1)) → R j → A),
      ∀ Z j (b : R j), T Z j b = ScaledSup.toFun Z (cast (congrArg
        (fun n ↦ LatticeLink (ι → ZMod (towerSize L N n)) ι) (Fin.val_eq_zero j)) b.1) :=
    ⟨ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun b : R j ↦
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N 0)) ι ↦ A) (cast (congrArg
          (fun n ↦ LatticeLink (ι → ZMod (towerSize L N n)) ι) (Fin.val_eq_zero j)) b.1)).comp
            (ScaledSup.equiv S).toContinuousLinearMap, fun _ _ _ ↦ rfl⟩
  have hΦ : ∀ᶠ Z in 𝓝 (0 : ScaledSup S),
      structureNewCoordC F W R (ScaledSup.toFun Z) = T Z := by
    refine hev.mono fun Z hZ ↦ ?_
    funext j b
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [hT, cast_eq]
    exact congrFun (towerNewCoordC_self_of_localLog F W hZ).1 b.1
  have hd : fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F W R (ScaledSup.toFun Z)) 0 = T :=
    (T.hasFDerivAt.congr_of_eventuallyEq hΦ).fderiv
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hΦ
  refine ⟨ρ, hρ, fun A' hA' ↦ linearizingMap_eq_zero_of_apply_eq_zero H ?_⟩
  rw [hd, hball A' hA', sub_self]

end LatticeGauge

namespace LatticeGauge

/-- **In a commutative C⋆-algebra the flat-form cubic vanishes**: for every list `g` and every
functional `τ`, `τ ((T₄ - T₃)(i g)) + τ ((T₄ - T₃)(-i g^rev)) = 0`, the two parts being
`(± i ∑ g)³ / 3!`. -/
theorem trace_expProdTaylor_four_sub_three_add_reverse_eq_zero {A : Type*} [CommCStarAlgebra A]
    (τ : A →L[ℂ] ℂ) (g : List A) :
    τ (List.expProdTaylor 4 (g.map (Complex.I • ·)) -
        List.expProdTaylor 3 (g.map (Complex.I • ·))) +
      τ (List.expProdTaylor 4 (g.reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 (g.reverse.map ((-Complex.I) • ·))) = 0 := by
  rw [List.expProdTaylor_succ_sub_eq_smul_sum_pow 3,
    List.expProdTaylor_succ_sub_eq_smul_sum_pow 3, ← List.smul_sum, ← List.smul_sum,
    List.sum_reverse, smul_pow, smul_pow, neg_pow,
    ← map_add]
  have h : (-1 : ℂ) ^ 3 = -1 := by norm_num
  rw [h, neg_one_mul, neg_smul, smul_neg, add_neg_cancel, map_zero]

end LatticeGauge

/-- info: 'linearizingMap_eq_zero_of_apply_eq_zero' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearizingMap_eq_zero_of_apply_eq_zero

/-- info: 'LatticeGauge.exists_linearizingMap_structureNewCoordC_depth_zero_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_linearizingMap_structureNewCoordC_depth_zero_eq_zero

/-- info: 'LatticeGauge.trace_expProdTaylor_four_sub_three_add_reverse_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_expProdTaylor_four_sub_three_add_reverse_eq_zero
