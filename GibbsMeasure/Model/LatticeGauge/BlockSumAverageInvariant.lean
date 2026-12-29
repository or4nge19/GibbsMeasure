/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Mathlib.Algebra.Star.UnitaryConjRep

/-!
# Subspaces preserved by the block-sum average

Gauge directions use forward transports. Contours can also traverse links backwards,
so their stability condition is stated on oriented steps. The tower argument separates
these algebraic facts from the action of the derivative of the root average.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] {𝔤 : Submodule ℝ A}

section Transport

variable {X : Type*} [AddGroup X] (e : ι → X) {W : LatticeLink X ι → unitary A}

/-- Gauge directions stay in every real subspace preserved by the link conjugations. -/
theorem gaugeDirection_mem (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    {ω : X → selfAdjoint A} (hω : ∀ x, (ω x : A) ∈ 𝔤) (l : LatticeLink X ι) :
    (gaugeDirection e W ω l : A) ∈ 𝔤 := by
  rw [coe_gaugeDirection_apply]
  exact 𝔤.sub_mem (hω _) (Unitary.le_comap_conjRep_iff.mp (hW l) _ (hω _))

/-- The linearised transport is a sum of transported link values, with a minus sign
and an inverse transport on a backward step. -/
theorem pathHolonomyDeriv_mem
    (hW : ∀ x s, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (stepTransport e W x s)))
    {Y : LatticeLink X ι → selfAdjoint A} (hY : ∀ l, (Y l : A) ∈ 𝔤)
    (x : X) (w : List (ι × Bool)) : pathHolonomyDeriv W e Y x w ∈ 𝔤 := by
  induction w generalizing x with
  | nil => exact 𝔤.zero_mem
  | cons s w ih =>
    have h (z : A) (hz : z ∈ 𝔤) : unitaryConj (stepTransport e W x s) z ∈ 𝔤 :=
      Unitary.le_comap_conjRep_iff.mp (hW x s) z hz
    rw [pathHolonomyDeriv]
    refine 𝔤.add_mem ?_ (h _ (ih _))
    unfold stepTransportDeriv
    split_ifs with hs
    · exact hY _
    · apply 𝔤.neg_mem
      simpa only [stepTransport, ite_eq_right hs] using h _ (hY ⟨x - e s.1, s.1⟩)

end Transport

variable [Fintype ι] [LinearOrder ι] {L M N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))

section Step

variable {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A}

/-- Averaging any family of contours preserves the subspace of the path sums. -/
theorem stepContourPotential_mem
    (hV : ∀ x s, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (stepTransport (Pi.single · 1) V x s)))
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A}
    (hY : ∀ l, (Y l : A) ∈ 𝔤) (z : ι → ZMod M) :
    (stepContourPotential F L M V Y z : A) ∈ 𝔤 := by
  exact 𝔤.sum_mem fun _ _ ↦ 𝔤.smul_mem _ (𝔤.sum_mem fun Γ _ ↦
    𝔤.smul_mem _ (pathHolonomyDeriv_mem _ hV hY (torusBlockCenter L M z) Γ))

/-- The contour correction preserves membership when the fine oriented transports
and the coarse links preserve the subspace. -/
theorem stepBlockSumAverage_mem
    (hV : ∀ x s, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (stepTransport (Pi.single · 1) V x s)))
    (hM : ∀ c, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (torusBlockAverageMap L M V c)))
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A}
    (hY : ∀ l, (Y l : A) ∈ 𝔤) (c : LatticeLink (ι → ZMod M) ι)
    (hq : (stepAverageDeriv L M V Y c : A) ∈ 𝔤) : (stepBlockSumAverage F V Y c : A) ∈ 𝔤 := by
  rw [stepBlockSumAverage_apply, Pi.sub_apply, AddSubgroupClass.coe_sub]
  exact 𝔤.sub_mem hq (gaugeDirection_mem _ hM (stepContourPotential_mem F hV hY) c)

end Step

variable (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- Stability under the actual steps implies stability of every tower average. The final
level only needs the chart identity near zero in one coordinate at a time. Above the tower
each coordinate is constant. -/
theorem towerBlockSumAverage_mem_of_step
    (hstep : ∀ j < K, ∀ Z : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι → selfAdjoint A,
      (∀ l, (Z l : A) ∈ 𝔤) → ∀ c,
      (stepBlockSumAverage (L := L) (M := towerSize L N j) F
        (levelFieldN A L N K W (j + 1)) Z c : A) ∈ 𝔤)
    (i : ℕ) {Y : FineField ι A L N K} (hY : ∀ l, (Y l : A) ∈ 𝔤)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage F W i Y c : A) ∈ 𝔤 := by
  by_cases hi : i ≤ K
  · induction hi using Nat.decreasingInduction with
    | self =>
      rw [towerBlockSumAverage_of_le F W le_rfl, ContinuousLinearMap.coe_coe,
        towerAverageDeriv_apply_eq_fderiv_apply]
      let p : FineField ι A L N K →L[ℝ] selfAdjoint A := ContinuousLinearMap.proj c
      have he : (fun Z ↦ levelCoord W K Z c) =ᶠ[𝓝 0] p := by
        have h : ∀ᶠ Z : FineField ι A L N K in 𝓝 0, ‖Z c‖ < Real.pi :=
          (continuous_apply c).norm.continuousAt.eventually_lt continuousAt_const
            (by simpa using Real.pi_pos)
        filter_upwards [h] with Z hZ
        change Unitary.argSelfAdjoint (levelFieldN A L N K (twistField W Z) K c *
          (levelFieldN A L N K W K c)⁻¹) = Z c
        rw [levelFieldN_self, levelFieldN_self, twistField, mul_inv_cancel_right,
          argSelfAdjoint_expUnitary hZ]
      rw [he.fderiv_eq, p.fderiv]
      exact hY c
    | of_succ j hj ih =>
      rw [towerBlockSumAverage_apply_of_lt F W hj]
      exact hstep j hj _ ih c
  · rw [towerBlockSumAverage_of_le F W (by omega), ContinuousLinearMap.coe_coe,
      towerAverageDeriv_apply_eq_fderiv_apply]
    have h : ¬ i < K + 1 := by omega
    simp only [levelCoord, levelCoordOfTower, levelFieldN, dite_eq_right h, fderiv_const_apply]
    exact 𝔤.zero_mem

/-- For the full self-adjoint submodule no input membership hypothesis is needed. -/
theorem towerBlockSumAverage_mem_selfAdjoint (i : ℕ) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerBlockSumAverage F W i Y c : A) ∈ selfAdjoint.submodule ℝ A :=
  (towerBlockSumAverage F W i Y c).2

end LatticeGauge
