/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis

/-!
# Cell volume in the normaliser equation

The scalar operator reads sums over cells. The physical average acts on gauge
functions by means. Intertwining through an ambient linear map makes the
conversion valid also for coordinates of a proper colour space.
-/

@[expose] public section

open Finset Matrix ScaledSup

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- At every retained corner the matrix acts by the volume times the physical
mean in any intertwining coordinates. -/
theorem averageOn_mulVec_eq_smul_towerGaugeAverage
    (p : κ → A →L[ℂ] ℂ) (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hσ : ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p i (unitaryConj u y)) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p i y))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hg : IsMultiscaleGeometry L k Ω) (hk : k ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (q : CornerIndex L k Ω univ κ) :
    let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z σ)
    let i := K - layer k Ω q.1.1
    (averageOn univ L k Ω Q *ᵥ fun x ↦ p x.1.2 (ω x.1.1)) q =
      (layerScale L k Ω q.1.1 ^ Fintype.card ι) •
        p q.1.2 (towerGaugeAverage F U i ω (towerIndex L N K i q.1.1)) := by
  intro Q i
  let c := q.1.1
  let f : A →ₗ[ℝ] 𝔼 :=
    { toFun := fun x ↦ WithLp.toLp 2 fun a ↦ p a x
      map_add' := fun x y ↦ by ext a; simp
      map_smul' := fun t x ↦ by ext a; simp }
  have hj : layer k Ω c ≤ K := (layer_le k Ω c).trans hk
  have hcell (x : ι → ZMod (towerSize L N K)) :
      layerCorner L k Ω x = c ↔ towerIndex L N K i x = towerIndex L N K i c := by
    unfold i
    rw [layerCorner_eq_iff hg.one_le hg.nested hg.block q.2.1,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hj]
  have h := towerGaugeAverage_eq_sum_contourFrame σ f hσ hF U
    (Nat.sub_le K (layer k Ω c)) ω (towerIndex L N K i c)
  rw [Nat.sub_sub_self hj, ← smul_sum, mul_comm (Fintype.card ι), pow_mul] at h
  have hv : (layerScale L k Ω c ^ Fintype.card ι) ≠ 0 :=
    (pow_pos (layerScale_pos (NeZero.pos L) c) _).ne'
  have he := (eq_inv_smul_iff₀ hv).mp h
  rw [averageOn_univ_mulVec]
  change (Q *ᵥ fun x ↦ p x.2 (ω x.1)) (c, q.1.2) = _
  rw [cellKernelMatrix_mulVec]
  refine Eq.trans ?_ (congrArg (fun z : 𝔼 ↦ z q.1.2) he.symm)
  exact congrArg (fun z : 𝔼 ↦ z q.1.2)
    (sum_congr (filter_congr fun x _ ↦ hcell x) fun _ _ ↦ rfl)

end LatticeGauge.Multiscale
