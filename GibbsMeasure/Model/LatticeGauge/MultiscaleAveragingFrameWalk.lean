/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkDistCorner

/-!
# The walk expansion of `G'` for a uniformly averaging frame family

The walk expansion (3.90) of T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, with
the bounds (3.94) (`MultiscaleGreenWalkDecay.lean`, `MultiscaleGreenWalkCover.lean`,
`MultiscaleGreenWalkDist.lean`, `MultiscaleGreenWalkDistCorner.lean`, at the family `𝒟` of p. 408
with the corrected cutoffs `coverCutoff` and the corrected localisation `Ω_n ∩ B_n`), restated for
the kernel `fun b z ↦ Φ (layer k Ω b) z` of any frame read at the layer and for every uniformly
averaging frame family (`IsUniformAveragingFrame`); the carrier statements on `gaugeAverageKernel`
are derived at the frame `contourFrame` of the (0.4) instance (`example`s against `type_of%`).

* `Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp`: the walk expansion
  of `G'` with the exponential weight, from the bounds of the local propagators, for the kernel of
  any frame read at the layer and any unitary field;
* `Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp`: **(3.94)
  level-uniform, from local operators**, for the kernel of any frame read at the layer, with
  constants independent of the frame;
* `Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp`: every
  walk term decays in the distance relative to its walk, from the bounds of the local propagators,
  for the kernel of any frame read at the layer;
* `Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp`: the same,
  level-uniform, each walk bounded in the distance relative to the walk;
* `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff`: **(3.90) and (3.94) at
  the cubes of the print** for every uniformly averaging frame family;
* `IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`: the same, each
  walk bounded in the distance relative to the walk;
* `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner`: **(3.94)
  with the block points of the print**, the chain points at the cell corners in the cubes.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The walk expansion of `G'` with the exponential weight, from the bounds of the local
propagators, for a frame kernel read at the layer** (T. Bałaban, CMP 99 (1985), 389, (3.89)–(3.94);
the generic form of `Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp`): the
statement of the carrier with the kernels `fun b z ↦ Φ (layer k Ω b) z` and
`fun b z ↦ Φ (layer k Ω'ᵢ b) z` of an arbitrary frame `Φ` and an arbitrary unitary field `U` in the
places of the gauge average kernels of the contour choice `F` and of the field: `Δ'_a` is
invertible, `G'` is the absolutely convergent sum of the walk terms, and the walks are bounded in
the exponential weights of `Ω`. The carrier's proof; the row agreement on the supports of the
cutoffs is `Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq`. -/
theorem Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp
    {N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {I : Type*} [Fintype I] {Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom' : ∀ i, IsMultiscaleGeometry L k (Ω' i)) (hsub : ∀ i j, Ω' i j ⊆ Ω j)
    (S : I → Finset (ι → ZMod (towerSize L N K)))
    (hinv : ∀ i, IsUnit (multiscaleOperatorOn (S i) L k (Ω' i) U
      (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a))
    (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1)
    (hfS : ∀ i x, f i x ≠ 0 → x ∈ S i) (hf : ∀ i x, |f i x| ≤ 1)
    (hlay : ∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
      layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    {Nₚ Nₜ : ℕ} (hNₚ : ∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0)
    (hNₜ : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
      f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a x y = 0)
    {t c ε : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hc : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
            Subtype.val)) : ℝ) ≤ c)
    (hε : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) r.1 / layerScale L k (Ω' i) y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k (Ω' i) r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) : ℝ) ≤ ε)
    (hq : Nₜ * ε < 1) :
    IsUnit (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)) ∧
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)) : ℝ) ≤
        Nₚ * c / (1 - Nₜ * ε) ∧
      ∀ m : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (∑ ω : Fin (m + 1) → I, (walkProd (fun i ↦
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
            (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
                multiscaleOperator L k Ω U
                  (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω).map
            (‖·‖)) : ℝ) ≤ Nₚ * c * (Nₜ * ε) ^ m := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hρ : ∀ i (x y : ι → ZMod (towerSize L N K)),
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x y ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) x y :=
    fun i x y ↦ layerDist_le_layerDist_of_subset hL1 (hsub i) (torus_connected.preconnected x y)
  obtain ⟨hw0, hw, hw0', hw'⟩ := layerScale_exp_weights (κ := κ) (k := k) (Ω := Ω) hL0
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z) ht
  have hq' : (Nₜ : ℝ≥0) * ε.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hε0]
    push_cast
    exact hq
  have hrow : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a x y :=
    fun i x y hx ↦ Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq hgeom (hgeom' i) Φ
      U a (hlay i x.1 hx).1.symm y
  have hcol : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i y.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a x y := by
    intro i x y hy
    have hH : (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    have hH' : (multiscaleOperator L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    exact (hH.apply x y).symm.trans ((congrArg star (hrow i y x hy)).trans (hH'.apply x y))
  have hinv' : ∀ i, IsUnit ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
      (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _)
        Subtype.val) := hinv
  have hNP : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₚ ∧
      ∀ i ∉ s, ∀ y, (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₚ x.1
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    rw [cutoffDiagonal, mul_diagonal, diagonal_mul, h0 i hi, Complex.ofReal_zero, zero_mul,
      zero_mul]
  have hNT : ∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧
      ∀ i ∉ s, ∀ y, (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) x y = 0 := by
    intro x
    obtain ⟨s, hs, h0⟩ := hNₜ x
    refine ⟨s, hs, fun i hi y ↦ ?_⟩
    obtain ⟨hx, hA0⟩ := h0 i hi
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_eq_zero fun z _ ↦ ?_
    rw [cutoffDiagonal, lie_diagonal_apply, hx, Complex.ofReal_zero, zero_mul, zero_sub]
    by_cases hz : f i z.1 = 0
    · rw [hz, Complex.ofReal_zero, mul_zero, neg_zero, zero_mul]
    · have h0z : multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a x z = 0 :=
        (hcol i x z hz).symm.trans (hA0 z hz)
      rw [h0z, zero_mul, neg_zero, zero_mul]
  have hC : ∀ i, weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤ c.toNNReal :=
    fun i ↦ (weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq (hf i)
      (fun x hx ↦ (hlay i x hx).1) (hρ i) ht _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]
        exact hc i)
  have hE : ∀ i, weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
      (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ≤
      ε.toNNReal :=
    fun i ↦ (weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq hgeom (hgeom' i) U _ a
      (hlay i) (hρ i) ht _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε0]
        exact hε i)
  obtain ⟨h1, h2, h3⟩ :=
    Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul
    (p := fun i (x : (ι → ZMod (towerSize L N K)) × κ) ↦ x.1 ∈ S i) hw0 hw hw0' hw' _ _ hinv'
    (fun i x ↦ f i x.1) (fun x ↦ hpart x.1) (fun i x hx ↦ hfS i x.1 hx) hrow hcol hNP hNT hC hE
    hq'
  refine ⟨h1, h2, ?_, fun m ↦ ?_⟩
  · have h4 := NNReal.coe_le_coe.2 h3
    rw [NNReal.coe_div, NNReal.coe_sub hq'.le, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
    push_cast at h4
    exact h4
  · have hlie : ∀ i, ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ =
        ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ :=
      fun i ↦ lie_cutoffDiagonal_eq_of_apply_eq (hrow i) (hcol i)
    have hT : weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (∑ i, (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k Ω U
              (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)).map (‖·‖)) ≤
        Nₜ * ε.toNNReal :=
      weightedRowNorm_sum_map_norm_le_of_card_le (fun x ↦ by simpa only [hlie] using hNT x)
        (fun i ↦ by rw [hlie]; exact hE i)
    have hP := weightedRowNorm_sum_map_norm_le_of_card_le hNP hC
    have hW := weightedRowNorm_sum_map_norm_mul_walkProd_le hw' 1
      (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
      (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
        chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) m
    simp only [Matrix.one_mul] at hW
    have h4 := NNReal.coe_le_coe.2 (hW.trans (mul_le_mul' hP (pow_le_pow_left₀ zero_le hT m)))
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
    push_cast at h4
    exact h4

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **(3.94) level-uniform, from local operators, for a frame kernel read at the layer**
(T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, (3.89)–(3.94); the generic form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp`): for `L ≥ 2`,
`a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a rate `t₀ > 0`, a
separation `ϱ₀` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ` only, such
that the statement of the carrier holds with the kernels `fun b z ↦ Φ (layer k Ω b) z` and
`fun b z ↦ Φ (layer k Ω'ᵢ b) z` of an arbitrary frame `Φ` (quantified after the geometry) in the
places of the gauge average kernels: the constants do not depend on the frame. The carrier's
proof, with `Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp`. -/
theorem Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp
    [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      ∀ (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (I : Type*) [Fintype I] (Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K)))
        (S : I → Finset (ι → ZMod (towerSize L N K))) (δ α : I → ℝ)
        (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (ε₁ ε₂ ε₃ : ℝ) (Nₚ Nₜ : ℕ),
      (∀ i, IsMultiscaleGeometry L k (Ω' i)) → (∀ i j, Ω' i j ⊆ Ω j) →
      (∀ i j, 1 ≤ j → j < k → ∀ x ∉ Ω' i j, ∀ y ∈ Ω' i (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, ∀ x ∉ S i, ∀ y ∈ Ω' i 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, IsAveragingKernel o L k (Ω' i) U (fun b z ↦ Φ (layer k (Ω' i) b) z) (δ i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsCellAverage L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a γ) →
      (∀ i, 0 ≤ α i) → (∀ i, α i + δ i ≤ α₀) →
      (∀ i, ∀ x ∈ Ω' i 1, ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α i / (L : ℝ) ^ layer k (Ω' i) x) ∧
        ∀ z, torusDist x z ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α i / ((L : ℝ) ^ layer k (Ω' i) x) ^ 2) →
      (∀ x, ∑ i, f i x ^ 2 = 1) → (∀ i x, f i x ≠ 0 → x ∈ S i) → (∀ i x, |f i x| ≤ 1) →
      (∀ i x μ, |f i (x + Pi.single μ 1) - f i x| ≤ ε₁ / layerScale L k (Ω' i) x) →
      (∀ i x, |∑ μ, (f i (x + Pi.single μ 1) + f i (x - Pi.single μ 1) - 2 * f i x)| ≤
        ε₂ / layerScale L k (Ω' i) x ^ 2) →
      (∀ i x y, layerCorner L k (Ω' i) x = layerCorner L k (Ω' i) y → |f i x - f i y| ≤ ε₃) →
      (∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
        layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
        layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1)) →
      (∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0) →
      (∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
        f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a x y = 0) →
      Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 →
      IsUnit (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (Ring.inverse (multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)) : ℝ) ≤
        Nₚ * (B * Real.sqrt (Fintype.card κ)) /
          (1 - Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ∧
      ∀ m : ℕ, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω r.1 y.1),
            mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
          (∑ ω : Fin (m + 1) → I, (walkProd (fun i ↦
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
            (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
                multiscaleOperator L k Ω U
                  (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
              chartInverse (ofInjOn
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
                Subtype.val_injective.injOn)
                ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                  (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                  Subtype.val) *
              cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω).map
            (‖·‖)) : ℝ) ≤
        Nₚ * (B * Real.sqrt (Fintype.card κ)) *
          (Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ)))) ^ m := by
  obtain ⟨B₁, t₁, ϱ₁, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱ₂, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  refine ⟨max B₁ B₂, min t₁ t₂, max ϱ₁ ϱ₂, min α₁ α₂, le_max_of_le_left hB₁, lt_min ht₁ ht₂,
    lt_min hα₁ hα₂, fun N K _ k Ω hgeom Φ o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ hgeom' hsub
      hsep hS hM hδ hQ hα hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ hq ↦ ?_⟩
  have hL0 : 0 < L := by omega
  -- the family is not empty, and the cutoff constants are nonnegative
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have h0 := hpart 0
    simp at h0
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (hf₁ i₀ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (layerScale_pos hL0 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (hf₂ i₀ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (layerScale_pos hL0 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (hf₃ i₀ 0 0 rfl)
  have hcoef : 0 ≤ Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂) (mul_nonneg ha.le hε₃)
  have hBm : 0 ≤ max B₁ B₂ * Real.sqrt (Fintype.card κ) :=
    mul_nonneg (le_max_of_le_left hB₁) (Real.sqrt_nonneg _)
  have key := fun (t : ℝ) (ht : 0 ≤ t) (htt : t ≤ min t₁ t₂) ↦
    Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp hgeom Φ U a hgeom'
    hsub S (fun i ↦ isUnit_multiscaleOperatorOn (hgeom' i) ha.le hγ (hQ i) (S i)) f hpart hfS hf
    hlay
    hNₚ hNₜ ht hBm (mul_nonneg hcoef hBm)
    (fun i ↦ (h₁ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_left _ _)) (hloc i) t ht
      (htt.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
    (fun i ↦ (h₂ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_right _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_right _ _)) (hloc i) t ht
      (htt.trans (min_le_right _ _)) (f i) ε₁ ε₂ ε₃ (hf i) (hf₁ i) (hf₂ i) (hf₃ i)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hcoef)) hq
  obtain ⟨h1, h2, -, -⟩ := key 0 le_rfl (le_min ht₁.le ht₂.le)
  exact ⟨h1, h2, fun t ht htt ↦ (key t ht htt).2.2⟩

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **Each walk term of `G'` decays in the distance relative to its walk, from the bounds of the
local propagators, for a frame kernel read at the layer** (T. Bałaban, CMP 99 (1985), 389,
(3.91)–(3.94), Corollary 3.8; the generic form of
`Multiscale.weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp`): the statement of
the carrier with the kernels `fun b z ↦ Φ (layer k Ω b) z` and `fun b z ↦ Φ (layer k Ω'ᵢ b) z` of
an arbitrary frame `Φ` and an arbitrary unitary field `U` in the places of the gauge average
kernels: every walk term satisfies `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ c εⁿ`. The carrier's
proof; the row agreement on the supports of the cutoffs is
`Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq`. -/
theorem Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp
    {N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {I : Type*} {Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom' : ∀ i, IsMultiscaleGeometry L k (Ω' i)) (hsub : ∀ i j, Ω' i j ⊆ Ω j)
    (S : I → Finset (ι → ZMod (towerSize L N K)))
    (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hlay : ∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
      layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    (X : I → Set (ι → ZMod (towerSize L N K))) (hX : ∀ i x, f i x ≠ 0 → x ∈ X i)
    (hXA : ∀ i (z u : (ι → ZMod (towerSize L N K)) × κ), f i u.1 ≠ 0 →
      multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a z u ≠ 0 → z.1 ∈ X i)
    {t c ε : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hc : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
            Subtype.val)) : ℝ) ≤ c)
    (hε : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) r.1 / layerScale L k (Ω' i) y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k (Ω' i) r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
              Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) : ℝ) ≤ ε)
    {n : ℕ} (ω : Fin (n + 1) → I) :
    (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω) X
          ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω)
      : ℝ) ≤ c * ε ^ n := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : 0 < L := hgeom.one_le
  set ρΩ := layerDist (addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω with hρΩ
  have hρ0 : ∀ x y : ι → ZMod (towerSize L N K), 0 ≤ ρΩ x y :=
    fun x y ↦ layerDist_nonneg (Nat.cast_nonneg L) x y
  have hρ : ∀ i (x y : ι → ZMod (towerSize L N K)), ρΩ x y ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) x y :=
    fun i x y ↦ layerDist_le_layerDist_of_subset hL1 (hsub i) (torus_connected.preconnected x y)
  have hℓ : ∀ y : ι → ZMod (towerSize L N K), 0 < layerScale L k Ω y :=
    fun y ↦ layerScale_pos hL0 y
  have hrow : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a x y :=
    fun i x y hx ↦ Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq hgeom (hgeom' i) Φ
      U a (hlay i x.1 hx).1.symm y
  have hcol : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i y.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a x y := by
    intro i x y hy
    have hH : (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    have hH' : (multiscaleOperator L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    exact (hH.apply x y).symm.trans ((congrArg star (hrow i y x hy)).trans (hH'.apply x y))
  have hlie : ∀ i, ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ =
        ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a⁆ :=
    fun i ↦ lie_cutoffDiagonal_eq_of_apply_eq (hrow i) (hcol i)
  let P : I → Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ :=
    (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
  let T : I → Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ :=
    (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
  -- the rows of the defects lie in the sets `X i`
  have hTrow : ∀ i (z y : (ι → ZMod (towerSize L N K)) × κ), T i z y ≠ 0 → z.1 ∈ X i := by
    intro i z y h
    by_contra hz
    refine h ?_
    simp only [T]
    rw [Matrix.mul_assoc, cutoffDiagonal]
    refine lie_diagonal_mul_apply_eq_zero ?_ (fun u hu ↦ ?_) _ y
    · have h0 : f i z.1 = 0 := by
        by_contra h0
        exact hz (hX i z.1 h0)
      simp [h0]
    · by_contra hA
      exact hz (hXA i z u (fun h0 ↦ hu (by simp [h0])) hA)
  -- the polynomial parts of the weights
  let w₀ : (ι → ZMod (towerSize L N K)) × κ → (ι → ZMod (towerSize L N K)) × κ → ℝ≥0 :=
    fun _ y ↦ ⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩
  let w : (ι → ZMod (towerSize L N K)) × κ → (ι → ZMod (towerSize L N K)) × κ → ℝ≥0 :=
    fun r y ↦ ⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩
  have hw₀ : ∀ x y z, w₀ x z ≤ w₀ x y * w y z := fun x y z ↦ by
    refine le_of_eq (NNReal.eq ?_)
    change (layerScale L k Ω z.1 ^ 2)⁻¹ =
      (layerScale L k Ω y.1 ^ 2)⁻¹ * (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2
    rw [div_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hℓ y.1).ne'), one_div]
  have hw : ∀ x y z, w x z ≤ w x y * w y z := fun x y z ↦ by
    refine le_of_eq (NNReal.eq ?_)
    change (layerScale L k Ω x.1 / layerScale L k Ω z.1) ^ 2 =
      (layerScale L k Ω x.1 / layerScale L k Ω y.1) ^ 2 *
        (layerScale L k Ω y.1 / layerScale L k Ω z.1) ^ 2
    rw [← mul_pow, div_mul_div_cancel₀ (hℓ y.1).ne']
  -- the per-cube bounds in the weights of `Ω`
  have heP : (fun r y ↦ w₀ r y * expWeight t
      (fun a b : (ι → ZMod (towerSize L N K)) × κ ↦ ρΩ (Prod.fst a) (Prod.fst b)) r y) =
      fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρΩ r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) := by
    funext r y
    refine NNReal.eq ?_
    change (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρΩ r.1 y.1) =
      (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * ρΩ r.1 y.1)
    rfl
  have heT : (fun r y ↦ w r y * expWeight t
      (fun a b : (ι → ZMod (towerSize L N K)) × κ ↦ ρΩ (Prod.fst a) (Prod.fst b)) r y) =
      fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρΩ r.1 y.1),
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0) := by
    funext r y
    refine NNReal.eq ?_
    change (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρΩ r.1 y.1) =
      (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * ρΩ r.1 y.1)
    rfl
  have hP : ∀ i, weightedRowNorm (fun r y ↦ w₀ r y * expWeight t
      (fun a b : (ι → ZMod (towerSize L N K)) × κ ↦ ρΩ (Prod.fst a) (Prod.fst b)) r y) (P i) ≤
      c.toNNReal := fun i ↦
    (congrArg (fun v ↦ weightedRowNorm v (P i)) heP).trans_le
      ((weightedRowNorm_cutoffDiagonal_mul_mul_exp_le_of_layer_eq (hf i)
        (fun x hx ↦ (hlay i x hx).1) (hρ i) ht _).trans (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]
          exact hc i))
  have hT : ∀ i, weightedRowNorm (fun r y ↦ w r y * expWeight t
      (fun a b : (ι → ZMod (towerSize L N K)) × κ ↦ ρΩ (Prod.fst a) (Prod.fst b)) r y) (T i) ≤
      ε.toNNReal := fun i ↦ by
    refine (congrArg (fun v ↦ weightedRowNorm v (T i)) heT).trans_le ?_
    simp only [T]
    rw [hlie i]
    exact (weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq hgeom (hgeom' i) U _ a
      (hlay i) (hρ i) ht _).trans (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hε0]
        exact hε i)
  have key := Matrix.weightedRowNorm_walkProd_le_walkDist Prod.fst hρ0 hTrow hw ht hT hw₀ hP ω
  have heW : (fun r y ↦ w₀ r y * expWeight t
      (fun a b : (ι → ZMod (towerSize L N K)) × κ ↦ walkDist ρΩ X ω (Prod.fst a) (Prod.fst b))
        r y) =
      fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist ρΩ X ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0) := by
    funext r y
    refine NNReal.eq ?_
    change (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist ρΩ X ω r.1 y.1) =
      (layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist ρΩ X ω r.1 y.1)
    rfl
  have key' := (congrArg (fun v ↦ weightedRowNorm v (walkProd P T ω)) heW).symm.trans_le key
  have h4 := NNReal.coe_le_coe.2 key'
  rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hc0, Real.coe_toNNReal _ hε0] at h4
  exact h4

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **(3.94) level-uniform, from local operators, each walk bounded in the distance relative to
the walk, for a frame kernel read at the layer** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and
Corollary 3.8, (3.89)–(3.94); the generic form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp`): for
`L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a rate
`t₀ > 0`, a separation `ϱ₀` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ`
only, such that the statement of the carrier holds with the kernels `fun b z ↦ Φ (layer k Ω b) z`
and `fun b z ↦ Φ (layer k Ω'ᵢ b) z` of an arbitrary frame `Φ` (quantified after the geometry) in
the places of the gauge average kernels. The carrier's proof, with
`Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp` and
`Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp`. -/
theorem Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp
    [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      ∀ (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (I : Type*) [Fintype I] (Ω' : I → ℕ → Finset (ι → ZMod (towerSize L N K)))
        (S : I → Finset (ι → ZMod (towerSize L N K))) (δ α : I → ℝ)
        (f : I → (ι → ZMod (towerSize L N K)) → ℝ) (ε₁ ε₂ ε₃ : ℝ) (Nₚ Nₜ : ℕ),
      (∀ i, IsMultiscaleGeometry L k (Ω' i)) → (∀ i j, Ω' i j ⊆ Ω j) →
      (∀ i j, 1 ≤ j → j < k → ∀ x ∉ Ω' i j, ∀ y ∈ Ω' i (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, ∀ x ∉ S i, ∀ y ∈ Ω' i 1, ϱ₀ < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      (∀ i, IsAveragingKernel o L k (Ω' i) U (fun b z ↦ Φ (layer k (Ω' i) b) z) (δ i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsCellAverage L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (fun b z ↦ Φ (layer k (Ω' i) b) z)) a γ) →
      (∀ i, 0 ≤ α i) → (∀ i, α i + δ i ≤ α₀) →
      (∀ i, ∀ x ∈ Ω' i 1, ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α i / (L : ℝ) ^ layer k (Ω' i) x) ∧
        ∀ z, torusDist x z ≤
            3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k (Ω' i) x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α i / ((L : ℝ) ^ layer k (Ω' i) x) ^ 2) →
      (∀ x, ∑ i, f i x ^ 2 = 1) → (∀ i x, f i x ≠ 0 → x ∈ S i) → (∀ i x, |f i x| ≤ 1) →
      (∀ i x μ, |f i (x + Pi.single μ 1) - f i x| ≤ ε₁ / layerScale L k (Ω' i) x) →
      (∀ i x, |∑ μ, (f i (x + Pi.single μ 1) + f i (x - Pi.single μ 1) - 2 * f i x)| ≤
        ε₂ / layerScale L k (Ω' i) x ^ 2) →
      (∀ i x y, layerCorner L k (Ω' i) x = layerCorner L k (Ω' i) y → |f i x - f i y| ≤ ε₃) →
      (∀ i x, f i x ≠ 0 → layer k (Ω' i) x = layer k Ω x ∧ ∀ μ,
        layer k (Ω' i) (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
        layer k (Ω' i) (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1)) →
      (∀ x, ∃ s : Finset I, s.card ≤ Nₚ ∧ ∀ i ∉ s, f i x = 0) →
      (∀ x : (ι → ZMod (towerSize L N K)) × κ, ∃ s : Finset I, s.card ≤ Nₜ ∧ ∀ i ∉ s,
        f i x.1 = 0 ∧ ∀ y : (ι → ZMod (towerSize L N K)) × κ, f i y.1 ≠ 0 →
          multiscaleOperator L k Ω U
            (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a x y = 0) →
      ∀ X : I → Set (ι → ZMod (towerSize L N K)), (∀ i x, f i x ≠ 0 → x ∈ X i) →
      (∀ i (z u : (ι → ZMod (towerSize L N K)) × κ), f i u.1 ≠ 0 →
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a z u ≠ 0 → z.1 ∈ X i) →
      Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 →
      IsUnit (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin (n + 1) → I),
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω) X
          ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (fun b z ↦ Φ (layer k (Ω' i) b) z)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω) : ℝ) ≤
        B * Real.sqrt (Fintype.card κ) *
          ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
            (B * Real.sqrt (Fintype.card κ))) ^ n := by
  obtain ⟨B₁, t₁, ϱ₁, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱ₂, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  refine ⟨max B₁ B₂, min t₁ t₂, max ϱ₁ ϱ₂, min α₁ α₂, le_max_of_le_left hB₁, lt_min ht₁ ht₂,
    lt_min hα₁ hα₂, fun N K _ k Ω hgeom Φ o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ hgeom' hsub
      hsep hS hM hδ hQ hα hαδ hloc hpart hfS hf hf₁ hf₂ hf₃ hlay hNₚ hNₜ X hX hXA hq ↦ ?_⟩
  have hL0 : 0 < L := by omega
  -- the family is not empty, and the cutoff constants are nonnegative
  obtain ⟨i₀⟩ : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    have h0 := hpart 0
    simp at h0
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (hf₁ i₀ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (layerScale_pos hL0 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (hf₂ i₀ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (layerScale_pos hL0 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (hf₃ i₀ 0 0 rfl)
  have hcoef : 0 ≤ Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂) (mul_nonneg ha.le hε₃)
  have hBm : 0 ≤ max B₁ B₂ * Real.sqrt (Fintype.card κ) :=
    mul_nonneg (le_max_of_le_left hB₁) (Real.sqrt_nonneg _)
  have hc' := fun (t : ℝ) (ht : 0 ≤ t) (htt : t ≤ min t₁ t₂) ↦
    (fun i ↦ (h₁ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_left _ _)) (hloc i) t ht
      (htt.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (Real.sqrt_nonneg _)))
  have hε' := fun (t : ℝ) (ht : 0 ≤ t) (htt : t ≤ min t₁ t₂) ↦
    (fun i ↦ (h₂ (towerSize L N K) k (Ω' i) (hgeom' i)
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (hsep i j hj hjk x hx y hy)) (S i)
      (fun x hx y hy ↦ lt_of_le_of_lt (le_max_right _ _) (hS i x hx y hy)) o ho ho' U _ (δ i)
      (hM i) (hδ i) (hQ i) (α i) (hα i) ((hαδ i).trans (min_le_right _ _)) (hloc i) t ht
      (htt.trans (min_le_right _ _)) (f i) ε₁ ε₂ ε₃ (hf i) (hf₁ i) (hf₂ i) (hf₃ i)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (Real.sqrt_nonneg _)) hcoef))
  have key := fun (t : ℝ) (ht : 0 ≤ t) (htt : t ≤ min t₁ t₂) ↦
    Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp hgeom Φ U a hgeom'
    hsub S (fun i ↦ isUnit_multiscaleOperatorOn (hgeom' i) ha.le hγ (hQ i) (S i)) f hpart hfS hf
    hlay
    hNₚ hNₜ ht hBm (mul_nonneg hcoef hBm) (hc' t ht htt) (hε' t ht htt) hq
  obtain ⟨h1, h2, -, -⟩ := key 0 le_rfl (le_min ht₁.le ht₂.le)
  exact ⟨h1, h2, fun t ht htt n ω ↦
    Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp hgeom Φ U
      a hgeom' hsub S f hf hlay X hX hXA ht hBm (mul_nonneg hcoef hBm) (hc' t ht htt)
      (hε' t ht htt) ω⟩

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **(3.90) and (3.94) at the cubes of the print, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, at the family `𝒟` of p. 408 with
the corrected cutoffs and localisation; the abstract form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff`, the plaquette class in the place of
(3.35)): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `B₀ ≥ 0`, a rate `t₀ > 0`, `C ≥ 0`,
`ε₀ > 0`, a separation `ϱc` and `ν₀` such that, under the hypotheses of the carrier statement and
`Ng ≤ L N`, for the operator `Δ'_a` of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U`:
`Δ'_a` is invertible, `G'` is the absolutely convergent sum over the walks of cubes of `𝒟` of
`h_□₀ G'_□₀ h_□₀ K(h_□₁) G'_□₁ h_□₁ ⋯` (the local propagators of the kernels of `Φ` on the localized
sequences), `∑_y ℓ(y)⁻² e^{t ρ(x, y)} |G'(x, y)| ≤ 2 · 3 · 2^d B₀ √m` for `0 ≤ t ≤ t₀`, and the
walks of length `n` contribute at most `3 · 2^d B₀ √m (C / M)ⁿ`. The carrier's proof: the family's
averaging error `C₀ ε` in the place of `gaugeAverageConst d L² ε`, the local gauge
`exists_local_gauge_of_norm_plaquette_le` of the represented field at the plaquette size `Cρ ε`, and
`Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ t₀ C ε₀ ϱc : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧ ∀ (N k M M₀ A : ℕ) [NeZero N]
      (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))), IsDomainSequence L N k M ϱ Ω → Ω 0 =
      univ → Ng ≤ L * N → 0 < k → 5 ≤ M → 5 * (Fintype.card ι * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱc ≤ M
      → ϱc ≤ 2 * A → 13 * Fintype.card ι * M * L < ϱ → M ∣ N → 2 * M ≤ N → M₀ ∣ N → M₀ * L ∣ M → M₀
      ∣ A → (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) → ν₀ * L ^ k ≤ towerSize L N k →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F → ∀ (o : List ι), o.Nodup → (∀
      μ, μ ∈ o) → ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, ‖((φ (plaquetteHolonomy (Pi.single ·
      1) U p) : unitary B) : B) - 1‖ ≤ ε / layerScale L k Ω p.site ^ 2) → IsUnit (multiscaleOperator
      L k Ω (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)
      ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι →
      ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)) ↦ walkProd (fun β ↦
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod
      (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun
      l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)) ∧ ∀ t
      : ℝ, 0 ≤ t → t ≤ t₀ → (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
      (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω r.1 y.1), mul_nonneg (inv_nonneg.2
      (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (Ring.inverse (multiscaleOperator L k Ω (fun l ↦ ρ
      (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)) : ℝ) ≤ 2 * ((3 *
      2 ^ Fintype.card ι : ℕ) * (B₀ * Real.sqrt (Fintype.card κ))) ∧ ∀ n : ℕ, (weightedRowNorm (fun
      r y : (ι → ZMod (towerSize L N k)) × κ ↦ (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t *
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L
      : ℝ) k Ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (∑ ω :
      Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2
      ∈ coverCentres L N k M Ω β.1), (walkProd (fun β ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize
      L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x
      : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A
      β.1.1 0 : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 0)} → _) univ
      Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) (fun l
      ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
      A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U
      (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize
      L N k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val Subtype.val) *
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M
      Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω
      (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι →
      ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
      0 : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 0)} → _) univ
      Subtype.val_injective.injOn) ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) (fun l
      ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M
      A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U
      (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize
      L N k))) (2 * patchRadius L M A β.1.1 n)) b) z)) a).submatrix Subtype.val Subtype.val) *
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1)) ω).map (‖·‖)) : ℝ) ≤ (3 * 2 ^ Fintype.card ι : ℕ) * (B₀ * Real.sqrt (Fintype.card κ)) *
      (C / M) ^ n := by
  classical
  have hL1' : 1 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1' (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, hT⟩ :=
    Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp (ι := ι)
      (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverCutoff_cutoff_bounds (ι := ι)
  have hBm : 0 ≤ B₀ * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B₀, t₀, (3 * 2 ^ Fintype.card ι : ℕ) * X * (B₀ * Real.sqrt (Fintype.card κ)),
    min ε₁ (min (εg / (Cρ + 1)) (α₀ / (Cg * Cρ + C₀ + 1))),
    max ϱ₀ (max ϱ₁ ϱg), νg, hB, ht₀, by positivity,
    lt_min hε₁ (lt_min (div_pos hεg (by positivity)) (div_pos hα₀ (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N hM₀M hM₀A hmarg hν F hF o
      ho ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hεc' : ε ≤ ε₁ := hεε₀.trans (min_le_left _ _)
  have hεg0 : ε ≤ εg / (Cρ + 1) := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCε : 0 ≤ Cρ * ε := mul_nonneg hCρ hε
  have hεg' : Cρ * ε ≤ εg := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1 hεg0
    linarith only [h1, hε]
  have hεα : ε ≤ α₀ / (Cg * Cρ + C₀ + 1) :=
    hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhol : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := fun p ↦ by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
  have h1L : (1 : ℝ) ≤ 13 * Fintype.card ι * L :=
    calc (1 : ℝ) ≤ 13 * 1 * 1 := by norm_num
      _ ≤ 13 * Fintype.card ι * L := by gcongr
  have h13 : (M : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    calc (M : ℝ) = M * 1 := (mul_one _).symm
      _ ≤ M * (13 * Fintype.card ι * L) := mul_le_mul_of_nonneg_left h1L hM0.le
      _ = 13 * Fintype.card ι * M * L := by ring
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hmin : max ϱ₀ (max ϱ₁ ϱg) ≤ min ϱ (min (2 * A) M) :=
    le_min (by linarith) (le_min hϱA hϱM)
  have hϱ8 : 8 * Fintype.card ι * M ≤ ϱ * L :=
    calc (8 * Fintype.card ι * M : ℝ) ≤ 13 * Fintype.card ι * M := by
          have : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
          linarith
      _ ≤ 13 * Fintype.card ι * M * L := le_mul_of_one_le_right (by positivity) hLR
      _ ≤ ϱ := hϱ.le
      _ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
  have hpart := hΩ.sum_coverCutoff_sq_coe (by omega) hMN hN h0
  have hcount := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ hML h0
  -- the cubes of `𝒟` and their localized sequences
  have hDk : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.1 ≤ k := fun β ↦
    Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 β.2).1).1)
  have hDc : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦
    (mem_filter.1 β.2).2
  have hDS : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M))
      fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 n) := fun β ↦
    isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDc β)).1
      (hmarg _ (hDk β))
  have hsepX : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (ϱX : ℝ), ϱX ≤ max ϱ₀ (max ϱ₁ ϱg) → ∀ j, 1 ≤ j →
      j < k → ∀ x ∉ Ω j ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 j : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 j),
      ∀ y ∈ Ω (j + 1) ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 (j + 1) : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 (j + 1)),
      ϱX * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun β ϱX hXϱ j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (hXϱ.trans hmin) (by positivity)) ((hDS β).separated_of_one_le j hj hjk x hx y hy)
  have hUβ : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hUVβ : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦ by
    rw [hhol p, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hUβ β p) hCρ)
  have hdist1 : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist x (x + Pi.single μ 1) ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist]
      exact (dist_add_single_le_one x μ).trans (by norm_num)
  have hdist1' : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist (x + Pi.single μ 1) x ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist, SimpleGraph.dist_comm, ← torusNatDist_eq_dist]
      exact hdist1 x μ
  -- the defect bound
  have hY : Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M :=
    div_le_div_of_nonneg_left (by positivity) hM0 (le_self_pow₀ hMR (by norm_num))
  have hle : (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) ≤ X / M := by
    have e : X / M = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
        Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M)) :=
      by rw [hX]; ring
    rw [e]
    linarith
  have hNε : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B₀ * Real.sqrt (Fintype.card κ))) ≤
      (3 * 2 ^ Fintype.card ι : ℕ) * X * (B₀ * Real.sqrt (Fintype.card κ)) / M :=
    calc _ ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (X / M * (B₀ * Real.sqrt (Fintype.card κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hBm) (by positivity)
      _ = _ := by ring
  have hhalf : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B₀ * Real.sqrt (Fintype.card κ))) ≤
      1 / 2 := by
    refine hNε.trans ?_
    rw [div_le_iff₀ hM0]
    linarith
  have key := hT N k k Ω hΩ.isMultiscaleGeometry (Φ N k F U) o ho ho'
    (fun l ↦ ρ (φ (U l)))
    ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)
    (fun (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1)) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n))
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 0))
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      C₀ * ε)
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦ Cg * (Cρ * ε))
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2) (C₁ * L / M)
    (Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2) (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))
    (3 * 2 ^ Fintype.card ι) (3 * 2 ^ Fintype.card ι)
    (fun β ↦ (hDS β).isMultiscaleGeometry) (fun _ _ ↦ inter_subset_left)
    (fun β ↦ hsepX β ϱ₀ (le_max_left _ _))
    (fun β x hx y hy ↦ by
      have h := (hDS β).separated 0 hk x hx y hy
      simp only [pow_zero, mul_one] at h
      exact lt_of_le_of_lt ((le_max_left _ _).trans hmin) h)
    (fun β ↦ (hΦ N k k _ (hDS β).isMultiscaleGeometry le_rfl hNg
      (hsepX β ϱ₁ ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).1)
    (fun _ ↦ mul_nonneg hC₀ hε)
    (fun β ↦ (hΦ N k k _ (hDS β).isMultiscaleGeometry le_rfl hNg
      (hsepX β ϱ₁ ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).2)
    (fun _ ↦ mul_nonneg hCg hCε)
    (fun _ ↦ by
      have hpos : (0 : ℝ) < Cg * Cρ + C₀ + 1 := by positivity
      have h1 := (le_div_iff₀ hpos).1 hεα
      linarith only [h1, hε])
    (fun β x _ ↦ by
      obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k _ (hDS β).isMultiscaleGeometry.nested
        (hsepX β ϱg ((le_max_right _ _).trans (le_max_right _ _))) hν (fun l ↦ ρ (φ (U l)))
        (Cρ * ε) hCε hεg' (hUVβ β) x
      exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩)
    (fun x ↦ (hpart x).1)
    (fun β x hx ↦ mem_inter.2 ⟨by rw [h0]; exact mem_univ x,
      (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).1⟩)
    (fun β x ↦ (hpart x).2 β)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.2)
    (fun β x hx ↦ (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).2)
    (fun x ↦ (hcount x).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ hs.2 β hβ x (Or.inl rfl)⟩)
    (fun x ↦ (hcount x.1).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ ⟨hs.2 β hβ x.1 (Or.inl rfl),
      fun y hy ↦ by
        by_contra hA
        rcases layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
            (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) a hA with hc | ⟨μ, hμ | hμ⟩
        · exact hy (hs.2 β hβ y.1 (Or.inl hc.symm))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1 y.1 μ)))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1' x.1 μ)))⟩⟩)
    (hhalf.trans_lt (by norm_num))
  have hNB : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (B₀ * Real.sqrt (Fintype.card κ)) :=
    mul_nonneg (Nat.cast_nonneg _) hBm
  have hNε0 : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) *
          (B₀ * Real.sqrt (Fintype.card κ))) := by
    positivity
  refine ⟨key.1, key.2.1, fun t ht htt ↦ ⟨(key.2.2 t ht htt).1.trans ?_,
    fun n ↦ ((key.2.2 t ht htt).2 n).trans ?_⟩⟩
  · refine (div_le_div_of_nonneg_left (c := 1 / 2) hNB (by norm_num) (by linarith)).trans_eq ?_
    ring
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNε0 hNε n) hNB

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **(3.90) and (3.94) at the cubes of the print, each walk bounded in the distance relative to
the walk, for every uniformly averaging frame family** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7
and Corollary 3.8, (3.91)–(3.94); the abstract form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`, the plaquette class in the
place of (3.35)): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `B₀ ≥ 0`, a rate
`t₀ > 0`, `C ≥ 0`, `ε₀ > 0`, a separation `ϱc` and `ν₀` such that, under the hypotheses of the
carrier statement and `Ng ≤ L N`, for the operator `Δ'_a` of the kernel of `Φ` at the represented
field `ρ ∘ φ ∘ U`: `Δ'_a` is invertible, `G'` is the absolutely convergent sum of the walk terms
over the cubes of `𝒟`, and for `0 ≤ t ≤ t₀` every walk `ω` of length `n` satisfies
`∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ B₀ √m (C / M)ⁿ`, `d` the distance (3.93) relative to
the walk with the chain points in the cubes of the walk. The carrier's proof: the family's
averaging error `C₀ ε` in the place of `gaugeAverageConst d L² ε`, the local gauge
`exists_local_gauge_of_norm_plaquette_le` of the represented field at the plaquette size `Cρ ε`, and
`Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ t₀ C ε₀ ϱc : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧ ∀ (N k M M₀ A : ℕ) [NeZero N]
      (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))), IsDomainSequence L N k M ϱ Ω → Ω 0 =
      univ → Ng ≤ L * N → 0 < k → 5 ≤ M → 5 * (Fintype.card ι * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱc ≤ M
      → ϱc ≤ 2 * A → 13 * Fintype.card ι * M * L < ϱ → M ∣ N → 2 * M ≤ N → M₀ ∣ N → M₀ * L ∣ M → M₀
      ∣ A → (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) → ν₀ * L ^ k ≤ towerSize L N k →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F → ∀ (o : List ι), o.Nodup → (∀
      μ, μ ∈ o) → ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, ‖((φ (plaquetteHolonomy (Pi.single ·
      1) U p) : unitary B) : B) - 1‖ ≤ ε / layerScale L k Ω p.site ^ 2) → IsUnit (multiscaleOperator
      L k Ω (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)
      ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι →
      ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)) ↦ walkProd (fun β ↦
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod
      (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun
      l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)) ∧ ∀ t
      : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ
      × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)), (weightedRowNorm (fun r y
      : (ι → ZMod (towerSize L N k)) × κ ↦ (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L
      : ℝ) k Ω) (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦ ((M * L ^ β.1.1 : ℕ) : ZMod
      (towerSize L N k))) (2 * (M * L ^ β.1.1)) : Set (ι → ZMod (towerSize L N k)))) ω r.1 y.1),
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod
      (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun
      l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ B₀ * Real.sqrt (Fintype.card κ) *
      (C / M) ^ n := by
  classical
  have hL1' : 1 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1' (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, hT⟩ :=
    Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp (ι := ι)
      (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverCutoff_cutoff_bounds (ι := ι)
  have hBm : 0 ≤ B₀ * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B₀, t₀, (3 * 2 ^ Fintype.card ι : ℕ) * X * (B₀ * Real.sqrt (Fintype.card κ)),
    min ε₁ (min (εg / (Cρ + 1)) (α₀ / (Cg * Cρ + C₀ + 1))),
    max ϱ₀ (max ϱ₁ ϱg), νg, hB, ht₀, by positivity,
    lt_min hε₁ (lt_min (div_pos hεg (by positivity)) (div_pos hα₀ (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N hM₀M hM₀A hmarg hν F hF o
      ho ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hεc' : ε ≤ ε₁ := hεε₀.trans (min_le_left _ _)
  have hεg0 : ε ≤ εg / (Cρ + 1) := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCε : 0 ≤ Cρ * ε := mul_nonneg hCρ hε
  have hεg' : Cρ * ε ≤ εg := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1 hεg0
    linarith only [h1, hε]
  have hεα : ε ≤ α₀ / (Cg * Cρ + C₀ + 1) :=
    hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhol : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := fun p ↦ by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
  have h1L : (1 : ℝ) ≤ 13 * Fintype.card ι * L :=
    calc (1 : ℝ) ≤ 13 * 1 * 1 := by norm_num
      _ ≤ 13 * Fintype.card ι * L := by gcongr
  have h13 : (M : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    calc (M : ℝ) = M * 1 := (mul_one _).symm
      _ ≤ M * (13 * Fintype.card ι * L) := mul_le_mul_of_nonneg_left h1L hM0.le
      _ = 13 * Fintype.card ι * M * L := by ring
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hmin : max ϱ₀ (max ϱ₁ ϱg) ≤ min ϱ (min (2 * A) M) :=
    le_min (by linarith) (le_min hϱA hϱM)
  have hϱ8 : 8 * Fintype.card ι * M ≤ ϱ * L :=
    calc (8 * Fintype.card ι * M : ℝ) ≤ 13 * Fintype.card ι * M := by
          have : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
          linarith
      _ ≤ 13 * Fintype.card ι * M * L := le_mul_of_one_le_right (by positivity) hLR
      _ ≤ ϱ := hϱ.le
      _ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
  have hpart := hΩ.sum_coverCutoff_sq_coe (by omega) hMN hN h0
  have hcount := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ hML h0
  -- the cubes of `𝒟` and their localized sequences
  have hDk : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.1 ≤ k := fun β ↦
    Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 β.2).1).1)
  have hDc : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦
    (mem_filter.1 β.2).2
  have hDS : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M))
      fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 n) := fun β ↦
    isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDc β)).1
      (hmarg _ (hDk β))
  have hsepX : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (ϱX : ℝ), ϱX ≤ max ϱ₀ (max ϱ₁ ϱg) → ∀ j, 1 ≤ j →
      j < k → ∀ x ∉ Ω j ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 j : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 j),
      ∀ y ∈ Ω (j + 1) ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 (j + 1) : ZMod (towerSize L N k)))
        (2 * patchRadius L M A β.1.1 (j + 1)),
      ϱX * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun β ϱX hXϱ j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (hXϱ.trans hmin) (by positivity)) ((hDS β).separated_of_one_le j hj hjk x hx y hy)
  have hUβ : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hUVβ : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦ by
    rw [hhol p, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hUβ β p) hCρ)
  have hdist1 : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist x (x + Pi.single μ 1) ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist]
      exact (dist_add_single_le_one x μ).trans (by norm_num)
  have hdist1' : ∀ (x : ι → ZMod (towerSize L N k)) μ, torusNatDist (x + Pi.single μ 1) x ≤ 2 :=
    fun x μ ↦ by
      rw [torusNatDist_eq_dist, SimpleGraph.dist_comm, ← torusNatDist_eq_dist]
      exact hdist1 x μ
  -- the defect bound
  have hY : Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M :=
    div_le_div_of_nonneg_left (by positivity) hM0 (le_self_pow₀ hMR (by norm_num))
  have hle : (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) ≤ X / M := by
    have e : X / M = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
        Fintype.card ι * C₂ * (L : ℝ) ^ 4 / M + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M)) :=
      by rw [hX]; ring
    rw [e]
    linarith
  have hNε : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B₀ * Real.sqrt (Fintype.card κ))) ≤
      (3 * 2 ^ Fintype.card ι : ℕ) * X * (B₀ * Real.sqrt (Fintype.card κ)) / M :=
    calc _ ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (X / M * (B₀ * Real.sqrt (Fintype.card κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hBm) (by positivity)
      _ = _ := by ring
  have hhalf : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B₀ * Real.sqrt (Fintype.card κ))) ≤
      1 / 2 := by
    refine hNε.trans ?_
    rw [div_le_iff₀ hM0]
    linarith
  have key := hT N k k Ω hΩ.isMultiscaleGeometry (Φ N k F U) o ho ho'
    (fun l ↦ ρ (φ (U l)))
    ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)
    (fun (β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1)) (n : ℕ) ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n))
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 0))
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      C₀ * ε)
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦ Cg * (Cρ * ε))
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2) (C₁ * L / M)
    (Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2) (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))
    (3 * 2 ^ Fintype.card ι) (3 * 2 ^ Fintype.card ι)
    (fun β ↦ (hDS β).isMultiscaleGeometry) (fun _ _ ↦ inter_subset_left)
    (fun β ↦ hsepX β ϱ₀ (le_max_left _ _))
    (fun β x hx y hy ↦ by
      have h := (hDS β).separated 0 hk x hx y hy
      simp only [pow_zero, mul_one] at h
      exact lt_of_le_of_lt ((le_max_left _ _).trans hmin) h)
    (fun β ↦ (hΦ N k k _ (hDS β).isMultiscaleGeometry le_rfl hNg
      (hsepX β ϱ₁ ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).1)
    (fun _ ↦ mul_nonneg hC₀ hε)
    (fun β ↦ (hΦ N k k _ (hDS β).isMultiscaleGeometry le_rfl hNg
      (hsepX β ϱ₁ ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).2)
    (fun _ ↦ mul_nonneg hCg hCε)
    (fun _ ↦ by
      have hpos : (0 : ℝ) < Cg * Cρ + C₀ + 1 := by positivity
      have h1 := (le_div_iff₀ hpos).1 hεα
      linarith only [h1, hε])
    (fun β x _ ↦ by
      obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k _ (hDS β).isMultiscaleGeometry.nested
        (hsepX β ϱg ((le_max_right _ _).trans (le_max_right _ _))) hν (fun l ↦ ρ (φ (U l)))
        (Cρ * ε) hCε hεg' (hUVβ β) x
      exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩)
    (fun x ↦ (hpart x).1)
    (fun β x hx ↦ mem_inter.2 ⟨by rw [h0]; exact mem_univ x,
      (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).1⟩)
    (fun β x ↦ (hpart x).2 β)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.1)
    (fun β ↦ (hcut hΩ hM5 hMN hN hϱ h0 (hDk β) (hDc β) _ (hDS β).isMultiscaleGeometry
      fun _ ↦ inter_subset_left).2.2)
    (fun β x hx ↦ (coverCutoff_ne_zero_patch hΩ (by omega) hϱ8 (hDc β) (hmarg _ (hDk β)) hx).2)
    (fun x ↦ (hcount x).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ hs.2 β hβ x (Or.inl rfl)⟩)
    (fun x ↦ (hcount x.1).imp fun s hs ↦ ⟨hs.1, fun β hβ ↦ ⟨hs.2 β hβ x.1 (Or.inl rfl),
      fun y hy ↦ by
        by_contra hA
        rcases layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
            (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) a hA with hc | ⟨μ, hμ | hμ⟩
        · exact hy (hs.2 β hβ y.1 (Or.inl hc.symm))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1 y.1 μ)))
        · exact hy (hs.2 β hβ y.1 (Or.inr (by rw [hμ]; exact hdist1' x.1 μ)))⟩⟩)
    (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
          β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
          ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) :
          Set (ι → ZMod (towerSize L N k))))
    (fun β x hx ↦ Finset.mem_coe.2 (hΩ.mem_torusBox_of_coverCutoff_ne_zero (by omega) hϱ hML h0
      (hDk β) (hDc β) hx (Or.inl rfl)))
    (fun β z u hu hA ↦ Finset.mem_coe.2 (hΩ.mem_torusBox_of_coverCutoff_ne_zero (by omega) hϱ hML
      h0 (hDk β) (hDc β) hu (by
        rcases layerCorner_eq_or_exists_eq_add_single_of_multiscaleOperator_ne_zero
            (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) a hA with hc | ⟨μ, hμ | hμ⟩
        · exact Or.inl hc.symm
        · exact Or.inr (by rw [hμ]; exact hdist1 u.1 μ)
        · exact Or.inr (by rw [hμ]; exact hdist1' z.1 μ))))
    (hhalf.trans_lt (by norm_num))
  have hε0 : 0 ≤ (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B₀ * Real.sqrt (Fintype.card κ)) := by
    positivity
  have h3 : (1 : ℝ) ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨key.1, key.2.1, fun t ht htt n ω ↦ (key.2.2 t ht htt n ω).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hε0 ((le_mul_of_one_le_left hε0 h3).trans hNε) n) hBm

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **(3.94) with the block points of the print, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, Corollary 3.8, (3.91)–(3.94); the abstract form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner`, the plaquette
class in the place of (3.35)): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with
`γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are
`B₀ ≥ 0`, a rate `t₀ > 0`, `C ≥ 0`, `ε₀ > 0`, a separation `ϱc` and `ν₀` such that, under the
hypotheses of the carrier statement and `Ng ≤ L N`, for the operator `Δ'_a` of the kernel of `Φ`
at the represented field `ρ ∘ φ ∘ U`, every walk term is at most `B₀ √m (C / M)ⁿ` in
`ℓ(y)⁻² e^{t d(ω, x, y)}`, `d` with the chain points at the cell corners in the cubes of the walk.
The carrier's proof, from
`IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`. -/
theorem IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ t₀ C ε₀ ϱc : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧ ∀ (N k M M₀ A : ℕ) [NeZero N]
      (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))), IsDomainSequence L N k M ϱ Ω → Ω 0 =
      univ → Ng ≤ L * N → 0 < k → 5 ≤ M → 5 * (Fintype.card ι * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱc ≤ M
      → ϱc ≤ 2 * A → 13 * Fintype.card ι * M * L < ϱ → M ∣ N → 2 * M ≤ N → M₀ ∣ N → M₀ * L ∣ M → M₀
      ∣ A → (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) → ν₀ * L ^ k ≤ towerSize L N k →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F → ∀ (o : List ι), o.Nodup → (∀
      μ, μ ∈ o) → ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, ‖((φ (plaquetteHolonomy (Pi.single ·
      1) U p) : unitary B) : B) - 1‖ ≤ ε / layerScale L k Ω p.site ^ 2) → IsUnit (multiscaleOperator
      L k Ω (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)
      ∧ HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι →
      ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)) ↦ walkProd (fun β ↦
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod
      (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun
      l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L k Ω
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)) ∧ ∀ t
      : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ
      × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)), (weightedRowNorm (fun r y
      : (ι → ZMod (towerSize L N k)) × κ ↦ (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L
      : ℝ) k Ω) (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦ ((M * L ^ β.1.1 : ℕ) :
      ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) ∧ layerCorner L k Ω z = z}) ω r.1 y.1),
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0)) (walkProd (fun β ↦
      cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2
      x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0
      ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod
      (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1), multiscaleOperator L k Ω (fun
      l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a⁆ *
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ω 0 ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn) ((multiscaleOperator L k
      (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A β.1.1 n)) (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k (fun n ↦ Ω n ∩
      torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 *
      patchRadius L M A β.1.1 n)) (fun b z ↦ Φ N k F U (layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
      _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) b)
      z)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N
      k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤ B₀ * Real.sqrt (Fintype.card κ) *
      (C / M) ^ n := by
  classical
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₀, hB, ht₀, hC, hε₀, H⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨B₀, t₀, C * Real.exp (2 * t₀ * (2 * Fintype.card ι)), ε₀, ϱc, ν₀, hB, ht₀,
    by positivity, hε₀, fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N
      hM₀M hM₀A hmarg hν F hF o ho ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hCC : C ≤ C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) :=
    le_mul_of_one_le_right hC (Real.one_le_exp (by positivity))
  obtain ⟨h1, h2, h3⟩ := H N k M M₀ A ϱ Ω hΩ h0 hNg hk hM5 hML (by linarith) hϱM hϱA hϱ hMN hN
    hM₀N hM₀M hM₀A hmarg hν F hF o ho ho' U ε hε hεε₀ hU
  refine ⟨h1, h2, fun t ht htt n ω ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hLM : L ∣ M := (Dvd.intro_left M₀ rfl).trans hM₀M
  have hρ0 : ∀ a b : ι → ZMod (towerSize L N k), 0 ≤ layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω a b :=
    fun a b ↦ layerDist_nonneg (Nat.cast_nonneg L) a b
  have hρt : ∀ a b c : ι → ZMod (towerSize L N k), layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω a c ≤
      layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω a b +
      layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω b c :=
    fun a b c ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) a b c
  have hDk : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.1 ≤ k := fun β ↦
    Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 β.2).1).1)
  have hDc : ∀ β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1), β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦
    (mem_filter.1 β.2).2
  have hcmp := fun r y : ι → ZMod (towerSize L N k) ↦ walkDist_le_walkDist_add hρ0 hρt
    (S := (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
            β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) :
            Set (ι → ZMod (towerSize L N k)))))
    (S' := (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
            β.2 ∈ coverCentres L N k M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) ∧
            layerCorner L k Ω z = z}))
    (layerCorner L k Ω) (fun β z hz ↦ ⟨hΩ.layerCorner_mem_torusBox (by omega) hϱ hLM hMN h0
      (hDk β) (hDc β) (Finset.mem_coe.1 hz),
      layerCorner_layerCorner hL0 hgeom.nested hgeom.block z⟩)
    (fun z ↦ ⟨layerDist_le_of_layerCorner_eq (by omega) hgeom.nested hgeom.block
      (layerCorner_layerCorner hL0 hgeom.nested hgeom.block z).symm,
      layerDist_le_of_layerCorner_eq (by omega) hgeom.nested hgeom.block
      (layerCorner_layerCorner hL0 hgeom.nested hgeom.block z)⟩) ω
    (fun i ↦ ⟨(ω i.succ).1.2, Finset.mem_coe.2 (mem_torusBox_of_coverBump_ne_zero
      (Nat.mul_pos (by omega) (pow_pos hL0 _)) (by rw [coverBump_self]; exact one_ne_zero))⟩) r y
  have h4 := h3 t ht htt n ω
  let wc : (ι → ZMod (towerSize L N k)) × κ → (ι → ZMod (towerSize L N k)) × κ → ℝ≥0 :=
    fun r y ↦ ⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist
        (layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω)
        (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
              β.2 ∈ coverCentres L N k M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦
              ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) ∧
              layerCorner L k Ω z = z})
        ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩
  let ws : (ι → ZMod (towerSize L N k)) × κ → (ι → ZMod (towerSize L N k)) × κ → ℝ≥0 :=
    fun r y ↦ ⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist
        (layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω)
        (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
              β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
              ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) :
              Set (ι → ZMod (towerSize L N k))))
        ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩
  let K : ℝ≥0 := ⟨Real.exp (t * (2 * n * (2 * Fintype.card ι))), (Real.exp_pos _).le⟩
  have hle : ∀ r y, wc r y ≤ K * ws r y := fun r y ↦ by
    refine NNReal.coe_le_coe.1 ?_
    rw [NNReal.coe_mul]
    change (_ : ℝ) * Real.exp _ ≤ Real.exp (t * (2 * n * (2 * Fintype.card ι))) *
      ((_ : ℝ) * Real.exp _)
    rw [mul_left_comm (Real.exp (t * (2 * n * (2 * Fintype.card ι)))), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (sq_nonneg _))
    have h7 := mul_le_mul_of_nonneg_left (hcmp r.1 y.1) ht
    rw [mul_add] at h7
    linarith
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_le_mul_of_le_mul hle _)) ?_
  rw [NNReal.coe_mul]
  change Real.exp (t * (2 * n * (2 * Fintype.card ι))) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
  have h6 : t * (2 * n * (2 * Fintype.card ι)) ≤ n * (2 * t₀ * (2 * Fintype.card ι)) :=
    calc t * (2 * n * (2 * Fintype.card ι)) = (4 * n * Fintype.card ι) * t := by ring
      _ ≤ (4 * n * Fintype.card ι) * t₀ := mul_le_mul_of_nonneg_left htt (by positivity)
      _ = n * (2 * t₀ * (2 * Fintype.card ι)) := by ring
  have hexp : Real.exp (t * (2 * n * (2 * Fintype.card ι))) ≤
      Real.exp (2 * t₀ * (2 * Fintype.card ι)) ^ n := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 h6
  have hBC : 0 ≤ B₀ * Real.sqrt (Fintype.card κ) * (C / M) ^ n :=
    mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _))
      (pow_nonneg (div_nonneg hC (Nat.cast_nonneg _)) _)
  calc Real.exp (t * (2 * n * (2 * Fintype.card ι))) *
        (B₀ * Real.sqrt (Fintype.card κ) * (C / M) ^ n)
      ≤ Real.exp (2 * t₀ * (2 * Fintype.card ι)) ^ n *
          (B₀ * Real.sqrt (Fintype.card κ) * (C / M) ^ n) := mul_le_mul_of_nonneg_right hexp hBC
    _ = B₀ * Real.sqrt (Fintype.card κ) *
          (C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) / M) ^ n := by
        rw [show C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) / M =
          C / M * Real.exp (2 * t₀ * (2 * Fintype.card ι)) by ring, mul_pow]
        ring

/-- The carrier's `Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp` (its
statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp := by
  intro ι _ _ κ _ _ L N K _ _ k Ω hgeom F U a I _ Ω' hgeom' hsub S hinv f hpart hfS hf hlay Nₚ Nₜ
    hNₚ hNₜ t c ε ht hc0 hε0 hc hε hq
  have h := Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp hgeom
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) U a
    hgeom' hsub S (Nₚ := Nₚ) (Nₜ := Nₜ) (t := t) (c := c) (ε := ε)
  exact h hinv f hpart hfS hf hlay hNₚ hNₜ ht hc0 hε0 hc hε hq

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp`
(its statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp := by
  intro ι _ _ _ κ _ _ L _ hL a ha γ hγ
  obtain ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, H⟩ :=
    Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp
      (ι := ι) (κ := κ) hL ha hγ
  refine ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, fun N K _ k Ω hgeom F o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃
    Nₚ Nₜ ↦ ?_⟩
  have h := H N K k Ω hgeom
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) o ho ho'
    U I Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ
  exact h

/-- The carrier's `Multiscale.weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp`
(its statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example :
    type_of% @Multiscale.weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp := by
  intro ι _ _ κ _ _ L N K _ _ k Ω hgeom F U a I Ω' hgeom' hsub S f hf hlay X hX hXA t c ε ht hc0 hε0
    hc hε n ω
  have h := Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp
    hgeom (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) U a
    hgeom' hsub S f hf hlay X hX (t := t) (c := c) (ε := ε)
  exact h hXA ht hc0 hε0 hc hε ω

/-- The carrier's
`Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp`
(its statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of%
    @Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp := by
  intro ι _ _ _ κ _ _ L _ hL a ha γ hγ
  obtain ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, H⟩ :=
    Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp
      (ι := ι) (κ := κ) hL ha hγ
  refine ⟨B₀, t₀, ϱ₀, α₀, hB, ht₀, hα₀, fun N K _ k Ω hgeom F o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃
    Nₚ Nₜ ↦ ?_⟩
  have h := H N K k Ω hgeom
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) o ho ho'
    U I Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ
  exact h

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff` (its statement
verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff := by
  intro ι _ _ _ κ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist` (its statement
verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist := by
  intro ι _ _ _ κ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner`
(its statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner := by
  intro ι _ _ _ κ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, t₀, C, ε₀, ϱc, ν₀, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_frame_of_local_exp

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.weightedRowNorm_walkProd_multiscaleOperator_frame_le_walkDist_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_frame_walkDist_of_local_exp

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cutoff_walkDist_layerCorner
