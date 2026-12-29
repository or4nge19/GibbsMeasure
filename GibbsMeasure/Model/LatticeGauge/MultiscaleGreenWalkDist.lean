/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WalkDist
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkCover

/-!
# The walk expansion of `G'`, each walk bounded in the distance relative to the walk

T. Bałaban, CMP 99 (1985), 389, Corollary 3.8, (3.91)–(3.94): a term of the expansion (3.90)
corresponding to a walk `ω = (□₀, …, □ₙ)` is bounded by itself, with the factor `O(M⁻¹)^{|ω|}` and
the exponential `e^{-t d(ω, y, y')}` of the distance relative to the walk (3.93),
`d(ω, y, y') = inf (d(y, y₁) + ⋯ + d(yₙ, y'))`, here over the sites `yᵢ ∈ □ᵢ` (a larger set than
the block points `yᵢ ∈ □ᵢ ∩ 𝔅` of the print, so a smaller `d`; the print's sets are
`exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner` in
`MultiscaleGreenWalkDistCorner`). At the cubes of `𝒟` it is at least the layer distance `ρ(y, y')`
(`layerDist_le_walkDist_torusBox`). This is the walk-by-walk form of
`exists_isUnit_and_hasSum_walkProd_coverCutoff`, whose walks are summed per length with the decay
in `ρ`.

* `IsDomainSequence.mem_torusBox_of_coverCutoff_ne_zero`: the sites in the cell of a site of the
  support of a cutoff of `𝒟`, or within `ℓ¹` distance `2` of it, lie in its cube
  `c + [−M L^j, M L^j)^ι`: the rows of the defect `⁅h_□, Δ'_a⁆ G'_□ h_□` lie in `□`;
* `layerDist_le_walkDist_torusBox`: every cube of `𝒟` contains its centre, so the distance relative
  to a walk of cubes is at least the layer distance (`Parametrix.le_walkDist`);
* `weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp`: from the per-cube bounds
  in the local exponential weights, every walk term satisfies
  `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ c εⁿ` (`Matrix.weightedRowNorm_walkProd_le_walkDist`);
* `exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp`: the same,
  level-uniform, with the constants of the exponentially weighted (3.42) and (3.89);
* `exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`: **(3.90) and (3.94) at the cubes of the
  print, each walk bounded in the distance relative to the walk**, under the hypotheses of
  `exists_isUnit_and_hasSum_walkProd_coverCutoff`: `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤
  B √m (C / M)ⁿ` with `yᵢ` ranging over the sites of the cubes of the walk;
* `exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist`: at the depth-`1` witness of
  `exists_nonconstant_hasSum_walkProd_coverCutoff` (`Ω₁` proper, a non-constant field and a
  non-constant cutoff, `t > 0`).

The rate: the walk keeps the rate `t` of the per-cube bounds read in the row norm; the per-cube
row-norm rate `t₀` is half the pointwise decay rate of the localized propagators of
`exists_norm_dirichletSolution_cellKernel_le` by its construction in
`exists_norm_dirichletSolution_cellKernel_weighted_exp_le` (the print's `(1/2) δ₀` of p. 410, the
halving spent on the sums over the intermediate blocks); the statements quantify `t₀`
existentially.
-/

@[expose] public section

namespace LatticeGauge.Multiscale

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

section CubeRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The sites joined to the support of a cutoff of `𝒟` lie in its cube** (CMP 99 (1985), 389,
p. 410: the rows of `K(h_□) G'_□ h_□` lie in `□`): for a domain sequence with `Ω₀` the whole
torus, `13 |ι| M L < ϱ` and `5 (|ι| L + 2) ≤ 2 M`, if the cutoff of the cube `c + [−m, m)^ι` of
`𝒟_j` (`m = M L^j`) is nonzero at `u` and `z` lies in the cell of `u` or within `ℓ¹` distance `2`
of `u`, then `z` lies in the cube: the bump lives in the box of radius `3m/5`
(`coverBump_eq_zero_of_le`), the layer of `u` is at most `j + 1`
(`IsDomainSequence.layer_le_add_one_of_mem_coverCentres`), so `z` is within `|ι| L^{j+1} + 2` of
`u` (`torusDist_le_of_layerCorner_eq`), and `5 (|ι| L^{j+1} + 2) ≤ 2m`. -/
theorem _root_.LatticeGauge.IsDomainSequence.mem_torusBox_of_coverCutoff_ne_zero [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    (hML : 5 * (Fintype.card ι * L + 2) ≤ 2 * M) (h0 : Ω 0 = univ) {j : ℕ} (hj : j ≤ k)
    {c u z : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (hu : coverCutoff L N k M Ω j c u ≠ 0)
    (hzu : layerCorner L k Ω u = layerCorner L k Ω z ∨ torusNatDist u z ≤ 2) :
    z ∈ torusBox (c - fun _ ↦ ((M * L ^ j : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ j)) := by
  have hL := NeZero.pos L
  have hgeom := hΩ.isMultiscaleGeometry
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hb : coverBump (M * L ^ j) c u ≠ 0 := fun h ↦ hu (by rw [coverCutoff, h, zero_div])
  have hcube := mem_torusBox_of_coverBump_ne_zero hm hb
  have h5 : ∀ μ, 5 * circleDist (u μ - c μ) < 3 * (M * L ^ j) := fun μ ↦ by
    by_contra h'
    exact hb (coverBump_eq_zero_of_le hm (not_lt.1 h'))
  have huu : torusNatDist u u ≤ 2 := by
    rw [torusNatDist_eq_zero_iff.2 rfl]
    omega
  have hlay : layer k Ω u ≤ j + 1 :=
    (hΩ.layer_le_add_one_of_mem_coverCentres hM hϱ hj hc hcube (h0 ▸ mem_univ u) huu).1
  have hd : torusNatDist u z ≤ Fintype.card ι * L ^ (j + 1) + 2 := by
    rcases hzu with h | h
    · have hd := torusDist_le_of_layerCorner_eq hgeom h
      rw [torusDist_eq_torusNatDist] at hd
      have hpow : (L : ℝ) ^ layer k Ω u ≤ (L : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL.ne') hlay
      have hd' : (torusNatDist u z : ℝ) ≤ Fintype.card ι * L ^ (j + 1) :=
        hd.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
      have hd'' : torusNatDist u z ≤ Fintype.card ι * L ^ (j + 1) := by exact_mod_cast hd'
      omega
    · omega
  have hR : 5 * (Fintype.card ι * L ^ (j + 1) + 2) ≤ 2 * (M * L ^ j) := by
    have h1 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL
    calc 5 * (Fintype.card ι * L ^ (j + 1) + 2)
        ≤ 5 * (Fintype.card ι * (L * L ^ j) + 2 * L ^ j) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 5 (Nat.add_le_add_left (by omega) _)
      _ = 5 * (Fintype.card ι * L + 2) * L ^ j := by ring
      _ ≤ 2 * M * L ^ j := Nat.mul_le_mul_right _ hML
      _ = 2 * (M * L ^ j) := by ring
  rw [mem_torusBox_iff_val]
  intro μ
  have hcd := circleDist_sub_le (z μ) (u μ) (c μ)
  have hzu' : circleDist (z μ - u μ) ≤ torusNatDist u z := by
    rw [← neg_sub, circleDist_neg, torusNatDist]
    exact single_le_sum (f := fun ν ↦ (u ν - z ν).valMinAbs.natAbs)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ μ)
  have hlt : circleDist (z μ - c μ) < M * L ^ j := by
    have := h5 μ
    omega
  simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := z μ) (c := c μ)
    (r := M * L ^ j) hlt

end CubeRows

section WalkDistLower

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **At the cubes of `𝒟` the distance relative to a walk is at least the layer distance**
(CMP 99 (1985), 389, (3.93)): every cube `c + [−M L^j, M L^j)^ι` of `𝒟` contains its centre, so
the sets of the chain are nonempty and `ρ(x, y) ≤ d(ω, x, y)` for every walk `ω` of cubes and all
sites `x`, `y` (`Parametrix.le_walkDist`, the triangle inequality of the layer distance). -/
theorem layerDist_le_walkDist_torusBox {L N k M : ℕ} [NeZero L] [NeZero N] (hM : 0 < M)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) {n : ℕ}
    (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (x y : ι → ZMod (towerSize L N k)) :
    layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
        (L : ℝ) k Ω x y ≤
      walkDist (layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω)
        (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
          β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
          ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) :
          Set (ι → ZMod (towerSize L N k)))) ω x y :=
  le_walkDist (fun a b c ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) a b c) _ ω
    (fun i ↦ ⟨(ω i.succ).1.2, Finset.mem_coe.2 (mem_torusBox_of_coverBump_ne_zero
      (Nat.mul_pos hM (pow_pos (NeZero.pos L) _)) (by rw [coverBump_self]; exact one_ne_zero))⟩)
    x y

end WalkDistLower

section WalkDistFromBounds

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **Each walk term of `G'` decays in the distance relative to its walk, from the bounds of the
local propagators** (T. Bałaban, CMP 99 (1985), 389, (3.91)–(3.94), Corollary 3.8). Under the
hypotheses of `isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp` on the pieces (local
geometries contained in `Ω` and agreeing with it near the supports of the cutoffs, the per-cube
bounds `c` and `ε` in the local exponential weights at a rate `t ≥ 0`), and sets `X i` containing
the support of `f i` and every site that `Δ'_a` joins to it (so the rows of the defect
`⁅h_i, Δ'_a⁆ G'_i h_i` lie in `X i`): for every walk `ω = (ω₀, …, ωₙ)` of cubes the walk term
`h G' h ⁅h, Δ'_a⁆ G' h ⋯` satisfies `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ c εⁿ`, `d` the
distance (3.93) relative to the walk for the layer distance `ρ` of `Ω` and the sets `X ωᵢ`
(`Parametrix.walkDist`): each walk is bounded by itself, at the rate `t` of the per-cube bounds
(`Matrix.weightedRowNorm_walkProd_le_walkDist`). -/
theorem weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp
    (hgeom : IsMultiscaleGeometry L k Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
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
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a z u ≠ 0 → z.1 ∈ X i)
    {t c ε : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hc : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k (Ω' i) r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
            (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
            Subtype.val)) : ℝ) ≤ c)
    (hε : ∀ i, (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k (Ω' i) r.1 / layerScale L k (Ω' i) y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k (Ω' i) r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
            multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ *
          chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
              (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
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
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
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
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y :=
    fun i x y hx ↦ multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq hgeom (hgeom' i) F
      U a (hlay i x.1 hx).1.symm y
  have hcol : ∀ i (x y : (ι → ZMod (towerSize L N K)) × κ), f i y.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
        x y = multiscaleOperator L k (Ω' i) U
          (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a x y := by
    intro i x y hy
    have hH : (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    have hH' : (multiscaleOperator L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a).IsHermitian :=
      isHermitian_multiscaleOperator
    exact (hH.apply x y).symm.trans ((congrArg star (hrow i y x hy)).trans (hH'.apply x y))
  have hlie : ∀ i, ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ =
        ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
          multiscaleOperator L k (Ω' i) U
            (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a⁆ :=
    fun i ↦ lie_cutoffDiagonal_eq_of_apply_eq (hrow i) (hcol i)
  let P : I → Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ :=
    (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
  let T : I → Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ :=
    (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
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

end WalkDistFromBounds

section WalkDistAssembly

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.94) level-uniform, from local operators, each walk bounded in the distance relative to
the walk** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, (3.89)–(3.94)). For
`L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a rate `t₀ > 0`,
a separation `ϱ₀` and `α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ` only,
such that under the hypotheses of
`exists_isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp` and for sets `X i` containing
the support of `f i` and the sites `Δ'_a` joins to it: `Δ'_a` is invertible, `G'` is the
absolutely convergent sum of the walk terms, and for `0 ≤ t ≤ t₀` every walk `ω` of length `n`
satisfies `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ B √m εⁿ`,
`ε = (d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`, `d` the distance (3.93) relative to the walk for the layer
distance of `Ω` and the sets `X ωᵢ`. -/
theorem exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp
    {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B t₀ ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < t₀ ∧ 0 < α₀ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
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
      (∀ i, IsAveragingKernel o L k (Ω' i) U (gaugeAverageKernel L N K F k (Ω' i) U) (δ i)) →
      (∀ i, 0 ≤ δ i) →
      (∀ i, IsCellAverage L k (Ω' i) U
        (cellKernelMatrix L k (Ω' i) (gaugeAverageKernel L N K F k (Ω' i) U)) a γ) →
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
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a x y = 0) →
      ∀ X : I → Set (ι → ZMod (towerSize L N K)), (∀ i x, f i x ≠ 0 → x ∈ X i) →
      (∀ i (z u : (ι → ZMod (towerSize L N K)) × κ), f i u.1 ≠ 0 →
        multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a z u ≠ 0 → z.1 ∈ X i) →
      Nₜ * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
        (B * Real.sqrt (Fintype.card κ))) < 1 →
      IsUnit (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → I) ↦
        walkProd (fun i ↦ cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1) *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)) ∧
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
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1))
          (fun i ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ f i x.1),
              multiscaleOperator L k Ω U
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a⁆ *
            chartInverse (ofInjOn
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S i} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k (Ω' i) U (cellKernelMatrix L k (Ω' i)
                (gaugeAverageKernel L N K F k (Ω' i) U)) a).submatrix Subtype.val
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
    lt_min hα₁ hα₂, fun N K _ k Ω hgeom F o ho ho' U I _ Ω' S δ α f ε₁ ε₂ ε₃ Nₚ Nₜ hgeom' hsub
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
    isUnit_and_hasSum_walkProd_multiscaleOperator_of_local_exp hgeom F U a hgeom' hsub S
    (fun i ↦ isUnit_multiscaleOperatorOn (hgeom' i) ha.le hγ (hQ i) (S i)) f hpart hfS hf hlay
    hNₚ hNₜ ht hBm (mul_nonneg hcoef hBm) (hc' t ht htt) (hε' t ht htt) hq
  obtain ⟨h1, h2, -, -⟩ := key 0 le_rfl (le_min ht₁.le ht₂.le)
  exact ⟨h1, h2, fun t ht htt n ω ↦
    weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp hgeom F U a hgeom' hsub S
      f hf hlay X hX hXA ht hBm (mul_nonneg hcoef hBm) (hc' t ht htt) (hε' t ht htt) ω⟩


end WalkDistAssembly

section WalkDistCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.90) and (3.94) at the cubes of the print, each walk bounded in the distance relative to
the walk** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7 and Corollary 3.8, (3.91)–(3.94), at the
family `𝒟` of p. 408 with the corrected cutoffs and localisation and under the hypotheses of
`exists_isUnit_and_hasSum_walkProd_coverCutoff`). For `L ≥ 2` and `a > 0` there are `B ≥ 0`, a rate
`t₀ > 0`, `C ≥ 0`, `ε₀ > 0`, `ϱ₁` and `ν₀`, depending on `d`, the number of colours, `L` and `a`
only, such that for every domain sequence, `M`, `A` and field as there: `Δ'_a` is invertible, `G'`
is the absolutely convergent sum of the walk terms `h_□₀ G'_□₀ h_□₀ K(h_□₁) G'_□₁ h_□₁ ⋯`, and for
`0 ≤ t ≤ t₀` every walk `ω = (□₀, …, □ₙ)` of cubes of `𝒟` satisfies
`∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ B √m (C / M)ⁿ`, `C / M ≤ 1/2` (the factor
`O(M^{-1/2})^{|ω|} M^{-|ω|/2}` of (3.94)), with `d(ω, x, y)` the distance (3.93) relative to
the walk for the layer distance: the infimum over `yᵢ` in the cubes `□ᵢ = c + [−M L^j, M L^j)^d`
of the walk of `ρ(x, y₁) + ⋯ + ρ(yₙ, y)` (`Parametrix.walkDist`, at least `ρ(x, y)` by
`layerDist_le_walkDist_torusBox`; the print's block points `yᵢ ∈ □ᵢ ∩ 𝔅` are
`exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner`). Each walk is bounded by
itself. -/
theorem exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ B t₀ C ε₀ ϱ₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B ∧ 0 < t₀ ∧ 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 0 < k → 5 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 2 * C ≤ M → ϱ₁ ≤ M → ϱ₁ ≤ 2 * A →
      13 * Fintype.card ι * M * L < ϱ → M ∣ N → 2 * M ≤ N → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) → ν₀ * L ^ k ≤ towerSize L N k →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary (EuclideanSpace ℂ κ →L[ℂ]
          EuclideanSpace ℂ κ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, ‖((plaquetteHolonomy (Pi.single · 1) U
          p : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / layerScale L k Ω
          p.site ^ 2) →
      IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U))
          a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι →
          ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦
          ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F
          k Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse
          (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F k Ω U))
          a)) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ)
      (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β :
          ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω)
          (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
            β.2 ∈ coverCentres L N k M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) :
            Set (ι → ZMod (towerSize L N k))))
          ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) (fun β ↦
          ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N k F
          k Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          k))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L k (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N k F k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L
          M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal (fun x : (ι →
          ZMod (towerSize L N k)) × κ ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤
        B * Real.sqrt (Fintype.card κ) * (C / M) ^ n := by
  classical
  have hL1' : 1 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hdR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp] at h
  delta _root_.id at h
  obtain ⟨γ, εc, ϱc, hγ, hεc, Hc⟩ := h
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1' (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B, t₀, ϱ₀, α₀, hB, ht₀, hα₀, hT⟩ :=
    exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp (ι := ι)
      (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverCutoff_cutoff_bounds (ι := ι)
  have hgac0 : 0 ≤ gaugeAverageConst (Fintype.card ι) := by
    simp only [gaugeAverageConst]; positivity
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 4 + a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B, t₀, (3 * 2 ^ Fintype.card ι : ℕ) * X * (B * Real.sqrt (Fintype.card κ)),
    min εc (min εg (α₀ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1))),
    max ϱ₀ (max ϱc ϱg), νg, hB, ht₀, by positivity,
    lt_min hεc (lt_min hεg (div_pos hα₀ (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N hM₀M hM₀A hmarg hν F hF o ho
      ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM0 : (0 : ℝ) < M := by linarith
  have hεc' : ε ≤ εc := hεε₀.trans (min_le_left _ _)
  have hεg' : ε ≤ εg := hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεα : ε ≤ α₀ / (Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1) :=
    hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1L : (1 : ℝ) ≤ 13 * Fintype.card ι * L :=
    calc (1 : ℝ) ≤ 13 * 1 * 1 := by norm_num
      _ ≤ 13 * Fintype.card ι * L := by gcongr
  have h13 : (M : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    calc (M : ℝ) = M * 1 := (mul_one _).symm
      _ ≤ M * (13 * Fintype.card ι * L) := mul_le_mul_of_nonneg_left h1L hM0.le
      _ = 13 * Fintype.card ι * M * L := by ring
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hmin : max ϱ₀ (max ϱc ϱg) ≤ min ϱ (min (2 * A) M) :=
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
      β.2 ∈ coverCentres L N k M Ω β.1)) (ϱX : ℝ), ϱX ≤ max ϱ₀ (max ϱc ϱg) → ∀ j, 1 ≤ j →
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
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        ε / layerScale L k (fun n ↦ Ω n ∩ torusBox
          (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) p.site ^ 2 := fun β p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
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
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ))) ≤
      (3 * 2 ^ Fintype.card ι : ℕ) * X * (B * Real.sqrt (Fintype.card κ)) / M :=
    calc _ ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (X / M * (B * Real.sqrt (Fintype.card κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hBm) (by positivity)
      _ = _ := by ring
  have hhalf : ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * ((Fintype.card ι * (1 + (L : ℝ) ^ 2) *
      (C₁ * L / M) + Fintype.card ι * C₂ * (L : ℝ) ^ 4 / (M : ℝ) ^ 2 +
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ))) ≤
      1 / 2 := by
    refine hNε.trans ?_
    rw [div_le_iff₀ hM0]
    linarith
  have key := hT N k k Ω hΩ.isMultiscaleGeometry F o ho ho' U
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
      1 * gaugeAverageConst (Fintype.card ι) * ((L : ℝ) ^ 2 * ε))
    (fun _ : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
        β.2 ∈ coverCentres L N k M Ω β.1) ↦ Cg * ε)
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
    (fun β ↦ (Hc N k k _ (hDS β).isMultiscaleGeometry le_rfl
      (hsepX β ϱc ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).1)
    (fun _ ↦ by positivity)
    (fun β ↦ (Hc N k k _ (hDS β).isMultiscaleGeometry le_rfl
      (hsepX β ϱc ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεc'
      (hUβ β)).2)
    (fun _ ↦ mul_nonneg hCg hε)
    (fun _ ↦ by
      have hpos : (0 : ℝ) < Cg + gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 + 1 := by
        positivity
      have h1 := (le_div_iff₀ hpos).1 hεα
      have h2 : 0 ≤ ε * 1 := by linarith
      linarith)
    (fun β x _ ↦ by
      obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k _ (hDS β).isMultiscaleGeometry.nested
        (hsepX β ϱg ((le_max_right _ _).trans (le_max_right _ _))) hν U ε hε hεg' (hUβ β) x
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
        a * (2 * Fintype.card ι * (C₁ * (L : ℝ) ^ 2 / M))) * (B * Real.sqrt (Fintype.card κ)) := by
    positivity
  have h3 : (1 : ℝ) ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨key.1, key.2.1, fun t ht htt n ω ↦ (key.2.2 t ht htt n ω).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hε0 ((le_mul_of_one_le_left hε0 h3).trans hNε) n) hBm

/-- **(3.90) and (3.94) at the cubes of the print, each walk bounded in the distance relative to
the walk, at a non-constant witness** (`exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist` at
the depth-`1` data `exists_nonconstant_isDomainSequence_one`): for `d ≥ 2`
(directions `μ₀ < ν₀`), `L ≥ 2` and `a > 0` there are a torus `(ℤ/L N)^ι`, `M`, `A`, `ϱ`, a domain
sequence of depth `1` with `Ω₀` the whole torus and `Ω₁` a big block of side `M L` (nonempty and
proper), a field `U` that is not constant (the plaquette class at `ε₀` holds at the data
(`exists_nonconstant_isDomainSequence_one` at `ε₁ = ε₀`); the witness's type does not record it), a
cube of `𝒟` whose cutoff is not constant, `B ≥ 0`, `C` with `C / M ≤ 1/2` and a rate `t > 0` at
which `Δ'_a` is invertible, `G'` is the sum of the walks over the cubes of `𝒟`, and every walk `ω`
of length `n` satisfies `∑_y ℓ(y)⁻² e^{t d(ω, x, y)} |G'_ω(x, y)| ≤ B √m (C / M)ⁿ`, `d` the distance
(3.93) relative to the walk with the points in the cubes of the walk. -/
theorem exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ (N M A : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1))) (U :
        LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ)) (B C t : ℝ),
      IsDomainSequence L N 1 M ϱ Ω ∧ Ω 0 = univ ∧ (Ω 1).Nonempty ∧ (∃ x, x ∉ Ω 1) ∧ (∃ l l', U l ≠ U
          l') ∧
      (∃ β ∈ ((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦ β.2 ∈
          coverCentres L N 1 M Ω β.1), ∃ x y, coverCutoff L N 1 M Ω β.1 β.2 x ≠ coverCutoff L N 1 M
          Ω β.1 β.2 y) ∧
      0 ≤ B ∧ 0 < t ∧ C / M ≤ 1 / 2 ∧
      IsUnit (multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a) ∧
      HasSum (fun ω : (j : ℕ) × (Fin (j + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι →
          ZMod (towerSize L N 1)) ↦ β.2 ∈ coverCentres L N 1 M Ω β.1)) ↦ walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          1))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L 1 (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1 contourFamily 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 *
          patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal
          (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1)) (fun β
          ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize
          L N 1)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
          _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n))
          U (cellKernelMatrix L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1
          contourFamily 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val
          Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N
          1 M Ω β.1.1 β.1.2 x.1)) ω.2) (Ring.inverse (multiscaleOperator L 1 Ω U (cellKernelMatrix L
          1 Ω (gaugeAverageKernel L N 1 contourFamily 1 Ω U)) a)) ∧
      ∀ (n : ℕ) (ω : Fin (n + 1) → ↥((range (1 + 1) ×ˢ univ).filter fun β :
          ℕ × (ι → ZMod (towerSize L N 1)) ↦ β.2 ∈ coverCentres L N 1 M Ω β.1)),
      (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N 1)) × κ ↦
        (⟨(layerScale L 1 Ω y.1 ^ 2)⁻¹ * Real.exp (t * walkDist (
          layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω)
          (fun β : ↥((range (1 + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N 1)) ↦
            β.2 ∈ coverCentres L N 1 M Ω β.1) ↦ (torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N 1))) (2 * (M * L ^ β.1.1)) :
            Set (ι → ZMod (towerSize L N 1))))
          ω r.1 y.1), mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (walkProd (fun β ↦
          cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1) * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod (towerSize L N
          1))) (2 * patchRadius L M A β.1.1 0)} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U (cellKernelMatrix L 1 (fun
          n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1)))
          (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1 contourFamily 1 (fun n ↦ Ω n ∩
          torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 *
          patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val Subtype.val) * cutoffDiagonal
          (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1 β.1.2 x.1)) (fun β
          ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N 1 M Ω β.1.1
          β.1.2 x.1), multiscaleOperator L 1 Ω U (cellKernelMatrix L 1 Ω (gaugeAverageKernel L N 1
          contourFamily 1 Ω U)) a⁆ * chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize
          L N 1)) × κ // x.1 ∈ Ω 0 ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 0 : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 0)} → _) univ
          Subtype.val_injective.injOn) ((multiscaleOperator L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun
          _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n))
          U (cellKernelMatrix L 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1
          n : ZMod (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) (gaugeAverageKernel L N 1
          contourFamily 1 (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod
          (towerSize L N 1))) (2 * patchRadius L M A β.1.1 n)) U)) a).submatrix Subtype.val
          Subtype.val) * cutoffDiagonal (fun x : (ι → ZMod (towerSize L N 1)) × κ ↦ coverCutoff L N
          1 M Ω β.1.1 β.1.2 x.1)) ω) : ℝ) ≤
        B * Real.sqrt (Fintype.card κ) * (C / M) ^ n := by
  classical
  obtain ⟨B, t₀, C, ε₀, ϱ₁, ν₀, hB, ht₀, hC, hε₀, H⟩ :=
    exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist (ι := ι) (κ := κ) hL ha
  obtain ⟨N, M, _, ϱ, Ω, U, hΩ, h0, hne, hout, hUne, hβ, hM₁, hM5, hMN, hN, hML, hϱ13, hϱ, hA,
    hϱM, hLM, hν, hmarg, hU⟩ :=
    exists_nonconstant_isDomainSequence_one ι κ hL hμν ϱ₁ hε₀ ν₀ ⌈2 * C⌉₊
  have hCM : 2 * C ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
  obtain ⟨hU1, hU2, hU3⟩ := H N 1 M 1 M ϱ Ω hΩ h0 one_pos hM5 hML hCM hϱM hA hϱ13 hMN hN
    (one_dvd _) (by rwa [one_mul]) (one_dvd _) hmarg hν contourFamily isContourChoice_contourFamily
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) U ε₀ hε₀.le le_rfl hU
  have hU4 := hU3 t₀ ht₀.le le_rfl
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  exact ⟨N, M, M, inferInstance, ϱ, Ω, U, B, C, t₀, hΩ, h0, hne, hout, hUne, hβ, hB, ht₀,
    by rw [div_le_iff₀ hM0]; linarith, hU1, hU2, hU4⟩


end WalkDistCover

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.IsDomainSequence.mem_torusBox_of_coverCutoff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.mem_torusBox_of_coverCutoff_ne_zero

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.weightedRowNorm_walkProd_multiscaleOperator_le_walkDist_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_multiscaleOperator_walkDist_of_local_exp

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist

/-- info:
'LatticeGauge.Multiscale.layerDist_le_walkDist_torusBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerDist_le_walkDist_torusBox
