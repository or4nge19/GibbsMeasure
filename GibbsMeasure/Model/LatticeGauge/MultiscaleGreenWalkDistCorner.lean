/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkDist

/-!
# The walk expansion of `G'` in the distance relative to the walk at the block points

T. Bałaban, CMP 99 (1985), 389, (3.91)–(3.94): the distance (3.93) relative to a walk takes the
infimum over block points `yᵢ ∈ □ᵢ ∩ 𝔅`. The carrier labels the block points by the corners of
their cells (`layerCorner z = z`); this file passes from the chain points at the sites of the cubes
(`exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist`) to the block points.

* `IsDomainSequence.layerCorner_mem_torusBox`: the corner of the cell of a site of a cube of `𝒟`
  lies in the cube (the cells there have layer at most `j + 1`, `L ∣ M`, and the cube has corner and
  side on the grid of the cells);
* `layerDist_le_walkDist_layerCorner`: the distance relative to a walk of cubes with the chain
  points at the cell corners is at least the layer distance (the sets are nonempty);
* `exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner`: **(3.94) with the block
  points**, every walk term at most `B √m (C / M)ⁿ` in `ℓ(y)⁻² e^{t d(ω, x, y)}`, `d` with the chain
  points at the cell corners in the cubes of the walk;
* `exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist_layerCorner`: at the depth-`1` witness.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

section CubeCorners

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The corner of the cell of a site of a cube of `𝒟` lies in the cube** (the block points of
CMP 99 (1985), 389, (3.91)–(3.93) in `□`): for a domain sequence with `Ω₀` the whole torus,
`13 |ι| M L < ϱ`, `L ∣ M` and `M ∣ N`, a site `z` of the cube `c + [−m, m)^ι` of `𝒟_j`
(`m = M L^j`) has layer at most `j + 1`
(`IsDomainSequence.layer_le_add_one_of_mem_coverCentres`), so its cell side `L^{j(z)}` divides `m`
and the cube, with corner and side on that grid, contains the whole cell
(`mem_torusBox_of_val_div_eq`). -/
theorem _root_.LatticeGauge.IsDomainSequence.layerCorner_mem_torusBox [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    (hLM : L ∣ M) (hMN : M ∣ N) (h0 : Ω 0 = univ) {j : ℕ} (hj : j ≤ k)
    {c z : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (hz : z ∈ torusBox (c - fun _ ↦ ((M * L ^ j : ℕ) : ZMod (towerSize L N k)))
      (2 * (M * L ^ j))) :
    layerCorner L k Ω z ∈
      torusBox (c - fun _ ↦ ((M * L ^ j : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ j)) := by
  have hL := NeZero.pos L
  have hzz : torusNatDist z z ≤ 2 := by
    rw [torusNatDist_eq_zero_iff.2 rfl]
    omega
  have hlay : layer k Ω z ≤ j + 1 :=
    (hΩ.layer_le_add_one_of_mem_coverCentres hM hϱ hj hc hz (h0 ▸ mem_univ z) hzz).1
  have hPm : L ^ layer k Ω z ∣ M * L ^ j := by
    refine (pow_dvd_pow L hlay).trans ?_
    rw [pow_succ']
    exact mul_dvd_mul_right hLM _
  have hmn : M * L ^ j ∣ towerSize L N k := by
    rw [towerSize_eq, mul_comm (L ^ k)]
    exact Nat.mul_dvd_mul hMN (pow_dvd_pow L hj)
  have hPn := hPm.trans hmn
  have hP0 : 0 < L ^ layer k Ω z := pow_pos hL _
  refine mem_torusBox_of_val_div_eq hPn (fun ν ↦ ?_) (Dvd.dvd.mul_left hPm 2) hz (fun ν ↦ ?_)
  · simp only [Pi.sub_apply]
    refine dvd_val_sub_of_dvd hPn (hPm.trans ((mem_coverCentres.1 hc).1 ν)) ?_
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hPn).2 hPm
  · rw [layerCorner, val_blockCorner, Nat.mul_div_cancel _ hP0]

end CubeCorners

section WalkDistLowerCorner

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- **At the block points of the cubes of `𝒟` the distance relative to a walk is at least the
layer distance** (CMP 99 (1985), 389, (3.93) with `yᵢ ∈ □ᵢ ∩ 𝔅`, the block points labelled by cell
corners): the corner of the cell of the centre of a cube lies in the cube and is a corner
(`IsDomainSequence.layerCorner_mem_torusBox`), so the sets of the chain are nonempty and
`ρ(x, y) ≤ d(ω, x, y)` (`Parametrix.le_walkDist`). -/
theorem layerDist_le_walkDist_layerCorner {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ) (hLM : L ∣ M) (hMN : M ∣ N)
    (h0 : Ω 0 = univ) {n : ℕ}
    (ω : Fin (n + 1) → ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
      β.2 ∈ coverCentres L N k M Ω β.1)) (x y : ι → ZMod (towerSize L N k)) :
    layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
        (L : ℝ) k Ω x y ≤
      walkDist (layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω)
        (fun β : ↥((range (k + 1) ×ˢ univ).filter fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦
          β.2 ∈ coverCentres L N k M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦
          ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) ∧
          layerCorner L k Ω z = z}) ω x y := by
  have hL0 : 0 < L := NeZero.pos L
  refine le_walkDist (fun a b c ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) a b c)
    _ ω (fun i ↦ ?_) x y
  have hβ := (ω i.succ).2
  have hk : (ω i.succ).1.1 ≤ k :=
    Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 (mem_filter.1 hβ).1).1)
  have hc : (ω i.succ).1.2 ∈ coverCentres L N k M Ω (ω i.succ).1.1 := (mem_filter.1 hβ).2
  have hcc := mem_torusBox_of_coverBump_ne_zero (n := towerSize L N k)
    (Nat.mul_pos hM (pow_pos hL0 (ω i.succ).1.1)) (c := (ω i.succ).1.2)
    (by rw [coverBump_self]; exact one_ne_zero)
  exact ⟨layerCorner L k Ω (ω i.succ).1.2,
    hΩ.layerCorner_mem_torusBox hM hϱ hLM hMN h0 hk hc hcc,
    layerCorner_layerCorner hL0 hΩ.isMultiscaleGeometry.nested hΩ.isMultiscaleGeometry.block _⟩

end WalkDistLowerCorner

section CornerCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.94) with the block points of the print** (T. Bałaban, CMP 99 (1985), 389, Corollary 3.8,
(3.91)–(3.94)): `exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist` with the chain points of
the distance (3.93) at the block points of `𝔅` in the cubes of the walk, the corners
`layerCorner z = z` of the cells in `□ᵢ`, under the same hypotheses, with `C` enlarged by the
factor `e^{4 t₀ d}`: moving a chain point to the corner of its cell keeps it in its cube
(`IsDomainSequence.layerCorner_mem_torusBox`) and costs at most `2 d` in the layer distance on each
side (`layerDist_le_of_layerCorner_eq`), so the two distances differ by at most `4 d n`
(`Parametrix.walkDist_le_walkDist_add`). -/
theorem exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner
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
            β.2 ∈ coverCentres L N k M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ β.1.1)) ∧
            layerCorner L k Ω z = z})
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
  obtain ⟨B, t₀, C, ε₀, ϱ₁, ν₀, hB, ht₀, hC, hε₀, H⟩ :=
    exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist (ι := ι) (κ := κ) hL ha
  refine ⟨B, t₀, C * Real.exp (2 * t₀ * (2 * Fintype.card ι)), ε₀, ϱ₁, ν₀, hB, ht₀,
    by positivity, hε₀, fun N k M M₀ A _ ϱ Ω hΩ h0 hk hM5 hML hCM hϱM hϱA hϱ hMN hN hM₀N hM₀M
      hM₀A hmarg hν F hF o ho ho' U ε hε hεε₀ hU ↦ ?_⟩
  have hCC : C ≤ C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) :=
    le_mul_of_one_le_right hC (Real.one_le_exp (by positivity))
  obtain ⟨h1, h2, h3⟩ := H N k M M₀ A ϱ Ω hΩ h0 hk hM5 hML (by linarith) hϱM hϱA hϱ hMN hN hM₀N
    hM₀M hM₀A hmarg hν F hF o ho ho' U ε hε hεε₀ hU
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
  have hBC : 0 ≤ B * Real.sqrt (Fintype.card κ) * (C / M) ^ n :=
    mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _))
      (pow_nonneg (div_nonneg hC (Nat.cast_nonneg _)) _)
  calc Real.exp (t * (2 * n * (2 * Fintype.card ι))) *
        (B * Real.sqrt (Fintype.card κ) * (C / M) ^ n)
      ≤ Real.exp (2 * t₀ * (2 * Fintype.card ι)) ^ n *
          (B * Real.sqrt (Fintype.card κ) * (C / M) ^ n) := mul_le_mul_of_nonneg_right hexp hBC
    _ = B * Real.sqrt (Fintype.card κ) *
          (C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) / M) ^ n := by
        rw [show C * Real.exp (2 * t₀ * (2 * Fintype.card ι)) / M =
          C / M * Real.exp (2 * t₀ * (2 * Fintype.card ι)) by ring, mul_pow]
        ring

/-- **(3.94) with the block points of the print, at a non-constant witness**
(`exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner` at the depth-`1` data
`exists_nonconstant_isDomainSequence_one`): those data (`Ω₁` proper, a field that is not constant,
a cube whose cutoff is not constant) and a rate `t > 0`, with every walk term bounded by
`B √m (C / M)ⁿ` in the weight `ℓ(y)⁻² e^{t d(ω, x, y)}`, the chain points at the cell corners in the
cubes of the walk. -/
theorem exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist_layerCorner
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
            β.2 ∈ coverCentres L N 1 M Ω β.1) ↦ {z | z ∈ torusBox (β.1.2 - fun _ ↦
            ((M * L ^ β.1.1 : ℕ) : ZMod (towerSize L N 1))) (2 * (M * L ^ β.1.1)) ∧
            layerCorner L 1 Ω z = z})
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
    exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner (ι := ι) (κ := κ) hL
    ha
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



end CornerCover

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.IsDomainSequence.layerCorner_mem_torusBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layerCorner_mem_torusBox

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_hasSum_walkProd_coverCutoff_walkDist_layerCorner

/-- info:
'LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonconstant_hasSum_walkProd_coverCutoff_walkDist_layerCorner

/-- info:
'LatticeGauge.Multiscale.layerDist_le_walkDist_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerDist_le_walkDist_layerCorner
