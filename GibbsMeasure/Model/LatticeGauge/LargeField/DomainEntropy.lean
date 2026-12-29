/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CouplingIncrement
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.SkeletonCount

/-!
# The edge size of a localisation domain and the source-rate domain sums

YM3_main.tex @5d883a6 measures a localisation domain `X` (a wall-connected finite set of cubes) by
its **edge size** `d_j(X)`: the least number of cube edges in a connected union of edges contained
in `X` which meets every cube of `X` (L34980–34985). On `ℤ^ι`, in units of the cube side, this is
`latticeEdgeSize X = treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' X)`; it is a natural number
equal to the least edge count (`EuclideanSpace.exists_isLeast_treeLength_cubeSkeleton`). Bałaban's
linear size `latticeLinearSize` (networks anywhere inside the cubes) is at most `d_j(X)`.

* `summable_exp_neg_mul_latticeEdgeSize`, `tsum_exp_neg_mul_latticeEdgeSize_le`: the domain sum
  `∑_{X ∋ n} e^{-c d_j(X)} ≤ 2^{d + 2ᵈ + 1}` for `c ≥ log (2 (2d)² 2^{2ᵈ})` — YM3 (II-18-29),
  `C_E = 4096`, `c_E = log 18432` at `d = 3` (the walk count (II-18-27), `SkeletonCount`), against
  the carrier's rate `3ᵈ (2 log 2d + 1)` for `latticeLinearSize` (`domainCountConst`);
* `oneNorm_sub_le_cubeDist_latticeEdgeSize`: the linear spread of a domain in its edge size;
* `abs_couplingIncrement_le_of_abs_pointedKernel_le`: a bound
  `|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}` on the pointed kernel alone bounds the coupling
  increment, `|β| ≤ C K_d S_{m/2} (64/m²) S_{m/4}`; the pointed kernel placed on the one-cube
  domains is a decaying family with the same kernels (`exists_hessianDecay_pointedKernel_eq`,
  `HessianDecay.abs_couplingIncrement_le`).
-/

@[expose] public section

open Real EuclideanSpace

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The edge size** `d_j(X)` of a finite set of cubes of `ℤ^ι` (YM3_main.tex L34980–34985, in
units of the cube side): the tree length of the networks in the 1-skeletons of the cubes of `X`
meeting each of them. On wall-connected `X` it is the least number of cube edges of a connected
union of edges contained in `X` meeting every cube of `X`
(`EuclideanSpace.exists_isLeast_treeLength_cubeSkeleton`). -/
noncomputable def latticeEdgeSize (X : Finset (ι → ℤ)) : ℝ :=
  (treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' (X : Set (ι → ℤ)))).toReal

omit [DecidableEq ι] in
theorem latticeEdgeSize_nonneg (X : Finset (ι → ℤ)) : 0 ≤ latticeEdgeSize X :=
  ENNReal.toReal_nonneg

/-- **The edge size of a domain is a natural number** (the least edge count). -/
theorem exists_latticeEdgeSize_eq_natCast {X : Finset (ι → ℤ)}
    (hX : ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) :
    ∃ k : ℕ, treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' (X : Set (ι → ℤ))) = k ∧
      latticeEdgeSize X = k := by
  obtain ⟨k, hk, -⟩ := exists_isLeast_treeLength_cubeSkeleton hX
  exact ⟨k, hk, by rw [latticeEdgeSize, hk, ENNReal.toReal_natCast]⟩

/-- **Bałaban's linear size is at most the edge size** on wall-connected domains: the 1-skeleton
of a cube lies in the cube (`treeLength_anti`). -/
theorem latticeLinearSize_le_latticeEdgeSize {X : Finset (ι → ℤ)}
    (hX : ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) :
    latticeLinearSize X ≤ latticeEdgeSize X := by
  obtain ⟨k, hk, -⟩ := exists_latticeEdgeSize_eq_natCast hX
  have hle : treeLength (⋃ n ∈ X, unitCube n) (unitCube '' (X : Set (ι → ℤ))) ≤
      treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' (X : Set (ι → ℤ))) :=
    treeLength_anti (Set.iUnion₂_mono fun n _ ↦ cubeSkeleton_subset_unitCube n)
  exact ENNReal.toReal_mono (by rw [hk]; exact ENNReal.natCast_ne_top k) hle

omit [DecidableEq ι] in
/-- A single cube has linear size `0`. -/
theorem latticeLinearSize_singleton (n : ι → ℤ) : latticeLinearSize {n} = 0 := by
  rw [latticeLinearSize, Finset.set_biUnion_singleton, Finset.coe_singleton, Set.image_singleton,
    treeLength_singleton ⟨_, toLp_mem_unitCube n, toLp_mem_unitCube n⟩]
  simp

/-- **The domain sum at the source rate is summable** (YM3 (II-18-29) on `ℤ^ι`): for
`c ≥ log (2 (2d)² 2^{2ᵈ})` (`log 18432` at `d = 3`), `X ↦ e^{-c d_j(X)}` is summable over the
domains containing the cube `n`. -/
theorem summable_exp_neg_mul_latticeEdgeSize (n : ι → ℤ) {c : ℝ}
    (hc : log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    Summable fun X : CubeDomain n ↦ exp (-c * latticeEdgeSize (X : Finset (ι → ℤ))) :=
  summable_exp_neg_mul_treeLength_cubeSkeleton n hc

/-- **The domain sum at the source rate** (YM3 (II-18-29) on `ℤ^ι`, L35005–35011):
`∑_{X ∋ n} e^{-c d_j(X)} ≤ C_E = 2^{d + 2ᵈ + 1}` for `c ≥ log (2 (2d)² 2^{2ᵈ})`
(`C_E = 4096`, `c_E = log 18432` at `d = 3`). -/
theorem tsum_exp_neg_mul_latticeEdgeSize_le (n : ι → ℤ) {c : ℝ}
    (hc : log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    ∑' X : CubeDomain n, exp (-c * latticeEdgeSize (X : Finset (ι → ℤ))) ≤
      2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι) :=
  tsum_exp_neg_mul_treeLength_cubeSkeleton_le n hc

/-- **The linear spread in the edge size** (YM3 L42996–43008, `diam X ≤ M (d_j(X) + 2)`): for the
cube of `z` in a wall-connected domain `X` and any bond `x`,
`|x - z|₁ ≤ M cubeDist(x, X) + M d · d_j(X) + 3 M d`, `d = card ι`. -/
theorem oneNorm_sub_le_cubeDist_latticeEdgeSize {M : ℕ} (hM : 0 < M) {X : Finset (ι → ℤ)}
    (hX : ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) {z : ι → ℤ}
    (hz : cubeOf M z ∈ X) (x : LatticeLink (ι → ℤ) ι) :
    oneNorm (x.site - z) ≤ M * cubeDist M x X + (M * Fintype.card ι) * latticeEdgeSize X +
      3 * M * Fintype.card ι := by
  refine (oneNorm_sub_le_cubeDist hM hX hz x).trans ?_
  gcongr
  exact latticeLinearSize_le_latticeEdgeSize hX

namespace HessianDecay

variable [Nonempty ι] {Q : LocalHessian ι} {C κ m : ℝ}

/-- **The coupling increment of a decaying family is bounded**:
`|∑_u Π((u, μ), (0, ν)) u_μ u_ν| ≤ C K_d S_{m/2} (64/m²) S_{m/4}`, `S_a = ∑_w e^{-a |w|₁}`
(the summed form of `abs_hessianKernel_mul_le`); the constant depends only on `C`, `m` and
`d = #ι`. -/
theorem abs_couplingIncrement_le {M : ℕ} (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (μ ν : ι) :
    |couplingIncrement M Q μ ν| ≤ C * domainCountConst ι *
      (∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w)) *
        (64 / m ^ 2 * ∑' w : ι → ℤ, Real.exp (-(m / 4) * oneNorm w)) := by
  have hs := h.summable_couplingIncrement (M := M) hκ hm μ ν
  have hb : Summable fun u : ι → ℤ ↦ C * domainCountConst ι *
      (∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w)) *
        (64 / m ^ 2 * Real.exp (-(m / 4) * oneNorm u)) :=
    ((summable_exp_neg_mul_oneNorm (ι := ι) (m := m / 4) (by linarith)).mul_left _).mul_left _
  calc |couplingIncrement M Q μ ν|
      ≤ ∑' u : ι → ℤ, |hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ))| := by
        change |∑' u : ι → ℤ, hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ))| ≤ _
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun u : ι → ℤ ↦ hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ)))
          (by simpa only [Real.norm_eq_abs] using hs.abs)
    _ ≤ ∑' u : ι → ℤ, C * domainCountConst ι *
          (∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w)) *
            (64 / m ^ 2 * Real.exp (-(m / 4) * oneNorm u)) :=
        hs.abs.tsum_le_tsum (fun u ↦ h.abs_hessianKernel_mul_le hκ hm μ ν u) hb
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]

end HessianDecay

/-- **The pointed kernel on the one-cube domains**: if
`|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}` for all bonds and base points, the family
`Q'(X, z) = [X = {cubeOf M z}] Π(·, ·, z)` has the pointed kernel of `Q` and decays at every rate
in the linear size, which vanishes on one cube. -/
theorem exists_hessianDecay_pointedKernel_eq [Nonempty ι] {M : ℕ} {Q : LocalHessian ι} {C m : ℝ}
    (hQ : ∀ x y z, |pointedKernel M Q x y z| ≤
      C * exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z)))) :
    ∃ Q' : LocalHessian ι, HessianDecay Q' C (3 ^ Fintype.card ι *
      (2 * log (2 * Fintype.card ι) + 1)) m ∧
        ∀ x y z, pointedKernel M Q' x y z = pointedKernel M Q x y z := by
  classical
  set Q' : LocalHessian ι := fun X z x y ↦
    if X = {cubeOf M z} then pointedKernel M Q x y z else 0 with hQ'
  have hconn (n : ι → ℤ) : ((SimpleGraph.cubeWallGraph ι ℤ).induce
      ((({n} : Finset (ι → ℤ)) : Set (ι → ℤ)))).Connected := by
    have : Subsingleton ↥((({n} : Finset (ι → ℤ)) : Set (ι → ℤ))) := by
      rw [Finset.coe_singleton]
      exact Set.subsingleton_singleton.coe_sort
    have : Nonempty ↥((({n} : Finset (ι → ℤ)) : Set (ι → ℤ))) := ⟨⟨n, by simp⟩⟩
    exact SimpleGraph.Connected.mk SimpleGraph.Preconnected.of_subsingleton
  have hpt : ∀ x y z, pointedKernel M Q' x y z = pointedKernel M Q x y z := fun x y z ↦ by
    change ∑' X : CubeDomain (cubeOf M z), Q' X z x y = _
    rw [tsum_eq_single (⟨{cubeOf M z}, Finset.mem_singleton_self _, hconn _⟩ :
      CubeDomain (cubeOf M z)) fun X hX ↦ ?_]
    · simp only [hQ', ↓reduceIte]
    · have hne : (X : Finset (ι → ℤ)) ≠ {cubeOf M z} := fun h ↦ hX (Subtype.ext h)
      simp only [hQ', hne, ↓reduceIte]
  have hC : 0 ≤ C := by
    set x : LatticeLink (ι → ℤ) ι := ⟨0, Classical.arbitrary ι⟩
    have h := (abs_nonneg _).trans (hQ x x 0)
    exact (mul_nonneg_iff_of_pos_right (exp_pos _)).1 h
  refine ⟨Q', fun X z x y ↦ ?_, hpt⟩
  by_cases hX : X = {cubeOf M z}
  · simp only [hQ', hX, ↓reduceIte]
    rw [latticeLinearSize_singleton, mul_zero, exp_zero, mul_one]
    exact hQ x y z
  · simp only [hQ', hX, ↓reduceIte, abs_zero]
    positivity

/-- **The coupling increment from a bound on the pointed kernel**: if
`|Π(x, y, z)| ≤ C e^{-m (|x - z|₁ + |y - z|₁)}` for all bonds and base points, `m > 0`, then
`|∑_u Π((u, μ), (0, ν)) u_μ u_ν| ≤ C K_d S_{m/2} (64/m²) S_{m/4}`, `S_a = ∑_w e^{-a |w|₁}`. The
family on the one-cube domains (`exists_hessianDecay_pointedKernel_eq`) has the pointed kernel of
`Q` (`HessianDecay.abs_couplingIncrement_le`). -/
theorem abs_couplingIncrement_le_of_abs_pointedKernel_le [Nonempty ι] {M : ℕ}
    {Q : LocalHessian ι} {C m : ℝ} (hm : 0 < m)
    (hQ : ∀ x y z, |pointedKernel M Q x y z| ≤
      C * exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))))
    (μ ν : ι) :
    |couplingIncrement M Q μ ν| ≤ C * domainCountConst ι *
      (∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w)) *
        (64 / m ^ 2 * ∑' w : ι → ℤ, exp (-(m / 4) * oneNorm w)) := by
  obtain ⟨Q', hdec, hpt⟩ := exists_hessianDecay_pointedKernel_eq (M := M) hQ
  have hCI : couplingIncrement M Q μ ν = couplingIncrement M Q' μ ν := by
    simp only [couplingIncrement, hessianKernel, hpt]
  rw [hCI]
  exact HessianDecay.abs_couplingIncrement_le hdec le_rfl hm μ ν

end LatticeGauge
