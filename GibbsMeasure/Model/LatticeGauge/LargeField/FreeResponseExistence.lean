/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauMinimizerDecay
public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponseUniqueness
public import GibbsMeasure.Model.LatticeGauge.LargeField.UsableNorm
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusLimit

/-!
# Existence of the free-response columns

`YM3/YM3_main.tex` @5d883a6 (YM3), §"The quadratic coefficient of the local output",
"The free response" (L42799–42860). The free Landau response `𝖧_N` on the torus of side `N`
(L42646–42656) is, in the units of the fine lattice, the Landau minimiser
`H = constrainedMinimizer 𝒜⁻¹ Q` of the straight-line average `Q` of side `S = L^j` and the
block mean on the fine torus `(ℤ/SN)^ι` (T. Bałaban, CMP 99 (1985), 389, (3.126) at `U = 1`; the
carrier object of `GibbsMeasure.Model.LatticeGauge.Abelian.LandauMinimizerDecay`,
`𝒜 = lineLandauForm` at the weight `a = 1`). Its column `c` in the units of level `j`, read on
`ℤ^ι` through the reduction `fineTorusCast` matched to the blocks, is `torusFreeResponseColumn`;
its multiplier `ω = (Q 𝒜⁻¹ Qᵀ)⁻¹ - a'` is `torusFreeResponseMultiplier`.

* The torus identities of `H` (`transpose_curlMatrix_mul_curlMatrix_mul_constrainedMinimizer`:
  `curlᵀ curl H = Qᵀ ω`; `Q H = 1`; `divergence_constrainedMinimizer_dotProduct_eq_zero`: the Landau
  gauge) read on `ℤ^ι` give (I-82-31) for the lifted column at every bond, row and block test
  (`fineCurlTranspose_fineCurl_torusFreeResponseColumn`, `straightAverage_torusFreeResponseColumn`
  with the periodic source `δ_{π c}`, `gaugeTest_torusFreeResponseColumn`), through the explicit
  transposes on the torus (`transpose_curlMatrix_mulVec_curlMatrix_mulVec`,
  `transpose_torusLineAverage_mulVec_apply`), summation by parts against finitely supported
  functions (`tsum_mul_divergence_gradient`) and the reduction of a block test function into
  `ker Q′` (`torusSiteAverage_push_eq_zero`).
* The uniform bounds of the torus columns, in the level `j` and the side `N`
  (`exists_abs_torusFreeResponseColumn_le`, `exists_abs_torusFreeResponseColumn_sub_le`,
  `exists_abs_torusFreeResponseMultiplier_le`), from the carrier's Bałaban bounds of the Landau
  minimiser and of the inverse coarse propagator.
* **Existence** (`exists_isFreeResponseColumn_bounds`, `exists_isFreeResponseColumn`,
  `existsUnique_isFreeResponseColumn`): the source's compactness argument (L42853–42860): "Lift
  finite-torus columns to the infinite lattice and let `N → ∞`. Their values at the countably many
  bonds and rows are uniformly bounded, so a diagonal subsequence converges pointwise. Every
  equation and every blockwise gauge test involves finitely many values and passes to the limit.
  At a fixed row the periodic source is eventually `Y δ_c`. The uniform exponential bounds pass to
  the limit too. The uniqueness just proved identifies all subsequential limits."

Proof route: the source derives the uniform torus bounds from (I-93-47) at the trivial field and the
multiplier estimate in its proof (L42803–42808); here they are the carrier's Bałaban bounds of the
same torus object (`exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le`,
`..._apply_sub_le`, `exists_abs_inv_lineLandauCoarse_apply_le`), uniform in the level. The general
(I-93-47) at a regular datum `V₀` is not used and not proved here. NOT here: the periodization
identity eq:coefficient-response-periodization (it needs the uniqueness of the torus column).
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace LatticeGauge.LargeField

/-! ### The reductions of `ℤ^ι` onto the tori -/

section Projection

variable {ι : Type*} {S N : ℕ}

/-- **The fine reduction** `ℤ^ι → (ℤ/SN)^ι` matched to the blocks: `x ↦ π(x + ⌊S/2⌋)`. It sends
the block `S y + blockOffsets S` of `ℤ^ι` onto the block of `π y` of the torus
(`fineTorusCast_smul_add`). -/
def fineTorusCast (S N : ℕ) (x : ι → ℤ) : ι → ZMod (S * N) :=
  ZMod.torusCast (S * N) (x + fun _ ↦ ((S / 2 : ℕ) : ℤ))

theorem fineTorusCast_add (x v : ι → ℤ) :
    fineTorusCast S N (x + v) = fineTorusCast S N x + ZMod.torusCast (S * N) v := by
  rw [fineTorusCast, fineTorusCast, add_right_comm, map_add]

theorem fineTorusCast_sub (x v : ι → ℤ) :
    fineTorusCast S N (x - v) = fineTorusCast S N x - ZMod.torusCast (S * N) v := by
  rw [sub_eq_add_neg, fineTorusCast_add, map_neg, ← sub_eq_add_neg]

theorem fineTorusCast_add_single [DecidableEq ι] (x : ι → ℤ) (μ : ι) :
    fineTorusCast S N (x + Pi.single μ 1) = fineTorusCast S N x + Pi.single μ 1 := by
  rw [fineTorusCast_add, ZMod.torusCast_single]

theorem fineTorusCast_sub_single [DecidableEq ι] (x : ι → ℤ) (μ : ι) :
    fineTorusCast S N (x - Pi.single μ 1) = fineTorusCast S N x - Pi.single μ 1 := by
  rw [fineTorusCast_sub, ZMod.torusCast_single]

theorem fineTorusCast_add_zsmul_single [DecidableEq ι] (x : ι → ℤ) (k : ℤ) (μ : ι) :
    fineTorusCast S N (x + k • Pi.single μ 1) = fineTorusCast S N x + k • Pi.single μ 1 := by
  rw [fineTorusCast_add, map_zsmul, ZMod.torusCast_single]

theorem fineTorusCast_sub_zsmul_single [DecidableEq ι] (x : ι → ℤ) (k : ℤ) (μ : ι) :
    fineTorusCast S N (x - k • Pi.single μ 1) = fineTorusCast S N x - k • Pi.single μ 1 := by
  rw [fineTorusCast_sub, map_zsmul, ZMod.torusCast_single]

/-- **The fine reduction of a block**: `π(S y + m + ⌊S/2⌋) = c(π y) + m`, `c` the block centre
of the torus (`torusBlockCenter`). -/
theorem fineTorusCast_smul_add [NeZero N] (y m : ι → ℤ) :
    fineTorusCast S N ((S : ℤ) • y + m) =
      torusBlockCenter S N (ZMod.torusCast N y) + fun ν ↦ (m ν : ZMod (S * N)) := by
  rw [torusBlockCenter_torusCast]
  funext μ
  simp only [fineTorusCast, ZMod.torusCast_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The block of a reduced site**: `⌊π(x + ⌊S/2⌋)⌋ = π (intBlockIndex S x)`. -/
theorem torusBlockIndex_fineTorusCast [Finite ι] [LinearOrder ι] [NeZero S] [NeZero N]
    (x : ι → ℤ) :
    torusBlockIndex S N (fineTorusCast S N x) = ZMod.torusCast N (intBlockIndex S x) := by
  cases nonempty_fintype ι
  have hm := sub_smul_intBlockIndex_mem (NeZero.pos S) x
  have hx : x = (S : ℤ) • intBlockIndex S x + (x - (S : ℤ) • intBlockIndex S x) := by abel
  rw [hx, fineTorusCast_smul_add, (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
    (mem_blockOffsets.1 hm)).1, ← hx]

/-- **The torus distance of reduced sites** is the `ℓ¹` norm (`oneNorm`) of their difference when
every coordinate difference is less than `N / 2` (`torusDist_torusCast_eq`). -/
theorem torusDist_torusCast_eq_oneNorm [Fintype ι] [NeZero N] {y y' : ι → ℤ}
    (h : ∀ ν, 2 * |y ν - y' ν| < N) :
    torusDist (ZMod.torusCast N y) (ZMod.torusCast N y') = oneNorm (y - y') := by
  rw [torusDist_torusCast_eq h, oneNorm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs]

end Projection

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The torus Landau minimiser -/

section TorusMinimizer

variable {S N : ℕ} [NeZero S] [NeZero N]

/-- **The Landau minimiser stays in the Landau gauge**: `R ∂* H = 0` (CMP 95 (1.95), (1.103)),
`H = constrainedMinimizer 𝒜⁻¹ Q` for the Landau form `𝒜` of the straight-line average at
`a = 1`. -/
theorem landauGaugeOf_mul_constrainedMinimizer_lineLandauForm :
    landauGaugeOf (LinearMap.toMatrix' (Abelian.gradient (X := ι → ZMod (S * N)) (ι := ι)
        (Pi.single · 1))) (LinearMap.toMatrix' (Abelian.torusSiteAverage (ι := ι) S N)) *
      constrainedMinimizer (Abelian.lineLandauForm ι S N 1)⁻¹
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N)) = 0 := by
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (NeZero.pos S)
  have ha : (0 : ℝ) < 1 * (S : ℝ) ^ Fintype.card ι / (S : ℝ) ^ 4 := by positivity
  have hF := (Abelian.isAveragedComplex_torusLineAverage (ι := ι) (L := S)
    (N := N)).landauGaugeOf_mul_inv_landauFormOf_mul_transpose ha
  rw [constrainedMinimizer_eq_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (congrArg (· * _) hF).trans (Matrix.zero_mul _)

/-- **The Euler–Lagrange equation of the torus Landau minimiser** (CMP 95 (1.103) at `U = 1`; the
torus form of the first equation of (I-82-31), YM3 L42652): `curlᵀ curl H = Qᵀ (P⁻¹ - a' 1)`,
`P = Q 𝒜⁻¹ Qᵀ`, `a' = S^{d-4}` the weight of `QᵀQ` in the Landau form at `a = 1`. -/
theorem transpose_curlMatrix_mul_curlMatrix_mul_constrainedMinimizer :
    (Abelian.curlMatrix ι (S * N))ᵀ * Abelian.curlMatrix ι (S * N) *
        constrainedMinimizer (Abelian.lineLandauForm ι S N 1)⁻¹
          (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N)) =
      (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N))ᵀ *
        ((LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N) *
            (Abelian.lineLandauForm ι S N 1)⁻¹ *
            (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N))ᵀ)⁻¹ -
          (1 * (S : ℝ) ^ Fintype.card ι / (S : ℝ) ^ 4) • 1) := by
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (NeZero.pos S)
  have ha : (0 : ℝ) < 1 * (S : ℝ) ^ Fintype.card ι / (S : ℝ) ^ 4 := by positivity
  have hcx := Abelian.isAveragedComplex_torusLineAverage (ι := ι) (L := S) (N := N)
  have hdet := (isUnit_iff_isUnit_det _).1 (hcx.posDef_landauFormOf ha).isUnit
  have hQH := Abelian.mul_constrainedMinimizer_inv_lineLandauForm ι one_pos (n := S) (N := N)
  have hFH := landauGaugeOf_mul_constrainedMinimizer_lineLandauForm (ι := ι) (S := S) (N := N)
  set H := constrainedMinimizer (Abelian.lineLandauForm ι S N 1)⁻¹
    (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N)) with hHdef
  set Q := LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N)
  set D := Abelian.curlMatrix ι (S * N)
  set F := landauGaugeOf (LinearMap.toMatrix' (Abelian.gradient (X := ι → ZMod (S * N))
    (ι := ι) (Pi.single · 1))) (LinearMap.toMatrix' (Abelian.torusSiteAverage (ι := ι) S N))
  set a' : ℝ := 1 * (S : ℝ) ^ Fintype.card ι / (S : ℝ) ^ 4
  have hAH : Abelian.lineLandauForm ι S N 1 * H =
      Qᵀ * (Q * (Abelian.lineLandauForm ι S N 1)⁻¹ * Qᵀ)⁻¹ := by
    rw [hHdef, constrainedMinimizer_eq_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  have h2 : Abelian.lineLandauForm ι S N 1 * H = Dᵀ * D * H + a' • Qᵀ := by
    rw [show Abelian.lineLandauForm ι S N 1 = Dᵀ * D + Fᵀ * F + a' • (Qᵀ * Q) from rfl,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Fᵀ F H, hFH, Matrix.mul_zero, add_zero,
      Matrix.smul_mul, Matrix.mul_assoc Qᵀ Q H, hQH, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← hAH, h2, add_sub_cancel_right]

/-- **The Landau gauge condition of a column** (the torus form of the gauge test of (I-82-31),
YM3 L42652–42656, L42821–42823): the divergence of a column of `H` is orthogonal to the
Laplacians `Δ χ = ∂* ∂ χ` of the potentials with zero block means. -/
theorem divergence_constrainedMinimizer_dotProduct_eq_zero (c : LatticeLink (ι → ZMod N) ι)
    {χ : (ι → ZMod (S * N)) → ℝ} (hχ : Abelian.torusSiteAverage S N χ = 0) :
    Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (S * N)))
        (fun l ↦ constrainedMinimizer (Abelian.lineLandauForm ι S N 1)⁻¹
          (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N)) l c) ⬝ᵥ
      Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (S * N)))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (S * N))) χ) = 0 := by
  have hcx := Abelian.isAveragedComplex_torusLineAverage (ι := ι) (L := S) (N := N)
  have hFH := landauGaugeOf_mul_constrainedMinimizer_lineLandauForm (ι := ι) (S := S) (N := N)
  set H := constrainedMinimizer (Abelian.lineLandauForm ι S N 1)⁻¹
    (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N))
  set G := LinearMap.toMatrix' (Abelian.gradient (X := ι → ZMod (S * N)) (ι := ι)
    (Pi.single · 1))
  set Q' := LinearMap.toMatrix' (Abelian.torusSiteAverage (ι := ι) S N)
  have hM : landauGaugeMatrix G Q' * H = 0 := by
    rw [(landauGaugeOf_eq_and hcx.eq_zero).2, Matrix.mul_assoc, hFH, Matrix.mul_zero]
  have hv : landauGaugeMatrix G Q' *ᵥ (fun l ↦ H l c) = 0 := by
    funext i
    have := congrFun (congrFun hM i) c
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have hχ' : Q' *ᵥ χ = 0 := by rw [LinearMap.toMatrix'_mulVec, hχ]
  have h := landauGaugeMatrix_mulVec_eq_zero_iff.1 hv χ hχ'
  simp only [conjTranspose_eq_transpose_of_trivial, star_trivial] at h
  rw [Abelian.transpose_toMatrix'_gradient_mulVec, Abelian.transpose_toMatrix'_gradient_mulVec,
    LinearMap.toMatrix'_mulVec] at h
  exact h

end TorusMinimizer

/-! ### The explicit transposes on the torus -/

section TorusTranspose

/-- **`curlᵀ curl` on the torus is the cubical `d* d`** (`CubicalCochain.sum_coboundary_mul`). -/
theorem transpose_curlMatrix_mulVec_curlMatrix_mulVec {M : ℕ} [NeZero M]
    (u : LatticeLink (ι → ZMod M) ι → ℝ) (l : LatticeLink (ι → ZMod M) ι) :
    ((Abelian.curlMatrix ι M)ᵀ *ᵥ (Abelian.curlMatrix ι M *ᵥ u)) l =
      CubicalCochain.codiff (fun μ ↦ (Pi.single μ 1 : ι → ZMod M)) 1
        (CubicalCochain.coboundary (fun μ ↦ (Pi.single μ 1 : ι → ZMod M)) 1
          (u ∘ LatticeLink.equivCubicalCell.symm)) (LatticeLink.equivCubicalCell l) := by
  rw [Abelian.curlMatrix_mulVec]
  simp only [mulVec, dotProduct, transpose_apply, Abelian.curlMatrix, LinearMap.toMatrix'_apply,
    Abelian.curl_apply_eq_coboundary]
  rw [Equiv.sum_comp LatticePlaquette.equivCubicalCell (fun c ↦
    CubicalCochain.coboundary (fun μ ↦ (Pi.single μ 1 : ι → ZMod M)) 1
      ((Pi.single l (1 : ℝ)) ∘ LatticeLink.equivCubicalCell.symm) c *
    CubicalCochain.coboundary (fun μ ↦ (Pi.single μ 1 : ι → ZMod M)) 1
      (u ∘ LatticeLink.equivCubicalCell.symm) c), CubicalCochain.sum_coboundary_mul]
  rw [Fintype.sum_eq_single (LatticeLink.equivCubicalCell l) fun c hc ↦ ?_]
  · simp
  · have : LatticeLink.equivCubicalCell.symm c ≠ l := fun h ↦ hc (by rw [← h]; simp)
    simp [Pi.single_eq_of_ne this]

variable {S N : ℕ} [NeZero S] [NeZero N]

/-- The unique block decomposition of a site of the torus: `∑_z ∑_m [c(z) + m = w] f(z) =
f(⌊w⌋)`. -/
theorem sum_sum_ite_torusBlockCenter_add (w : ι → ZMod (S * N)) (f : (ι → ZMod N) → ℝ) :
    ∑ z, ∑ m ∈ (blockOffsets S : Finset (ι → ℤ)),
      (if torusBlockCenter S N z + (fun ν ↦ (m ν : ZMod (S * N))) = w then f z else 0) =
      f (torusBlockIndex S N w) := by
  rw [Fintype.sum_eq_single (torusBlockIndex S N w) fun z hz ↦ ?_]
  · rw [Finset.sum_eq_single (torusBlockOffset S N w) (fun m hm hne ↦ ?_) fun h ↦ ?_]
    · simp [torusBlockCenter_torusBlockIndex_add_torusBlockOffset w]
    · refine ite_eq_right fun h ↦ hne ?_
      rw [← h]
      exact ((torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
        (mem_blockOffsets.1 hm)).2).symm
    · exact absurd (mem_blockOffsets.2 (torusBlockOffset_mem_box w)) h
  · refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ hz ?_
    rw [← h]
    exact ((torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
      (mem_blockOffsets.1 hm)).1).symm

/-- **The straight-line average on the torus**: `(Q u)(c) = S^{-d} ∑_m ∑_{k<S} u(c(z) + m + k e_μ)`
(`torusLineAverage_apply`, `pathSum_replicate`). -/
theorem torusLineAverage_mulVec_apply (u : LatticeLink (ι → ZMod (S * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N) *ᵥ u) c =
      ∑ m ∈ (blockOffsets S : Finset (ι → ℤ)), ((S : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ k ∈ range S, u ⟨torusBlockCenter S N c.site + (fun ν ↦ (m ν : ZMod (S * N))) +
          k • Pi.single c.dir 1, c.dir⟩ := by
  rw [LinearMap.toMatrix'_mulVec, Abelian.torusLineAverage_apply]
  simp only [Abelian.pathSum_replicate, sum_zsmul_single_one]

/-- **The transpose of the straight-line average on the torus** (the torus form of YM3 L42644):
`(Qᵀ ω)(⟨u, μ⟩) = S^{-d} ∑_{k<S} ω(⟨⌊u - k e_μ⌋, μ⟩)`. -/
theorem transpose_torusLineAverage_mulVec_apply (ω : LatticeLink (ι → ZMod N) ι → ℝ)
    (l : LatticeLink (ι → ZMod (S * N)) ι) :
    ((LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N))ᵀ *ᵥ ω) l =
      ((S : ℝ) ^ Fintype.card ι)⁻¹ * ∑ k ∈ range S,
        ω ⟨torusBlockIndex S N (l.site - (k : ℤ) • Pi.single l.dir 1), l.dir⟩ := by
  have hrow (c : LatticeLink (ι → ZMod N) ι) :
      LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) S N) c l =
        ∑ k ∈ range S, ∑ m ∈ (blockOffsets S : Finset (ι → ℤ)), ((S : ℝ) ^ Fintype.card ι)⁻¹ *
          if c.dir = l.dir ∧ torusBlockCenter S N c.site + (fun ν ↦ (m ν : ZMod (S * N))) =
            l.site - (k : ℤ) • Pi.single l.dir 1 then 1 else 0 := by
    rw [LinearMap.toMatrix'_apply, ← LinearMap.toMatrix'_mulVec, torusLineAverage_mulVec_apply,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Pi.single_apply]
    refine if_congr ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩ rfl rfl
    · subst h
      exact ⟨rfl, by simp only [natCast_zsmul, add_sub_cancel_right]⟩
    · exact LatticeLink.ext (by rw [h2, h1, natCast_zsmul, sub_add_cancel]) h1
  simp only [mulVec, dotProduct, transpose_apply, hrow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Abelian.sum_latticeLink_eq, Fintype.sum_eq_single l.dir fun μ hμ ↦ ?_]
  · rw [← sum_sum_ite_torusBlockCenter_add (S := S) (l.site - (k : ℤ) • Pi.single l.dir 1)
      (fun z ↦ ((S : ℝ) ^ Fintype.card ι)⁻¹ * ω ⟨z, l.dir⟩)]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [true_and]
    split_ifs <;> ring
  · refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    simp [hμ]

end TorusTranspose

/-! ### The torus identities read on `ℤ^ι` -/

section Lift

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `d* d` commutes with the fine reduction. -/
theorem codiff_coboundary_one_comp_fineTorusCast {S : ℕ}
    (u : LatticeLink (ι → ZMod (S * N)) ι → ℝ) (x : ι → ℤ) (μ : ι) :
    CubicalCochain.codiff (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 1
        (CubicalCochain.coboundary (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) 1
          ((fun b : LatticeLink (ι → ℤ) ι ↦ u ⟨fineTorusCast S N b.site, b.dir⟩) ∘
            LatticeLink.equivCubicalCell.symm)) (CubicalCell.linkEquiv (x, μ)) =
      CubicalCochain.codiff (fun ν ↦ (Pi.single ν 1 : ι → ZMod (S * N))) 1
        (CubicalCochain.coboundary (fun ν ↦ (Pi.single ν 1 : ι → ZMod (S * N))) 1
          (u ∘ LatticeLink.equivCubicalCell.symm))
        (CubicalCell.linkEquiv (fineTorusCast S N x, μ)) := by
  rw [CubicalCochain.codiff_coboundary_one_apply, CubicalCochain.codiff_coboundary_one_apply]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv,
    fineTorusCast_add_single, fineTorusCast_sub_single]

/-- **`Dᵀ D` of a lifted torus field** (YM3 L42636–42638):
`Dᵀ D (u ∘ π) = L^{2j} (curlᵀ curl u) ∘ π`, `π` the fine reduction (`fineTorusCast`). -/
theorem fineCurlTranspose_fineCurl_comp_fineTorusCast (L j : ℕ) [NeZero L]
    (u : LatticeLink (ι → ZMod (L ^ j * N)) ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    fineCurlTranspose L j (fineCurl L j fun b' ↦ u ⟨fineTorusCast (L ^ j) N b'.site, b'.dir⟩) b =
      (L : ℝ) ^ (2 * j) * ((Abelian.curlMatrix ι (L ^ j * N))ᵀ *ᵥ
        (Abelian.curlMatrix ι (L ^ j * N) *ᵥ u)) ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ := by
  rw [fineCurlTranspose_fineCurl_eq, transpose_curlMatrix_mulVec_curlMatrix_mulVec,
    LatticeLink.equivCubicalCell_apply, LatticeLink.equivCubicalCell_apply,
    codiff_coboundary_one_comp_fineTorusCast]


/-- **`Qᵀ` of a lifted coarse field** (YM3 L42644): `Qᵀ (ω ∘ π) = L^{2j} (Qᵀ ω) ∘ π`, for the
fine weight `ξ³` and the coarse weight `1` on `ℤ^ι` and the plain sums on the torus. -/
theorem straightAverageTranspose_comp_torusCast (L j : ℕ) [NeZero L]
    (ω : LatticeLink (ι → ZMod N) ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    straightAverageTranspose L j (fun c ↦ ω ⟨ZMod.torusCast N c.site, c.dir⟩) b =
      (L : ℝ) ^ (2 * j) *
        ((LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))ᵀ *ᵥ ω)
          ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ := by
  rw [transpose_torusLineAverage_mulVec_apply]
  simp only [← fineTorusCast_sub_zsmul_single, torusBlockIndex_fineTorusCast]
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hc : (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) =
      (L : ℝ) ^ (2 * j) * (((L ^ j : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [levelSpacing, Nat.cast_pow, ← pow_mul]
    field_simp
    ring
  rw [straightAverageTranspose, hc, mul_assoc]

/-- **`Q` of a lifted fine field** (YM3 L42640–42641): `Q (u ∘ π) = ξ (Q u) ∘ π`. -/
theorem straightAverage_comp_fineTorusCast (L j : ℕ) [NeZero L]
    (u : LatticeLink (ι → ZMod (L ^ j * N)) ι → ℝ) (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (fun b ↦ u ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩) c =
      levelSpacing L j *
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N) *ᵥ u)
          ⟨ZMod.torusCast N c.site, c.dir⟩ := by
  rw [torusLineAverage_mulVec_apply, straightAverage, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [fineTorusCast_add_zsmul_single]
  simp only [fineTorusCast_smul_add]
  simp only [natCast_zsmul, Nat.cast_pow, ← pow_mul]

omit [NeZero N] in
/-- **`d*` of a lifted fine field**: `d* (u ∘ π) = L^j (δ u) ∘ π`. -/
theorem fineDivergence_comp_fineTorusCast (L j : ℕ)
    (u : LatticeLink (ι → ZMod (L ^ j * N)) ι → ℝ) (x : ι → ℤ) :
    fineDivergence L j (fun b ↦ u ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩) x =
      (L : ℝ) ^ j * Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) u
        (fineTorusCast (L ^ j) N x) := by
  rw [fineDivergence, Abelian.divergence_apply, levelSpacing, inv_inv]
  simp only [fineTorusCast_sub_single]

omit [NeZero N] [LinearOrder ι] in
/-- The site Laplacian `δ ∇ f (x) = ∑_μ ((f x - f (x - e_μ)) - (f (x + e_μ) - f x))`. -/
theorem divergence_gradient_apply {X : Type*} [AddCommGroup X] (e : ι → X) (f : X → ℝ)
    (x : X) :
    Abelian.divergence e (Abelian.gradient e f) x =
      ∑ μ, ((f x - f (x - e μ)) - (f (x + e μ) - f x)) := by
  rw [Abelian.divergence_apply]
  simp only [Abelian.gradient_apply, LatticeLink.target_mk, sub_add_cancel]

omit [NeZero N] in
/-- The site Laplacian commutes with the fine reduction. -/
theorem divergence_gradient_comp_fineTorusCast {S : ℕ} (f : (ι → ZMod (S * N)) → ℝ)
    (x : ι → ℤ) :
    Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) (f ∘ fineTorusCast S N)) x =
      Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (S * N)))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (S * N))) f)
          (fineTorusCast S N x) := by
  rw [divergence_gradient_apply, divergence_gradient_apply]
  simp only [Function.comp_apply, fineTorusCast_add_single, fineTorusCast_sub_single]

omit [NeZero N] in
/-- **The fine Laplacian** `Δ = d* d = L^{2j} δ ∇` (YM3 L42638). -/
theorem fineLaplacian_eq (L j : ℕ) (χ : (ι → ℤ) → ℝ) (x : ι → ℤ) :
    fineLaplacian L j χ x = (L : ℝ) ^ (2 * j) *
      Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) χ) x := by
  rw [fineLaplacian, fineDivergence, Abelian.divergence_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [fineGradient, Abelian.gradient_apply, levelSpacing, inv_inv, pow_mul]
  ring

end Lift

/-! ### Summation by parts and the reduction of finitely supported site functions -/

section Finite

omit [Fintype ι] [LinearOrder ι] in
theorem summable_mul_comp_add {A χ : (ι → ℤ) → ℝ} (hχ : (Function.support χ).Finite)
    (v : ι → ℤ) : Summable fun x ↦ A x * χ (x + v) :=
  summable_of_hasFiniteSupport ((hχ.preimage (add_left_injective v).injOn).subset
    (Function.support_mul_subset_right _ _))

omit [Fintype ι] [LinearOrder ι] in
theorem summable_comp_mul {A χ : (ι → ℤ) → ℝ} (hχ : (Function.support χ).Finite) :
    Summable fun x ↦ A x * χ x :=
  summable_of_hasFiniteSupport (hχ.subset (Function.support_mul_subset_right _ _))

omit [Fintype ι] [LinearOrder ι] in
theorem tsum_mul_comp_add (A χ : (ι → ℤ) → ℝ) (v : ι → ℤ) :
    ∑' x, A x * χ (x + v) = ∑' x, A (x - v) * χ x := by
  rw [← (Equiv.subRight v).tsum_eq]
  simp only [Equiv.subRight_apply, sub_add_cancel]

/-- **Summation by parts for the site Laplacian** against a finitely supported function:
`∑_x A(x) (δ∇χ)(x) = ∑_x (δ∇A)(x) χ(x)`. -/
theorem tsum_mul_divergence_gradient {A χ : (ι → ℤ) → ℝ} (hχ : (Function.support χ).Finite) :
    ∑' x, A x * Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) χ) x =
      ∑' x, Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) A) x * χ x := by
  simp only [divergence_gradient_apply]
  have e1 : ∀ x, A x * ∑ μ, ((χ x - χ (x - Pi.single μ 1)) - (χ (x + Pi.single μ 1) - χ x)) =
      ∑ μ, (2 * (A x * χ x) - A x * χ (x + -Pi.single μ 1) -
        A x * χ (x + Pi.single μ 1)) := fun x ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← sub_eq_add_neg]
    ring
  have e2 : ∀ x, (∑ μ, ((A x - A (x - Pi.single μ 1)) - (A (x + Pi.single μ 1) - A x))) * χ x =
      ∑ μ, (2 * (A x * χ x) - A (x - -Pi.single μ 1) * χ x -
        A (x - Pi.single μ 1) * χ x) := fun x ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sub_neg_eq_add]
    ring
  simp only [e1, e2]
  have hs0 := summable_comp_mul (A := A) hχ
  have hs1 : ∀ μ : ι, Summable fun x ↦ A x * χ (x + -Pi.single μ 1) :=
    fun μ ↦ summable_mul_comp_add hχ _
  have hs2 : ∀ μ : ι, Summable fun x ↦ A x * χ (x + Pi.single μ 1) :=
    fun μ ↦ summable_mul_comp_add hχ _
  have hs3 : ∀ μ : ι, Summable fun x ↦ A (x - -Pi.single μ 1) * χ x :=
    fun μ ↦ summable_comp_mul hχ
  have hs4 : ∀ μ : ι, Summable fun x ↦ A (x - Pi.single μ 1) * χ x :=
    fun μ ↦ summable_comp_mul hχ
  have hs5 : Summable fun x ↦ 2 * (A x * χ x) := hs0.mul_left 2
  have hL : ∀ μ : ι, Summable fun x ↦
      2 * (A x * χ x) - A x * χ (x + -Pi.single μ 1) - A x * χ (x + Pi.single μ 1) :=
    fun μ ↦ (hs5.sub (hs1 μ)).sub (hs2 μ)
  have hR : ∀ μ : ι, Summable fun x ↦
      2 * (A x * χ x) - A (x - -Pi.single μ 1) * χ x - A (x - Pi.single μ 1) * χ x :=
    fun μ ↦ (hs5.sub (hs3 μ)).sub (hs4 μ)
  rw [Summable.tsum_finsetSum fun μ _ ↦ hL μ, Summable.tsum_finsetSum fun μ _ ↦ hR μ]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Summable.tsum_sub (hs5.sub (hs1 μ)) (hs2 μ), Summable.tsum_sub hs5 (hs1 μ),
    Summable.tsum_sub (hs5.sub (hs3 μ)) (hs4 μ), Summable.tsum_sub hs5 (hs3 μ),
    tsum_mul_comp_add, tsum_mul_comp_add]

omit [LinearOrder ι] in
/-- **The reduction of a finitely supported function**: for every map `p` to a finite set,
`∑_x F(p x) χ(x) = ∑_w F(w) (p_* χ)(w)`, `(p_* χ)(w) = ∑_{p x = w} χ(x)`. -/
theorem tsum_comp_mul_eq_sum {X Y : Type*} [Fintype Y] [DecidableEq Y] (p : X → Y)
    (F : Y → ℝ) {χ : X → ℝ} (hχ : (Function.support χ).Finite) :
    ∑' x, F (p x) * χ x = ∑ w, F w * ∑' x, if p x = w then χ x else 0 := by
  have hs (w : Y) : Summable fun x ↦ F w * if p x = w then χ x else 0 :=
    summable_of_hasFiniteSupport (hχ.subset fun x hx ↦ by
      by_contra h
      simp [Function.notMem_support.1 h] at hx)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun w _ ↦ hs w]
  refine tsum_congr fun x ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp


omit [LinearOrder ι] in
/-- `δ∇` is symmetric on a finite lattice: `⟨δ∇f, g⟩ = ⟨f, δ∇g⟩` (`sum_gradient_mul`). -/
theorem sum_divergence_gradient_mul_comm {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)
    (f g : X → ℝ) :
    ∑ w, Abelian.divergence e (Abelian.gradient e f) w * g w =
      ∑ w, f w * Abelian.divergence e (Abelian.gradient e g) w := by
  calc ∑ w, Abelian.divergence e (Abelian.gradient e f) w * g w
      = ∑ w, g w * Abelian.divergence e (Abelian.gradient e f) w :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ l, Abelian.gradient e g l * Abelian.gradient e f l :=
        (Abelian.sum_gradient_mul e g (Abelian.gradient e f)).symm
    _ = ∑ l, Abelian.gradient e f l * Abelian.gradient e g l :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ w, f w * Abelian.divergence e (Abelian.gradient e g) w :=
        Abelian.sum_gradient_mul e f (Abelian.gradient e g)

/-- **A block test function reduces into `ker Q′`**: if `χ` is supported in the block
`S y + blockOffsets S` of `ℤ^ι` with zero sum there, its reduction `π_* χ` to the torus
(`(π_* χ)(w) = ∑_{π x = w} χ(x)`) has zero block means. -/
theorem torusSiteAverage_push_eq_zero {S N : ℕ} [NeZero S] [NeZero N] (y : ι → ℤ)
    {χ : (ι → ℤ) → ℝ}
    (hχ : ∀ x, χ x ≠ 0 → x - (S : ℤ) • y ∈ (blockOffsets S : Finset (ι → ℤ)))
    (hsum : ∑ m ∈ (blockOffsets S : Finset (ι → ℤ)), χ ((S : ℤ) • y + m) = 0) :
    Abelian.torusSiteAverage S N
      (fun w ↦ ∑' x, if fineTorusCast S N x = w then χ x else 0) = 0 := by
  have hblock (w : ι → ZMod (S * N)) : (∑' x, if fineTorusCast S N x = w then χ x else 0) =
      ∑ m ∈ (blockOffsets S : Finset (ι → ℤ)),
        if fineTorusCast S N ((S : ℤ) • y + m) = w then χ ((S : ℤ) • y + m) else 0 := by
    rw [tsum_eq_sum (s := (blockOffsets S).image fun m ↦ (S : ℤ) • y + m) fun x hx ↦ ?_]
    · exact Finset.sum_image fun m _ m' _ h ↦ add_left_cancel h
    · have : χ x = 0 := by
        by_contra h
        exact hx (Finset.mem_image.2 ⟨x - (S : ℤ) • y, hχ x h, by abel⟩)
      simp [this]
  have key (z : ι → ZMod N) (m : ι → ℤ) (hm : m ∈ (blockOffsets S : Finset (ι → ℤ))) :
      ∑ m' ∈ (blockOffsets S : Finset (ι → ℤ)),
        (if torusBlockCenter S N (ZMod.torusCast N y) + (fun ν ↦ (m' ν : ZMod (S * N))) =
          torusBlockCenter S N z + (fun ν ↦ (m ν : ZMod (S * N)))
          then χ ((S : ℤ) • y + m') else 0) =
        if ZMod.torusCast N y = z then χ ((S : ℤ) • y + m) else 0 := by
    have hm1 := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (N := N) z
      (mem_blockOffsets.1 hm)
    rw [Finset.sum_eq_single m (fun m' hm' hne ↦ ite_eq_right fun h ↦ hne ?_)
      fun h ↦ absurd hm h]
    · by_cases hz : ZMod.torusCast N y = z
      · subst hz
        simp
      · rw [ite_eq_right fun h ↦ hz ?_, ite_eq_right hz]
        have h2 := congrArg (torusBlockIndex S N) h
        rwa [(torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
          (mem_blockOffsets.1 hm)).1, hm1.1] at h2
    · have h2 := congrArg (torusBlockOffset S N) h
      rwa [(torusBlockIndex_torusBlockOffset_torusBlockCenter_add _
        (mem_blockOffsets.1 hm')).2, hm1.2] at h2
  funext z
  rw [Abelian.torusSiteAverage_apply, Pi.zero_apply]
  simp only [sum_zsmul_single_one, hblock, fineTorusCast_smul_add]
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [key z m hm]]
  by_cases hz : ZMod.torusCast N y = z
  · simp only [hz, ite_true]
    rw [← Finset.mul_sum, hsum, mul_zero]
  · simp [hz]

end Finite

/-! ### The finite-torus column -/

section TorusColumn

variable (L j N : ℕ) [NeZero L] [NeZero N]

/-- **The finite-torus free-response column, lifted to `ℤ^ι`** (YM3 L42646–42656, L42853): the
column `h^N_{pr c}` of the free Landau response on the torus of side `N` at level `j`, in the units
of level `j`, read on `ℤ^ι` through the fine reduction:
`h(b) = L^j H(π b, π c)`, `H = constrainedMinimizer 𝒜⁻¹ Q` the Landau minimiser of the
straight-line average of side `L^j` (`𝒜 = lineLandauForm` at the weight `a = 1`). -/
noncomputable def torusFreeResponseColumn (c b : LatticeLink (ι → ℤ) ι) : ℝ :=
  (L : ℝ) ^ j * constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹
    (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))
    ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩

/-- **The multiplier of the finite-torus column, lifted to `ℤ^ι`** (YM3 L42652, the `ω` of
(I-82-31)): `ω(c') = L^j W(π c', π c)`, `W = (Q 𝒜⁻¹ Qᵀ)⁻¹ - a' 1`, `a' = (L^j)^{d-4}`. -/
noncomputable def torusFreeResponseMultiplier (c c' : LatticeLink (ι → ℤ) ι) : ℝ :=
  (L : ℝ) ^ j * (((LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N) *
      (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹ *
      (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))ᵀ)⁻¹ -
    (1 * ((L ^ j : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ j : ℕ) : ℝ) ^ 4) •
      (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ))
    ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩)

/-- The torus column is the lift of `L^j` times a column of the torus minimiser. -/
theorem torusFreeResponseColumn_eq (c : LatticeLink (ι → ℤ) ι) :
    torusFreeResponseColumn L j N c = fun b ↦ ((L : ℝ) ^ j • fun l ↦
      constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N)) l
          ⟨ZMod.torusCast N c.site, c.dir⟩) ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ :=
  rfl

/-- The torus multiplier is the lift of `L^j` times a column of `W`. -/
theorem torusFreeResponseMultiplier_eq (c : LatticeLink (ι → ℤ) ι) :
    torusFreeResponseMultiplier L j N c = fun c' ↦ ((L : ℝ) ^ j • fun c'' ↦
      ((LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N) *
        (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹ *
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))ᵀ)⁻¹ -
      (1 * ((L ^ j : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ j : ℕ) : ℝ) ^ 4) •
        (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)) c''
        ⟨ZMod.torusCast N c.site, c.dir⟩) ⟨ZMod.torusCast N c'.site, c'.dir⟩ :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- A column of a matrix product is the matrix applied to the column. -/
theorem mulVec_col {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) (k : o) :
    (A *ᵥ fun i ↦ B i k) = fun i ↦ (A * B) i k :=
  rfl

/-- **The first equation of (I-82-31) for the torus column** (YM3 L42652):
`Dᵀ D h = Qᵀ ω` at every bond of `ℤ^ι`. -/
theorem fineCurlTranspose_fineCurl_torusFreeResponseColumn (c b : LatticeLink (ι → ℤ) ι) :
    fineCurlTranspose L j (fineCurl L j (torusFreeResponseColumn L j N c)) b =
      straightAverageTranspose L j (torusFreeResponseMultiplier L j N c) b := by
  rw [torusFreeResponseColumn_eq, fineCurlTranspose_fineCurl_comp_fineTorusCast,
    torusFreeResponseMultiplier_eq, straightAverageTranspose_comp_torusCast, mulVec_smul,
    mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_col, mulVec_col,
    transpose_curlMatrix_mul_curlMatrix_mul_constrainedMinimizer]

/-- **The second equation of (I-82-31) for the torus column** (YM3 L42652): `Q h = δ_{π c}` read
through the reduction of the coarse bonds. -/
theorem straightAverage_torusFreeResponseColumn (c c' : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (torusFreeResponseColumn L j N c) c' =
      (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)
        ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ := by
  have hL : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  rw [torusFreeResponseColumn_eq, straightAverage_comp_fineTorusCast, mulVec_smul, mulVec_col,
    Abelian.mul_constrainedMinimizer_inv_lineLandauForm ι one_pos, Pi.smul_apply, smul_eq_mul,
    levelSpacing, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- **The blockwise gauge tests of (I-82-31) for the torus column** (YM3 L42653–42656):
`(d* h, Δ χ)_ξ = 0` for every `χ` supported in one fine block with zero sum there (the reduction
of `χ` to the torus has zero block means, and the column is in the Landau gauge). -/
theorem gaugeTest_torusFreeResponseColumn (c : LatticeLink (ι → ℤ) ι) (y : ι → ℤ)
    (χ : (ι → ℤ) → ℝ)
    (hχ : ∀ x, χ x ≠ 0 → x - ((L ^ j : ℕ) : ℤ) • y ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)))
    (hsum : ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), χ (((L ^ j : ℕ) : ℤ) • y + m) = 0) :
    levelSpacing L j ^ 3 * ∑' x, fineDivergence L j (torusFreeResponseColumn L j N c) x *
      fineLaplacian L j χ x = 0 := by
  set Q := LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N)
  set H := constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹ Q
  set ct : LatticeLink (ι → ZMod N) ι := ⟨ZMod.torusCast N c.site, c.dir⟩
  set dv : (ι → ZMod (L ^ j * N)) → ℝ :=
    Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) (fun l' ↦ H l' ct)
  set χt : (ι → ZMod (L ^ j * N)) → ℝ :=
    fun w ↦ ∑' x, if fineTorusCast (L ^ j) N x = w then χ x else 0
  have hfin : (Function.support χ).Finite :=
    (((blockOffsets (L ^ j)).image fun m ↦ ((L ^ j : ℕ) : ℤ) • y + m).finite_toSet).subset
      fun x hx ↦ Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hχ x hx, by abel⟩)
  have hker : Abelian.torusSiteAverage (L ^ j) N χt = 0 :=
    torusSiteAverage_push_eq_zero (N := N) y hχ hsum
  have hgauge : dv ⬝ᵥ Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N)))
      (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) χt) = 0 :=
    divergence_constrainedMinimizer_dotProduct_eq_zero (S := L ^ j) ct hker
  have hdiv (x : ι → ℤ) : fineDivergence L j (torusFreeResponseColumn L j N c) x =
      (L : ℝ) ^ j * ((L : ℝ) ^ j * dv (fineTorusCast (L ^ j) N x)) := by
    have h := fineDivergence_comp_fineTorusCast (N := N) L j
      ((L : ℝ) ^ j • fun l' ↦ H l' ct) x
    rw [map_smul] at h
    exact h
  have hsbp : ∑' x, dv (fineTorusCast (L ^ j) N x) *
        Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
          (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) χ) x =
      ∑' x, Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
          (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
            (dv ∘ fineTorusCast (L ^ j) N)) x * χ x :=
    tsum_mul_divergence_gradient hfin
  have hlift : ∀ x, Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
      (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) (dv ∘ fineTorusCast (L ^ j) N)) x =
      Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N)))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) dv)
          (fineTorusCast (L ^ j) N x) :=
    divergence_gradient_comp_fineTorusCast dv
  have hpush : ∑' x, Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N)))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) dv)
          (fineTorusCast (L ^ j) N x) * χ x =
      ∑ w, Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N)))
        (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) dv) w * χt w :=
    tsum_comp_mul_eq_sum (fineTorusCast (L ^ j) N) _ hfin
  have hsym := sum_divergence_gradient_mul_comm
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ j * N))) dv χt
  have e (x : ι → ℤ) : fineDivergence L j (torusFreeResponseColumn L j N c) x *
      fineLaplacian L j χ x = (L : ℝ) ^ j * (L : ℝ) ^ j * (L : ℝ) ^ (2 * j) *
        (dv (fineTorusCast (L ^ j) N x) * Abelian.divergence (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
          (Abelian.gradient (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) χ) x) := by
    rw [hdiv, fineLaplacian_eq]
    ring
  rw [tsum_congr e, tsum_mul_left, hsbp, tsum_congr fun x ↦ by rw [hlift x], hpush]
  rw [hsym]
  change _ * (_ * (dv ⬝ᵥ _)) = 0
  rw [hgauge, mul_zero, mul_zero]

end TorusColumn

/-! ### The uniform bounds of the torus columns -/

section Bounds

variable [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The torus columns decay at the block scale, uniformly in the level and the side**
(CMP 99 (3.126) at `U = 1`, `exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le`; the
first bound of (II-56-6) on the torus): `|h^N_c(b)| ≤ B e^{-δ d(⌊b⌋, c)}`. -/
theorem exists_abs_torusFreeResponseColumn_le (hL : 2 ≤ L) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (j N : ℕ) [NeZero N] (c b : LatticeLink (ι → ℤ) ι),
      |torusFreeResponseColumn L j N c b| ≤ B * Real.exp (-(δ * torusDist
        (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site))) := by
  obtain ⟨B, δ, hB, hδ, h⟩ :=
    Abelian.exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le ι hL one_pos
  refine ⟨B, δ, hB, hδ, fun j N _ c b ↦ ?_⟩
  have hb := h j N ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩
  simp only [Abelian.linkBlock, torusBlockIndex_fineTorusCast] at hb
  have hL' : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  rw [torusFreeResponseColumn, abs_mul, abs_of_pos hL']
  calc (L : ℝ) ^ j * |constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))
        ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩|
      ≤ (L : ℝ) ^ j * (B / (L : ℝ) ^ j * Real.exp (-(δ * torusDist
        (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site)))) :=
        mul_le_mul_of_nonneg_left hb hL'.le
    _ = _ := by field_simp

/-- **The first differences of the torus columns** (CMP 99 (3.126) at `U = 1`, the second bound of
(II-56-6) on the torus): `L^j |h^N_c(b + e_ν) - h^N_c(b)| ≤ B e^{-δ d(⌊b⌋, c)}`. -/
theorem exists_abs_torusFreeResponseColumn_sub_le (hL : 2 ≤ L) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (j N : ℕ) [NeZero N] (ν : ι) (c b : LatticeLink (ι → ℤ) ι),
      (L : ℝ) ^ j * |torusFreeResponseColumn L j N c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        torusFreeResponseColumn L j N c b| ≤ B * Real.exp (-(δ * torusDist
          (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site))) := by
  obtain ⟨B, δ, hB, hδ, h⟩ :=
    Abelian.exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_sub_le ι hL one_pos
  refine ⟨B, δ, hB, hδ, fun j N _ ν c b ↦ ?_⟩
  have hb := h j N ν ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩
  simp only [Abelian.linkBlock, torusBlockIndex_fineTorusCast] at hb
  have hL' : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  rw [torusFreeResponseColumn, torusFreeResponseColumn, fineTorusCast_add_single, ← mul_sub,
    abs_mul, abs_of_pos hL', ← mul_assoc]
  calc (L : ℝ) ^ j * (L : ℝ) ^ j * |constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))
        ⟨fineTorusCast (L ^ j) N b.site + Pi.single ν 1, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ -
      constrainedMinimizer (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹
        (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))
        ⟨fineTorusCast (L ^ j) N b.site, b.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩|
      ≤ (L : ℝ) ^ j * (L : ℝ) ^ j * (B / ((L : ℝ) ^ j) ^ 2 * Real.exp (-(δ * torusDist
        (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site)))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

/-- **The multipliers of the torus columns decay** (CMP 99 (3.132) at `U = 1`,
`exists_abs_inv_lineLandauCoarse_apply_le`): `|ω^N_c(c')| ≤ B L^j (L^j)^{d-4} e^{-δ d(c', c)}`. -/
theorem exists_abs_torusFreeResponseMultiplier_le (hL : 2 ≤ L) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (j N : ℕ) [NeZero N] (c c' : LatticeLink (ι → ℤ) ι),
      |torusFreeResponseMultiplier L j N c c'| ≤ B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^
        Fintype.card ι / ((L : ℝ) ^ j) ^ 4 * Real.exp (-(δ * torusDist
          (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site))) := by
  obtain ⟨B, δ, hB, hδ, h⟩ := Abelian.exists_abs_inv_lineLandauCoarse_apply_le ι hL one_pos
  refine ⟨B + 1, δ, by positivity, hδ, fun j N _ c c' ↦ ?_⟩
  have hb := h j N ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩
  have hL' : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  set E := Real.exp (-(δ * torusDist (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site)))
  set s := ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4
  have hs : 0 ≤ s := by positivity
  have hone : |(1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)
      ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩| ≤ E := by
    by_cases he : (⟨ZMod.torusCast N c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) =
      ⟨ZMod.torusCast N c.site, c.dir⟩
    · rw [he, Matrix.one_apply_eq, abs_one]
      have hsite : ZMod.torusCast N c'.site = ZMod.torusCast N c.site :=
        congrArg LatticeLink.site he
      simp only [E, hsite, torusDist_self, mul_zero, neg_zero, Real.exp_zero, le_refl]
    · rw [Matrix.one_apply_ne he, abs_zero]
      exact (Real.exp_pos _).le
  rw [torusFreeResponseMultiplier, abs_mul, abs_of_pos hL', Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_pow, one_mul]
  calc (L : ℝ) ^ j * |(LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N) *
          (Abelian.lineLandauForm ι (L ^ j) N 1)⁻¹ *
          (LinearMap.toMatrix' (Abelian.torusLineAverage (ι := ι) (L ^ j) N))ᵀ)⁻¹
          ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ -
        s * (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)
          ⟨ZMod.torusCast N c'.site, c'.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩|
      ≤ (L : ℝ) ^ j * (B * s * E + s * E) := by
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (hb.trans_eq (by simp only [s]; ring)) ?_)) hL'.le
        rw [abs_mul, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left hone hs
    _ = _ := by ring

end Bounds

/-! ### Passage to the limit -/

section Limit

omit [Fintype ι] [LinearOrder ι] in
theorem eventually_two_mul_abs_lt [Finite ι] {φ : ℕ → ℕ} (hφ : StrictMono φ) (d : ι → ℤ) :
    ∀ᶠ n in atTop, ∀ ν, 2 * |d ν| < ((φ n + 1 : ℕ) : ℤ) := by
  cases nonempty_fintype ι
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (∑ ν, (2 * |d ν|).toNat)] with n hn ν
  have h1 : (2 * |d ν|).toNat ≤ ∑ ν', (2 * |d ν'|).toNat :=
    Finset.single_le_sum (f := fun ν' ↦ (2 * |d ν'|).toNat) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ ν)
  have h2 : (((2 * |d ν|).toNat : ℕ) : ℤ) = 2 * |d ν| := Int.toNat_of_nonneg (by positivity)
  have h3 : 2 * |d ν| ≤ (φ n : ℤ) := by
    rw [← h2]
    exact_mod_cast h1.trans hn
  push_cast
  linarith

omit [Fintype ι] [LinearOrder ι] in
theorem eq_of_torusCast_eq_of_two_mul_abs_lt {N : ℕ} {y y' : ι → ℤ} (h : ∀ ν, 2 * |y ν - y' ν| < N)
    (he : ZMod.torusCast N y = ZMod.torusCast N y') : y = y' := by
  funext ν
  have h1 := congrFun he ν
  rw [ZMod.torusCast_apply, ZMod.torusCast_apply, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := h ν
  have h3 : |y' ν - y ν| < N := by
    rw [abs_sub_comm]
    linarith [abs_nonneg (y ν - y' ν)]
  have := Int.eq_zero_of_abs_lt_dvd h1 h3
  linarith

/-- A site of `ℤ^ι` is within `S` times the `ℓ¹` distance of its block from `c`, plus `‖c‖ + 1`. -/
theorem norm_le_mul_oneNorm_intBlockIndex_sub {S : ℕ} [NeZero S] (x c : ι → ℤ) :
    ‖x‖ ≤ S * (oneNorm (intBlockIndex S x - c) + ‖c‖ + 1) := by
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (NeZero.pos S)
  have h0 : 0 ≤ oneNorm (intBlockIndex S x - c) := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ ?_
  have hm := mem_blockOffsets.1 (sub_smul_intBlockIndex_mem (NeZero.pos S) x) ν
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
  have hmS : |x ν - (S : ℤ) * intBlockIndex S x ν| ≤ S := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> omega
  have hz : |x ν| ≤ (S : ℤ) * |intBlockIndex S x ν - c ν| + (S : ℤ) * |c ν| + S := by
    have e1 : x ν = (S : ℤ) * (intBlockIndex S x ν - c ν) + (S : ℤ) * c ν +
        (x ν - (S : ℤ) * intBlockIndex S x ν) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) hmS)
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg S)]
  have hc : |((c ν : ℤ) : ℝ)| ≤ ‖c‖ := by
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm c ν
  have hs : |((intBlockIndex S x ν - c ν : ℤ) : ℝ)| ≤ oneNorm (intBlockIndex S x - c) :=
    Finset.single_le_sum (f := fun ν' ↦ |(((intBlockIndex S x - c) ν' : ℤ) : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν)
  have hz' : |((x ν : ℤ) : ℝ)| ≤ (S : ℝ) * |((intBlockIndex S x ν - c ν : ℤ) : ℝ)| +
      (S : ℝ) * |((c ν : ℤ) : ℝ)| + S := by exact_mod_cast hz
  rw [Int.norm_eq_abs]
  nlinarith

/-- An exponential bound in the block distance gives the decay of `IsFreeResponseColumn`. -/
theorem exists_abs_le_exp_norm {S : ℕ} [NeZero S] {h : LatticeLink (ι → ℤ) ι → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (c : ι → ℤ)
    (hh : ∀ b, |h b| ≤ B * Real.exp (-(δ * oneNorm (intBlockIndex S b.site - c)))) :
    ∃ C δ' : ℝ, 0 < δ' ∧ ∀ b, |h b| ≤ C * Real.exp (-δ' * ‖b.site‖) := by
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (NeZero.pos S)
  refine ⟨B * Real.exp (δ * (‖c‖ + 1)), δ / S, div_pos hδ hS, fun b ↦ (hh b).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  have h1 := norm_le_mul_oneNorm_intBlockIndex_sub (S := S) b.site c
  have h2 : δ / S * ‖b.site‖ ≤ δ * (oneNorm (intBlockIndex S b.site - c) + ‖c‖ + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS]
    nlinarith
  linarith

variable (L j : ℕ)

omit [Fintype ι] in
theorem continuous_fineCurl_apply (p : LatticePlaquette (ι → ℤ) ι) :
    Continuous fun g : LatticeLink (ι → ℤ) ι → ℝ ↦ fineCurl L j g p := by
  simp only [fineCurl, Abelian.curl_apply]
  fun_prop

theorem continuous_fineCurlTranspose_fineCurl_apply (b : LatticeLink (ι → ℤ) ι) :
    Continuous fun g : LatticeLink (ι → ℤ) ι → ℝ ↦ fineCurlTranspose L j (fineCurl L j g) b := by
  unfold fineCurlTranspose
  refine continuous_const.mul (continuous_finsetSum _ fun ν _ ↦ ?_)
  rcases lt_trichotomy b.dir ν with h1 | h1 | h1
  · simp only [h1, ↓reduceDIte]
    exact (continuous_fineCurl_apply L j _).sub (continuous_fineCurl_apply L j _)
  · subst h1
    simp only [lt_irrefl, ↓reduceDIte]
    exact continuous_const
  · have h2 : ¬ b.dir < ν := lt_asymm h1
    simp only [h1, h2, ↓reduceDIte]
    exact (continuous_fineCurl_apply L j _).sub (continuous_fineCurl_apply L j _)

theorem continuous_straightAverageTranspose_apply (b : LatticeLink (ι → ℤ) ι) :
    Continuous fun ω : LatticeLink (ι → ℤ) ι → ℝ ↦ straightAverageTranspose L j ω b := by
  unfold straightAverageTranspose
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_apply _)

theorem continuous_straightAverage_apply (c : LatticeLink (ι → ℤ) ι) :
    Continuous fun g : LatticeLink (ι → ℤ) ι → ℝ ↦ straightAverage L j g c := by
  unfold straightAverage
  exact continuous_const.mul (continuous_finsetSum _ fun m _ ↦
    continuous_finsetSum _ fun k _ ↦ continuous_apply _)

theorem continuous_fineDivergence_apply (x : ι → ℤ) :
    Continuous fun g : LatticeLink (ι → ℤ) ι → ℝ ↦ fineDivergence L j g x := by
  unfold fineDivergence
  fun_prop

theorem finite_support_fineLaplacian {χ : (ι → ℤ) → ℝ} (hχ : (Function.support χ).Finite) :
    (Function.support (fineLaplacian L j χ)).Finite := by
  have hU : (Function.support χ ∪ ⋃ μ : ι,
      ((fun x ↦ x - Pi.single μ 1) ⁻¹' Function.support χ ∪
        (fun x ↦ x + Pi.single μ 1) ⁻¹' Function.support χ)).Finite :=
    hχ.union (Set.finite_iUnion fun μ ↦ (hχ.preimage sub_left_injective.injOn).union
      (hχ.preimage (add_left_injective _).injOn))
  refine hU.subset fun x hx ↦ ?_
  by_contra hn
  apply hx
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support, not_or,
    not_exists, not_not] at hn
  rw [fineLaplacian_eq, divergence_gradient_apply]
  simp [hn.1, (hn.2 _).1, (hn.2 _).2]

theorem continuous_gaugeTest {χ : (ι → ℤ) → ℝ} (hχ : (Function.support χ).Finite) :
    Continuous fun g : LatticeLink (ι → ℤ) ι → ℝ ↦
      levelSpacing L j ^ 3 * ∑' x, fineDivergence L j g x * fineLaplacian L j χ x := by
  have hfin := finite_support_fineLaplacian L j hχ
  have e : (fun g : LatticeLink (ι → ℤ) ι → ℝ ↦
      levelSpacing L j ^ 3 * ∑' x, fineDivergence L j g x * fineLaplacian L j χ x) =
      fun g ↦ levelSpacing L j ^ 3 *
        ∑ x ∈ hfin.toFinset, fineDivergence L j g x * fineLaplacian L j χ x := by
    funext g
    rw [tsum_eq_sum (s := hfin.toFinset) fun x hx ↦ by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hx
      rw [hx, mul_zero]]
  rw [e]
  exact continuous_const.mul (continuous_finsetSum _ fun x _ ↦
    (continuous_fineDivergence_apply L j x).mul continuous_const)

end Limit

/-! ### Existence of the free-response columns -/

section Existence

variable [Nonempty ι] {L : ℕ} [NeZero L]

/-- **Existence of the free-response columns, with the bounds of the torus columns** (YM3
L42853–42860, YM3-FREE-RESPONSE). For `L ≥ 2` there are `B ≥ 0` and `δ > 0` such that at every
level `j` and every coarse bond `c` a free-response column `(h, ω)` (`IsFreeResponseColumn`)
exists with
`|h(b)| ≤ B e^{-δ d(⌊b⌋, c)}`, `L^j |h(b + e_ν) - h(b)| ≤ B e^{-δ d(⌊b⌋, c)}` and
`|ω(c')| ≤ B L^j (L^j)^{d-4} e^{-δ d(c', c)}`, `⌊b⌋ = intBlockIndex (L^j) b.site`, `d` the `ℓ¹`
distance (`oneNorm`). The proof is the source's: the lifted finite-torus columns
(`torusFreeResponseColumn`, `torusFreeResponseMultiplier`, sides `N = n + 1`) are uniformly
bounded at every bond and row (`exists_abs_torusFreeResponseColumn_le`,
`exists_abs_torusFreeResponseMultiplier_le`), so a
subsequence converges pointwise (`IsCompact.tendsto_subseq` on a product of intervals); every
equation and every blockwise gauge test involves finitely many values and passes to the limit
(`fineCurlTranspose_fineCurl_torusFreeResponseColumn`, `gaugeTest_torusFreeResponseColumn`); at a
fixed row the periodic source is eventually `δ_c` (`straightAverage_torusFreeResponseColumn`,
`eq_of_torusCast_eq_of_two_mul_abs_lt`); the bounds pass to the limit
(`torusDist_torusCast_eq_oneNorm`). -/
theorem exists_isFreeResponseColumn_bounds (hL : 2 ≤ L) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (j : ℕ) (c : LatticeLink (ι → ℤ) ι),
      ∃ h ω : LatticeLink (ι → ℤ) ι → ℝ, IsFreeResponseColumn L j c h ω ∧
        (∀ b, |h b| ≤ B * Real.exp (-(δ * oneNorm (intBlockIndex (L ^ j) b.site - c.site)))) ∧
        (∀ b ν, (L : ℝ) ^ j * |h ⟨b.site + Pi.single ν 1, b.dir⟩ - h b| ≤
          B * Real.exp (-(δ * oneNorm (intBlockIndex (L ^ j) b.site - c.site)))) ∧
        ∀ c', |ω c'| ≤ B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 *
          Real.exp (-(δ * oneNorm (c'.site - c.site))) := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_torusFreeResponseColumn_le (ι := ι) hL
  obtain ⟨B₂, δ₂, hB₂, hδ₂, h₂⟩ := exists_abs_torusFreeResponseColumn_sub_le (ι := ι) hL
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_torusFreeResponseMultiplier_le (ι := ι) hL
  have hB : 0 ≤ max B₁ (max B₂ B₃) := le_max_of_le_left hB₁
  have hδ : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hexp : ∀ {δ' t : ℝ}, 0 ≤ t → min δ₁ (min δ₂ δ₃) ≤ δ' →
      Real.exp (-(δ' * t)) ≤ Real.exp (-(min δ₁ (min δ₂ δ₃) * t)) := fun ht hδδ ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδδ ht))
  refine ⟨max B₁ (max B₂ B₃), min δ₁ (min δ₂ δ₃), hB, hδ, fun j c ↦ ?_⟩
  set B := max B₁ (max B₂ B₃)
  set δ := min δ₁ (min δ₂ δ₃)
  have hX : 0 ≤ (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 := by positivity
  have hc1 (N : ℕ) [NeZero N] (b : LatticeLink (ι → ℤ) ι) :
      |torusFreeResponseColumn L j N c b| ≤ B * Real.exp (-(δ * torusDist
        (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site))) :=
    (h₁ j N c b).trans (mul_le_mul (le_max_left _ _) (hexp (torusDist_nonneg' (ι := ι) _ _)
      (min_le_left _ _)) (Real.exp_pos _).le hB)
  have hc2 (N : ℕ) [NeZero N] (b : LatticeLink (ι → ℤ) ι) (ν : ι) :
      (L : ℝ) ^ j * |torusFreeResponseColumn L j N c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        torusFreeResponseColumn L j N c b| ≤ B * Real.exp (-(δ * torusDist
          (ZMod.torusCast N (intBlockIndex (L ^ j) b.site)) (ZMod.torusCast N c.site))) :=
    (h₂ j N ν c b).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (hexp (torusDist_nonneg' (ι := ι) _ _) ((min_le_right _ _).trans (min_le_left _ _)))
      (Real.exp_pos _).le hB)
  have hc3 (N : ℕ) [NeZero N] (c' : LatticeLink (ι → ℤ) ι) :
      |torusFreeResponseMultiplier L j N c c'| ≤
        B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 *
          Real.exp (-(δ * torusDist (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site))) := by
    refine (h₃ j N c c').trans ?_
    have hB3 : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hE := hexp (δ' := δ₃) (torusDist_nonneg' (ι := ι) (ZMod.torusCast N c'.site)
      (ZMod.torusCast N c.site)) ((min_le_right _ _).trans (min_le_right _ _))
    calc B₃ * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 *
          Real.exp (-(δ₃ * torusDist (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site)))
        = B₃ * ((L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4) *
          Real.exp (-(δ₃ * torusDist (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site))) := by
          ring
      _ ≤ B * ((L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4) *
          Real.exp (-(δ * torusDist (ZMod.torusCast N c'.site) (ZMod.torusCast N c.site))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hB3 hX) hE (Real.exp_pos _).le
            (mul_nonneg hB hX)
      _ = _ := by ring
  have hle1 {t : ℝ} (ht : 0 ≤ t) : B * Real.exp (-(δ * t)) ≤ B :=
    mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ.le ht)))
  set X := (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 with hXdef
  have hK : IsCompact ((Set.univ.pi fun _ : LatticeLink (ι → ℤ) ι ↦ Set.Icc (-B) B) ×ˢ
      (Set.univ.pi fun _ : LatticeLink (ι → ℤ) ι ↦ Set.Icc (-(B * X)) (B * X))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem (n : ℕ) : (torusFreeResponseColumn L j (n + 1) c,
      torusFreeResponseMultiplier L j (n + 1) c) ∈
      (Set.univ.pi fun _ : LatticeLink (ι → ℤ) ι ↦ Set.Icc (-B) B) ×ˢ
        (Set.univ.pi fun _ : LatticeLink (ι → ℤ) ι ↦ Set.Icc (-(B * X)) (B * X)) := by
    refine ⟨fun b _ ↦ abs_le.1 ((hc1 (n + 1) b).trans (hle1 (torusDist_nonneg' (ι := ι) _ _))),
      fun c' _ ↦ abs_le.1 ((hc3 (n + 1) c').trans ?_)⟩
    have hE : Real.exp (-(δ * torusDist (ZMod.torusCast (n + 1) c'.site)
        (ZMod.torusCast (n + 1) c.site))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ.le (torusDist_nonneg' (ι := ι) _ _)))
    calc B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 *
          Real.exp (-(δ * torusDist (ZMod.torusCast (n + 1) c'.site)
            (ZMod.torusCast (n + 1) c.site)))
        = B * X * Real.exp (-(δ * torusDist (ZMod.torusCast (n + 1) c'.site)
            (ZMod.torusCast (n + 1) c.site))) := by
          rw [hXdef]
          ring
      _ ≤ B * X := mul_le_of_le_one_right (mul_nonneg hB hX) hE
  obtain ⟨⟨h, ω⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hfst : Tendsto (fun n ↦ torusFreeResponseColumn L j (φ n + 1) c) atTop (𝓝 h) :=
    (continuous_fst.tendsto _).comp hlim
  have hsnd : Tendsto (fun n ↦ torusFreeResponseMultiplier L j (φ n + 1) c) atTop (𝓝 ω) :=
    (continuous_snd.tendsto _).comp hlim
  have hb (b : LatticeLink (ι → ℤ) ι) :
      Tendsto (fun n ↦ torusFreeResponseColumn L j (φ n + 1) c b) atTop (𝓝 (h b)) :=
    ((continuous_apply b).tendsto h).comp hfst
  have hω (c' : LatticeLink (ι → ℤ) ι) :
      Tendsto (fun n ↦ torusFreeResponseMultiplier L j (φ n + 1) c c') atTop (𝓝 (ω c')) :=
    ((continuous_apply c').tendsto ω).comp hsnd
  have hdist (y y' : ι → ℤ) : ∀ᶠ n in atTop, torusDist (ZMod.torusCast (φ n + 1) y)
      (ZMod.torusCast (φ n + 1) y') = oneNorm (y - y') :=
    (eventually_two_mul_abs_lt hφ (y - y')).mono fun n hn ↦
      torusDist_torusCast_eq_oneNorm fun ν ↦ hn ν
  have hb1 (b : LatticeLink (ι → ℤ) ι) :
      |h b| ≤ B * Real.exp (-(δ * oneNorm (intBlockIndex (L ^ j) b.site - c.site))) :=
    le_of_tendsto (hb b).abs ((hdist (intBlockIndex (L ^ j) b.site) c.site).mono fun n hn ↦
      (hc1 (φ n + 1) b).trans_eq (by rw [hn]))
  have hb2 (b : LatticeLink (ι → ℤ) ι) (ν : ι) :
      (L : ℝ) ^ j * |h ⟨b.site + Pi.single ν 1, b.dir⟩ - h b| ≤
        B * Real.exp (-(δ * oneNorm (intBlockIndex (L ^ j) b.site - c.site))) :=
    le_of_tendsto (((hb _).sub (hb b)).abs.const_mul _)
      ((hdist (intBlockIndex (L ^ j) b.site) c.site).mono fun n hn ↦
        (hc2 (φ n + 1) b ν).trans_eq (by rw [hn]))
  have hb3 (c' : LatticeLink (ι → ℤ) ι) : |ω c'| ≤ B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^
      Fintype.card ι / ((L : ℝ) ^ j) ^ 4 * Real.exp (-(δ * oneNorm (c'.site - c.site))) :=
    le_of_tendsto (hω c').abs ((hdist c'.site c.site).mono fun n hn ↦
      (hc3 (φ n + 1) c').trans_eq (by rw [hn]))
  refine ⟨h, ω, ⟨exists_abs_le_exp_norm (S := L ^ j) hB hδ c.site hb1, fun b ↦ ?_,
    fun c' ↦ ?_, fun y χ hχ hsum ↦ ?_⟩, hb1, hb2, hb3⟩
  · exact tendsto_nhds_unique ((((continuous_fineCurlTranspose_fineCurl_apply L j b).tendsto
      h).comp hfst).congr fun n ↦ fineCurlTranspose_fineCurl_torusFreeResponseColumn L j
        (φ n + 1) c b) (((continuous_straightAverageTranspose_apply L j b).tendsto ω).comp hsnd)
  · refine tendsto_nhds_unique (((continuous_straightAverage_apply L j c').tendsto h).comp hfst)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_two_mul_abs_lt hφ (c'.site - c.site)] with n hn
    change (if c' = c then (1 : ℝ) else 0) =
      straightAverage L j (torusFreeResponseColumn L j (φ n + 1) c) c'
    rw [straightAverage_torusFreeResponseColumn]
    by_cases hcc : c' = c
    · subst hcc
      simp
    · rw [ite_eq_right hcc, Matrix.one_apply_ne]
      intro he
      have hsite : c'.site = c.site :=
        eq_of_torusCast_eq_of_two_mul_abs_lt (fun ν ↦ hn ν) (LatticeLink.mk.inj he).1
      have hdir : c'.dir = c.dir := (LatticeLink.mk.inj he).2
      exact hcc (LatticeLink.ext hsite hdir)
  · have hfin : (Function.support χ).Finite :=
      (((blockOffsets (L ^ j)).image fun m ↦ ((L ^ j : ℕ) : ℤ) • y + m).finite_toSet).subset
        fun x hx ↦ Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hχ x hx, by abel⟩)
    exact tendsto_nhds_unique (((continuous_gaugeTest L j hfin).tendsto h).comp hfst)
      (tendsto_const_nhds.congr fun n ↦
        (gaugeTest_torusFreeResponseColumn L j (φ n + 1) c y χ hχ hsum).symm)

end Existence

/-! ### The columns at every blocking factor -/

section Columns

omit [Fintype ι] [LinearOrder ι] in
/-- The spacing `ξ = L^{-j}` depends only on `L^j`. -/
theorem levelSpacing_eq_of_pow_eq {L j L' k : ℕ} (hLk : L ^ j = L' ^ k) :
    levelSpacing L j = levelSpacing L' k := by
  simp only [levelSpacing]
  rw [← Nat.cast_pow, ← Nat.cast_pow, hLk]

/-- **The column system depends on `L` and `j` only through the block side `L^j`.** -/
theorem isFreeResponseColumn_congr {L j L' k : ℕ} (hLk : L ^ j = L' ^ k)
    {c : LatticeLink (ι → ℤ) ι} {h ω : LatticeLink (ι → ℤ) ι → ℝ} :
    IsFreeResponseColumn L j c h ω ↔ IsFreeResponseColumn L' k c h ω := by
  have h1 := levelSpacing_eq_of_pow_eq hLk
  have h2 : (L : ℝ) ^ (j * Fintype.card ι) = (L' : ℝ) ^ (k * Fintype.card ι) := by
    rw [pow_mul, pow_mul, ← Nat.cast_pow L, ← Nat.cast_pow L', hLk]
  simp only [IsFreeResponseColumn, fineCurlTranspose, fineCurl, straightAverageTranspose,
    straightAverage, fineDivergence, fineLaplacian, fineGradient, h1, h2, hLk]

variable {L : ℕ} [NeZero L]

/-- **Existence of the free-response columns** (YM3 L42853–42860; lgt Divergences
YM3-FREE-RESPONSE): at every level `j` and for every coarse bond `c` the system (I-82-31) on the
infinite lattice has an exponentially decaying solution, for every blocking factor `L ≥ 1`
(`exists_isFreeResponseColumn_bounds` for `L ≥ 2`; `L = 1` is the case `2^0` by
`isFreeResponseColumn_congr`; no bonds when `ι` is empty). -/
theorem exists_isFreeResponseColumn (j : ℕ) (c : LatticeLink (ι → ℤ) ι) :
    ∃ hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact (existsUnique_isFreeResponseColumn_of_isEmpty L j c).exists
  · rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)).eq_or_lt with h1 | h2
    · obtain ⟨B, δ, -, -, hex⟩ := exists_isFreeResponseColumn_bounds (ι := ι) (L := 2) le_rfl
      obtain ⟨h, ω, H, -⟩ := hex 0 c
      exact ⟨(h, ω), (isFreeResponseColumn_congr (by rw [← h1]; simp)).2 H⟩
    · obtain ⟨B, δ, -, -, hex⟩ := exists_isFreeResponseColumn_bounds (ι := ι) (L := L) h2
      obtain ⟨h, ω, H, -⟩ := hex j c
      exact ⟨(h, ω), H⟩

/-- **The column system is uniquely solvable** (YM3 L42813–42860): existence
(`exists_isFreeResponseColumn`) and uniqueness (`eq_of_isFreeResponseColumn`). -/
theorem existsUnique_isFreeResponseColumn (j : ℕ) (c : LatticeLink (ι → ℤ) ι) :
    ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 :=
  (existsUnique_isFreeResponseColumn_iff L j c).2 (exists_isFreeResponseColumn j c)

/-- **The kernel `𝔨^c` is a free-response column** (II-56-6): `freeResponseKernel L j c` solves
(I-82-31) with some multiplier. -/
theorem exists_isFreeResponseColumn_freeResponseKernel (j : ℕ) (c : LatticeLink (ι → ℤ) ι) :
    ∃ ω, IsFreeResponseColumn L j c (freeResponseKernel L j c) ω := by
  obtain ⟨⟨h, ω⟩, H⟩ := exists_isFreeResponseColumn (L := L) j c
  exact ⟨ω, (freeResponseKernel_eq_of_isFreeResponseColumn L j H).symm ▸ H⟩

end Columns

/-! ### The bounds (II-56-6) of the kernel -/

section KernelBounds

/-- The kernel depends on `L` and `j` only through the block side `L^j`. -/
theorem freeResponseKernel_congr {L j L' k : ℕ} (hLk : L ^ j = L' ^ k) :
    freeResponseKernel (ι := ι) L j = freeResponseKernel L' k := by
  funext c b
  have hP : ∀ hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 ↔ IsFreeResponseColumn L' k c hω.1 hω.2 :=
    fun _ ↦ isFreeResponseColumn_congr hLk
  unfold freeResponseKernel
  by_cases h1 : ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2
  · have h2 := (existsUnique_congr hP).1 h1
    rw [dite_eq_left h1, dite_eq_left h2,
      h2.unique ((hP _).1 h1.exists.choose_spec) h2.exists.choose_spec]
  · have h2 : ¬ ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
        IsFreeResponseColumn L' k c hω.1 hω.2 := fun h ↦ h1 ((existsUnique_congr hP).2 h)
    rw [dite_eq_right h1, dite_eq_right h2]

omit [Fintype ι] in
theorem fineCurl_congr {L j L' k : ℕ} (hLk : L ^ j = L' ^ k)
    (h : LatticeLink (ι → ℤ) ι → ℝ) : fineCurl L j h = fineCurl L' k h := by
  funext p
  simp only [fineCurl, levelSpacing_eq_of_pow_eq hLk]

theorem fineCurlTranspose_congr {L j L' k : ℕ} (hLk : L ^ j = L' ^ k)
    (F : LatticePlaquette (ι → ℤ) ι → ℝ) : fineCurlTranspose L j F = fineCurlTranspose L' k F := by
  funext b
  simp only [fineCurlTranspose, levelSpacing_eq_of_pow_eq hLk]

/-- A fine site in the units of level `j` is within `1` (sup distance) of its block:
`|x/S - c|_∞ ≤ |⌊x⌋ - c|₁ + 1`. -/
theorem norm_div_sub_le_oneNorm_add_one {S : ℕ} [NeZero S] (x c : ι → ℤ) :
    ‖fun i ↦ (x i : ℝ) / (S : ℝ) - c i‖ ≤ oneNorm (intBlockIndex S x - c) + 1 := by
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (NeZero.pos S)
  have h0 : 0 ≤ oneNorm (intBlockIndex S x - c) := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hm := mem_blockOffsets.1 (sub_smul_intBlockIndex_mem (NeZero.pos S) x) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
  have hmS : |x i - (S : ℤ) * intBlockIndex S x i| ≤ S := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> omega
  have hs : |((intBlockIndex S x i - c i : ℤ) : ℝ)| ≤ oneNorm (intBlockIndex S x - c) :=
    Finset.single_le_sum (f := fun ν' ↦ |(((intBlockIndex S x - c) ν' : ℤ) : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have e : (x i : ℝ) / S - c i = ((x i - (S : ℤ) * intBlockIndex S x i : ℤ) : ℝ) / S +
      ((intBlockIndex S x i - c i : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  have h1 : |((x i - (S : ℤ) * intBlockIndex S x i : ℤ) : ℝ) / S| ≤ 1 := by
    rw [abs_div, abs_of_pos hS, div_le_one hS]
    exact_mod_cast hmS
  rw [Real.norm_eq_abs, e]
  linarith [abs_add_le (((x i - (S : ℤ) * intBlockIndex S x i : ℤ) : ℝ) / S)
    (((intBlockIndex S x i - c i : ℤ) : ℝ))]

omit [Fintype ι] in
/-- The start `x - k e_μ`, `0 ≤ k < S`, of a straight path through `x` lies in the block of `x` or
in the previous one along `μ`. -/
theorem abs_intBlockIndex_sub_zsmul_single_sub_le {S : ℕ} [NeZero S] (x : ι → ℤ) (μ ν : ι)
    {k : ℕ} (hk : k < S) :
    |intBlockIndex S x ν - intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν| ≤
      if ν = μ then 1 else 0 := by
  have hS : (0 : ℤ) < S := by exact_mod_cast NeZero.pos S
  by_cases hν : ν = μ
  · subst hν
    rw [ite_eq_left rfl]
    simp only [intBlockIndex, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    set t := x ν + ((S / 2 : ℕ) : ℤ)
    have e : x ν - (k : ℤ) + ((S / 2 : ℕ) : ℤ) = t - k := by simp only [t]; ring
    rw [e]
    have h1 : (t - k) / (S : ℤ) ≤ t / (S : ℤ) := Int.ediv_le_ediv hS (by omega)
    have h2 : (t + (-1) * (S : ℤ)) / (S : ℤ) ≤ (t - k) / (S : ℤ) :=
      Int.ediv_le_ediv hS (by omega)
    rw [Int.add_mul_ediv_right _ _ hS.ne'] at h2
    rw [abs_le]
    constructor <;> omega
  · rw [ite_eq_right hν]
    simp only [intBlockIndex, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero,
      sub_zero, sub_self, abs_zero, le_refl]

/-- `|⌊x⌋ - c|₁ ≤ |⌊x - k e_μ⌋ - c|₁ + 1` for `0 ≤ k < S`. -/
theorem oneNorm_intBlockIndex_sub_le {S : ℕ} [NeZero S] (x c : ι → ℤ) (μ : ι) {k : ℕ}
    (hk : k < S) :
    oneNorm (intBlockIndex S x - c) ≤
      oneNorm (intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) - c) + 1 := by
  have hc (ν : ι) : |((intBlockIndex S x ν - c ν : ℤ) : ℝ)| ≤
      |((intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν - c ν : ℤ) : ℝ)| +
        if ν = μ then 1 else 0 := by
    have h := abs_intBlockIndex_sub_zsmul_single_sub_le x μ ν hk
    have h2 := abs_add_le (intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν - c ν)
      (intBlockIndex S x ν - intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν)
    rw [show intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν - c ν +
        (intBlockIndex S x ν - intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν) =
        intBlockIndex S x ν - c ν by ring] at h2
    by_cases hν : ν = μ
    · simp only [hν, ite_true] at h ⊢
      have h3 : |intBlockIndex S x μ - c μ| ≤
          |intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) μ - c μ| + 1 := by
        subst hν
        linarith
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast h3
    · simp only [hν, ite_false, add_zero] at h ⊢
      have h3 : |intBlockIndex S x ν - c ν| ≤
          |intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν - c ν| := by linarith
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast h3
  unfold oneNorm
  simp only [Pi.sub_apply]
  calc ∑ ν, |((intBlockIndex S x ν - c ν : ℤ) : ℝ)|
      ≤ ∑ ν, (|((intBlockIndex S (x - (k : ℤ) • Pi.single μ 1) ν - c ν : ℤ) : ℝ)| +
          if ν = μ then 1 else 0) := Finset.sum_le_sum fun ν _ ↦ hc ν
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp

/-- **The bounds (II-56-6) of the free-response kernel for `L ≥ 2`** (YM3 L42660–42669):
`|𝔨^c(b)|`, `L^j |𝔨^c(b + e_ν) - 𝔨^c(b)|` and `|(Dᵀ D 𝔨^c)(b)|` are at most
`C_H e^{-δ_H |x - c_-|_∞}`, `x = ξ b` the base point of `b` in the units of level `j`, with
`C_H ≥ 1` and `0 < δ_H ≤ 1` common to every level (`exists_isFreeResponseColumn_bounds`;
`Dᵀ D 𝔨^c = Qᵀ ω` and the bound of the multiplier). -/
theorem exists_freeResponseKernel_bounds_of_two_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ CH δH : ℝ, 1 ≤ CH ∧ 0 < δH ∧ δH ≤ 1 ∧ ∀ (j : ℕ) (c b : LatticeLink (ι → ℤ) ι),
      |freeResponseKernel L j c b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖) ∧
        (∀ ν, (L : ℝ) ^ j * |freeResponseKernel L j c ⟨b.site + Pi.single ν 1, b.dir⟩ -
            freeResponseKernel L j c b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖)) ∧
        |fineCurlTranspose L j (fineCurl L j (freeResponseKernel L j c)) b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖) := by
  obtain ⟨B, δ, hB, hδ, hex⟩ := exists_isFreeResponseColumn_bounds (ι := ι) hL
  refine ⟨max 1 (B * Real.exp (2 * δ)), min δ 1, le_max_left _ _, lt_min hδ one_pos,
    min_le_right _ _, fun j c b ↦ ?_⟩
  obtain ⟨h, ω, H, h1, h2, h3⟩ := hex j c
  rw [freeResponseKernel_eq_of_isFreeResponseColumn L j H, H.2.1 b]
  have hℓ : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  set R := ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖ with hR
  have hRO : R ≤ oneNorm (intBlockIndex (L ^ j) b.site - c.site) + 1 := by
    have := norm_div_sub_le_oneNorm_add_one (S := L ^ j) b.site c.site
    simpa only [Nat.cast_pow] using this
  have hR0 : 0 ≤ R := norm_nonneg _
  have hE {t : ℝ} (ht : oneNorm (intBlockIndex (L ^ j) b.site - c.site) ≤ t + 1) :
      Real.exp (-(δ * t)) ≤ Real.exp (2 * δ) * Real.exp (-min δ 1 * R) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a1 := mul_le_mul_of_nonneg_left ht hδ.le
    have a2 := mul_le_mul_of_nonneg_left hRO hδ.le
    have a3 : min δ 1 * R ≤ δ * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR0
    nlinarith
  have hE0 := hE (t := oneNorm (intBlockIndex (L ^ j) b.site - c.site)) (by linarith)
  have hCH : B * Real.exp (2 * δ) ≤ max 1 (B * Real.exp (2 * δ)) := le_max_right _ _
  have hexp : 0 ≤ Real.exp (-min δ 1 * R) := (Real.exp_pos _).le
  have fin {u : ℝ} (hu : u ≤ B * (Real.exp (2 * δ) * Real.exp (-min δ 1 * R))) :
      u ≤ max 1 (B * Real.exp (2 * δ)) * Real.exp (-min δ 1 * R) :=
    hu.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCH hexp)
  refine ⟨fin ((h1 b).trans (mul_le_mul_of_nonneg_left hE0 hB)),
    fun ν ↦ fin ((h2 b ν).trans (mul_le_mul_of_nonneg_left hE0 hB)), fin ?_⟩
  -- `Dᵀ D 𝔨^c = Qᵀ ω` and the bound of `ω`
  have hC : 0 < (levelSpacing L j ^ 3)⁻¹ *
      (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) := by
    have := levelSpacing_pos (NeZero.pos L) j
    positivity
  have hterm (k : ℕ) (hk : k ∈ range (L ^ j)) :
      |ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩| ≤
        B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4 *
          (Real.exp (2 * δ) * Real.exp (-min δ 1 * R)) :=
    (h3 _).trans (mul_le_mul_of_nonneg_left (hE (oneNorm_intBlockIndex_sub_le b.site c.site
      b.dir (Finset.mem_range.1 hk))) (by positivity))
  have hconst : (levelSpacing L j ^ 3)⁻¹ *
      (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * ((L ^ j : ℕ) : ℝ) *
        ((L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4) = 1 := by
    rw [levelSpacing, Nat.cast_pow, pow_mul]
    field_simp
  unfold straightAverageTranspose
  rw [abs_mul, abs_of_pos hC]
  calc (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
        |∑ k ∈ range (L ^ j), ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1),
          b.dir⟩|
      ≤ (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
          ∑ k ∈ range (L ^ j), B * (L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι /
            ((L : ℝ) ^ j) ^ 4 * (Real.exp (2 * δ) * Real.exp (-min δ 1 * R)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hterm)) hC.le
    _ = ((levelSpacing L j ^ 3)⁻¹ *
          (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * ((L ^ j : ℕ) : ℝ) *
          ((L : ℝ) ^ j * ((L : ℝ) ^ j) ^ Fintype.card ι / ((L : ℝ) ^ j) ^ 4)) *
          (B * (Real.exp (2 * δ) * Real.exp (-min δ 1 * R))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ = B * (Real.exp (2 * δ) * Real.exp (-min δ 1 * R)) := by rw [hconst, one_mul]

/-- **The bounds (II-56-6) of the free-response kernel** (YM3 L42660–42669): for every blocking
factor `L ≥ 1` there are `C_H ≥ 1` and `0 < δ_H ≤ 1` such that at every level `j`, for all
bonds, `|𝔨^c(b)|`, `|∇^ξ_ν 𝔨^c(b)| = L^j |𝔨^c(b + e_ν) - 𝔨^c(b)|` and `|(Dᵀ D 𝔨^c)(b)|` are at
most `C_H e^{-δ_H |x - c_-|_∞}`, `x = ξ b` (`L = 1` is the case `2^0`). -/
theorem exists_freeResponseKernel_bounds (L : ℕ) [NeZero L] :
    ∃ CH δH : ℝ, 1 ≤ CH ∧ 0 < δH ∧ δH ≤ 1 ∧ ∀ (j : ℕ) (c b : LatticeLink (ι → ℤ) ι),
      |freeResponseKernel L j c b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖) ∧
        (∀ ν, (L : ℝ) ^ j * |freeResponseKernel L j c ⟨b.site + Pi.single ν 1, b.dir⟩ -
            freeResponseKernel L j c b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖)) ∧
        |fineCurlTranspose L j (fineCurl L j (freeResponseKernel L j c)) b| ≤
          CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (L : ℝ) ^ j - c.site i‖) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, 1, le_rfl, one_pos, le_rfl, fun j c b ↦ isEmptyElim b.dir⟩
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)).eq_or_lt with h1 | h2
  · subst h1
    obtain ⟨CH, δH, hCH, hδH, hδ1, H⟩ :=
      exists_freeResponseKernel_bounds_of_two_le (ι := ι) (L := 2) le_rfl
    refine ⟨CH, δH, hCH, hδH, hδ1, fun j c b ↦ ?_⟩
    have e : (1 : ℕ) ^ j = 2 ^ 0 := by simp
    have e1 : ((1 : ℕ) : ℝ) ^ j = ((2 : ℕ) : ℝ) ^ 0 := by simp
    rw [freeResponseKernel_congr e, fineCurlTranspose_congr e, fineCurl_congr e, e1]
    exact H 0 c b
  · exact exists_freeResponseKernel_bounds_of_two_le h2

end KernelBounds


end LatticeGauge.LargeField
