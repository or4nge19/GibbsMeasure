/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Model.LatticeGauge.CurvatureFrame
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauSlice
public import GibbsMeasure.Model.LatticeGauge.OneFormSlice

/-!
# The gauge-fixed block-sum form at the constant curvature backgrounds (rs21)

The pieces of the coercivity of the gauge-fixed block-sum form at the backgrounds
`U_s = curvatureBackground L N K t₀ θ c s` (rs21 (9.3)) that are the data of the Landau assembly
`Matrix.exists_projection_laplacian_forall_le_gaugeFixed`, with `D = X` the matrix of the gauge
directions, `T = m^{d/2} P'`, `P'` the matrix of the average of gauge functions
`towerGaugeAverage F U_s (K - k)`, `m = L^k`, and `S x = xᵀ H x + w ‖Q^B x‖²`:

* `dotProduct_levelSiteBasis_equivFun`: the coordinate norm of a gauge function in
  `levelSiteBasis` is the sum over the sites of the coordinate norms of its values;
* `toMatrix_towerGaugeAverage_mulVec_dotProduct_le`: **`‖T‖ ≤ 1`**, `(L^d)^k ‖P' f‖² ≤ ‖f‖²` at
  every background, in a trace-orthonormal basis (`sum_dotProduct_equivFun_towerGaugeAverage_le`,
  rs21 (3.7));
* `exists_gaugeFixedEnergy_sub_curvatureBackground`: **`S` is gauge invariant** (rs21 (7.2)):
  `S (x - X μ) = S x` for the gauge functions with `Q'_{K-k}(U_s) μ = 0`, from `H X = 0` at the
  critical point `U_s` and `Q^B X = D̄ Q'` ((L2)), for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`;
* `abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_curl_le`: **rs21 (7.1)** in the
  holonomy-curl form, `|xᵀ H x - ∑_p τ (C_p²)| ≤ h |s| Θ ‖t₀‖ |x|²` with
  `h = 2 ‖τ‖ 16 d² (d + 1) ∑_a ‖b_a‖²` (the operator-norm decomposition of W118, no `hstar`);
* `exists_levelFieldN_gaugeTransform_curvatureBackground_sub_one_le`: **rs21 (3.8)**, in the
  affine frame of a box of `n^d` cells of side `m` the links of level `i` inside it are within
  `(d n + π/2 R²) |s| Θ ‖t₀‖ m L^{K-i}` of `1`;
* `norm_levelFieldN_sub_one_le_of_box`: the same bound from the fine links of a box and the
  plaquettes of the levels, at any background (frame-abstract);
  `exists_levelFieldN_gaugeTransform_sub_one_le`: **rs21 (3.8) at a small-field background**,
  whose plaquettes of level `j` are within `(L²)^{K-j} B` of `1`, in the axial frame of the box
  (`exists_cornerBoxAxialGauge`), with `3 B` in place of `|s| Θ ‖t₀‖`;
* `norm_towerGaugeAverage_sub_one_le_of_geometric`: the kernel of `Q'` on a cell at any background
  whose levels in the cell are within `C B m L^{K-i}` of `1` is within `2 d L C B m²` of the flat
  mean;
* `exists_norm_towerGaugeAverage_gaugeTransform_curvatureBackground_sub_one_le`: **the kernel of
  `Q'` on a cell** (rs21 (3.6)), within `2 d L (d + π/2 R²) β` of the flat mean,
  `β = |s| Θ ‖t₀‖ m²`, returned with the level bounds of its frame;
* `sum_dotProduct_le_of_towerGaugeAverage_eq_zero`: **the Poincaré inequality on a cell**
  (rs21 (4.2)) at any background with a frame on the cell in which the fine links are within `δ`
  of `1` and `Q'` within `ε` of the flat block mean: on `Q'_t(U) ω (c_t) = 0`,
  `∑_{c_t} |ω|² ≤ 4 d m² ∑_{l ⊂ c_t} |D(U) ω (l)|²` once
  `‖τ‖ (∑_a ‖b_a‖²) (8 d² m² δ² + 2 ε²) ≤ 1/2`;
* `exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le`: the kernel of `Q'` on a cell at a
  small-field background, in the axial frame;
* `exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette`: the same at every
  small-field background (`B L^{2K} ≤ κ₀`, `κ₀` depending on `d`, `L`, `τ`, `b` only);
  `exists_sum_dotProduct_le_of_towerGaugeAverage_curvatureBackground_eq_zero`: its instance at
  `U_s`, for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`;
* `exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette`:
  **(c) `hP`** at a small-field background, `|f|² ≤ (2 √d L^k)² |X f|²` on the kernel of `P'`
  (summed over the cells); `…_curvatureBackground_mulVec_eq_zero`: its instance at `U_s`.
-/

@[expose] public section

open Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-! ### The coordinate norm of the gauge functions -/

section Coordinates

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- The coordinates of a gauge function in `levelSiteBasis` are those of its values. -/
theorem levelSiteBasis_equivFun_apply [Finite κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (i : ℕ)
    (ω : (ι → ZMod (towerSize L N i)) → selfAdjoint A) (g : (ι → ZMod (towerSize L N i)) × κ) :
    (levelSiteBasis (L := L) (N := N) b i).equivFun ω g = b.equivFun (ω g.1) g.2 := by
  have := Fintype.ofFinite κ
  simp [levelSiteBasis, Module.Basis.equivFun_apply]

omit [DecidableEq κ] in
/-- **The coordinate norm of a gauge function** is the sum over the sites of the coordinate norms
of its values. -/
theorem dotProduct_levelSiteBasis_equivFun (b : Module.Basis κ ℝ (selfAdjoint A)) (i : ℕ)
    (ω : (ι → ZMod (towerSize L N i)) → selfAdjoint A) :
    (levelSiteBasis (L := L) (N := N) b i).equivFun ω ⬝ᵥ
        (levelSiteBasis (L := L) (N := N) b i).equivFun ω =
      ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
  simp only [dotProduct, Fintype.sum_prod_type, levelSiteBasis_equivFun_apply]

omit [DecidableEq κ] in
/-- **The coordinate norm of a field** is the sum over the links of the coordinate norms of its
values. -/
theorem dotProduct_levelBasis_equivFun (b : Module.Basis κ ℝ (selfAdjoint A)) (i : ℕ)
    (Y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) :
    (levelBasis b i).equivFun Y ⬝ᵥ (levelBasis b i).equivFun Y =
      ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  simp only [dotProduct, Fintype.sum_prod_type, Module.Basis.equivFun_apply, levelBasis_repr_apply]

/-- **`‖m^{d/2} Q'_{K-k}(U)‖ ≤ 1`** in coordinates (rs21 (3.7), (8.1)): for a basis `b` orthonormal
for a cyclic `τ`, `(L^d)^k ‖P' f‖² ≤ ‖f‖²`, `P'` the matrix of the average of gauge functions of
level `K - k` at any background `U` (`sum_dotProduct_equivFun_towerGaugeAverage_le`). -/
theorem toMatrix_towerGaugeAverage_mulVec_dotProduct_le {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ} (hk : k ≤ K)
    (f : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
    ((L : ℝ) ^ Fintype.card ι) ^ k *
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F U (K - k)) *ᵥ f) ⬝ᵥ
        (LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F U (K - k)) *ᵥ f)) ≤ f ⬝ᵥ f := by
  rw [toMatrix_mulVec_eq_equivFun, dotProduct_levelSiteBasis_equivFun]
  have h := sum_dotProduct_equivFun_towerGaugeAverage_le hτ hb hF U (Nat.sub_le K k)
    ((levelSiteBasis b K).equivFun.symm f)
  rw [show K - (K - k) = k by omega] at h
  refine h.trans_eq ?_
  rw [← dotProduct_levelSiteBasis_equivFun, LinearEquiv.apply_symm_apply]

end Coordinates

/-! ### Gauge invariance of the block-sum energy -/

section Invariance

variable [Nonempty ι]

/-- **The block-sum energy is gauge invariant at `U_s`** (rs21 (7.2)): there is `κ₀ > 0` such that
for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, every `k ≤ K`, every weight `w` and every gauge function `μ` with
`Q'_{K-k}(U_s) μ = 0`,
`(x - X μ)ᵀ H (x - X μ) + w ‖Q^B (x - X μ)‖² = xᵀ H x + w ‖Q^B x‖²`, `H` the Hessian matrix with
zero multipliers, `X` the matrix of the gauge directions and `Q^B` that of
`towerBlockSumAverage F U_s (K - k)`. The Hessian kills the gauge directions at the critical
point `U_s` (`towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero`) and
`Q^B D μ = D̄ Q' μ = 0` ((L2), `exists_towerBlockSumAverage_gaugeDirection`). -/
theorem exists_gaugeFixedEnergy_sub_curvatureBackground (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K, ∀ (w : ℝ)
      (x : levelCoordIndex ι κ L N K → ℝ) (μ : (ι → ZMod (towerSize L N K)) × κ → ℝ),
      towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)
          (fun y ↦ ∑ a, μ (y, a) • b a) = 0 →
      (x - Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ) ⬝ᵥ
          (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 *ᵥ
            (x - Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ)) +
        w * ((LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
            (towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ
              (x - Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
                (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ)) ⬝ᵥ
          (LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
            (towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ
              (x - Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
                (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ μ))) =
      x ⬝ᵥ (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 *ᵥ x) +
        w * ((LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
            (towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ x) ⬝ᵥ
          (LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
            (towerBlockSumAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ x)) := by
  obtain ⟨r₅, hr₅, H₅⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr₅
  refine ⟨κ₃, hκ₃, fun N K _ t₀ θ c s Θ hq hΘ hκ k hk w x μ hμ ↦ ?_⟩
  set U := curvatureBackground L N K t₀ θ c s with hU
  set H := towerHessianMatrix b τ Finset.univ U k 0 with hH
  set QB := LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
    (towerBlockSumAverage F U (K - k)) with hQB
  set X := Matrix.of (fun (r : levelCoordIndex ι κ L N K) (g : (ι → ZMod (towerSize L N K)) × κ) ↦
    (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) with hX
  have hXμ : X *ᵥ μ = (levelBasis b K).equivFun
      (gaugeDirection (Pi.single · 1) U (fun y ↦ ∑ a, μ (y, a) • b a)) := by
    rw [hX, of_repr_gaugeDirection_mulVec, levelSiteBasis_equivFun_symm_apply]
  obtain ⟨hA, -⟩ := towerHessianMatrix_curvatureBackground b τ hτ c hq k k
  have hHX : H *ᵥ (X *ᵥ μ) = 0 := by
    rw [hXμ, Module.Basis.equivFun_apply]
    exact (towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero b τ hτ _
      (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτ c hq) k).2 _
  have hQX : QB *ᵥ (X *ᵥ μ) = 0 := by
    rw [hXμ, hQB, toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply,
      (H₅ N K U (Hl N K t₀ θ c s Θ hq hΘ hκ) hF (Nat.sub_le K k) _).1, hμ, map_zero, map_zero]
  have hXH : (X *ᵥ μ) ⬝ᵥ (H *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, hHX, zero_dotProduct]
  rw [mulVec_sub, hHX, sub_zero, sub_dotProduct, hXH, sub_zero, mulVec_sub, hQX, sub_zero]

end Invariance

/-! ### The Hessian at `U_s` and the covariant curl -/

section Curl

variable [Nonempty ι] {L N K : ℕ} [NeZero L] [NeZero N]

omit [DecidableEq κ] in
/-- **The Hessian at `U_s` is the square of the covariant curl up to the plaquette phases**
(rs21 (7.1), in the holonomy-curl form; T. Bałaban, CMP 99 (1985), 389, (3.10)): in the
coordinates `x` of `levelBasis b`, `Y` the field of coordinates `x`,
`|xᵀ H(U_s) x - ∑_p τ (C_p(Y)²)| ≤ h |s| Θ ‖t₀‖ |x|²`,
`h = 2 ‖τ‖ 16 d² (d + 1) ∑_a ‖b_a‖²`, `C_p` the covariant curl at `U_s` and `H` the Hessian matrix
with zero multipliers. The plaquettes of `U_s` are within `|s| Θ ‖t₀‖` of `1`
(`norm_plaquetteHolonomy_curvatureBackground_sub_one_le`); the covariant decomposition of the
Hessian (`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`) holds at any flux, for any
cyclic `τ`. No smallness of `s` is needed. -/
theorem abs_dotProduct_towerHessianMatrix_curvatureBackground_sub_curl_le
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (m : ℕ) (x : levelCoordIndex ι κ L N K → ℝ) :
    |x ⬝ᵥ (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 *ᵥ x) -
        ∑ p, τ (covariantCurlC (Pi.single · 1) (curvatureBackground L N K t₀ θ c s)
            (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p *
          covariantCurlC (Pi.single · 1) (curvatureBackground L N K t₀ θ c s)
            (fun l ↦ ((levelBasis b K).equivFun.symm x l : A)) p)| ≤
      2 * ‖τ‖ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
        (∑ a, ‖(b a : A)‖ ^ 2) * (|s| * Θ * ‖t₀‖) * (x ⬝ᵥ x) := by
  rw [dotProduct_towerHessianMatrix_mulVec]
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hδ : 0 ≤ |s| * Θ * ‖t₀‖ := by positivity
  have h := abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq hδ
    (norm_plaquetteHolonomy_curvatureBackground_sub_one_le (c := c) hq hΘ) τ hτ
    ((levelBasis b K).equivFun.symm x)
  refine h.trans ?_
  have hY2 := sum_norm_sq_levelBasis_equivFun_symm_le b x
  calc 2 * ‖τ‖ * (|s| * Θ * ‖t₀‖) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
          ∑ l, ‖((levelBasis b K).equivFun.symm x l : A)‖ ^ 2 ≤
      2 * ‖τ‖ * (|s| * Θ * ‖t₀‖) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
          ((∑ a, ‖(b a : A)‖ ^ 2) * (x ⬝ᵥ x)) := by gcongr
    _ = _ := by ring

end Curl

/-! ### The levels of `U_s` in the affine frame of a cell -/

section Frame

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The displacement of a site from the corner of a cell** `c_t` of level `t`: the lift of
`x - x_c` is `L^{K-t}` times the lift of the cell offset `towerIndex x - c_t` plus the position of
`x` in its own cell, `x mod L^{K-t}` (for `x` in `c_t` the offset is `0`). -/
theorem torusLift_sub_towerCorner {t : ℕ} (ht : t ≤ K) (x : ι → ZMod (towerSize L N K))
    (ct : ι → ZMod (towerSize L N t)) (ν : ι) :
    ZMod.torusLift (x - towerCorner L N K t ct) ν =
      ZMod.torusLift (towerIndex L N K t x - ct) ν * (L : ℤ) ^ (K - t) +
        ((x ν).val % L ^ (K - t) : ℕ) := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  have hm0 : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  have hM : towerSize L N K = towerSize L N t * L ^ (K - t) := by
    rw [towerSize_eq, towerSize_eq, mul_right_comm, ← pow_add, Nat.add_sub_cancel' ht]
  obtain ⟨V, hVdef⟩ : ∃ V, V = (towerIndex L N K t x ν - ct ν).val := ⟨_, rfl⟩
  have hV : V < towerSize L N t := hVdef ▸ ZMod.val_lt _
  have hr : (x ν).val % L ^ (K - t) < L ^ (K - t) := Nat.mod_lt _ hm0
  have hlt : V * L ^ (K - t) + (x ν).val % L ^ (K - t) < towerSize L N K := by
    refine lt_of_lt_of_eq ?_ hM.symm
    calc V * L ^ (K - t) + (x ν).val % L ^ (K - t) < V * L ^ (K - t) + L ^ (K - t) := by omega
      _ = (V + 1) * L ^ (K - t) := by ring
      _ ≤ towerSize L N t * L ^ (K - t) := Nat.mul_le_mul_right _ hV
  -- `V + c ≡ x / m` modulo the coarse size
  have hVc : (V + (ct ν).val) % towerSize L N t =
      (x ν).val / L ^ (K - t) % towerSize L N t := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, hVdef, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_add_cancel]
    rfl
  have key : x ν - towerCorner L N K t ct ν =
      ((V * L ^ (K - t) + (x ν).val % L ^ (K - t) : ℕ) : ZMod (towerSize L N K)) := by
    rw [sub_eq_iff_eq_add]
    simp only [towerCorner, ← Nat.cast_add]
    conv_lhs => rw [← ZMod.natCast_zmod_val (x ν)]
    rw [ZMod.natCast_eq_natCast_iff']
    have h1 : (V + (ct ν).val) * L ^ (K - t) ≡ (x ν).val / L ^ (K - t) * L ^ (K - t)
        [MOD towerSize L N t * L ^ (K - t)] := Nat.ModEq.mul_right' _ hVc
    rw [← hM] at h1
    have h2 := Nat.ModEq.add_right ((x ν).val % L ^ (K - t)) h1
    rw [Nat.div_add_mod'] at h2
    rw [show V * L ^ (K - t) + (x ν).val % L ^ (K - t) + (ct ν).val * L ^ (K - t) =
      (V + (ct ν).val) * L ^ (K - t) + (x ν).val % L ^ (K - t) by ring]
    exact h2.symm
  have e1 : ZMod.torusLift (x - towerCorner L N K t ct) ν =
      ((V * L ^ (K - t) + (x ν).val % L ^ (K - t) : ℕ) : ℤ) := by
    rw [ZMod.torusLift_apply, Pi.sub_apply, key, ZMod.val_natCast_of_lt hlt]
  have e2 : ZMod.torusLift (towerIndex L N K t x - ct) ν = (V : ℤ) := by
    rw [hVdef, ZMod.torusLift_apply, Pi.sub_apply]
  rw [e1, e2]
  push_cast
  ring

omit [Fintype ι] [LinearOrder ι] in
/-- Adding `1` raises the lift of a coordinate below `M - 1` by one. -/
theorem torusLift_add_one_apply_of_lt {M : ℕ} [NeZero M] (y : ι → ZMod M) (ν : ι)
    (h : ZMod.torusLift y ν + 1 < M) : ZMod.torusLift (y + 1) ν = ZMod.torusLift y ν + 1 := by
  rw [ZMod.torusLift_apply] at h
  have hM : M ≠ 1 := by omega
  rw [ZMod.torusLift_apply, ZMod.torusLift_apply, Pi.add_apply, Pi.one_apply,
    ZMod.val_add_of_lt (by rw [ZMod.val_one'' hM]; omega), ZMod.val_one'' hM]
  push_cast
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- Subtracting `e_μ` does not change the lifts of the other coordinates. -/
theorem torusLift_sub_single_apply_of_ne {M : ℕ} [DecidableEq ι] (y : ι → ZMod M) {μ ν : ι}
    (h : ν ≠ μ) : ZMod.torusLift (y - Pi.single μ 1) ν = ZMod.torusLift y ν := by
  simp [ZMod.torusLift_apply, Pi.single_eq_of_ne h]

omit [Fintype ι] [LinearOrder ι] in
/-- Subtracting `e_μ` lowers a positive lift of the coordinate `μ` by one. -/
theorem torusLift_sub_single_apply_self {M : ℕ} [NeZero M] [DecidableEq ι] (y : ι → ZMod M)
    (μ : ι) (h : 1 ≤ ZMod.torusLift y μ) :
    ZMod.torusLift (y - Pi.single μ 1) μ = ZMod.torusLift y μ - 1 := by
  rw [ZMod.torusLift_apply] at h
  have hlt := ZMod.val_lt (y μ)
  have hM : M ≠ 1 := by omega
  have h1 : (1 : ZMod M).val ≤ (y μ).val := by rw [ZMod.val_one'' hM]; omega
  rw [ZMod.torusLift_apply, ZMod.torusLift_apply, Pi.sub_apply, Pi.single_eq_same,
    ZMod.val_sub h1, ZMod.val_one'' hM]
  push_cast [show 1 ≤ (y μ).val by omega]
  rfl

/-- **The levels in a box of cells from the fine links and the plaquettes of the levels**
(rs21 (3.8), frame-abstract; T. Bałaban, CMP 98 (1985), 17, Proposition 1 with the straight
transports): for `L ≥ 2`, `L N ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, a cell `c_t` of level `t`
(side `m = L^{K-t}`) and `n`, if the fine links of `V` at the sites `x_c - 1 + [0, n m]^d` are
within `d n m B` of `1` and the plaquettes of every level `j > t` are within `(L²)^{K-j} B` of
`1`, then every link of every level `i ≥ t` with both ends in cells of the box `c_t + [0, n)^d`
is within `(d n + π/2 R²) B m L^{K-i}` of `1`: each level multiplies by `L` and adds `π/2 R²`
times the plaquettes of the level above (`norm_levelFieldN_sub_one_le_of_towerIndex_eq`). -/
theorem norm_levelFieldN_sub_one_le_of_box (hL : 2 ≤ L)
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {B : ℝ} (hB0 : 0 ≤ B) {t : ℕ}
    (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) {n : ℕ} (hn : n + 2 ≤ N)
    (hE : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤ n * (L : ℤ) ^ (K - t)) →
      ‖((V l : unitary A) : A) - 1‖ ≤ Fintype.card ι * (n * (L : ℝ) ^ (K - t)) * B)
    (hpl : ∀ j, t < j → j ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V j) p : unitary A) : A) - 1‖ ≤
        ((L : ℝ) ^ 2) ^ (K - j) * B)
    {i : ℕ} (hti : t ≤ i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : ∀ ν, ZMod.torusLift (towerIndex L N i t l.site - ct) ν < n)
    (hl' : ∀ ν, ZMod.torusLift (towerIndex L N i t (l.site + Pi.single l.dir 1) - ct) ν < n) :
    ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤
      (Fintype.card ι * n + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
        B * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set m : ℝ := (L : ℝ) ^ (K - t) with hm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hmM : n * (L : ℤ) ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    push_cast
    have h1 : (L : ℤ) ^ (K - t) ≤ (L : ℤ) ^ K :=
      pow_le_pow_right₀ (by exact_mod_cast hL1) (Nat.sub_le K t)
    have h2 : (1 : ℤ) ≤ (L : ℤ) ^ K := one_le_pow₀ (by exact_mod_cast hL1)
    have h3 : (n : ℤ) + 2 ≤ N := by exact_mod_cast hn
    have h4 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith
  -- the bounds of the levels
  set b : ℕ → ℝ := fun i ↦ (L : ℝ) ^ (K - i) * (Fintype.card ι * (n * m) * B) +
    Real.pi / 2 * R ^ 2 * B * ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ (K - i - 1 + q) with hb
  set δ : ℕ → ℝ := fun i ↦ ((L : ℝ) ^ 2) ^ (K - i) * B with hδ
  have hrec : ∀ i, t ≤ i → i < K →
      Real.pi / 2 * (R ^ 2 * δ (i + 1)) + L * b (i + 1) ≤ b i := fun i _ hiK ↦ by
    obtain ⟨n, hn⟩ : ∃ n, K - i = n + 1 := ⟨K - (i + 1), by omega⟩
    have hn' : K - (i + 1) = n := by omega
    simp only [hb, hδ, hn, hn', Nat.add_sub_cancel]
    have h1 : (L : ℝ) ^ (n + 1) = (L : ℝ) ^ n * L := pow_succ _ _
    have h2 : ∑ q ∈ Finset.range (n + 1), (L : ℝ) ^ (n + q) =
        ∑ q ∈ Finset.range n, (L : ℝ) ^ (n + q) + (L : ℝ) ^ (n + n) := Finset.sum_range_succ _ _
    have h3 : (L : ℝ) * ∑ q ∈ Finset.range n, (L : ℝ) ^ (n - 1 + q) =
        ∑ q ∈ Finset.range n, (L : ℝ) ^ (n + q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_range] at hq
      rw [← pow_succ']
      congr 1
      omega
    have h4 : ((L : ℝ) ^ 2) ^ n = (L : ℝ) ^ (n + n) := by
      rw [← pow_mul]
      congr 1
      ring
    have h3' : Real.pi / 2 * R ^ 2 * B * ((L : ℝ) * ∑ q ∈ Finset.range n,
        (L : ℝ) ^ (n - 1 + q)) = Real.pi / 2 * R ^ 2 * B *
          ∑ q ∈ Finset.range n, (L : ℝ) ^ (n + q) := by rw [h3]
    rw [h1, h2, h4]
    nlinarith [h3']
  -- the fine links of the box
  set S : Set (ι → ZMod (towerSize L N t)) := {c' | ∀ ν, ZMod.torusLift (c' - ct) ν < n} with hS
  have hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K t l.site ∈ S → towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ S →
      ‖((V l : unitary A) : A) - 1‖ ≤ b K := by
    intro l h1 _
    refine (hE l fun ν ↦ ?_).trans (le_of_eq ?_)
    · have hr : ZMod.torusLift (l.site - towerCorner L N K t ct) ν < n * L ^ (K - t) := by
        rw [torusLift_sub_towerCorner ht]
        have hj : ZMod.torusLift (towerIndex L N K t l.site - ct) ν < n := h1 ν
        have hmod : (((l.site ν).val % L ^ (K - t) : ℕ) : ℤ) < (L : ℤ) ^ (K - t) := by
          exact_mod_cast Nat.mod_lt _ (pow_pos (NeZero.pos L) _)
        have hm0 : (0 : ℤ) ≤ (L : ℤ) ^ (K - t) := by positivity
        have hj' : ZMod.torusLift (towerIndex L N K t l.site - ct) ν ≤ n - 1 := by omega
        nlinarith [mul_le_mul_of_nonneg_right hj' hm0]
      rw [show l.site - (towerCorner L N K t ct - 1) = l.site - towerCorner L N K t ct + 1 by
        abel, torusLift_add_one_apply_of_lt _ _ (by omega)]
      omega
    · simp only [hb, Nat.sub_self, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
  have hlev := norm_levelFieldN_sub_one_le_of_towerIndex_eq hN V (i₀ := t) le_rfl S (b := b)
    (δ := δ) (fun i ↦ by simp only [hδ]; positivity) hfine
    (fun i hti hiK _ _ p _ ↦ (hpl (i + 1) (by omega) (by omega) p).trans_eq (by simp only [hδ]))
    hrec hti hiK l hl hl'
  refine hlev.trans ?_
  -- the closed form
  have hsum : ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ (K - i - 1 + q) ≤
      (L : ℝ) ^ (K - i) * m := by
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hgeom : ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ q ≤ (L : ℝ) ^ (K - i) := by
      have h := geom_sum_mul (L : ℝ) (K - i)
      have h0 : 0 ≤ ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ q :=
        Finset.sum_nonneg fun q _ ↦ by positivity
      nlinarith
    have hm' : (L : ℝ) ^ (K - i - 1) ≤ m := pow_le_pow_right₀ hL1 (by omega)
    calc ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ (K - i - 1 + q) =
        (L : ℝ) ^ (K - i - 1) * ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ q := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ pow_add _ _ _
      _ ≤ m * (L : ℝ) ^ (K - i) := mul_le_mul hm' hgeom (Finset.sum_nonneg fun q _ ↦
          by positivity) (by positivity)
      _ = (L : ℝ) ^ (K - i) * m := mul_comm _ _
  have hlm : (L : ℝ) ^ (K - i) ≤ m := pow_le_pow_right₀ hL1 (by omega)
  simp only [hb]
  have hP0 : 0 ≤ Real.pi / 2 * R ^ 2 * B := by positivity
  have hℓ0 : 0 ≤ (L : ℝ) ^ (K - i) := by positivity
  have h1 : (L : ℝ) ^ (K - i) * (Fintype.card ι * (n * m) * B) =
      Fintype.card ι * n * B * m * (L : ℝ) ^ (K - i) := by ring
  have h2 : Real.pi / 2 * R ^ 2 * B * ∑ q ∈ Finset.range (K - i), (L : ℝ) ^ (K - i - 1 + q) ≤
      Real.pi / 2 * R ^ 2 * B * ((L : ℝ) ^ (K - i) * m) := mul_le_mul_of_nonneg_left hsum hP0
  rw [h1]
  nlinarith [h2]

/-- **The levels of a small-field background in the axial frame of a box of cells** (rs21 (3.8)
at a general background; the axial gauge `exists_cornerBoxAxialGauge` of the box of side
`n m + 2` with corner `x_c - 1`): for `L ≥ 2`, `L N ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, every `U` whose
plaquettes of every level `j ≤ K` are within `(L²)^{K-j} B` of `1`, every cell `c_t` of level `t`
(side `m = L^{K-t}`) and every `n ≥ 1` with `n + 2 ≤ N`, there is a gauge `u` in which the fine
links at the sites `x_c - 1 + [0, n m]^d` are within `d n m (3 B)` of `1` and every link of every
level `i ≥ t` with both ends in cells of the box `c_t + [0, n)^d` is within
`(d n + π/2 R²) (3 B) m L^{K-i}` of `1` (`norm_sub_one_le_of_cornerBoxTransport_eq_one`,
`norm_levelFieldN_sub_one_le_of_box`). -/
theorem exists_levelFieldN_gaugeTransform_sub_one_le (hL : 2 ≤ L)
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {B : ℝ} (hB0 : 0 ≤ B)
    (hpl : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        ((L : ℝ) ^ 2) ^ (K - j) * B)
    {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n + 2 ≤ N) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤
          n * (L : ℤ) ^ (K - t)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤ Fintype.card ι * (n * (L : ℝ) ^ (K - t)) * (3 * B)) ∧
      ∀ i, t ≤ i → i ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (∀ ν, ZMod.torusLift (towerIndex L N i t l.site - ct) ν < n) →
        (∀ ν, ZMod.torusLift (towerIndex L N i t (l.site + Pi.single l.dir 1) - ct) ν < n) →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) i l : unitary A) : A) - 1‖ ≤
          (Fintype.card ι * n + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (3 * B) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hL1 : 1 ≤ L := NeZero.pos L
  have hm1 : 1 ≤ L ^ (K - t) := Nat.one_le_pow _ _ hL1
  have hℓ : n * L ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ (K - t) ≤ L ^ K := Nat.pow_le_pow_right hL1 (Nat.sub_le K t)
    have h2 : n * L ^ (K - t) + 2 * L ^ (K - t) ≤ N * L ^ K := by nlinarith
    nlinarith
  have hnd : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have hmem (μ : ι) : μ ∈ (Finset.univ : Finset ι).toList :=
    Finset.mem_toList.2 (Finset.mem_univ μ)
  obtain ⟨u, -, hu⟩ := exists_cornerBoxAxialGauge hnd hmem hℓ (towerCorner L N K t ct - 1) U
  have h3B : 0 ≤ 3 * B := by positivity
  have hE : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤ n * (L : ℤ) ^ (K - t)) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ Fintype.card ι * (n * (L : ℝ) ^ (K - t)) * (3 * B) := by
    intro l hl
    obtain ⟨x, μ⟩ := l
    have hle (ν : ι) : ((x - (towerCorner L N K t ct - 1)) ν).val ≤ n * L ^ (K - t) := by
      have := hl ν
      rw [ZMod.torusLift_apply] at this
      exact_mod_cast this
    have hlt (ν : ι) : ((x - (towerCorner L N K t ct - 1)) ν).val < n * L ^ (K - t) + 2 := by
      have := hle ν
      omega
    have hx : cornerBoxSite (towerCorner L N K t ct - 1) (fun ν ↦ ⟨_, hlt ν⟩) = x := by
      funext ν
      simp only [cornerBoxSite, ZMod.natCast_zmod_val, Pi.sub_apply]
      abel
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one hnd hmem
      (fun p _ ↦ by
        rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]
        have := hpl K le_rfl p
        rwa [levelFieldN_self, Nat.sub_self, pow_zero, one_mul] at this) hB0 hu
      (fun ν ↦ ⟨_, hlt ν⟩) (μ := μ) (by have := hle μ; simp only; omega)
    rw [hx] at h
    refine h.trans ?_
    have hnm' : 1 ≤ n * L ^ (K - t) := by simpa using Nat.mul_le_mul hn1 hm1
    have hnm : (1 : ℝ) ≤ n * (L : ℝ) ^ (K - t) := by exact_mod_cast hnm'
    have hc : (((n * L ^ (K - t) + 2 : ℕ) : ℝ)) ≤ 3 * (n * (L : ℝ) ^ (K - t)) := by
      push_cast
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((n * L ^ (K - t) + 2 : ℕ) : ℝ) * B ≤
        Fintype.card ι * (3 * (n * (L : ℝ) ^ (K - t))) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hd) hB0
      _ = Fintype.card ι * (n * (L : ℝ) ^ (K - t)) * (3 * B) := by ring
  refine ⟨u, hE, fun i hti hiK l hl hl' ↦ norm_levelFieldN_sub_one_le_of_box hL hN _ h3B ht ct hn
    hE (fun j _ hjK p ↦ ?_) hti hiK l hl hl'⟩
  rw [levelFieldN_gaugeTransform u _ hjK, norm_plaquetteHolonomy_gaugeTransform_sub_one]
  refine (hpl j hjK p).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))


variable [Nonempty ι]

/-- **The levels of `U_s` in the affine frame of a box of cells** (rs21 (3.8)): for
`L N ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, flux quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))`, for every cell `c_t` of level `t` (side `m = L^{K-t}`)
and every `n` with `n + 2 ≤ N`, there is a gauge `u` (the affine frame at the site `a = x_c - 1`
before the corner of the cell, `exists_affineFrame_curvatureBackground`) in which the fine links
at the sites `a + [0, n m]^d` (the box of `n^d` cells `c_t + [0, n)^d` and its lower collar) are
within `d n m |s| Θ ‖t₀‖` of `1` and do not depend on the coordinate along the link (Landau form,
`intPhase_landau_apply`), and every link of every level `i ≥ t` with both ends in cells of the box
is within `(d n + π/2 R²) |s| Θ ‖t₀‖ m L^{K-i}` of `1`: curvature times the block area `m ℓ_i`,
not the depth. The fine links are within `d n m |s| Θ ‖t₀‖`; each level multiplies by `L` and
adds `π/2 R²` times the plaquettes of the level above, `(L²)^{K-i-1} |s| Θ ‖t₀‖`
(`norm_levelFieldN_sub_one_le_of_towerIndex_eq`). A single cell is `n = 1`. -/
theorem exists_levelFieldN_gaugeTransform_curvatureBackground_sub_one_le (hL : 2 ≤ L)
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) {n : ℕ} (hn : n + 2 ≤ N) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤
          n * (L : ℤ) ^ (K - t)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) l : unitary A) : A) - 1‖ ≤
          Fintype.card ι * (n * (L : ℝ) ^ (K - t)) * (|s| * Θ * ‖t₀‖)) ∧
      (∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
        (∀ ν, ZMod.torusLift (x - (towerCorner L N K t ct - 1)) ν ≤ n * (L : ℤ) ^ (K - t)) →
        1 ≤ ZMod.torusLift (x - (towerCorner L N K t ct - 1)) μ →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (curvatureBackground L N K t₀ θ c s) ⟨x, μ⟩ =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (curvatureBackground L N K t₀ θ c s) ⟨x - Pi.single μ 1, μ⟩) ∧
      ∀ i, t ≤ i → i ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (∀ ν, ZMod.torusLift (towerIndex L N i t l.site - ct) ν < n) →
        (∀ ν, ZMod.torusLift (towerIndex L N i t (l.site + Pi.single l.dir 1) - ct) ν < n) →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u (curvatureBackground L N K t₀ θ c s)) i l :
            unitary A) : A) - 1‖ ≤
          (Fintype.card ι * n + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (|s| * Θ * ‖t₀‖) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  set B := |s| * Θ * ‖t₀‖ with hB
  have hB0 : 0 ≤ B := by positivity
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set m : ℝ := (L : ℝ) ^ (K - t) with hm
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hN2 : 2 ≤ N := by nlinarith [NeZero.pos L]
  obtain ⟨u, hu⟩ := exists_affineFrame_curvatureBackground (L := L) (N := N) (K := K) hq c hΘ
    (towerCorner L N K t ct - 1)
  have hmM : n * (L : ℤ) ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    push_cast
    have h1 : (L : ℤ) ^ (K - t) ≤ (L : ℤ) ^ K :=
      pow_le_pow_right₀ (by exact_mod_cast hL1) (Nat.sub_le K t)
    have h2 : (1 : ℤ) ≤ (L : ℤ) ^ K := one_le_pow₀ (by exact_mod_cast hL1)
    have h3 : (n : ℤ) + 2 ≤ N := by exact_mod_cast hn
    have h4 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    nlinarith
  -- the fine links on the box and its lower collar
  have hE : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤ n * (L : ℤ) ^ (K - t)) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (curvatureBackground L N K t₀ θ c s) l : unitary A) : A) - 1‖ ≤
        Fintype.card ι * (n * m) * B := by
    intro l hl
    have hl1 : ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) l.dir + 1 <
        towerSize L N K := by
      have := hl l.dir
      omega
    refine ((hu l hl1).2 (n * m) fun ν ↦ ?_).trans (le_of_eq (by rw [hB]; ring))
    have h' : ((ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν : ℤ) : ℝ) ≤
        ((n * (L : ℤ) ^ (K - t) : ℤ) : ℝ) := by exact_mod_cast hl ν
    simpa [hm] using h'
  -- the Landau frame does not depend on the coordinate along the link
  have hC : ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      (∀ ν, ZMod.torusLift (x - (towerCorner L N K t ct - 1)) ν ≤ n * (L : ℤ) ^ (K - t)) →
      1 ≤ ZMod.torusLift (x - (towerCorner L N K t ct - 1)) μ →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) ⟨x, μ⟩ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) ⟨x - Pi.single μ 1, μ⟩ := by
    intro x μ hx hx1
    have e : x - Pi.single μ 1 - (towerCorner L N K t ct - 1) =
        x - (towerCorner L N K t ct - 1) - Pi.single μ 1 := by abel
    have h1 : ZMod.torusLift (x - (towerCorner L N K t ct - 1)) μ + 1 < towerSize L N K := by
      have := hx μ
      omega
    have h2 : ZMod.torusLift (x - Pi.single μ 1 - (towerCorner L N K t ct - 1)) μ + 1 <
        towerSize L N K := by
      rw [e, torusLift_sub_single_apply_self _ _ hx1]
      have := hx μ
      omega
    rw [(hu ⟨x, μ⟩ h1).1, (hu ⟨x - Pi.single μ 1, μ⟩ h2).1]
    simp only [lineField, linearCurvatureField, Pi.zero_apply, add_zero]
    rw [intPhase_landau_apply, intPhase_landau_apply]
    refine congrArg (fun r : ℝ ↦ selfAdjoint.expUnitary (r • t₀))
      (Finset.sum_congr rfl fun ν _ ↦ ?_)
    split_ifs with hν
    · rw [e, torusLift_sub_single_apply_of_ne _ hν.ne]
    · rfl
  refine ⟨u, hE, hC, fun i hti hiK l hl hl' ↦ norm_levelFieldN_sub_one_le_of_box hL hN _ hB0 ht
    ct hn hE (fun j htj hjK p ↦ ?_) hti hiK l hl hl'⟩
  rw [levelFieldN_gaugeTransform u _ hjK, norm_plaquetteHolonomy_gaugeTransform_sub_one]
  refine (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ hκπ hjK
    p).trans (le_of_eq ?_)
  rw [hB]
  ring

/-- **The kernel of `Q'` on a cell from geometric level bounds**: for `L ≥ 2`, if the links of
every level `i > t` with both ends in the cell `c_t` (side `m = L^{K-t}`) are within
`C B m L^{K-i}` of `1`, then
`‖Q'_t(V) ω (c_t) - Q'_t(1) ω (c_t)‖ ≤ 2 d L C B m² · A`, `A = m^{-d} ∑_{x ↦ c_t} ‖ω x‖`
(`norm_towerGaugeAverage_sub_one_le_of_cell`, the level bounds summed geometrically). -/
theorem norm_towerGaugeAverage_sub_one_le_of_geometric (hL : 2 ≤ L)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ} (ht : t ≤ K)
    (ct : ι → ZMod (towerSize L N t)) {C B : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B)
    (hV : ∀ i, t < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i t l.site = ct → towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
      ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤
        C * B * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i))
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    ‖(towerGaugeAverage F V t ω ct : A) - towerGaugeAverage F 1 t ω ct‖ ≤
      2 * ((Fintype.card ι * L : ℕ) : ℝ) * C * B * ((L : ℝ) ^ (K - t)) ^ 2 *
        (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω x : A)‖) := by
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have h := norm_towerGaugeAverage_sub_one_le_of_cell hF V ct
    (b := fun i ↦ C * B * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i)) (fun i ↦ by positivity)
    hV ω le_rfl ht ct (towerIndex_self ct)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  -- the geometric sum of the levels
  have hgeo : ∑ j ∈ Finset.Ico t K, (L : ℝ) ^ (K - (j + 1)) ≤ (L : ℝ) ^ (K - t) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have e : ∀ q ∈ Finset.range (K - t),
        (L : ℝ) ^ (K - (t + q + 1)) = (L : ℝ) ^ (K - t - 1 - q) := fun q hq ↦ by
      rw [Finset.mem_range] at hq
      congr 1
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_range_reflect (fun q ↦ (L : ℝ) ^ q) (K - t)]
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hg := geom_sum_mul (L : ℝ) (K - t)
    have h0 : 0 ≤ ∑ q ∈ Finset.range (K - t), (L : ℝ) ^ q :=
      Finset.sum_nonneg fun q _ ↦ by positivity
    nlinarith
  calc ∑ j ∈ Finset.Ico t K, 2 * dL * (C * B * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - (j + 1))) =
      2 * dL * C * B * (L : ℝ) ^ (K - t) * ∑ j ∈ Finset.Ico t K, (L : ℝ) ^ (K - (j + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 2 * dL * C * B * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - t) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 2 * dL * C * B * ((L : ℝ) ^ (K - t)) ^ 2 := by ring

/-- **The average of gauge functions of a cell of a small-field background is flat up to `β`**
(rs21 (3.6)–(3.7) at a general background): with the hypotheses of
`exists_levelFieldN_gaugeTransform_sub_one_le`, in the axial frame `u` of the cell `c_t` (side
`m = L^{K-t}`; its fine and level bounds are returned as well),
`‖Q'_t(u · U) ω (c_t) - Q'_t(1) ω (c_t)‖ ≤ 2 d L (d + π/2 R²) (3 B) m² · A`,
`A = m^{-d} ∑_{x ↦ c_t} ‖ω x‖` the flat mean of `‖ω‖` over the cell
(`norm_towerGaugeAverage_sub_one_le_of_geometric`). -/
theorem exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le (hL : 2 ≤ L)
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {B : ℝ} (hB0 : 0 ≤ B)
    (hpl : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        ((L : ℝ) ^ 2) ^ (K - j) * B)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤ (L : ℤ) ^ (K - t)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ (K - t) * (3 * B)) ∧
      (∀ i, t < i → i ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι, towerIndex L N i t l.site = ct →
        towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) i l : unitary A) : A) - 1‖ ≤
          (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (3 * B) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i)) ∧
      ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ‖(towerGaugeAverage F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u U) t ω ct : A) - towerGaugeAverage F 1 t ω ct‖ ≤
        2 * ((Fintype.card ι * L : ℕ) : ℝ) *
          (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (3 * B) * ((L : ℝ) ^ (K - t)) ^ 2 *
          (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω x : A)‖) := by
  have hN3 : 1 + 2 ≤ N := by nlinarith [NeZero.pos L]
  obtain ⟨u, hE, hu⟩ :=
    exists_levelFieldN_gaugeTransform_sub_one_le (A := A) hL hN U hB0 hpl ht ct le_rfl hN3
  have hu' : ∀ i, t < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i t l.site = ct → towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
      ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u U) i l : unitary A) : A) - 1‖ ≤
        (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (3 * B) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i) := fun i hti hiK l hl hl' ↦ by
    have h := hu i hti.le hiK l (fun ν ↦ by simp [hl]) (fun ν ↦ by simp [hl'])
    simpa using h
  refine ⟨u, fun l hl ↦ by simpa using hE l (fun ν ↦ by simpa using hl ν), hu', fun ω ↦ ?_⟩
  exact norm_towerGaugeAverage_sub_one_le_of_geometric hL hF _ ht ct (by positivity)
    (by positivity) hu' ω

/-- **The average of gauge functions of a cell of `U_s` is flat up to `β`** (rs21 (3.6), last
line, and (3.7)): with the hypotheses of
`exists_levelFieldN_gaugeTransform_curvatureBackground_sub_one_le`, in the affine frame `u` of the
cell `c_t` (side `m = L^{K-t}`; its level bounds are returned as well),
`‖Q'_t(u · U_s) ω (c_t) - Q'_t(1) ω (c_t)‖ ≤ 2 d L (d + π/2 R²) |s| Θ ‖t₀‖ m² · A`,
`A = m^{-d} ∑_{x ↦ c_t} ‖ω x‖` the flat mean of `‖ω‖` over the cell: the kernel of `Q'` is within
`O(β)`, `β = |s| Θ ‖t₀‖ m²`, of the flat one (`norm_towerGaugeAverage_sub_one_le_of_cell`, the
level bounds summed geometrically). -/
theorem exists_norm_towerGaugeAverage_gaugeTransform_curvatureBackground_sub_one_le
    (hL : 2 ≤ L) (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ ν, ZMod.torusLift (l.site - (towerCorner L N K t ct - 1)) ν ≤ (L : ℤ) ^ (K - t)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) l : unitary A) : A) - 1‖ ≤
          Fintype.card ι * (L : ℝ) ^ (K - t) * (|s| * Θ * ‖t₀‖)) ∧
      (∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
        (∀ ν, ZMod.torusLift (x - (towerCorner L N K t ct - 1)) ν ≤ (L : ℤ) ^ (K - t)) →
        1 ≤ ZMod.torusLift (x - (towerCorner L N K t ct - 1)) μ →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (curvatureBackground L N K t₀ θ c s) ⟨x, μ⟩ =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (curvatureBackground L N K t₀ θ c s) ⟨x - Pi.single μ 1, μ⟩) ∧
      (∀ i, t < i → i ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι, towerIndex L N i t l.site = ct →
        towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u (curvatureBackground L N K t₀ θ c s)) i l :
            unitary A) : A) - 1‖ ≤
          (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (|s| * Θ * ‖t₀‖) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i)) ∧
      ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ‖(towerGaugeAverage F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u (curvatureBackground L N K t₀ θ c s)) t ω ct : A) -
          towerGaugeAverage F 1 t ω ct‖ ≤
        2 * ((Fintype.card ι * L : ℕ) : ℝ) *
          (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
            (|s| * Θ * ‖t₀‖) * ((L : ℝ) ^ (K - t)) ^ 2 *
          (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω x : A)‖) := by
  have hN3 : 1 + 2 ≤ N := by nlinarith [NeZero.pos L]
  obtain ⟨u, hE, hC, hu⟩ :=
    exists_levelFieldN_gaugeTransform_curvatureBackground_sub_one_le (A := A) hL hN hq hΘ hκπ ht ct
      hN3
  have hu' : ∀ i, t < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i t l.site = ct → towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
      ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u (curvatureBackground L N K t₀ θ c s)) i l :
          unitary A) : A) - 1‖ ≤
        (Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (|s| * Θ * ‖t₀‖) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - i) := fun i hti hiK l hl hl' ↦ by
    have h := hu i hti.le hiK l (fun ν ↦ by simp [hl]) (fun ν ↦ by simp [hl'])
    simpa using h
  refine ⟨u, fun l hl ↦ by simpa using hE l (fun ν ↦ by simpa using hl ν),
    fun x μ hx hx1 ↦ hC x μ (fun ν ↦ by simpa using hx ν) hx1, hu', fun ω ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  exact norm_towerGaugeAverage_sub_one_le_of_geometric hL hF _ ht ct (by positivity)
    (by positivity) hu' ω

end Frame

/-! ### The Poincaré inequality on a cell -/

section CellPoincare

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The flat Poincaré inequality on a cell of the tower** (rs21 (4.2), the flat part): for `f`
with values in a real inner product space and the cell `c_t` of level `t`, side `m = L^{K-t}`,
`∑_{c_t} ‖f‖² ≤ d m² ∑_μ ∑_{x, x + e_μ ∈ c_t} ‖f (x + e_μ) - f x‖² + 2 m^{-d} ‖∑_{c_t} f‖²`
(`Multiscale.sum_norm_sq_le_of_sum_block_eq_zero` for `f` minus its mean). -/
theorem sum_norm_sq_le_of_towerIndex_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t))
    (f : (ι → ZMod (towerSize L N K)) → E) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖f x‖ ^ 2 ≤
      Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
        (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
          ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) +
      2 * ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
        ‖∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), f x‖ ^ 2 := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hLn : L ^ (K - t) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact (pow_dvd_pow L (Nat.sub_le K t)).mul_right N
  set c := Multiscale.blockCorner L (K - t) (towerCorner L N K t ct)
  have hc : Multiscale.blockCorner L (K - t) c = c :=
    Multiscale.blockCorner_blockCorner (NeZero.pos L) (K - t) _
  have hcell : ∀ x, towerIndex L N K t x = ct ↔ Multiscale.blockCorner L (K - t) x = c :=
    towerIndex_eq_iff_blockCorner_eq ht ct
  set S := Finset.univ.filter (fun x : ι → ZMod (towerSize L N K) ↦ towerIndex L N K t x = ct)
  have hS : S = Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - t) x = c) :=
    Finset.filter_congr fun x _ ↦ hcell x
  set n : ℝ := (L : ℝ) ^ (Fintype.card ι * (K - t)) with hn
  have hn0 : 0 < n := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hcard : (S.card : ℝ) = n := card_filter_towerIndex_eq ht ct
  set a : E := n⁻¹ • ∑ x ∈ S, f x
  have hg : ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - t) x = c),
      (f x - a) = 0 := by
    rw [← hS, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard,
      smul_smul, mul_inv_cancel₀ hn0.ne', one_smul, sub_self]
  have hP := Multiscale.sum_norm_sq_le_of_sum_block_eq_zero (NeZero.pos L) hLn hc hg
  rw [← hS] at hP
  simp only [sub_sub_sub_cancel_right, ← hcell] at hP
  have h2 : ∀ x, ‖f x‖ ^ 2 ≤ 2 * ‖f x - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := fun x ↦ by
    simpa only [sub_add_cancel] using Multiscale.norm_add_sq_le_two_mul (f x - a) a
  have ha : ∑ _x ∈ S, 2 * ‖a‖ ^ 2 = 2 * n⁻¹ * ‖∑ x ∈ S, f x‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg hn0.le]
    field_simp
  have hcast : (((L ^ (K - t) : ℕ) : ℝ)) = (L : ℝ) ^ (K - t) := by push_cast; ring
  rw [hcast] at hP
  calc ∑ x ∈ S, ‖f x‖ ^ 2 ≤ ∑ x ∈ S, (2 * ‖f x - a‖ ^ 2 + 2 * ‖a‖ ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ h2 x
    _ = 2 * ∑ x ∈ S, ‖f x - a‖ ^ 2 + 2 * n⁻¹ * ‖∑ x ∈ S, f x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha]
    _ ≤ _ := by linarith


omit [DecidableEq κ] in
/-- **The flat Poincaré inequality on a cell for coordinate vectors**: for `v` with values in
`κ → ℝ`, `∑_{c_t} |v|² ≤ d m² ∑_μ ∑_{x, x + e_μ ∈ c_t} |v (x + e_μ) - v x|² + 2 m^{-d} |∑_{c_t} v|²`
(`sum_norm_sq_le_of_towerIndex_eq` in every coordinate). -/
theorem sum_dotProduct_le_of_towerIndex_eq {t : ℕ} (ht : t ≤ K)
    (ct : ι → ZMod (towerSize L N t)) (v : (ι → ZMod (towerSize L N K)) → κ → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x ≤
      Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
        (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
          (v (x + Pi.single μ 1) - v x) ⬝ᵥ (v (x + Pi.single μ 1) - v x) else 0) +
      2 * ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
        ((∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) ⬝ᵥ
          (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x)) := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    sum_norm_sq_le_of_towerIndex_eq (E := ℝ) ht ct (fun x ↦ v x a)
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have e1 : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x =
      ∑ a, ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x a ^ 2 := by
    simp only [dotProduct, sq]
    exact Finset.sum_comm
  have e2 : ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
        towerIndex L N K t (x + Pi.single μ 1) = ct then
        (v (x + Pi.single μ 1) - v x) ⬝ᵥ (v (x + Pi.single μ 1) - v x) else 0) =
      ∑ a, ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
        towerIndex L N K t (x + Pi.single μ 1) = ct then
        (v (x + Pi.single μ 1) a - v x a) ^ 2 else 0) := by
    refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans Finset.sum_comm
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans Finset.sum_comm
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [dotProduct, Pi.sub_apply, sq]
  have e3 : (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) ⬝ᵥ
      (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) =
      ∑ a, (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x a) ^ 2 := by
    simp only [dotProduct, Finset.sum_apply, sq]
  rw [e1, e2, e3]
  exact h

/-- **The Poincaré inequality on a cell in the physical fibres** (rs21 (4.2), at a background
with a near-flat frame on the cell): if in the gauge `u` the links of `u · U` with both ends in
the cell `c_t` (side `m = L^{K-t}`) are within `δ` of `1`, the average of gauge functions of
`u · U` at `c_t` is within `ε` (times the flat mean of the norms) of the flat block mean, and
`‖τ‖ (∑_a ‖b_a‖²) (8 d² m² δ² + 2 ε²) ≤ 1/2`, then every gauge function `ω` with
`Q'_t(U) ω (c_t) = 0` satisfies `∑_{c_t} |ω|² ≤ 4 d m² ∑_{l ⊂ c_t} |D(U) ω (l)|²` in the
coordinates of a trace-orthonormal basis `b`. In the frame, `Ad(u) ω` has flat mean `O(ε)`
(gauge covariance of `Q'`) and its flat differences are `D(u · U) (Ad(u) ω) = Ad(u) D(U) ω` up to
`2 δ |ω|`; the flat Poincaré inequality (`sum_dotProduct_le_of_towerIndex_eq`) and the absorption
of the `O(δ² m² + ε²)` terms give `P² = 4 d`. -/
theorem sum_dotProduct_le_of_towerGaugeAverage_eq_zero {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) {t : ℕ} (ht : t ≤ K)
    (ct : ι → ZMod (towerSize L N t)) {δ ε : ℝ}
    (hδ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K t l.site = ct →
      towerIndex L N K t (l.site + Pi.single l.dir 1) = ct →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ δ)
    (hε : ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ‖(towerGaugeAverage F (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) t ω ct : A) - towerGaugeAverage F 1 t ω ct‖ ≤
        ε * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω x : A)‖))
    (hsmall : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
      (8 * (Fintype.card ι : ℝ) ^ 2 * ((L : ℝ) ^ (K - t)) ^ 2 * δ ^ 2 + 2 * ε ^ 2) ≤ 1 / 2)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (hω : towerGaugeAverage F U t ω ct = 0) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
        b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) ≤
      4 * Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
        (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
          b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0) := by
  classical
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  set ω' : (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
    fun x ↦ selfAdjoint.unitaryConjLinear (u x) (ω x) with hω'
  set v : (ι → ZMod (towerSize L N K)) → κ → ℝ := fun x ↦ b.equivFun (ω' x) with hv
  have hα0 : 0 ≤ ‖τ‖ := norm_nonneg _
  have hγ0 : 0 ≤ ∑ a, ‖(b a : A)‖ ^ 2 := Finset.sum_nonneg fun a _ ↦ by positivity
  have hn0 : 0 < (L : ℝ) ^ (Fintype.card ι * (K - t)) :=
    pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hcard := card_filter_towerIndex_eq (L := L) (N := N) ht ct
  have hvx (x) : v x ⬝ᵥ v x = b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) :=
    dotProduct_equivFun_unitaryConjLinear hτ hb (u x) (ω x)
  have hnorm (x) : ‖(ω' x : A)‖ ^ 2 ≤ (∑ a, ‖(b a : A)‖ ^ 2) * (v x ⬝ᵥ v x) :=
    norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (ω' x)
  have hX0 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x :=
    Finset.sum_nonneg fun x _ ↦ dotProduct_self_nonneg _
  -- the flat mean of `Ad(u) ω` is small
  have hQ : towerGaugeAverage F V t ω' ct = 0 := by
    have h := towerGaugeAverage_gaugeTransform F u U ht ω ct
    rw [hω, map_zero] at h
    exact h
  have hsumA : ‖((∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ω' x :
      selfAdjoint A) : A)‖ ≤
      ε * ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω' x : A)‖ := by
    have h := hε ω'
    rw [hQ, towerGaugeAverage_one_apply hF ht ω' ct, ZeroMemClass.coe_zero, zero_sub,
      norm_neg, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le),
      mul_left_comm ε] at h
    exact le_of_mul_le_mul_left h (inv_pos.2 hn0)
  have hM : (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) ⬝ᵥ
      (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) ≤
      ‖τ‖ * (ε ^ 2 * ((L : ℝ) ^ (Fintype.card ι * (K - t)) * ((∑ a, ‖(b a : A)‖ ^ 2) *
        ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x))) := by
    have e : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x =
        b.equivFun (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ω' x) :=
      (map_sum b.equivFun _ _).symm
    rw [e]
    refine (dotProduct_equivFun_le_norm_sq b hb _).trans (mul_le_mul_of_nonneg_left ?_ hα0)
    refine (pow_le_pow_left₀ (norm_nonneg _) hsumA 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
    rw [hcard]
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ hnorm x
  have hω'x (y : ι → ZMod (towerSize L N K)) :
      ω' y = selfAdjoint.unitaryConjLinear (u y) (ω y) := rfl
  clear_value ω'
  -- the flat differences of `Ad(u) ω` are its covariant ones up to `2 δ |ω|`
  have hdiff (μ : ι) (x : ι → ZMod (towerSize L N K)) (hx : towerIndex L N K t x = ct)
      (hx' : towerIndex L N K t (x + Pi.single μ 1) = ct) :
      (v (x + Pi.single μ 1) - v x) ⬝ᵥ (v (x + Pi.single μ 1) - v x) ≤
        2 * (b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩)) +
        8 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 *
          (v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1)) := by
    set l : LatticeLink (ι → ZMod (towerSize L N K)) ι := ⟨x, μ⟩ with hl
    have htg : l.target (Pi.single · 1) = x + Pi.single μ 1 := rfl
    have hsite : l.site = x := rfl
    set y₁ : selfAdjoint A := ω' (x + Pi.single μ 1) -
      selfAdjoint.unitaryConjLinear (V l) (ω' (x + Pi.single μ 1)) with hy₁
    have hD : gaugeDirection (Pi.single · 1) V ω' l =
        selfAdjoint.unitaryConjLinear (u x) (gaugeDirection (Pi.single · 1) U ω l) := by
      apply Subtype.ext
      rw [hV, coe_gaugeDirection_gaugeTransform (Pi.single · 1) u U (ω := ω') (ω' := ω)
        (fun y ↦ by rw [hω'x, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]) l,
        selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply, hsite]
    have hsplit : ω' (x + Pi.single μ 1) - ω' x = y₁ - gaugeDirection (Pi.single · 1) V ω' l := by
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, hy₁, AddSubgroupClass.coe_sub,
        coe_gaugeDirection_apply, htg, hsite,
        selfAdjoint.coe_unitaryConjLinear_apply (V l) (ω' (x + Pi.single μ 1))]
      abel
    have hvd : v (x + Pi.single μ 1) - v x =
        b.equivFun y₁ - b.equivFun (gaugeDirection (Pi.single · 1) V ω' l) := by
      rw [← map_sub, hsplit, map_sub]
    rw [hvd]
    refine (sub_dotProduct_sub_le _ _).trans ?_
    rw [hD, dotProduct_equivFun_unitaryConjLinear hτ hb]
    have h1 : ‖(y₁ : A)‖ ≤ 2 * δ * ‖(ω' (x + Pi.single μ 1) : A)‖ := by
      have e : (y₁ : A) = -(unitaryConj (V l) (ω' (x + Pi.single μ 1)) -
          ω' (x + Pi.single μ 1)) := by
        rw [hy₁, AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply,
          unitaryConj_apply]
        abel
      rw [e, norm_neg]
      refine (norm_unitaryConj_sub_le (V l) _).trans ?_
      have := hδ l hx hx'
      gcongr
    have h2 : b.equivFun y₁ ⬝ᵥ b.equivFun y₁ ≤
        4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 *
          (v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1)) := by
      refine (dotProduct_equivFun_le_norm_sq b hb y₁).trans ?_
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 := hnorm (x + Pi.single μ 1)
      calc ‖τ‖ * ‖(y₁ : A)‖ ^ 2 ≤
            ‖τ‖ * ((2 * δ) ^ 2 * ‖(ω' (x + Pi.single μ 1) : A)‖ ^ 2) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h3 hα0
        _ ≤ ‖τ‖ * ((2 * δ) ^ 2 * ((∑ a, ‖(b a : A)‖ ^ 2) *
              (v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1)))) := by gcongr
        _ = _ := by ring
    linarith
  -- the sum of the differences
  have hshift (μ : ι) : ∑ x, (if towerIndex L N K t x = ct ∧
      towerIndex L N K t (x + Pi.single μ 1) = ct then
        v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1) else 0) ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x := by
    calc _ ≤ ∑ x, (if towerIndex L N K t (x + Pi.single μ 1) = ct then
          v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1) else 0) :=
          Finset.sum_le_sum fun x _ ↦ by
            by_cases h1 : towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct
            · simp only [h1.1, h1.2, and_self, ↓reduceIte, le_refl]
            · simp only [h1, ↓reduceIte]
              split_ifs
              · exact dotProduct_self_nonneg _
              · exact le_rfl
      _ = ∑ y, (if towerIndex L N K t y = ct then v y ⬝ᵥ v y else 0) :=
          Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun x ↦ by
            rw [Equiv.coe_addRight]
      _ = _ := (Finset.sum_filter _ _).symm
  have hY : ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
      towerIndex L N K t (x + Pi.single μ 1) = ct then
        (v (x + Pi.single μ 1) - v x) ⬝ᵥ (v (x + Pi.single μ 1) - v x) else 0) ≤
      2 * ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct
        then b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0) +
      8 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 * (Fintype.card ι *
        ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x) := by
    have hc0 : 0 ≤ 8 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 := by positivity
    calc _ ≤ ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
          towerIndex L N K t (x + Pi.single μ 1) = ct then
          2 * (b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩)) +
          8 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 *
            (v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1)) else 0) :=
          Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun x _ ↦ by
            split_ifs with h
            · exact hdiff μ x h.1 h.2
            · exact le_rfl
      _ = 2 * ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
            towerIndex L N K t (x + Pi.single μ 1) = ct
          then b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0) +
          8 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ ^ 2 * ∑ μ, ∑ x, (if towerIndex L N K t x = ct ∧
            towerIndex L N K t (x + Pi.single μ 1) = ct then
            v (x + Pi.single μ 1) ⬝ᵥ v (x + Pi.single μ 1) else 0) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
      _ ≤ _ := by
          gcongr
          calc _ ≤ ∑ _μ : ι, ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
                v x ⬝ᵥ v x := Finset.sum_le_sum fun μ _ ↦ hshift μ
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- absorption
  have h1 := sum_dotProduct_le_of_towerIndex_eq ht ct v
  have hd0 : (0 : ℝ) ≤ Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 := by positivity
  have hY' := mul_le_mul_of_nonneg_left hY hd0
  have hM' : 2 * ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
      ((∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x) ⬝ᵥ
        (∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x)) ≤
      2 * ‖τ‖ * ε ^ 2 * (∑ a, ‖(b a : A)‖ ^ 2) *
        ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x := by
    have h2 : (0 : ℝ) ≤ 2 * ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hM h2).trans (le_of_eq ?_)
    field_simp
  have hc := mul_le_mul_of_nonneg_right hsmall hX0
  have hfin : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), v x ⬝ᵥ v x ≤
      4 * Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
        (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
          b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0) := by
    nlinarith [h1, hY', hM', hc]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ ↦ (hvx x).symm) hfin

end CellPoincare

section CellPoincareCurvature

variable [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The Poincaré inequality on the cells of a small-field background** (rs21 (4.2) at a general
background, `P = 2 √d`): there is `κ₀ > 0`, depending on `d`, `L`, `τ`, `b` only, such that for
`L N ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, and every `U` whose plaquettes of every level `j ≤ K` are
within `(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₀`, every gauge function `ω` with
`Q'_t(U) ω (c_t) = 0` at a cell `c_t` of a level `t ≤ K` satisfies
`∑_{c_t} |ω|² ≤ 4 d m² ∑_{l ⊂ c_t} |D(U) ω (l)|²`, `m = L^{K-t}`, in the coordinates of a
trace-orthonormal basis `b`. The axial frame of the cell
(`exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le`) has fine links within
`δ = (d + π/2 R²) (3 B) m` of `1` and the kernel of `Q'` within `ε = 2 d L (d + π/2 R²) (3 B) m²`
of the flat one, both `O(β)`, `β = B m²` (`sum_dotProduct_le_of_towerGaugeAverage_eq_zero`). At
`t = K` the cell is one site and `Q'_K = 1`. -/
theorem exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K, ∀ (ct : ι → ZMod (towerSize L N t))
      (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A),
      towerGaugeAverage F U t ω ct = 0 →
      ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
          b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) ≤
        4 * Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
          (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
              b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0) := by
  classical
  set C : ℝ := Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
    with hC
  set Z : ℝ := ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (8 * (Fintype.card ι : ℝ) ^ 2 * C ^ 2 +
    2 * (2 * ((Fintype.card ι * L : ℕ) : ℝ) * C) ^ 2) + 1 with hZ
  have hZ1 : 1 ≤ Z := by
    have : 0 ≤ ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (8 * (Fintype.card ι : ℝ) ^ 2 * C ^ 2 +
        2 * (2 * ((Fintype.card ι * L : ℕ) : ℝ) * C) ^ 2) := by positivity
    linarith
  refine ⟨(6 * Z)⁻¹, inv_pos.2 (by linarith), fun N K _ hN U B hB0 hpl hκ t ht ct ω hω ↦ ?_⟩
  rcases ht.lt_or_eq with htK | rfl
  · obtain ⟨u, -, hu, hker⟩ :=
      exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le (A := A) hL hN U hB0 hpl hF ht ct
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have hm : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 (Nat.sub_le K t)) 2
    have hβ0 : 0 ≤ 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 := by positivity
    have hβ : 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ (2 * Z)⁻¹ := by
      have h1 : B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ (6 * Z)⁻¹ :=
        (mul_le_mul_of_nonneg_left hm hB0).trans hκ
      have e : 3 * (6 * Z)⁻¹ = (2 * Z)⁻¹ := by
        rw [show (6 : ℝ) * Z = 3 * (2 * Z) by ring, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_mul]
      rw [← e, mul_assoc]
      linarith
    refine sum_dotProduct_le_of_towerGaugeAverage_eq_zero hτ hb hF _ u ht ct
      (δ := C * (3 * B) * (L : ℝ) ^ (K - t)) (fun l h1 h2 ↦ ?_) hker ?_ ω hω
    · have h := hu K htK le_rfl l h1 h2
      rw [levelFieldN_self, Nat.sub_self, pow_zero, mul_one] at h
      exact h
    · have hZβ : Z * (3 * B * ((L : ℝ) ^ (K - t)) ^ 2) ≤ 1 / 2 := by
        have hZ0 : (0 : ℝ) < Z := by linarith
        calc Z * (3 * B * ((L : ℝ) ^ (K - t)) ^ 2) ≤ Z * (2 * Z)⁻¹ :=
              mul_le_mul_of_nonneg_left hβ hZ0.le
          _ = 1 / 2 := by field_simp
      have hβ2 : 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ 1 / 2 := by
        refine hβ.trans ?_
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      have e : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (8 * (Fintype.card ι : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - t)) ^ 2 * (C * (3 * B) * (L : ℝ) ^ (K - t)) ^ 2 +
          2 * (2 * ((Fintype.card ι * L : ℕ) : ℝ) * C * (3 * B) *
            ((L : ℝ) ^ (K - t)) ^ 2) ^ 2) =
          (Z - 1) * (3 * B * ((L : ℝ) ^ (K - t)) ^ 2) ^ 2 := by
        rw [hZ]; ring
      rw [e]
      nlinarith [hZβ, hβ2, hβ0]
  · -- the finest level: the cell is one site and `Q'_K = 1`
    rw [towerGaugeAverage_self, LinearMap.id_apply] at hω
    have hl : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N t t x = ct),
        b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_filter, towerIndex_self] at hx
      rw [hx.2, hω, map_zero, dotProduct_zero]
    rw [hl]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun x _ ↦ ?_)
    split_ifs
    · exact dotProduct_self_nonneg _
    · exact le_rfl


/-- **The Poincaré inequality on the cells of `U_s`** (rs21 (4.2), `P = 2 √d`): there is `κ₀ > 0`,
depending on `d`, `L`, `τ`, `b` only, such that for `L N ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, flux
quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, at `U_s = curvatureBackground L N K t₀ θ c s`
every gauge function `ω` with `Q'_t(U_s) ω (c_t) = 0` at a cell `c_t` of a level `t ≤ K` satisfies
`∑_{c_t} |ω|² ≤ 4 d m² ∑_{l ⊂ c_t} |D(U_s) ω (l)|²`, `m = L^{K-t}`, in the coordinates of a
trace-orthonormal basis `b`. The instance `B = |s| Θ ‖t₀‖` of
`exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette`: the plaquettes of the
levels of `U_s` are within `(L²)^{K-j} |s| Θ ‖t₀‖` of `1`
(`norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le`). -/
theorem exists_sum_dotProduct_le_of_towerGaugeAverage_curvatureBackground_eq_zero (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K, ∀ (ct : ι → ZMod (towerSize L N t))
      (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A),
      towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) t ω ct = 0 →
      ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
          b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) ≤
        4 * Fintype.card ι * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
          (if towerIndex L N K t x = ct ∧ towerIndex L N K t (x + Pi.single μ 1) = ct then
            b.equivFun (gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) ω
              ⟨x, μ⟩) ⬝ᵥ b.equivFun (gaugeDirection (Pi.single · 1)
                (curvatureBackground L N K t₀ θ c s) ω ⟨x, μ⟩) else 0) := by
  obtain ⟨κ₀, hκ₀, H⟩ :=
    exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette (A := A) hL hτ hb hF
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) κ₀,
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L])) hκ₀,
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ t ht ct ω hω ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  exact H N K hN _ (|s| * Θ * ‖t₀‖) (by positivity)
    (fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ
      (hκ.trans (min_le_left _ _)) hj p).trans_eq (by ring)) (hκ.trans (min_le_right _ _)) t ht
    ct ω hω

/-- **(c) `hP` at a small-field background**, the Poincaré inequality on the kernel of the average
of gauge functions (rs21 (4.2) summed over the cells, `P = 2 √d`): with `κ₀` of
`exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette`, for every `U` whose
plaquettes of every level `j ≤ K` are within `(L²)^{K-j} B` of `1`, `B L^{2K} ≤ κ₀`, every
`k ≤ K` and every `f` with `P' f = 0`, `P'` the matrix of `Q'_{K-k}(U)` in `levelSiteBasis b`,
`|f|² ≤ 4 d (L^k)² |X f|²`, `X` the matrix of the gauge directions at `U`. The cells of level
`K - k` partition the sites and their internal links are disjoint. -/
theorem exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ f : (ι → ZMod (towerSize L N K)) × κ → ℝ,
      LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F U (K - k)) *ᵥ f = 0 →
      f ⬝ᵥ f ≤ 4 * Fintype.card ι * ((L : ℝ) ^ k) ^ 2 *
        ((Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            U (Pi.single g.1 (b g.2))) r) *ᵥ f) ⬝ᵥ
          (Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            U (Pi.single g.1 (b g.2))) r) *ᵥ f)) := by
  classical
  obtain ⟨κ₀, hκ₀, H⟩ :=
    exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette hL hτ hb hF
  refine ⟨κ₀, hκ₀, fun N K _ hN U B hB0 hpl hκ k hk f hf ↦ ?_⟩
  set ω := (levelSiteBasis (L := L) (N := N) b K).equivFun.symm f with hω
  have hQ : towerGaugeAverage F U (K - k) ω = 0 := by
    rw [toMatrix_mulVec_eq_equivFun] at hf
    exact (levelSiteBasis b (K - k)).equivFun.map_eq_zero_iff.1 hf
  have hff : f ⬝ᵥ f = ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
    rw [← dotProduct_levelSiteBasis_equivFun, hω, LinearEquiv.apply_symm_apply]
  rw [of_repr_gaugeDirection_mulVec, dotProduct_levelBasis_equivFun, hff, ← hω]
  have hK : K - (K - k) = k := by omega
  set g : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ := fun l ↦
    b.equivFun (gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
      b.equivFun (gaugeDirection (Pi.single · 1) U ω l) with hg
  have hg0 (l) : 0 ≤ g l := dotProduct_self_nonneg _
  have hcell (μ : ι) (x : ι → ZMod (towerSize L N K)) :
      ∑ ct : ι → ZMod (towerSize L N (K - k)), (if towerIndex L N K (K - k) x = ct ∧
        towerIndex L N K (K - k) (x + Pi.single μ 1) = ct then g ⟨x, μ⟩ else 0) ≤ g ⟨x, μ⟩ := by
    calc _ ≤ ∑ ct : ι → ZMod (towerSize L N (K - k)),
          (if towerIndex L N K (K - k) x = ct then g ⟨x, μ⟩ else 0) :=
          Finset.sum_le_sum fun ct _ ↦ by
            by_cases h1 : towerIndex L N K (K - k) x = ct
            · simp only [h1, true_and]
              split_ifs
              · exact le_rfl
              · exact hg0 _
            · simp only [h1, false_and, ↓reduceIte, le_refl]
      _ = g ⟨x, μ⟩ := by rw [Finset.sum_ite_eq]; simp
  calc ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x)
      = ∑ ct : ι → ZMod (towerSize L N (K - k)), ∑ x ∈ Finset.univ.filter
          (fun x ↦ towerIndex L N K (K - k) x = ct), b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ ct : ι → ZMod (towerSize L N (K - k)), 4 * Fintype.card ι *
          ((L : ℝ) ^ (K - (K - k))) ^ 2 * ∑ μ, ∑ x, (if towerIndex L N K (K - k) x = ct ∧
            towerIndex L N K (K - k) (x + Pi.single μ 1) = ct then g ⟨x, μ⟩ else 0) :=
        Finset.sum_le_sum fun ct _ ↦ H N K hN U B hB0 hpl hκ (K - k) (Nat.sub_le K k) ct ω
          (by rw [hQ]; rfl)
    _ = 4 * Fintype.card ι * ((L : ℝ) ^ k) ^ 2 * ∑ μ, ∑ x,
          ∑ ct : ι → ZMod (towerSize L N (K - k)), (if towerIndex L N K (K - k) x = ct ∧
            towerIndex L N K (K - k) (x + Pi.single μ 1) = ct then g ⟨x, μ⟩ else 0) := by
        rw [hK, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm)
    _ ≤ 4 * Fintype.card ι * ((L : ℝ) ^ k) ^ 2 * ∑ μ, ∑ x, g ⟨x, μ⟩ := by
        gcongr with μ _ x _
        exact hcell μ x
    _ = 4 * Fintype.card ι * ((L : ℝ) ^ k) ^ 2 * ∑ l, g l := by
        congr 1
        rw [← (LatticeLink.equivProd (X := ι → ZMod (towerSize L N K)) (ι := ι)).symm.sum_comp,
          Fintype.sum_prod_type]
        exact Finset.sum_comm

/-- **(c) `hP` at `U_s`**, the Poincaré inequality on the kernel of the average of gauge
functions (rs21 (4.2) summed over the cells, `P = 2 √d`): there is `κ₀ > 0` such that for
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀` (and the volume and flux hypotheses), for every `k ≤ K` and every `f`
with `P' f = 0`, `P'` the matrix of `Q'_{K-k}(U_s)` in `levelSiteBasis b`,
`|f|² ≤ 4 d (L^k)² |X f|²`, `X` the matrix of the gauge directions at `U_s`: the instance
`B = |s| Θ ‖t₀‖` of
`exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette`. -/
theorem exists_dotProduct_le_of_toMatrix_towerGaugeAverage_curvatureBackground_mulVec_eq_zero
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ f : (ι → ZMod (towerSize L N K)) × κ → ℝ,
      LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
          (towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k)) *ᵥ f = 0 →
      f ⬝ᵥ f ≤ 4 * Fintype.card ι * ((L : ℝ) ^ k) ^ 2 *
        ((Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ f) ⬝ᵥ
          (Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single g.1 (b g.2))) r) *ᵥ f)) := by
  obtain ⟨κ₀, hκ₀, H⟩ :=
    exists_dotProduct_le_of_toMatrix_towerGaugeAverage_mulVec_eq_zero_of_levelPlaquette (A := A) hL
      hτ hb hF
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) κ₀,
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L])) hκ₀,
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ k hk f hf ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  exact H N K hN _ (|s| * Θ * ‖t₀‖) (by positivity)
    (fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ
      (hκ.trans (min_le_left _ _)) hj p).trans_eq (by ring)) (hκ.trans (min_le_right _ _)) k hk
    f hf

end CellPoincareCurvature

end LatticeGauge
