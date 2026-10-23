/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauPropagator

/-!
# The block-mean propagator `Q′ G′² Q′*` is uniformly bounded below

T. Bałaban, CMP 95 (1984), 17, (1.42)–(1.45), at `U = 1`: on the torus `(ℤ/ℓN)^ι` (`d = #ι`)
blocked to `(ℤ/N)^ι` with the block mean `Q′` (`torusSiteAverage`) of side `ℓ`, the scalar
operator `G′ = (Δ + a Q′*Q′)⁻¹` on the lattice of spacing `η = ℓ⁻¹` has

  `γ₄ ‖ψ‖² ≤ ⟨ψ, Q′ G′² Q′* ψ⟩`, `γ₄ = blockMeanPropagatorConst ι a`,

uniformly in `ℓ` and `N` (`blockMeanPropagatorConst_mul_le`); for odd `L` the same holds for
the `k`-step block mean on `(ℤ/L^k N)^ι`, uniformly in `k`
(`blockMeanPropagatorConst_mul_le_iter`).

**Units.** In the fine lattice, `Δ^η = ℓ² Δ`, the adjoint of `Q′` for `⟨·,·⟩_η = η^d ∑` is the
lift `Q′* ψ = ψ ∘ ⌊·/ℓ⌋ = ℓ^d Q′ᵀ ψ` (`transpose_toMatrix'_torusSiteAverage_mulVec`), so
`G′ = B⁻¹` with `B = (ℓ ∂)ᵀ (ℓ ∂) + a ℓ^d Q′ᵀ Q′` and `Q′ G′² Q′* = ℓ^d Q′ B⁻² Q′ᵀ`.

**Proof.** The quadratic form of `B` is `ℓ² ‖∇χ‖² + a ℓ^d ‖Q′χ‖²`
(`re_star_dotProduct_blockMeanForm`), at most `ℓ² ‖∇χ‖² + a ‖χ‖²` by Cauchy–Schwarz on the blocks
(`pow_mul_sum_norm_sq_complexSiteAverage_le`), which is the hypothesis of the plane-wave bound
`LatticeGauge.mul_sq_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift`
(`GibbsMeasure.Model.LatticeGauge.Abelian.Fourier`).
-/

@[expose] public section

open Finset Matrix Complex ZMod Function

namespace LatticeGauge.Abelian

/-- **The lower bound of `Q′ G′² Q′*`** in dimension `d = #ι` with coupling `a`:
`((2/π)^{2d} / (d π² + a))²`. -/
noncomputable def blockMeanPropagatorConst (ι : Type*) [Fintype ι] (a : ℝ) : ℝ :=
  ((2 / Real.pi) ^ (2 * Fintype.card ι) / (Fintype.card ι * Real.pi ^ 2 + a)) ^ 2

theorem blockMeanPropagatorConst_pos (ι : Type*) [Fintype ι] {a : ℝ} (ha : 0 < a) :
    0 < blockMeanPropagatorConst ι a := by
  unfold blockMeanPropagatorConst
  have := Real.pi_pos
  have : 0 < (Fintype.card ι : ℝ) * Real.pi ^ 2 + a := by positivity
  positivity

section OneStep

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ℓ N ι) in
/-- **The block-mean form** `B = (ℓ ∂)ᵀ (ℓ ∂) + a ℓ^d Q′ᵀ Q′`: `Δ^η + a Q′* Q′` in the units of
the fine lattice. -/
noncomputable def blockMeanForm (a : ℝ) : Matrix (ι → ZMod (ℓ * N)) (ι → ZMod (ℓ * N)) ℝ :=
  ((ℓ : ℝ) • LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))ᵀ *
      ((ℓ : ℝ) • LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))) +
    (a * (ℓ : ℝ) ^ Fintype.card ι) • ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *
      LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))

theorem posDef_blockMeanForm {a : ℝ} (ha : 0 < a) : (blockMeanForm ℓ N ι a).PosDef := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  refine posDef_transpose_mul_add_smul_transpose_mul (fun χ hG hQ ↦ ?_)
    (mul_pos ha (pow_pos (Nat.cast_pos.2 (NeZero.pos ℓ)) _))
  rw [smul_mulVec, smul_eq_zero] at hG
  exact isAveragedComplex_torusLineAverage.eq_zero χ (hG.resolve_left hℓ) hQ

/-- **The pairing of the block mean with a lift**:
`∑_z (Q′ χ)(z) ψ(z) = ℓ^{-d} ∑_x χ(x) ψ(⌊x / ℓ⌋)`. -/
theorem sum_torusSiteAverage_mul (χ : (ι → ZMod (ℓ * N)) → ℝ) (ψ : (ι → ZMod N) → ℝ) :
    ∑ z, torusSiteAverage ℓ N χ z * ψ z =
      ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x, χ x * ψ (torusBlockIndex ℓ N x) := by
  rw [← sum_sum_blockOffsets_torusBlockCenter_add (L := ℓ) (N := N)
    (fun x ↦ χ x * ψ (torusBlockIndex ℓ N x)), mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [torusSiteAverage_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have h := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := ℓ) z
    (mem_blockOffsets.1 hn)).1
  rw [sum_zsmul_single_one, h]
  ring

/-- **The transpose of the block mean is the normalized lift**: `Q′ᵀ ψ = ℓ^{-d} ψ ∘ ⌊·/ℓ⌋`. -/
theorem transpose_toMatrix'_torusSiteAverage_mulVec (ψ : (ι → ZMod N) → ℝ) :
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *ᵥ ψ =
      fun x ↦ ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ψ (torusBlockIndex ℓ N x) := by
  funext x
  have h := sum_torusSiteAverage_mul (Pi.single x 1) ψ
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte] at h
  rw [← h]
  simp only [mulVec, dotProduct, transpose_apply, LinearMap.toMatrix'_apply]

/-- **The complexified block-mean form**:
`B̃ = (ℓ ∂̃)* (ℓ ∂̃) + a ℓ^d Q̃′* Q̃′`, `∂̃`, `Q̃′` the complexified gradient and block mean. -/
theorem map_ofRealHom_blockMeanForm (a : ℝ) :
    (blockMeanForm ℓ N ι a).map Complex.ofRealHom =
      (((ℓ : ℝ) : ℂ) • chartMatrix (Equiv.refl _) (Equiv.refl _)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1))))ᴴ *
        (((ℓ : ℝ) : ℂ) • chartMatrix (Equiv.refl _) (Equiv.refl _)
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N)) (ι := ι) (Pi.single · 1)))) +
      ((a * (ℓ : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
        ((chartMatrix (Equiv.refl _) (Equiv.refl _)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)))ᴴ *
          chartMatrix (Equiv.refl _) (Equiv.refl _)
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))) := by
  change chartMatrix (Equiv.refl _) (Equiv.refl _) (blockMeanForm ℓ N ι a) = _
  rw [blockMeanForm, chartMatrix_add, chartMatrix_mul _ (Equiv.refl _), chartMatrix_transpose,
    chartMatrix_smul, chartMatrix_smul, chartMatrix_mul _ (Equiv.refl _), chartMatrix_transpose]

theorem isHermitian_map_ofRealHom_blockMeanForm (a : ℝ) :
    ((blockMeanForm ℓ N ι a).map Complex.ofRealHom).IsHermitian := by
  rw [map_ofRealHom_blockMeanForm]
  refine (isHermitian_conjTranspose_mul_self _).add ?_
  rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_self _).eq,
    Complex.star_def, Complex.conj_ofReal]

/-- **The quadratic form of the complexified block-mean form**:
`Re ⟨χ, B̃ χ⟩ = ℓ² ‖∇χ‖² + a ℓ^d ‖Q̃′ χ‖²`. -/
theorem re_star_dotProduct_blockMeanForm (a : ℝ) (χ : (ι → ZMod (ℓ * N)) → ℂ) :
    RCLike.re (star χ ⬝ᵥ ((blockMeanForm ℓ N ι a).map Complex.ofRealHom *ᵥ χ)) =
      (ℓ : ℝ) ^ 2 * ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 +
        a * (ℓ : ℝ) ^ Fintype.card ι * ∑ z, ‖complexSiteAverage ℓ N χ z‖ ^ 2 := by
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hre : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z) = r * RCLike.re z := fun r z ↦ by
    rw [RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [map_ofRealHom_blockMeanForm, add_mulVec, dotProduct_add, map_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, hre, re_star_dotProduct_conjTranspose_mul_mulVec,
    re_star_dotProduct_conjTranspose_mul_mulVec]
  congr 1
  · rw [smul_mulVec]
    change ∑ l, ‖((((ℓ : ℝ) : ℂ)) • ((LinearMap.toMatrix' (gradient (X := ι → ZMod (ℓ * N))
      (ι := ι) (Pi.single · 1))).map Complex.ofRealHom *ᵥ χ)) l‖ ^ 2 = _
    rw [gradient_map_ofRealHom_mulVec, sum_latticeLink_eq, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hℓ, mul_pow, complexGradient, LinearMap.coe_mk, AddHom.coe_mk]
  · change _ * ∑ z, ‖((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N)).map
      Complex.ofRealHom *ᵥ χ) z‖ ^ 2 = _
    rw [siteAverage_map_ofRealHom_mulVec]

/-- **The block mean is a contraction in the fine norm**: `ℓ^d ‖Q̃′ χ‖² ≤ ‖χ‖²`. -/
theorem pow_mul_sum_norm_sq_complexSiteAverage_le (χ : (ι → ZMod (ℓ * N)) → ℂ) :
    (ℓ : ℝ) ^ Fintype.card ι * ∑ z, ‖complexSiteAverage ℓ N χ z‖ ^ 2 ≤ ∑ x, ‖χ x‖ ^ 2 := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  rw [← sum_sum_blockOffsets_torusBlockCenter_add (L := ℓ) (N := N) (fun x ↦ ‖χ x‖ ^ 2),
    mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  simp only [complexSiteAverage, LinearMap.coe_mk, AddHom.coe_mk, ← mul_sum]
  rw [norm_mul, mul_pow]
  have hcs := norm_sum_mul_sq_le (blockOffsets ℓ) (fun _ ↦ (1 : ℂ))
    (fun n ↦ χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1))
  simp only [one_mul, norm_one, one_pow, sum_const, card_blockOffsets, nsmul_eq_mul,
    mul_one] at hcs
  push_cast at hcs
  have hk : (ℓ : ℝ) ^ Fintype.card ι * ‖((ℓ : ℂ) ^ Fintype.card ι)⁻¹‖ ^ 2 *
      (ℓ : ℝ) ^ Fintype.card ι = 1 := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
    field_simp
  have hpos : 0 ≤ (ℓ : ℝ) ^ Fintype.card ι * ‖((ℓ : ℂ) ^ Fintype.card ι)⁻¹‖ ^ 2 := by
    positivity
  calc (ℓ : ℝ) ^ Fintype.card ι * (‖((ℓ : ℂ) ^ Fintype.card ι)⁻¹‖ ^ 2 *
        ‖∑ n ∈ blockOffsets ℓ, χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)‖ ^ 2)
      = (ℓ : ℝ) ^ Fintype.card ι * ‖((ℓ : ℂ) ^ Fintype.card ι)⁻¹‖ ^ 2 *
        ‖∑ n ∈ blockOffsets ℓ, χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)‖ ^ 2 := by
        ring
    _ ≤ (ℓ : ℝ) ^ Fintype.card ι * ‖((ℓ : ℂ) ^ Fintype.card ι)⁻¹‖ ^ 2 *
        ((ℓ : ℝ) ^ Fintype.card ι *
          ∑ n ∈ blockOffsets ℓ, ‖χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hpos
    _ = ∑ n ∈ blockOffsets ℓ, ‖χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)‖ ^ 2 := by
        linear_combination (∑ n ∈ blockOffsets ℓ,
          ‖χ (torusBlockCenter ℓ N z + ∑ ν, n ν • Pi.single ν 1)‖ ^ 2) * hk

/-- **The block-mean propagator is uniformly bounded below** (T. Bałaban, CMP 95 (1984), 17,
(1.42)–(1.45), at `U = 1`, in the units of the fine lattice): on `(ℤ/ℓN)^ι` with the block mean
`Q′` of side `ℓ`, for every coarse field `ψ`,
`γ₄ ‖ψ‖² ≤ ℓ^d ⟨ψ, Q′ B⁻¹ B⁻¹ Q′ᵀ ψ⟩ = ⟨ψ, Q′ G′² Q′* ψ⟩`, `B = blockMeanForm ℓ N ι a`,
`γ₄ = blockMeanPropagatorConst ι a` independent of `ℓ` and `N`. -/
theorem blockMeanPropagatorConst_mul_le {a : ℝ} (ha : 0 < a) (ψ : (ι → ZMod N) → ℝ) :
    blockMeanPropagatorConst ι a * (ψ ⬝ᵥ ψ) ≤
      (ℓ : ℝ) ^ Fintype.card ι * (ψ ⬝ᵥ ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N) *
        (blockMeanForm ℓ N ι a)⁻¹ * (blockMeanForm ℓ N ι a)⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ) *ᵥ ψ)) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hB := posDef_blockMeanForm (ℓ := ℓ) (N := N) (ι := ι) ha
  have hBdet : IsUnit (blockMeanForm ℓ N ι a).det := hB.det_pos.ne'.isUnit
  have hBs : (blockMeanForm ℓ N ι a)⁻¹ᵀ = (blockMeanForm ℓ N ι a)⁻¹ := by
    have h := hB.isHermitian.inv
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hinv : ((blockMeanForm ℓ N ι a).map Complex.ofRealHom)⁻¹ =
      (blockMeanForm ℓ N ι a)⁻¹.map Complex.ofRealHom := by
    refine inv_eq_left_inv ?_
    rw [← Matrix.map_mul, nonsing_inv_mul _ hBdet, Matrix.map_one _ (map_zero _) (map_one _)]
  have hH := isHermitian_map_ofRealHom_blockMeanForm (ℓ := ℓ) (N := N) (ι := ι) a
  have hpos : ∀ v, 0 ≤ RCLike.re (star v ⬝ᵥ ((blockMeanForm ℓ N ι a).map Complex.ofRealHom *ᵥ v)) :=
    fun v ↦ by
      rw [re_star_dotProduct_blockMeanForm]
      have h1 : 0 ≤ a * (ℓ : ℝ) ^ Fintype.card ι := (mul_pos ha (pow_pos hℓ _)).le
      exact add_nonneg (by positivity) (mul_nonneg h1 (sum_nonneg fun _ _ ↦ by positivity))
  have hup (χ : (ι → ZMod (ℓ * N)) → ℂ) :
      RCLike.re (star χ ⬝ᵥ ((blockMeanForm ℓ N ι a).map Complex.ofRealHom *ᵥ χ)) ≤
        (ℓ : ℝ) ^ 2 * ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 + a * ∑ x, ‖χ x‖ ^ 2 := by
    rw [re_star_dotProduct_blockMeanForm, mul_assoc]
    have := mul_le_mul_of_nonneg_left
      (pow_mul_sum_norm_sq_complexSiteAverage_le (ℓ := ℓ) (N := N) χ) ha.le
    linarith
  have hBu : IsUnit ((blockMeanForm ℓ N ι a).map Complex.ofRealHom) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hBdet.map _
  have h := mul_sq_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift hH hpos hBu ha hup
    (fun z ↦ (ψ z : ℂ))
  -- the real form
  set w := (blockMeanForm ℓ N ι a)⁻¹ *ᵥ
    ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *ᵥ ψ) with hw
  have hlift : blockLift ℓ N (fun z ↦ (ψ z : ℂ)) =
      fun x ↦ (((ℓ : ℝ) ^ Fintype.card ι *
        ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *ᵥ ψ) x : ℝ) : ℂ) := by
    funext x
    simp only [transpose_toMatrix'_torusSiteAverage_mulVec]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hℓ.ne'), one_mul]
    rfl
  have hv : ((blockMeanForm ℓ N ι a).map Complex.ofRealHom)⁻¹ *ᵥ
      blockLift ℓ N (fun z ↦ (ψ z : ℂ)) =
      fun x ↦ (((ℓ : ℝ) ^ Fintype.card ι * w x : ℝ) : ℂ) := by
    rw [hinv, hlift]
    funext x
    have := (RingHom.map_mulVec Complex.ofRealHom ((blockMeanForm ℓ N ι a)⁻¹)
      ((ℓ : ℝ) ^ Fintype.card ι • ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ *ᵥ ψ))
      x).symm
    rw [mulVec_smul] at this
    simpa [hw, Function.comp_def] using this
  rw [hv, re_star_dotProduct_self] at h
  have hww : (w ⬝ᵥ w) = ψ ⬝ᵥ ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N) *
      (blockMeanForm ℓ N ι a)⁻¹ * (blockMeanForm ℓ N ι a)⁻¹ *
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) ℓ N))ᵀ) *ᵥ ψ) := by
    rw [hw, mulVec_mulVec, ← dotProduct_transpose_mul_mulVec, transpose_mul,
      transpose_transpose, hBs]
    simp only [Matrix.mul_assoc]
  have hnorm : ∑ x, ‖(((ℓ : ℝ) ^ Fintype.card ι * w x : ℝ) : ℂ)‖ ^ 2 =
      ((ℓ : ℝ) ^ Fintype.card ι) ^ 2 * (w ⬝ᵥ w) := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hψ : ∑ y, ‖(ψ y : ℂ)‖ ^ 2 = ψ ⬝ᵥ ψ := by
    rw [dotProduct]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm, hψ, hww] at h
  have hLd : 0 < (ℓ : ℝ) ^ Fintype.card ι := pow_pos hℓ _
  refine le_of_mul_le_mul_left ?_ hLd
  unfold blockMeanPropagatorConst
  linarith [h]

end OneStep

section Iterate

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The `k`-step block-mean propagator is uniformly bounded below** (T. Bałaban, CMP 95 (1984),
17, (1.42)–(1.45), at `U = 1`, `k` steps of odd side `L`): on `(ℤ/L^k N)^ι` with the `k`-step
block mean `Q′_k`, `ℓ = L^k`, `γ₄ ‖ψ‖² ≤ ℓ^d ⟨ψ, Q′_k B⁻¹ B⁻¹ Q′_kᵀ ψ⟩`,
`B = (ℓ ∂)ᵀ (ℓ ∂) + a ℓ^d Q′_kᵀ Q′_k`, `γ₄ = blockMeanPropagatorConst ι a` independent of `k` and
`N`. -/
theorem blockMeanPropagatorConst_mul_le_iter {L : ℕ} [NeZero L] (hL : Odd L) (k : ℕ) {a : ℝ}
    (ha : 0 < a) (ψ : (ι → ZMod N) → ℝ) :
    blockMeanPropagatorConst ι a * (ψ ⬝ᵥ ψ) ≤
      ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι *
        (ψ ⬝ᵥ ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) *
          (((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
              (X := ι → ZMod (torusSize L N k)) (ι := ι) (Pi.single · 1)))ᵀ *
            ((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
              (X := ι → ZMod (torusSize L N k)) (ι := ι) (Pi.single · 1))) +
            (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
              ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
                LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹ *
          (((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
              (X := ι → ZMod (torusSize L N k)) (ι := ι) (Pi.single · 1)))ᵀ *
            ((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
              (X := ι → ZMod (torusSize L N k)) (ι := ι) (Pi.single · 1))) +
            (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
              ((LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ *
                LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)))⁻¹ *
          (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))ᵀ) *ᵥ ψ)) := by
  have hQ' : LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k) =
      LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
        (siteTransport (ι := ι) (torusSize_eq (L := L) (N := N) k)).toLinearMap) :=
    congrArg _ (LinearMap.ext fun χ ↦ iterSiteAverage_eq_torusSiteAverage hL k χ)
  rw [hQ']
  have key : ∀ (M : ℕ) [NeZero M] (h : M = L ^ k * N),
      blockMeanPropagatorConst ι a * (ψ ⬝ᵥ ψ) ≤
        ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι *
          (ψ ⬝ᵥ ((LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
              (siteTransport (ι := ι) h).toLinearMap) *
            (((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
                (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))ᵀ *
              ((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
                (X := ι → ZMod M) (ι := ι) (Pi.single · 1))) +
              (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
                ((LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
                  (siteTransport (ι := ι) h).toLinearMap))ᵀ *
                  LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
                    (siteTransport (ι := ι) h).toLinearMap)))⁻¹ *
            (((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
                (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))ᵀ *
              ((((L ^ k : ℕ) : ℝ)) • LinearMap.toMatrix' (gradient
                (X := ι → ZMod M) (ι := ι) (Pi.single · 1))) +
              (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
                ((LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
                  (siteTransport (ι := ι) h).toLinearMap))ᵀ *
                  LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
                    (siteTransport (ι := ι) h).toLinearMap)))⁻¹ *
            (LinearMap.toMatrix' ((torusSiteAverage (ι := ι) (L ^ k) N).comp
              (siteTransport (ι := ι) h).toLinearMap))ᵀ) *ᵥ ψ)) := by
    intro M _ h
    subst h
    have e2 : ((torusSiteAverage (ι := ι) (L ^ k) N).comp
        (siteTransport (ι := ι) (rfl : L ^ k * N = L ^ k * N)).toLinearMap) =
        torusSiteAverage (ι := ι) (L ^ k) N :=
      LinearMap.ext fun χ ↦ by simp [siteTransport_self]
    rw [e2]
    exact blockMeanPropagatorConst_mul_le ha ψ
  exact key _ (torusSize_eq k)

end Iterate

end LatticeGauge.Abelian
