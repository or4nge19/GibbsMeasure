/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockDiagonalPart
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifferenceEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOnEntry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormRowLocality

/-!
# The second covariant differences of the `1`-form Green operator compressed to a domain

For a set `S` of sites and `T = Δ₁(U) + M` on the bonds of the torus (`Δ₁ = ½ Cᴴ C + D Dᴴ`), the
zero extension `û` of `u = (T↾S)⁻¹ f` solves `T_S' û = f̂` for the block-diagonal part `T_S'` of
`T` along `BondOn S` (`Matrix.of_iff_mulVec_extend`). `T_S'` is `Δ₁(U) + M'` with
`M' = M_S' + cross(-Δ₁)`, `cross(K)` the entries of `K` between `BondOn S` and its complement; it
keeps the lower bound of `T`, and when `Sᶜ` is more than `2` from `Ω 1` the cross part lives at
layer `0`, so the second-difference bound of the torus applies to `T_S'`.

* `norm_half_smul_curl_add_diff_apply_le`,
  `torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero`: the entries and the range of `Δ₁`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The entries of the Hodge Laplacian of the `1`-forms**: every entry of `½ Cᴴ C + D Dᴴ` has
norm at most `8 d + 2 (#κ + 1)` (`Matrix.norm_conjTranspose_mul_self_apply_le` with
`∑ ‖C A‖² ≤ 16 d ∑ ‖A‖²`; the rows of `D` have `ℓ¹` norm at most `#κ + 1`, entries at most `2`). -/
theorem norm_half_smul_curl_add_diff_apply_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (r r' : ((ι → ZMod n) × ι) × κ) :
    ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
          Matrix _ _ ℂ)) r r'‖ ≤ 8 * Fintype.card ι + 2 * (Fintype.card κ + 1) := by
  rw [Matrix.add_apply, Matrix.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    have h := Matrix.norm_conjTranspose_mul_self_apply_le _
      (sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul U) r r'
    have h2 : ‖(((1 / 2 : ℝ) : ℂ))‖ = 1 / 2 := by
      rw [Complex.norm_real]
      norm_num
    rw [h2]
    linarith
  · rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ y, ‖torusDiffMatrix U r' y‖ ≤ 2 := fun y ↦
      (norm_covariantDiffMatrix_apply_le _ _ U r' y).trans (by split_ifs <;> norm_num)
    calc ∑ y, ‖torusDiffMatrix U r y * (torusDiffMatrix U)ᴴ y r'‖
        ≤ ∑ y, ‖torusDiffMatrix U r y‖ * 2 := Finset.sum_le_sum fun y _ ↦ by
          rw [norm_mul, conjTranspose_apply, norm_star]
          exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
      _ = 2 * ∑ y, ‖torusDiffMatrix U r y‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (Fintype.card κ + 1) :=
          mul_le_mul_of_nonneg_left (sum_norm_covariantDiffMatrix_apply_le _ _ U r) zero_le_two

/-- **The Hodge Laplacian of the `1`-forms has range `2`**: a nonzero entry of `½ Cᴴ C + D Dᴴ`
joins bonds whose base sites are at torus distance at most `2`
(`eq_or_of_covariantCurlMatrix_apply_ne_zero`, `covariantDiffMatrix_apply_ne_zero`). -/
theorem torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {r r' : ((ι → ZMod n) × ι) × κ}
    (h : ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
          Matrix _ _ ℂ)) r r' ≠ 0) :
    torusDist r.1.1 r'.1.1 ≤ 2 := by
  by_contra hfar
  apply h
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ q, (covariantCurlMatrix (Pi.single · 1) U)ᴴ r q *
      covariantCurlMatrix (Pi.single · 1) U q r' = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [conjTranspose_apply]
    by_cases hq : covariantCurlMatrix (Pi.single · 1) U q r = 0
    · rw [hq, star_zero, zero_mul]
    by_cases hq' : covariantCurlMatrix (Pi.single · 1) U q r' = 0
    · rw [hq', mul_zero]
    exfalso
    have d1 := torusDist_le_one_of_eq_or (eq_or_of_covariantCurlMatrix_apply_ne_zero _ U hq)
    have d2 := torusDist_le_one_of_eq_or (eq_or_of_covariantCurlMatrix_apply_ne_zero _ U hq')
    rw [torusDist_comm] at d1
    exact hfar (by linarith [torusDist_triangle r.1.1 q.1.1 r'.1.1])
  have h2 : ∑ y, torusDiffMatrix U r y * (torusDiffMatrix U)ᴴ y r' = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [conjTranspose_apply]
    by_cases hy : torusDiffMatrix U r y = 0
    · rw [hy, zero_mul]
    by_cases hy' : torusDiffMatrix U r' y = 0
    · rw [hy', star_zero, mul_zero]
    exfalso
    have d1 := torusDist_le_one_of_eq_or (μ := r.1.2) (ν := r.1.2)
      ((covariantDiffMatrix_apply_ne_zero hy).elim (fun h ↦ Or.inr (Or.inl h)) Or.inl)
    have d2 := torusDist_le_one_of_eq_or (μ := r'.1.2) (ν := r'.1.2)
      ((covariantDiffMatrix_apply_ne_zero hy').elim (fun h ↦ Or.inr (Or.inl h)) Or.inl)
    rw [torusDist_comm] at d2
    exact hfar (by linarith [torusDist_triangle r.1.1 y.1 r'.1.1])
  rw [h1, h2, smul_zero, zero_add]

omit [DecidableEq κ] in
/-- **The cross part of a local matrix at a domain is in the sup form at layer `0`**: if `K` has
range `2` and entries at most `c`, and `Sᶜ` is more than `2` from `Ω 1`, the entries `cross(K)` of
`K` between `BondOn S` and its complement satisfy
`‖(cross(K) v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ 2 ℓ(x)} ‖v(y)‖`, `e = #κ d e 4^d 2^d c`: a nonzero
row sits at layer `0` (`norm_euclideanField_mulVec_le_iSup_of_local` at `ρ = 2`). -/
theorem norm_euclideanField_of_iff_mulVec_le_iSup_of_local (L : ℕ) (hL : 1 ≤ L) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hloc : ∀ r r', K r r' ≠ 0 → torusDist r.1.1 r'.1.1 ≤ 2) (hent : ∀ r r', ‖K r r'‖ ≤ c)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦
        if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
          (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else K b b') *ᵥ v) x‖ ≤
      Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          2 ^ Fintype.card ι)) * c / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))).dist y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖ := by
  have hS0 : 0 ≤ ⨆ y : {y : (ι → ZMod n) × ι // ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1},
      ‖euclideanField v y.1‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hK0 : (0 : ℝ) ≤ Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by positivity
  have hP : ∀ y : (ι → ZMod n) × ι, torusDist x.1 y.1 ≤ 2 →
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
        y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1 := fun y hy ↦ by
    have h1 := dist_le_torusDist y.1 x.1
    have h2 := one_le_layerScale (k := k) (Ω := Ω) hL x.1
    rw [torusDist_comm] at h1
    linarith
  have hloc' : ∀ y : (ι → ZMod n) × ι, (2 : ℝ) < torusDist x.1 y.1 → ∀ i j : κ,
      (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
        if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
          (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else K b b')
        (x, i) (y, j) = 0 := by
    intro y hy i j
    rw [of_apply]
    split_ifs
    · rfl
    · by_contra h
      exact absurd (hloc (x, i) (y, j) h) (not_le.2 hy)
  by_cases hx : layer k Ω x.1 = 0
  · have hl : Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι)) * c / layerScale L k Ω x.1 ^ 2 = Fintype.card κ *
          (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) * c := by
      rw [layerScale, hx, pow_zero, one_pow, div_one]
    rw [hl]
    exact norm_euclideanField_mulVec_le_iSup_of_local _ v x (ρ := 2) (c := c) one_le_two hc
      hloc' (fun y i j ↦ by
        rw [of_apply]
        split_ifs
        · rw [norm_zero]
          exact hc
        · exact hent _ _) _ hP
  · have hx1 : x.1 ∈ Ω 1 := mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 hx)
    have hxS : x.1 ∈ S := by
      by_contra h
      have h2 := hS x.1 h x.1 hx1
      rw [torusDist_self] at h2
      linarith
    have h := norm_euclideanField_mulVec_le_iSup_of_local _ v x (ρ := 2) (c := 0) one_le_two
      le_rfl hloc' (fun y i j ↦ by
        rw [of_apply]
        split_ifs with hiff
        · exact norm_zero.le
        · have hyS : y.1 ∉ S := fun hy ↦ hiff (iff_of_true (Or.inl hxS) (Or.inl hy))
          have h3 := hS y.1 hyS x.1 hx1
          rw [torusDist_comm] at h3
          have h0 : K (x, i) (y, j) = 0 := by
            by_contra hne
            exact absurd (hloc (x, i) (y, j) hne) (not_le.2 h3)
          rw [h0, norm_zero]) _ hP
    rw [mul_zero, zero_mul] at h
    exact h.trans (mul_nonneg (div_nonneg (mul_nonneg hK0 hc) (sq_nonneg _)) hS0)

open scoped Matrix.Norms.L2Operator in
/-- **The block Schur norm of the scaled cross part at a domain**: for a Hermitian `K` of range `2`
with entries at most `c`, `Sᶜ` more than `2` from `Ω 1`, a geometry separated by `ϱ ≥ 4 L` and
the counting condition `2 d log L ≤ (σ / 2) (ϱ - 1)`,
`𝒩_σ(ℓ cross(K) ℓ) ≤ L √#κ e e^{2 σ (2 L + 2 d)} κ_σ`, `e = #κ d e 4^d 2^d c`
(`blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup` at `R = 2`). -/
theorem blockSchurNorm_scale_mul_of_iff_mul_scale_le_of_local {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ σ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hH : K.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hloc : ∀ r r', K r r' ≠ 0 → torusDist r.1.1 r'.1.1 ≤ 2)
    (hent : ∀ r r', ‖K r r'‖ ≤ c) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
            (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else K b b') *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      L * √(Fintype.card κ) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
          4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) * c) *
        Real.exp (2 * σ * (2 * L + 2 * Fintype.card ι)) *
          layerSumConst (Fintype.card ι) L σ := by
  have hHE : (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
      if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
        (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else K b b').IsHermitian := by
    refine Matrix.IsHermitian.ext fun b b' ↦ ?_
    simp only [of_apply]
    by_cases h : ((b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S) ↔
        (b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S))
    · rw [ite_eq_left h, ite_eq_left h.symm, star_zero]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
      exact hH.apply b b'
  exact blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1 hsep
    (R := 2) zero_le_two (by linarith) (mul_nonneg (by positivity) hc) hσ hcond _ hHE
    fun v x ↦ norm_euclideanField_of_iff_mulVec_le_iSup_of_local L hgeom.one_le hgeom.nested hS
      K hc hloc hent v x

open scoped Matrix.Norms.L2Operator in
/-- **The mass part of the block-diagonal completion along a domain**: for `Sᶜ` more than `2` from
`Ω 1`, the matrix `M' = M_S' + cross(-Δ₁)` (`M_S'` the block-diagonal part of `M` along
`BondOn S`, `cross(-Δ₁)` the entries of `-Δ₁` between `BondOn S` and its complement) has
`𝒩_σ(ℓ M' ℓ) ≤ 2 m₀ + L √#κ e e^{2 σ (2 L + 2 d)} κ_σ` whenever `𝒩_σ(ℓ M ℓ) ≤ m₀`,
`e = #κ d e 4^d 2^d (8 d + 2 (#κ + 1))` (`Matrix.blockSchurNorm_of_iff_le`,
`blockSchurNorm_scale_mul_of_iff_mul_scale_le_of_local`). -/
theorem blockSchurNorm_scale_completion_mass_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {ϱ σ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {m₀ : ℝ}
    (hM : (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀) :
    (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦
            if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
              (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then M b b' else 0) +
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦
            if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
              (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else
              -((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
                covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
                  Matrix _ _ ℂ) b b')) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
          4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
            (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
        Real.exp (2 * σ * (2 * L + 2 * Fintype.card ι)) *
          layerSumConst (Fintype.card ι) L σ := by
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have hΔ : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
        Matrix _ _ ℂ).IsHermitian :=
    (IsHermitian.smul (isHermitian_conjTranspose_mul_self _) hc).add
      (isHermitian_mul_conjTranspose_self _)
  have hX := blockSchurNorm_scale_mul_of_iff_mul_scale_le_of_local hgeom hϱ1 hsep hϱ hσ hcond hS
    _ hΔ.neg (c := 8 * Fintype.card ι + 2 * (Fintype.card κ + 1)) (by positivity)
    (fun r r' h ↦ torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero U fun h0 ↦
      h (by rw [Matrix.neg_apply, h0, neg_zero]))
    (fun r r' ↦ by
      rw [Matrix.neg_apply, norm_neg]
      exact norm_half_smul_curl_add_diff_apply_le U r r')
  have hD : (blockSchurNorm (expWeight σ (layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
            if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
              (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then M b b' else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      2 * m₀ := by
    have e := Matrix.diagonal_mul_of_iff_mul_diagonal
      (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) M
    have h2 := Matrix.blockSchurNorm_of_iff_le
      (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)
      (expWeight σ (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)))
    rw [← e] at h2
    refine (NNReal.coe_le_coe.2 h2).trans ?_
    rw [NNReal.coe_mul, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_left hM zero_le_two
  rw [Matrix.mul_add, Matrix.add_mul]
  refine (NNReal.coe_le_coe.2 (blockSchurNorm_add_le (fun _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_add_le _ _) _ _ _ _)).trans ?_
  rw [NNReal.coe_add]
  exact add_le_add hD hX

open scoped Matrix.Norms.L2Operator in
/-- **Entry 4 of (3.46) for the compression of `Δ₁(U) + M` to the bonds of a domain** (REDUCTION of
CMP 99 (3.46), entry 4, `‖h ∇_U ∇_U G(U) λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖`, Theorem 3.3, p. 399;
the premises named first are those of
`norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette` with the mass `m₁` of the
completion): if `Sᶜ` is more than `2` from `Ω 1`, `ϱ ≥ 4 L` and `2 d log L ≤ (ν / 2) (ϱ - 1)`, then
for `f` on `BondOn S` based in `F` and `J` where
`t₀ · dist(·, F) ≥ D₀`, `‖⟨J, N (T_S⁻¹ f)^⟩‖ ≤ √B e^{-D₀} ‖J‖ ‖f‖`, `T_S` the compression, `^` the
extension by zero, `N` the componentwise second differences, `B` the constant of the torus. The
extension solves `(Δ₁ + M') û = f̂` for the block-diagonal completion
(`Matrix.of_iff_mulVec_extend`), which keeps the lower bound
(`Matrix.sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec`) and has mass at most `m₁`
(`blockSchurNorm_scale_completion_mass_le`). -/
theorem norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (hϱL : 4 * (L : ℝ) ≤ ϱ) (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    {m₁ : ℝ} (hm₁ : 2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ * (Fintype.card ι *
          (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
            (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
        Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν ≤
          m₁)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₁ ≤ γ / 4)
    {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₁) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ} {f : BondOn S κ → ℂ}
    {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hA : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := fun w ↦
    le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w)
  have hTS : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
      torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) :=
    isUnit_of_sum_mul_norm_sq_le
      (fun i : BondOn S κ ↦ div_pos hγ (pow_pos (layerScale_pos hL0 _) 2))
      fun v ↦ Matrix.sum_mul_norm_sq_le_re_submatrix Subtype.val_injective hA v
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      M' = (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
            (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then M b b' else 0) +
        of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
            (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else
            -((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
                Matrix _ _ ℂ) b b') := ⟨_, rfl⟩
  have hT' : ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M' =
      of fun b b' : ((ι → ZMod n) × ι) × κ ↦
        if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
          (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then
          (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
            covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
            M) b b' else 0 := by
    rw [hM']
    ext b b'
    simp only [Matrix.add_apply, of_apply]
    split_ifs <;> ring
  have hu : (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M') *ᵥ
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f) 0 =
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) f 0 := by
    have hinv : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f) = f := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hTS),
        one_mulVec]
    rw [hT']
    refine (Matrix.of_iff_mulVec_extend
      (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S)
      (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      _).trans ?_
    exact congrArg (fun v : BondOn S κ → ℂ ↦
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) v
        (0 : ((ι → ZMod n) × ι) × κ → ℂ)) hinv
  have hB' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M') *ᵥ w)) := fun w ↦ by
    rw [hT']
    exact le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring)
      (Matrix.sum_mul_norm_sq_le_re_star_dotProduct_of_iff_mulVec
        (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) hA w)
  have hMb : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M' *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₁ := by
    rw [hM']
    exact (blockSchurNorm_scale_completion_mass_le hgeom hϱ hsep hϱL hν hcond hS U hM).trans hm₁
  have hfe : ∀ b, Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) f 0 b ≠ 0 →
      t₀ * infLayerDist L k Ω F hF b.1.1 = 0 := by
    intro b hb
    by_cases hbS : ∃ i : BondOn S κ, i.1 = b
    · obtain ⟨i, rfl⟩ := hbS
      rw [Subtype.val_injective.extend_apply] at hb
      rw [infLayerDist_eq_zero hF (hf i hb), mul_zero]
    · exact absurd (Function.extend_apply' _ _ _ hbS) hb
  have key := norm_star_dotProduct_covariantStep_mul_mulVec_le_of_plaquette hgeom hadj hϱ hsep hκ₀
    hU hν hMb hγ hB' ht₀ ht1 htν hbud (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht₀ hF) hu hfe
    hA₁ hA₂ hA₃ hJ
  have hsum : ∑ b, ‖Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) f 0 b‖ ^ 2 =
      ∑ i, ‖f i‖ ^ 2 :=
    Matrix.sum_extend_zero Subtype.val_injective f (fun _ w ↦ ‖w‖ ^ 2) fun _ ↦ by simp
  rw [hsum] at key
  rw [Matrix.submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **Entry 6 of (3.46) for the compression of `Δ₁(U) + M` to the bonds of a domain** (REDUCTION
of CMP 99 (3.46), entry 6, `‖h G(U) ∇_U⋆ ∇_U⋆ λ‖ ≤ B₀ |h| e^{-δ₀ d(y, y')} ‖λ‖`, Theorem 3.3,
p. 399; the premises of `norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le`, named
first, and `T_S` Hermitian): for `g` on `BondOn S` based in `F` and `J` where
`t₀ · dist(·, F) ≥ D₀`, `‖⟨g, T_S⁻¹ Nᴴ J⟩‖ ≤ √B e^{-D₀} ‖g‖ ‖J‖` with the constant `B` of that
entry 4 (`Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec`). -/
theorem norm_star_dotProduct_inv_submatrix_bondOn_conjTranspose_covariantStep_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    (hϱL : 4 * (L : ℝ) ≤ ϱ) (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    {m₁ : ℝ} (hm₁ : 2 * m₀ + L * √(Fintype.card κ) * (Fintype.card κ * (Fintype.card ι *
          (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
            (8 * Fintype.card ι + 2 * (Fintype.card κ + 1))) *
        Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν ≤
          m₁)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht1 : t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2)
    (htν : t₀ + Real.log L / (ϱ - 1) ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * (t₀ + Real.log L / (ϱ - 1)) +
        (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₁ ≤ γ / 4)
    {A₁ A₂ A₃ : ℝ} (hA₁ : (4 / 3 * L / γ) ^ 2 ≤ A₁ ^ 2)
    (hA₂ : (1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ)) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / γ))) ≤ A₂ ^ 2)
    (hA₃ : ((1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₁) ^ 2 *
          (4 / 3 * L / γ) ^ 2 ≤ A₃ ^ 2)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ} {g : BondOn S κ → ℂ}
    {J : ι × ((ι × ι) × ((ι → ZMod n) × κ)) → ℂ} (hg : ∀ i, g i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω F hF r.2.2.1)
    (hH : (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).IsHermitian) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × ((ι × ι) × ((ι → ZMod n) × κ))) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) U r.2.1.1 * covariantStep (Pi.single · 1) U r.2.1.2)
            r.2.2 (b.1.1, b.2) else 0 :
          Matrix (ι × ((ι × ι) × ((ι → ZMod n) × κ))) (((ι → ZMod n) × ι) × κ) ℂ).submatrix id
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J))‖ ≤
      √(2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * (κ₀ ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) * A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * κ₀ + κ₀ + κ₀ * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          A₂ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t₀ * κ₀ / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2) *
        Real.exp (-D₀) * (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  rw [Matrix.star_dotProduct_inv_mulVec_conjTranspose_mulVec hH, norm_star,
    mul_comm (√(∑ i, ‖g i‖ ^ 2))]
  exact norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le hgeom hadj hϱ hsep hκ₀ hU
    hν hM hγ hB hS hϱL hcond hm₁ ht₀ ht1 htν hbud hA₁ hA₂ hA₃ hF hg hJ

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_half_smul_curl_add_diff_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_half_smul_curl_add_diff_apply_le

/-- info:
'LatticeGauge.Multiscale.torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_of_iff_mulVec_le_iSup_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_of_iff_mulVec_le_iSup_of_local

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_of_iff_mul_scale_le_of_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_mul_of_iff_mul_scale_le_of_local

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_completion_mass_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_completion_mass_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_covariantStep_mul_inv_submatrix_bondOn_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_submatrix_bondOn_conjTranspose_covariantStep_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_submatrix_bondOn_conjTranspose_covariantStep_le
