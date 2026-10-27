/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauGreenPointwise

/-!
# The block-mean Green function, Landau projection and minimiser in supremum norms

On the fine torus `(ℤ/L^k N)^ι` (`d = #ι`, `L` odd, `L ≥ 3`) with blocks of side `ℓ = L^k`, the
block mean `Q′` (`torusSiteAverage`) and `G′ = (∇ᵀ∇ + a ℓ^{d-2} Q′ᵀ Q′)⁻¹`
(`meanForm (L^k) N ι (meanWeight ι a (L^k))`, lattice units), the operators of T. Bałaban,
CMP 99 (1985), 389, Theorems 3.1–3.2 at `U = 1`, for one layer (all of the torus), satisfy, with
constants depending on `d`, `L` and `a` only (not on `k` or `N`):

* **(G′)** `|G′ f| ≤ B ℓ² |f|` and `ℓ |∇ G′ f| ≤ B ℓ² |f|`
  (`exists_abs_inv_meanForm_mulVec_le_of_abs_le`,
  `exists_abs_inv_meanForm_mulVec_sub_le_of_abs_le`):
  in the physical units of the lattice of spacing `η` (`G′^η = η² G′`), `|G′ f| ≤ B |f|_{(-2)}`
  and `|D G′ f|_{(-1)} ≤ B |f|_{(-2)}`, `|f|_{(-n)} = (L^k η)^n |f|`;
* **(R)** the Landau projection `R = 1 - G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′`
  (`Matrix.landauProjectionOf_eq_one_sub`) is bounded in the supremum norm, `|R f| ≤ B |f|`
  (`exists_abs_landauProjectionOf_mulVec_le`; for one layer this is also
  `|R f|_{(-2)} ≤ B |f|_{(-2)}`), from the entries of `R - 1`,
  `B ℓ^{-d} e^{-δ d(⌊x⌋, ⌊y⌋)}` (`exists_abs_one_sub_landauProjectionOf_apply_le`);
* **(H′)** the block-mean minimiser `H′ = G′² Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹`
  (`Matrix.constrainedMinimizer (G′ G′) Q′`, `Q′ H′ = 1`,
  `mul_constrainedMinimizer_inv_meanForm_sq`) has entries `B e^{-δ d(⌊x⌋, z)}` and differences
  `B ℓ⁻¹ e^{-δ d(⌊x⌋, z)}` (`exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_le`,
  `exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_sub_le`); hence `|H′ X| ≤ B |X|` and
  `ℓ |∇ H′ X| ≤ B |X|` (CMP 95 (1.92), `exists_abs_constrainedMinimizer_inv_meanForm_sq_mulVec_le`).

The proofs compose the block forms of `G′` and of its differences (CMP 99 (3.42) at `U = 1`,
`exists_abs_inv_meanForm_mulVec_le_of_block`, `exists_abs_inv_meanForm_mulVec_sub_le_of_block`)
and the decay of `(Q′ G′² Q′ᵀ)⁻¹` ((3.48), `exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le`)
through the fibres of the blocking (`abs_mulVec_le_of_fibre_of_coarse`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### (G′) in the supremum norm -/

section Green

variable (ι) in
/-- **(G′)**: `|G′ f| ≤ B ℓ² sup |f|`, uniformly in `k` and `N`. -/
theorem exists_abs_inv_meanForm_mulVec_le_of_abs_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k N : ℕ) [NeZero N] (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ y, |f y| ≤ m) → ∀ x,
        |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) x| ≤
          B * ((L : ℝ) ^ k) ^ 2 * m := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  set T := (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ hδ).le
  refine ⟨B * T, by positivity, fun k N _ f m hf x ↦ ?_⟩
  have hm : 0 ≤ m := by
    obtain ⟨y⟩ : Nonempty (ι → ZMod (L ^ k * N)) := inferInstance
    exact (abs_nonneg _).trans (hf y)
  have h1 := Matrix.abs_mulVec_le_sum_of_fibre (torusBlockIndex (L ^ k) N)
    (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
    (fun x z ↦ B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)))
    (fun z g m' hg hg' x ↦ h k N x z g m' hg hg') f (fun _ ↦ m) (fun _ ↦ hm) hf x
  refine h1.trans ?_
  rw [← sum_mul, ← mul_sum]
  calc B * ((L : ℝ) ^ k) ^ 2 *
        (∑ z, Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z))) * m
      ≤ B * ((L : ℝ) ^ k) ^ 2 * T * m := by
        gcongr
        exact sum_exp_neg_mul_torusDist_le (torusBlockIndex (L ^ k) N x) hδ
    _ = _ := by ring

variable (ι) in
/-- **(G′), differences**: `|G′ f (x + e_α) - G′ f (x)| ≤ B ℓ sup |f|`, uniformly in `k` and
`N`. -/
theorem exists_abs_inv_meanForm_mulVec_sub_le_of_abs_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k N : ℕ) [NeZero N] (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ y, |f y| ≤ m) → ∀ (x : ι → ZMod (L ^ k * N)) (α : ι),
        |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) (x + Pi.single α 1) -
          ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) x| ≤
        B * (L : ℝ) ^ k * m := by
  classical
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_inv_meanForm_mulVec_sub_le_of_block ι hL hLo ha
  set T := (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ hδ).le
  refine ⟨B * T, by positivity, fun k N _ f m hf x α ↦ ?_⟩
  have hm : 0 ≤ m := by
    obtain ⟨y⟩ : Nonempty (ι → ZMod (L ^ k * N)) := inferInstance
    exact (abs_nonneg _).trans (hf y)
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Dα := diffMatrix (X := ι → ZMod (L ^ k * N)) (Pi.single · 1) α
  have hD : ∀ g : (ι → ZMod (L ^ k * N)) → ℝ, ∀ y, ((Dα * G) *ᵥ g) y =
      (G *ᵥ g) (y + Pi.single α 1) - (G *ᵥ g) y := fun g y ↦ by
    rw [← mulVec_mulVec, diffMatrix_mulVec, gradient_apply]
    rfl
  have h1 := Matrix.abs_mulVec_le_sum_of_fibre (torusBlockIndex (L ^ k) N) (Dα * G)
    (fun y z ↦ B * (L : ℝ) ^ k * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N y) z)))
    (fun z g m' hg hg' y ↦ by rw [hD]; exact h k N y α z g m' hg hg') f (fun _ ↦ m)
    (fun _ ↦ hm) hf x
  rw [hD] at h1
  refine h1.trans ?_
  rw [← sum_mul, ← mul_sum]
  calc B * (L : ℝ) ^ k * (∑ z, Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z))) * m
      ≤ B * (L : ℝ) ^ k * T * m := by
        gcongr
        exact sum_exp_neg_mul_torusDist_le (torusBlockIndex (L ^ k) N x) hδ
    _ = _ := by ring

end Green

/-! ### (H′) and (R) -/

section Projection

variable (ι) in
/-- The coarse operator `Q′ G′² Q′ᵀ` is invertible. -/
theorem isUnit_det_siteAverage_inv_meanForm_sq {a : ℝ} (ha : 0 < a) {n N : ℕ} [NeZero n]
    [NeZero N] :
    IsUnit (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N) *
      (meanForm n N ι (meanWeight ι a n))⁻¹ * (meanForm n N ι (meanWeight ι a n))⁻¹ *
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ).det := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hγ := blockMeanPropagatorConst_pos ι ha
  refine (isUnit_iff_isUnit_det _).1 (Matrix.isUnit_of_sum_mul_norm_sq_le (𝕜 := ℝ)
    (Γ := fun _ ↦ blockMeanPropagatorConst ι a * (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι)
    (fun _ ↦ by positivity) fun v ↦ ?_)
  have h := mul_dotProduct_le_dotProduct_siteAverage_inv_meanForm_sq (ℓ := n) (N := N) (ι := ι)
    ha v
  simp only [Real.norm_eq_abs, sq_abs, star_trivial, RCLike.re_to_real]
  rw [← mul_sum]
  have hvv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp [dotProduct, sq]
  rw [← hvv]
  exact h

variable (ι) in
/-- **The block-mean minimiser is a right inverse of the block mean**: `Q′ H′ = 1`,
`H′ = constrainedMinimizer (G′ G′) Q′`. -/
theorem mul_constrainedMinimizer_inv_meanForm_sq {a : ℝ} (ha : 0 < a) {n N : ℕ} [NeZero n]
    [NeZero N] :
    LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N) *
      constrainedMinimizer ((meanForm n N ι (meanWeight ι a n))⁻¹ *
        (meanForm n N ι (meanWeight ι a n))⁻¹) (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))
      = 1 := by
  refine mul_constrainedMinimizer ?_
  rw [← Matrix.mul_assoc]
  exact isUnit_det_siteAverage_inv_meanForm_sq ι ha

variable (ι) in
/-- **The block-mean minimiser decays** (CMP 95 (1.92) at `U = 1`, uniformly in the level):
`|H′(x, z)| ≤ B e^{-δ d(⌊x⌋, z)}`. -/
theorem exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N))
      (z : ι → ZMod N),
      |constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) x z| ≤
        B * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) := by
  obtain ⟨B₀, δ₀, hB₀, hδ₀, h₀⟩ := exists_abs_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_meanForm_mul_transpose_apply_le ι hL hLo ha
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le ι hL hLo ha
  set δ := min (min δ₀ δ₁) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hδ₃
  set T := (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι
  set T' := (2 / (1 - Real.exp (-(δ / 2 / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ (half_pos hδ)).le
  have hT' : 0 ≤ T' := (torusExpSum_pos _ (half_pos (half_pos hδ))).le
  refine ⟨B₀ * B₁ * T * B₃ * T', δ / 2 / 2, by positivity, by positivity,
    fun k N _ x z ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  -- the columns of `G G Qᵀ`
  have hcol : ∀ z', |(G * G * Qᵀ) x z'| ≤ B₀ * ℓ ^ 2 * (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι) * T *
      Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) := fun z' ↦ by
    have he : (G * G * Qᵀ) x z' = (G *ᵥ fun y ↦ (G * Qᵀ) y z') x := by
      rw [Matrix.mul_assoc, mul_apply, mulVec, dotProduct]
    rw [he]
    refine abs_mulVec_le_of_fibre_of_coarse (torusBlockIndex (L ^ k) N) hδ (by positivity)
      (by positivity) (fun z₀ g m' hg hg' i ↦ (h₀ k N i z₀ g m' hg hg').trans ?_) z' _
      (fun y ↦ (h₁ k N y z').trans ?_) x
    · have hm' : 0 ≤ m' := by
        obtain ⟨y⟩ : Nonempty (ι → ZMod (L ^ k * N)) := inferInstance
        exact (abs_nonneg _).trans (hg' y)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hexp _ (torusDist_nonneg' _ _) ((min_le_left _ _).trans (min_le_left _ _)))
        (by positivity)) hm'
    · exact mul_le_mul_of_nonneg_left
        (hexp _ (torusDist_nonneg' _ _) ((min_le_left _ _).trans (min_le_right _ _)))
        (by positivity)
  have he : constrainedMinimizer (G * G) Q x z =
      ∑ z', (G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z := by
    rw [constrainedMinimizer, mul_apply]
    simp only [Matrix.mul_assoc]
  rw [he]
  calc |∑ z', (G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z|
      ≤ ∑ z', |(G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z', B₀ * B₁ * T * B₃ *
          (Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) *
            Real.exp (-(δ / 2 * torusDist z' z))) := by
        refine sum_le_sum fun z' _ ↦ ?_
        rw [abs_mul]
        calc |(G * G * Qᵀ) x z'| * |(Q * G * G * Qᵀ)⁻¹ z' z|
            ≤ (B₀ * ℓ ^ 2 * (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι) * T *
                Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z'))) *
              (B₃ * ℓ ^ Fintype.card ι / ℓ ^ 4 * Real.exp (-(δ / 2 * torusDist z' z))) := by
              refine mul_le_mul (hcol z') ((h₃ k N z' z).trans ?_) (abs_nonneg _)
                (by positivity)
              exact mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _)
                ((half_le_self hδ.le).trans (min_le_right _ _))) (by positivity)
          _ = _ := by field_simp
    _ = B₀ * B₁ * T * B₃ * ∑ z', Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) *
          Real.exp (-(δ / 2 * torusDist z' z)) := by rw [mul_sum]
    _ ≤ B₀ * B₁ * T * B₃ * (T' * Real.exp (-(δ / 2 / 2 *
          torusDist (torusBlockIndex (L ^ k) N x) z))) := by
        gcongr
        exact sum_exp_mul_exp_le (half_pos hδ) _ _
    _ = _ := by ring

variable (ι) in
/-- **The differences of the block-mean minimiser** (CMP 95 (1.92) at `U = 1`, uniformly in the
level): `|H′(x + e_α, z) - H′(x, z)| ≤ B ℓ⁻¹ e^{-δ d(⌊x⌋, z)}`. -/
theorem exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_sub_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N)) (α : ι)
      (z : ι → ZMod N),
      |constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) (x + Pi.single α 1) z -
        constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) x z| ≤
        B / (L : ℝ) ^ k * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) := by
  classical
  obtain ⟨B₀, δ₀, hB₀, hδ₀, h₀⟩ := exists_abs_inv_meanForm_mulVec_sub_le_of_block ι hL hLo ha
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_meanForm_mul_transpose_apply_le ι hL hLo ha
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le ι hL hLo ha
  set δ := min (min δ₀ δ₁) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hδ₃
  set T := (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι
  set T' := (2 / (1 - Real.exp (-(δ / 2 / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ (half_pos hδ)).le
  have hT' : 0 ≤ T' := (torusExpSum_pos _ (half_pos (half_pos hδ))).le
  refine ⟨B₀ * B₁ * T * B₃ * T', δ / 2 / 2, by positivity, by positivity,
    fun k N _ x α z ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  set Dα := diffMatrix (X := ι → ZMod (L ^ k * N)) (Pi.single · 1) α
  have hD : ∀ (M : Matrix (ι → ZMod (L ^ k * N)) (ι → ZMod N) ℝ) (c : ι → ZMod N),
      (Dα * M) x c = M (x + Pi.single α 1) c - M x c := fun M c ↦ by
    have h := diffMatrix_mulVec (X := ι → ZMod (L ^ k * N)) (Pi.single · 1) α (fun y ↦ M y c) x
    rw [gradient_apply] at h
    rw [mul_apply]
    exact h
  have hDG : ∀ g : (ι → ZMod (L ^ k * N)) → ℝ, ∀ y, ((Dα * G) *ᵥ g) y =
      (G *ᵥ g) (y + Pi.single α 1) - (G *ᵥ g) y := fun g y ↦ by
    rw [← mulVec_mulVec, diffMatrix_mulVec, gradient_apply]
    rfl
  -- the columns of `D_α G G Qᵀ`
  have hcol : ∀ z', |(Dα * G * G * Qᵀ) x z'| ≤ B₀ * ℓ * (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι) * T *
      Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) := fun z' ↦ by
    have he : (Dα * G * G * Qᵀ) x z' = ((Dα * G) *ᵥ fun y ↦ (G * Qᵀ) y z') x := by
      rw [Matrix.mul_assoc (Dα * G), mul_apply, mulVec, dotProduct]
    rw [he]
    refine abs_mulVec_le_of_fibre_of_coarse (torusBlockIndex (L ^ k) N) hδ (by positivity)
      (by positivity) (fun z₀ g m' hg hg' i ↦ ?_) z' _ (fun y ↦ (h₁ k N y z').trans ?_) x
    · have hm' : 0 ≤ m' := by
        obtain ⟨y⟩ : Nonempty (ι → ZMod (L ^ k * N)) := inferInstance
        exact (abs_nonneg _).trans (hg' y)
      rw [hDG]
      exact (h₀ k N i α z₀ g m' hg hg').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (hexp _ (torusDist_nonneg' _ _) ((min_le_left _ _).trans (min_le_left _ _)))
          (by positivity)) hm')
    · exact mul_le_mul_of_nonneg_left
        (hexp _ (torusDist_nonneg' _ _) ((min_le_left _ _).trans (min_le_right _ _)))
        (by positivity)
  have he : constrainedMinimizer (G * G) Q (x + Pi.single α 1) z -
      constrainedMinimizer (G * G) Q x z =
      ∑ z', (Dα * G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z := by
    rw [← hD (constrainedMinimizer (G * G) Q) z, ← mul_apply (M := Dα * G * G * Qᵀ)]
    unfold constrainedMinimizer
    simp only [Matrix.mul_assoc]
  rw [he]
  calc |∑ z', (Dα * G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z|
      ≤ ∑ z', |(Dα * G * G * Qᵀ) x z' * (Q * G * G * Qᵀ)⁻¹ z' z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z', B₀ * B₁ * T * B₃ / ℓ *
          (Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) *
            Real.exp (-(δ / 2 * torusDist z' z))) := by
        refine sum_le_sum fun z' _ ↦ ?_
        rw [abs_mul]
        calc |(Dα * G * G * Qᵀ) x z'| * |(Q * G * G * Qᵀ)⁻¹ z' z|
            ≤ (B₀ * ℓ * (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι) * T *
                Real.exp (-(δ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z'))) *
              (B₃ * ℓ ^ Fintype.card ι / ℓ ^ 4 * Real.exp (-(δ / 2 * torusDist z' z))) := by
              refine mul_le_mul (hcol z') ((h₃ k N z' z).trans ?_) (abs_nonneg _)
                (by positivity)
              exact mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _)
                ((half_le_self hδ.le).trans (min_le_right _ _))) (by positivity)
          _ = _ := by field_simp
    _ = B₀ * B₁ * T * B₃ / ℓ * ∑ z', Real.exp (-(δ / 2 * torusDist
          (torusBlockIndex (L ^ k) N x) z')) * Real.exp (-(δ / 2 * torusDist z' z)) := by
        rw [mul_sum]
    _ ≤ B₀ * B₁ * T * B₃ / ℓ * (T' * Real.exp (-(δ / 2 / 2 *
          torusDist (torusBlockIndex (L ^ k) N x) z))) := by
        gcongr
        exact sum_exp_mul_exp_le (half_pos hδ) _ _
    _ = _ := by ring

variable (ι) in
/-- **(H′) in the supremum norm** (CMP 95 (1.92) at `U = 1`): `|H′ X| ≤ B sup |X|` and
`ℓ |H′ X (x + e_α) - H′ X (x)| ≤ B sup |X|`, uniformly in the level. -/
theorem exists_abs_constrainedMinimizer_inv_meanForm_sq_mulVec_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k N : ℕ) [NeZero N] (X : (ι → ZMod N) → ℝ) (m : ℝ), (∀ z, |X z| ≤ m) →
      ∀ (x : ι → ZMod (L ^ k * N)) (α : ι),
        |(constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) *ᵥ X) x| ≤ B * m ∧
        (L : ℝ) ^ k * |(constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) *ᵥ X) (x + Pi.single α 1) -
          (constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) *ᵥ X) x| ≤ B * m := by
  obtain ⟨B₀, δ₀, hB₀, hδ₀, h₀⟩ :=
    exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_le ι hL hLo ha
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ :=
    exists_abs_constrainedMinimizer_inv_meanForm_sq_apply_sub_le ι hL hLo ha
  set T₀ := (2 / (1 - Real.exp (-δ₀))) ^ Fintype.card ι
  set T₁ := (2 / (1 - Real.exp (-δ₁))) ^ Fintype.card ι
  have hT₀ : 0 ≤ T₀ := (torusExpSum_pos _ hδ₀).le
  have hT₁ : 0 ≤ T₁ := (torusExpSum_pos _ hδ₁).le
  refine ⟨B₀ * T₀ + B₁ * T₁, by positivity, fun k N _ X m hX x α ↦ ⟨?_, ?_⟩⟩
  · set H := constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
      (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))
    have hm : 0 ≤ m := (abs_nonneg _).trans (hX 0)
    rw [mulVec, dotProduct]
    calc |∑ z, H x z * X z| ≤ ∑ z, |H x z * X z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, B₀ * Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N x) z)) * m :=
          sum_le_sum fun z _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (h₀ k N x z) (hX z) (abs_nonneg _) (by positivity)
      _ = B₀ * (∑ z, Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N x) z))) * m := by
          rw [← sum_mul, ← mul_sum]
      _ ≤ B₀ * T₀ * m := by
          gcongr
          exact sum_exp_neg_mul_torusDist_le (torusBlockIndex (L ^ k) N x) hδ₀
      _ ≤ _ := by
          have : 0 ≤ B₁ * T₁ * m := by positivity
          nlinarith
  · set H := constrainedMinimizer ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
      (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))
    have hm : 0 ≤ m := (abs_nonneg _).trans (hX 0)
    have hℓ : (0 : ℝ) < (L : ℝ) ^ k := by positivity
    have hsub : (H *ᵥ X) (x + Pi.single α 1) - (H *ᵥ X) x =
        ∑ z, (H (x + Pi.single α 1) z - H x z) * X z := by
      simp only [mulVec, dotProduct, ← sum_sub_distrib, sub_mul]
    rw [hsub]
    calc (L : ℝ) ^ k * |∑ z, (H (x + Pi.single α 1) z - H x z) * X z|
        ≤ (L : ℝ) ^ k * ∑ z, B₁ / (L : ℝ) ^ k *
            Real.exp (-(δ₁ * torusDist (torusBlockIndex (L ^ k) N x) z)) * m := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul (h₁ k N x α z) (hX z) (abs_nonneg _) (by positivity)
      _ = B₁ * (∑ z, Real.exp (-(δ₁ * torusDist (torusBlockIndex (L ^ k) N x) z))) * m := by
          rw [← sum_mul, ← mul_sum]
          field_simp
      _ ≤ B₁ * T₁ * m := by
          gcongr
          exact sum_exp_neg_mul_torusDist_le (torusBlockIndex (L ^ k) N x) hδ₁
      _ ≤ _ := by
          have : 0 ≤ B₀ * T₀ * m := by positivity
          nlinarith

variable (ι) in
/-- **The entries of `1 - R`**, `R` the Landau projection of the block mean (CMP 99 (3.25) at
`U = 1`): `|(G′ Q′ᵀ (Q′ G′² Q′ᵀ)⁻¹ Q′ G′)(x, y)| ≤ B ℓ^{-d} e^{-δ d(⌊x⌋, ⌊y⌋)}`, uniformly in the
level. -/
theorem exists_abs_one_sub_landauProjectionOf_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x y : ι → ZMod (L ^ k * N)),
      |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N) *
            (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
            (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))ᵀ)⁻¹ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N) *
            (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹)) x y| ≤
        B / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) (torusBlockIndex (L ^ k) N y)))
      := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_meanForm_mul_transpose_apply_le ι hL hLo ha
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le ι hL hLo ha
  set δ := min δ₁ δ₃
  have hδ : 0 < δ := lt_min hδ₁ hδ₃
  set T₁ := (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι
  set T₂ := (2 / (1 - Real.exp (-(δ / 2 / 2)))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := (torusExpSum_pos _ (half_pos hδ)).le
  have hT₂ : 0 ≤ T₂ := (torusExpSum_pos _ (half_pos (half_pos hδ))).le
  refine ⟨B₁ ^ 2 * B₃ * T₁ * T₂, δ / 2 / 2, by positivity, by positivity, fun k N _ x y ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  set Kinv := (Q * G * G * Qᵀ)⁻¹
  have hG : ∀ x y, G x y = G y x := fun x y ↦ inv_meanForm_apply_comm ha x y
  have hQG : ∀ w x, (Q * G) w x = (G * Qᵀ) x w := fun w x ↦ by
    simp only [mul_apply, transpose_apply]
    exact sum_congr rfl fun y _ ↦ by rw [hG y x, mul_comm]
  have he : (G * Qᵀ * Kinv * (Q * G)) x y =
      ∑ z, ∑ z', (G * Qᵀ) x z * Kinv z z' * (G * Qᵀ) y z' := by
    rw [mul_apply, sum_comm]
    refine sum_congr rfl fun z' _ ↦ ?_
    rw [mul_apply, sum_mul, hQG]
  have hterm : ∀ z z', |(G * Qᵀ) x z * Kinv z z' * (G * Qᵀ) y z'| ≤
      B₁ ^ 2 * B₃ / ℓ ^ Fintype.card ι *
        (Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) *
          Real.exp (-(δ * torusDist z z')) *
          Real.exp (-(δ * torusDist z' (torusBlockIndex (L ^ k) N y)))) := fun z z' ↦ by
    rw [abs_mul, abs_mul]
    have e1 := (h₁ k N x z).trans (mul_le_mul_of_nonneg_left
      (hexp _ (torusDist_nonneg' _ _) (min_le_left δ₁ δ₃)) (by positivity))
    have e2 := (h₃ k N z z').trans (mul_le_mul_of_nonneg_left
      (hexp _ (torusDist_nonneg' _ _) (min_le_right δ₁ δ₃)) (by positivity))
    have e3 := (h₁ k N y z').trans (mul_le_mul_of_nonneg_left
      (hexp _ (torusDist_nonneg' _ _) (min_le_left δ₁ δ₃)) (by positivity))
    rw [torusDist_comm (torusBlockIndex (L ^ k) N y)] at e3
    calc |(G * Qᵀ) x z| * |Kinv z z'| * |(G * Qᵀ) y z'|
        ≤ (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι *
            Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z))) *
          (B₃ * ℓ ^ Fintype.card ι / ℓ ^ 4 * Real.exp (-(δ * torusDist z z'))) *
          (B₁ * ℓ ^ 2 / ℓ ^ Fintype.card ι *
            Real.exp (-(δ * torusDist z' (torusBlockIndex (L ^ k) N y)))) := by
          gcongr
      _ = _ := by field_simp
  rw [he]
  calc |∑ z, ∑ z', (G * Qᵀ) x z * Kinv z z' * (G * Qᵀ) y z'|
      ≤ ∑ z, ∑ z', |(G * Qᵀ) x z * Kinv z z' * (G * Qᵀ) y z'| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ z, ∑ z', B₁ ^ 2 * B₃ / ℓ ^ Fintype.card ι *
          (Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) *
            Real.exp (-(δ * torusDist z z')) *
            Real.exp (-(δ * torusDist z' (torusBlockIndex (L ^ k) N y)))) :=
        sum_le_sum fun z _ ↦ sum_le_sum fun z' _ ↦ hterm z z'
    _ = B₁ ^ 2 * B₃ / ℓ ^ Fintype.card ι * ∑ z, ∑ z',
          Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)) *
            Real.exp (-(δ * torusDist z z')) *
            Real.exp (-(δ * torusDist z' (torusBlockIndex (L ^ k) N y))) := by
        simp only [mul_sum]
    _ ≤ B₁ ^ 2 * B₃ / ℓ ^ Fintype.card ι * (T₁ * T₂ * Real.exp (-(δ / 2 / 2 *
          torusDist (torusBlockIndex (L ^ k) N x) (torusBlockIndex (L ^ k) N y)))) := by
        gcongr
        exact sum_sum_exp_neg_mul_torusDist_le hδ _ _
    _ = _ := by ring

variable (ι) in
/-- **(R) in the supremum norm** (CMP 99 Theorems 3.1–3.2 at `U = 1`, uniformly in the level):
the Landau projection `R = landauProjectionOf ∇ Q′` of the block mean satisfies
`|R f| ≤ B sup |f|`. -/
theorem exists_abs_landauProjectionOf_mulVec_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k N : ℕ) [NeZero N] (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ y, |f y| ≤ m) → ∀ x,
        |(landauProjectionOf
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1)))
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)) *ᵥ f) x| ≤ B * m := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_one_sub_landauProjectionOf_apply_le ι hL hLo one_pos
  set T := (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ hδ).le
  refine ⟨1 + B * T, by positivity, fun k N _ f m hf x ↦ ?_⟩
  have hm : 0 ≤ m := (abs_nonneg _).trans (hf x)
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set D := LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1))
  set Q := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  set w := meanWeight ι 1 (L ^ k)
  have hw : 0 < w := by
    simp only [w, meanWeight]
    positivity
  have hR := Matrix.landauProjectionOf_eq_one_sub D Q
    (isAveragedComplex_torusLineAverage (ι := ι) (L := L ^ k) (N := N)).eq_zero
    (injective_vecMul_toMatrix' torusSiteAverage_surjective) hw
  set M := (meanForm (L ^ k) N ι w)⁻¹ * Qᵀ * (Q * (meanForm (L ^ k) N ι w)⁻¹ *
    (meanForm (L ^ k) N ι w)⁻¹ * Qᵀ)⁻¹ * (Q * (meanForm (L ^ k) N ι w)⁻¹)
  have hR' : landauProjectionOf D Q = 1 - M := hR
  rw [hR', sub_mulVec, one_mulVec, Pi.sub_apply]
  have hMf : |(M *ᵥ f) x| ≤ B * T * m := by
    rw [mulVec, dotProduct]
    calc |∑ y, M x y * f y| ≤ ∑ y, |M x y * f y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, B / ℓ ^ Fintype.card ι * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x)
            (torusBlockIndex (L ^ k) N y))) * m := sum_le_sum fun y _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h k N x y) (hf y) (abs_nonneg _) (by positivity)
      _ = B / ℓ ^ Fintype.card ι * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι *
            (∑ z, Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z))) * m := by
          rw [← sum_mul, ← mul_sum, sum_comp_torusBlockIndex (n := L ^ k) (N := N)
            (fun z ↦ Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z)))]
          ring
      _ ≤ B / ℓ ^ Fintype.card ι * ℓ ^ Fintype.card ι * T * m := by
          rw [hcast]
          gcongr
          exact sum_exp_neg_mul_torusDist_le (torusBlockIndex (L ^ k) N x) hδ
      _ = B * T * m := by field_simp
  calc |f x - (M *ᵥ f) x| ≤ |f x| + |(M *ᵥ f) x| := abs_sub _ _
    _ ≤ m + B * T * m := add_le_add (hf x) hMf
    _ = _ := by ring

end Projection

end LatticeGauge.Abelian
