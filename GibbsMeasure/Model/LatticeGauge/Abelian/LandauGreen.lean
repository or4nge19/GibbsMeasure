/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauScale
public import GibbsMeasure.Model.LatticeGauge.Abelian.VectorLaplacian
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauPropagator
public import GibbsMeasure.Mathlib.Analysis.Matrix.ResolventComparison

/-!
# The Landau form of block means as a perturbation of the componentwise block-mean form

On the fine torus `(ℤ/nN)^ι` (`d = #ι`) with blocks of side `n`, the straight-line average `Q`
(`torusLineAverage`), the block mean `Q′` (`torusSiteAverage`) and the gradient `∇`, the Landau
form of T. Bałaban, CMP 95 (1984), 17, (1.69), in the units of the fine lattice,

  `𝒜 = curlᵀ curl + ∇ R ∇ᵀ + a n^{d-4} Qᵀ Q` (`lineLandauForm`, `R = landauProjectionOf ∇ Q′`),

differs from the block-mean form `∇ᵀ∇ + w Q′ᵀ Q′`, `w = a n^{d-2}`
(`meanForm n N ι (meanWeight ι a n)`), acting on each component of a field on the links
(`linkDiag`), by

  `linkDiag (∇ᵀ∇ + w Q′ᵀQ′) - 𝒜 = (∇ G′ Q′ᵀ) K⁻¹ (∇ G′ Q′ᵀ)ᵀ + w linkDiag (Q′ᵀ Q′) - a n^{d-4} QᵀQ`

(`linkDiag_meanForm_sub_lineLandauForm`), `G′ = (∇ᵀ∇ + w Q′ᵀQ′)⁻¹`, `K = Q′ G′² Q′ᵀ`: the flat
vector Laplacian is the componentwise Laplacian (`transpose_curl_mul_add_gradient_mul_transpose`)
and `∇ (1 - R) ∇ᵀ = (∇ G′ Q′ᵀ) K⁻¹ (∇ G′ Q′ᵀ)ᵀ` (CMP 99 (1985), 389, (3.25),
`Matrix.landauProjectionOf_eq_one_sub`). This is the comparison of CMP 95 (1.132)–(1.133) at
`U = 1`, with `G′` (whose pointwise bounds are `exists_isScaleBounded`) in place of `G₀`.

**The entries of the difference** (`exists_abs_linkDiag_meanForm_sub_lineLandauForm_apply_le`):
for odd `L ≥ 3`, `n = ℓ = L^k`, `|(linkDiag (∇ᵀ∇ + w Q′ᵀQ′) - 𝒜)(l, l')| ≤ C ℓ^{-2-d}
e^{-δ d(l, l') / ℓ}` with `C`, `δ` independent of `k` and `N`. The Landau term uses the bounds
of `∇ G′ Q′ᵀ` and of `K⁻¹` of `GibbsMeasure.Model.LatticeGauge.Abelian.LandauScale` and a sum of
three exponentials over the coarse torus (`sum_sum_exp_neg_mul_torusDist_le`); the averaging
terms use that the entries of the straight-line average are nonnegative with column sums
`n^{1-d}` (`toMatrix'_torusLineAverage_apply_nonneg`, `sum_toMatrix'_torusLineAverage_apply`), so
`0 ≤ (QᵀQ)(l, l') ≤ n^{2-2d}` (`toMatrix'_torusLineAverage_transpose_mul_apply_le`), vanishing
unless the links are within `2 (d + 1) n`
(`torusDist_le_of_transpose_mul_torusLineAverage_ne_zero`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### The entries of the straight-line average -/

section LineEntries

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

variable (n N) in
/-- The indicator that the `j`-th link of the line in the direction `μ` from `x` is `l`. -/
def lineHit (l : LatticeLink (ι → ZMod (n * N)) ι) (μ : ι) (j : ℕ) (x : ι → ZMod (n * N)) : ℝ :=
  if (⟨x + j • Pi.single μ 1, μ⟩ : LatticeLink (ι → ZMod (n * N)) ι) = l then 1 else 0

/-- The entries of the straight-line average count the lines through a link:
`Q(c, l) = n^{-d} ∑_{m} ∑_{j < n} [the j-th link of the line from c_z + m is l]`. -/
theorem toMatrix'_torusLineAverage_apply_eq (c : LatticeLink (ι → ZMod N) ι)
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l =
      ∑ m ∈ blockOffsets n, ((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ j ∈ range n,
        lineHit n N l c.dir j (torusBlockCenter n N c.site + ∑ ν, m ν • Pi.single ν 1) := by
  rw [LinearMap.toMatrix'_apply, torusLineAverage_apply]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [pathSum_replicate]
  simp only [Pi.single_apply, lineHit]

omit [NeZero n] [NeZero N] in
theorem lineHit_nonneg (l : LatticeLink (ι → ZMod (n * N)) ι) (μ : ι) (j : ℕ)
    (x : ι → ZMod (n * N)) : 0 ≤ lineHit n N l μ j x := by
  unfold lineHit
  split_ifs <;> norm_num

/-- One link of each direction lies at the `j`-th step of a line from some site. -/
theorem sum_lineHit (l : LatticeLink (ι → ZMod (n * N)) ι) (μ : ι) (j : ℕ) :
    ∑ x, lineHit n N l μ j x = if μ = l.dir then 1 else 0 := by
  unfold lineHit
  by_cases hμ : μ = l.dir
  · simp only [hμ, ↓reduceIte]
    rw [sum_eq_single (l.site - j • Pi.single l.dir 1)]
    · rw [sub_add_cancel]
      simp
    · intro x _ hx
      rw [ite_eq_right_iff]
      intro h
      exact absurd (eq_sub_of_add_eq (congrArg LatticeLink.site h)) hx
    · simp
  · simp only [hμ, ↓reduceIte]
    refine sum_eq_zero fun x _ ↦ ?_
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd (congrArg LatticeLink.dir h) hμ

theorem toMatrix'_torusLineAverage_apply_nonneg (c : LatticeLink (ι → ZMod N) ι)
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    0 ≤ LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l := by
  rw [toMatrix'_torusLineAverage_apply_eq]
  exact sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun j _ ↦ lineHit_nonneg _ _ _ _)

/-- **The column sums of the straight-line average**: `∑_c Q(c, l) = n^{1-d}`. -/
theorem sum_toMatrix'_torusLineAverage_apply (l : LatticeLink (ι → ZMod (n * N)) ι) :
    ∑ c, LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l =
      (n : ℝ) / (n : ℝ) ^ Fintype.card ι := by
  have key : ∀ μ : ι, ∑ z : ι → ZMod N,
      LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) ⟨z, μ⟩ l =
        if μ = l.dir then (n : ℝ) / (n : ℝ) ^ Fintype.card ι else 0 := fun μ ↦ by
    simp only [toMatrix'_torusLineAverage_apply_eq]
    have h : ∀ z : ι → ZMod N, ∑ m ∈ blockOffsets n, ((n : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ j ∈ range n, lineHit n N l μ j (torusBlockCenter n N z + ∑ ν, m ν • Pi.single ν 1) =
        ((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ j ∈ range n, ∑ m ∈ blockOffsets n,
          lineHit n N l μ j (torusBlockCenter n N z + ∑ ν, m ν • Pi.single ν 1) := fun z ↦ by
      rw [← mul_sum, sum_comm]
    rw [sum_congr rfl fun z _ ↦ h z, ← mul_sum, sum_comm]
    have h2 : ∀ j ∈ range n, ∑ z : ι → ZMod N, ∑ m ∈ blockOffsets n,
        lineHit n N l μ j (torusBlockCenter n N z + ∑ ν, m ν • Pi.single ν 1) =
        if μ = l.dir then 1 else 0 := fun j _ ↦ by
      rw [sum_sum_blockOffsets_torusBlockCenter_add (lineHit n N l μ j), sum_lineHit]
    rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]
    split_ifs
    · field_simp
    · simp
  rw [sum_latticeLink_eq]
  simp only [key]
  rw [sum_ite_eq']
  simp

/-- The entries of the straight-line average are at most `n^{1-d}`. -/
theorem toMatrix'_torusLineAverage_apply_le (c : LatticeLink (ι → ZMod N) ι)
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l ≤
      (n : ℝ) / (n : ℝ) ^ Fintype.card ι := by
  rw [← sum_toMatrix'_torusLineAverage_apply l]
  exact single_le_sum (fun c' _ ↦ toMatrix'_torusLineAverage_apply_nonneg c' l) (mem_univ c)

/-- **The entries of `QᵀQ`**: `0 ≤ (QᵀQ)(l, l') ≤ n^{2-2d}`. -/
theorem toMatrix'_torusLineAverage_transpose_mul_apply_le
    (l l' : LatticeLink (ι → ZMod (n * N)) ι) :
    |((LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ *
        LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) l l'| ≤
      ((n : ℝ) / (n : ℝ) ^ Fintype.card ι) ^ 2 := by
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)
  have h0 : ∀ c l, 0 ≤ Q c l := toMatrix'_torusLineAverage_apply_nonneg
  rw [mul_apply]
  simp only [transpose_apply]
  rw [abs_of_nonneg (sum_nonneg fun c _ ↦ mul_nonneg (h0 c l) (h0 c l')), sq]
  calc ∑ c, Q c l * Q c l' ≤ ∑ c, Q c l * ((n : ℝ) / (n : ℝ) ^ Fintype.card ι) :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (toMatrix'_torusLineAverage_apply_le c l')
          (h0 c l)
    _ = _ := by rw [← sum_mul, sum_toMatrix'_torusLineAverage_apply]

/-- `QᵀQ` reaches at most `2 (d + 1) n`. -/
theorem torusDist_le_of_transpose_mul_torusLineAverage_ne_zero
    {l l' : LatticeLink (ι → ZMod (n * N)) ι}
    (h : ((LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ *
        LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) l l' ≠ 0) :
    torusDist l.site l'.site ≤ 2 * (Fintype.card ι * n + n) := by
  rw [mul_apply] at h
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [transpose_apply] at hc
  have h1 := torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero (left_ne_zero_of_mul hc)
  have h2 := torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero (right_ne_zero_of_mul hc)
  have h3 := torusDist_triangle l.site (torusBlockCenter n N c.site) l'.site
  rw [torusDist_comm] at h1
  linarith

end LineEntries

/-! ### The Landau form as a perturbation of the componentwise block-mean form -/

section Comparison

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

variable (ι n N) in
/-- **The Landau form of the straight-line average and the block mean** of side `n` on
`(ℤ/nN)^ι`, in the units of the fine lattice (T. Bałaban, CMP 95 (1984), 17, (1.69)):
`𝒜 = curlᵀ curl + ∇ R ∇ᵀ + a n^{d-4} Qᵀ Q`. -/
noncomputable abbrev lineLandauForm (a : ℝ) :
    Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod (n * N)) ι) ℝ :=
  landauFormOf (curlMatrix ι (n * N))
    (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)))
    (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))
    (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 4)

/-- **The comparison identity** (CMP 95 (1.132)–(1.133) at `U = 1`): with
`G′ = (∇ᵀ∇ + w Q′ᵀQ′)⁻¹`, `w = a n^{d-2}`, and `K = Q′ G′² Q′ᵀ`,
`linkDiag (∇ᵀ∇ + w Q′ᵀQ′) - 𝒜 = (∇ G′ Q′ᵀ) K⁻¹ (∇ G′ Q′ᵀ)ᵀ + w linkDiag (Q′ᵀQ′) - a n^{d-4} QᵀQ`. -/
theorem linkDiag_meanForm_sub_lineLandauForm {a : ℝ} (ha : 0 < a) :
    linkDiag ι (meanForm n N ι (meanWeight ι a n)) - lineLandauForm ι n N a =
      LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)) *
            (meanForm n N ι (meanWeight ι a n))⁻¹ *
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N) *
            (meanForm n N ι (meanWeight ι a n))⁻¹ * (meanForm n N ι (meanWeight ι a n))⁻¹ *
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ)⁻¹ *
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)) *
            (meanForm n N ι (meanWeight ι a n))⁻¹ *
            (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ)ᵀ +
        meanWeight ι a n • linkDiag ι ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *
          LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N)) -
        (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 4) •
          ((LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ *
            LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) := by
  set D := LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1))
    with hD
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) with hQ
  set Q' := LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N) with hQ'
  set w := meanWeight ι a n with hwdef
  set G := (meanForm n N ι w)⁻¹ with hG
  have hw : 0 < w := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    simp only [w, meanWeight]
    positivity
  have hGs : Gᵀ = G := PosDef.isSymm_inv (posDef_meanForm (n := n) (N := N) (ι := ι) ha)
  have hGQ := (isAveragedComplex_torusLineAverage (ι := ι) (L := n) (N := N)).eq_zero
  have hR := Matrix.landauProjectionOf_eq_one_sub D Q' hGQ
    (injective_vecMul_toMatrix' torusSiteAverage_surjective) hw
  have hmean : Dᵀ * D + w • (Q'ᵀ * Q') = meanForm n N ι w := rfl
  rw [hmean] at hR
  have hW := transpose_curl_mul_add_gradient_mul_transpose (X := ι → ZMod (n * N)) (ι := ι)
    (Pi.single · 1)
  have hcurl : (curlMatrix ι (n * N))ᵀ * curlMatrix ι (n * N) = linkDiag ι (Dᵀ * D) - D * Dᵀ := by
    rw [← hW]
    exact (add_sub_cancel_right _ _).symm
  have hL : linkDiag ι (meanForm n N ι w) = linkDiag ι (Dᵀ * D) + w • linkDiag ι (Q'ᵀ * Q') := by
    rw [← linkDiag_smul, ← linkDiag_add]
    rfl
  rw [lineLandauForm, landauFormOf, transpose_landauGaugeOf_mul_self hGQ, hR, hcurl, hL]
  simp only [← hD, ← hG]
  have hT : (D * G * Q'ᵀ)ᵀ = Q' * G * Dᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hGs, Matrix.mul_assoc]
  rw [hT]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

end Comparison

/-! ### The entries of the difference, uniformly in the spacing -/

section DiffEntries

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Three exponentials along a path on the torus**:
`∑_{z, z'} e^{-δ d(x, z)} e^{-δ d(z, z')} e^{-δ d(z', y)} ≤ T(δ/2) T(δ/4) e^{-(δ/4) d(x, y)}`,
`T(δ) = (2 / (1 - e^{-δ}))^d`. -/
theorem sum_sum_exp_neg_mul_torusDist_le {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ)
    (x y : ι → ZMod N) :
    ∑ z, ∑ z', Real.exp (-(δ * torusDist x z)) * Real.exp (-(δ * torusDist z z')) *
        Real.exp (-(δ * torusDist z' y)) ≤
      (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
        (2 / (1 - Real.exp (-(δ / 2 / 2)))) ^ Fintype.card ι *
        Real.exp (-(δ / 2 / 2 * torusDist x y)) := by
  set T₁ := (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := (torusExpSum_pos (Fintype.card ι) (half_pos hδ)).le
  have h1 : ∀ z', ∑ z, Real.exp (-(δ * torusDist x z)) * Real.exp (-(δ * torusDist z z')) ≤
      T₁ * Real.exp (-(δ / 2 * torusDist x z')) := fun z' ↦ by
    refine le_trans (le_of_eq ?_) (sum_exp_neg_mul_torusDist_add_le hδ x z')
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← Real.exp_add, torusDist_comm x z]
    ring_nf
  have h2 : ∀ z', Real.exp (-(δ / 2 * torusDist x z')) * Real.exp (-(δ * torusDist z' y)) ≤
      Real.exp (-(δ / 2 * (torusDist z' x + torusDist z' y))) := fun z' ↦ by
    rw [← Real.exp_add, torusDist_comm x z']
    refine Real.exp_le_exp.2 ?_
    have := torusDist_nonneg' z' y
    nlinarith
  rw [sum_comm]
  calc ∑ z', ∑ z, Real.exp (-(δ * torusDist x z)) * Real.exp (-(δ * torusDist z z')) *
          Real.exp (-(δ * torusDist z' y))
      = ∑ z', (∑ z, Real.exp (-(δ * torusDist x z)) * Real.exp (-(δ * torusDist z z'))) *
          Real.exp (-(δ * torusDist z' y)) := by simp only [sum_mul]
    _ ≤ ∑ z', T₁ * Real.exp (-(δ / 2 * torusDist x z')) * Real.exp (-(δ * torusDist z' y)) := by
        gcongr with z'
        exact h1 z'
    _ ≤ ∑ z', T₁ * Real.exp (-(δ / 2 * (torusDist z' x + torusDist z' y))) := by
        refine sum_le_sum fun z' _ ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h2 z') hT₁
    _ = T₁ * ∑ z', Real.exp (-(δ / 2 * (torusDist z' x + torusDist z' y))) := by rw [mul_sum]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_add_le (half_pos hδ) x y) hT₁

omit [LinearOrder ι] in
/-- **Coarse decay is fine decay at the block scale**:
`e^{-c d(⌊x⌋, ⌊y⌋)} ≤ e^{c d} e^{-(c / n) d(x, y)}`. -/
theorem exp_neg_mul_torusDist_torusBlockIndex_le {n N : ℕ} [NeZero n] [NeZero N] {c : ℝ}
    (hc : 0 ≤ c) (x y : ι → ZMod (n * N)) :
    Real.exp (-(c * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y))) ≤
      Real.exp (c * Fintype.card ι) * Real.exp (-(c / n * torusDist x y)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h := torusDist_le_mul_torusDist_torusBlockIndex (n := n) (N := N) x y
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h' : torusDist x y / n ≤
      torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) + Fintype.card ι := by
    rw [div_le_iff₀ hn]
    nlinarith
  have : c / n * torusDist x y = c * (torusDist x y / n) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left h' hc]

/-- Within distance `R n` the decay `e^{-(δ / n) d}` is at least `e^{-δ R}`. -/
theorem one_le_exp_mul_exp_neg_of_le {n : ℕ} [NeZero n] {δ R t : ℝ} (hδ : 0 ≤ δ)
    (ht : t ≤ R * n) : 1 ≤ Real.exp (δ * R) * Real.exp (-(δ / n * t)) := by
  rw [← Real.exp_add, ← Real.exp_zero]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have : δ / n * t ≤ δ * R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith
  linarith

/-- **The entries of the componentwise block-mean term** `w linkDiag (Q′ᵀ Q′)`, `w = a n^{d-2}`:
`a n^{-2-d}` on pairs of links of one direction in one block, so at most
`a e^{δ d} n^{-2-d} e^{-(δ / n) d(l, l')}` for every `δ ≥ 0`. -/
theorem abs_meanWeight_smul_linkDiag_apply_le {n N : ℕ} [NeZero n] [NeZero N] {a δ : ℝ}
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (l l' : LatticeLink (ι → ZMod (n * N)) ι) :
    |(meanWeight ι a n • linkDiag ι ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *
        LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))) l l'| ≤
      a * Real.exp (δ * Fintype.card ι) / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) *
        Real.exp (-(δ / n * torusDist l.site l'.site)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Matrix.smul_apply, linkDiag_apply, smul_eq_mul]
  split_ifs with hdir
  · have hQQ := transpose_mul_meanMatrix_apply (L := n) (N := N) (ι := ι) l.site l'.site
    simp only [meanMatrix] at hQQ
    rw [hQQ]
    split_ifs with hb
    · have hdist := torusDist_le_of_torusBlockIndex_eq hb.symm
      have h1 := one_le_exp_mul_exp_neg_of_le (n := n) hδ (R := Fintype.card ι)
        (t := torusDist l.site l'.site) (by nlinarith)
      rw [abs_of_nonneg (by simp only [meanWeight]; positivity), meanWeight]
      calc a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2 * (((n : ℝ) ^ Fintype.card ι)⁻¹ ^ 2)
          = a / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) * 1 := by field_simp
        _ ≤ a / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) *
            (Real.exp (δ * Fintype.card ι) * Real.exp (-(δ / n * torusDist l.site l'.site))) := by
          gcongr
        _ = _ := by ring
    · rw [mul_zero, abs_zero]
      positivity
  · rw [mul_zero, abs_zero]
    positivity

variable (ι) in
/-- **The entries of the difference** `linkDiag (∇ᵀ∇ + w Q′ᵀQ′) - 𝒜` decay at the block scale
with amplitude `ℓ^{-2-d}`, uniformly in the level: `|·(l, l')| ≤ C ℓ^{-2-d} e^{-δ d(l, l') / ℓ}`,
`ℓ = L^k`. -/
theorem exists_abs_linkDiag_meanForm_sub_lineLandauForm_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l l' : LatticeLink (ι → ZMod (L ^ k * N)) ι),
      |(linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))) -
          lineLandauForm ι (L ^ k) N a) l l'| ≤
        C / (((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ k) ^ Fintype.card ι) *
          Real.exp (-(δ / (L : ℝ) ^ k * torusDist l.site l'.site)) := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ :=
    exists_abs_gradient_mul_inv_meanForm_mul_transpose_apply_le ι hL hLo ha
  obtain ⟨B₂, δ₂, hB₂, hδ₂, h₂⟩ := exists_abs_inv_siteAverage_inv_meanForm_sq_apply_le ι hL hLo ha
  set δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  set T₁ := (2 / (1 - Real.exp (-(δ₀ / 2)))) ^ Fintype.card ι
  set T₂ := (2 / (1 - Real.exp (-(δ₀ / 2 / 2)))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := (torusExpSum_pos (Fintype.card ι) (half_pos hδ₀)).le
  have hT₂ : 0 ≤ T₂ := (torusExpSum_pos (Fintype.card ι) (half_pos (half_pos hδ₀))).le
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set δ := min (δ₀ / 2 / 2) 1
  have hδ : 0 < δ := lt_min (half_pos (half_pos hδ₀)) one_pos
  have hδ4 : δ ≤ δ₀ / 2 / 2 := min_le_left _ _
  set C₁ := B₁ ^ 2 * B₂ * T₁ * T₂ * Real.exp (δ₀ / 2 / 2 * d)
  set C₂ := a * Real.exp (δ * d)
  set C₃ := a * Real.exp (δ * (2 * (d + 1)))
  refine ⟨C₁ + C₂ + C₃, δ, by positivity, hδ, fun k N _ l l' ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set D := LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1))
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  set Q' := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set P := D * G * Q'ᵀ
  set Kinv := (Q' * G * G * Q'ᵀ)⁻¹
  set E := Real.exp (-(δ / ℓ * torusDist l.site l'.site))
  have hE : 0 < E := Real.exp_pos _
  have hdecomp := linkDiag_meanForm_sub_lineLandauForm (n := L ^ k) (N := N) (ι := ι) ha
  rw [hdecomp, Matrix.sub_apply, Matrix.add_apply]
  -- the Landau part
  have hV : |(P * Kinv * Pᵀ) l l'| ≤ C₁ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := by
    have hexp : ∀ z z', |P l z| * |Kinv z z'| * |P l' z'| ≤
        B₁ ^ 2 * B₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) *
          (Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N l.site) z)) *
            Real.exp (-(δ₀ * torusDist z z')) *
            Real.exp (-(δ₀ * torusDist z' (torusBlockIndex (L ^ k) N l'.site)))) := by
      intro z z'
      have e1 := (h₁ k N l z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) (torusDist_nonneg' _ _)))) (by positivity))
      have e2 := (h₂ k N z z').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) (torusDist_nonneg' _ _)))) (by positivity))
      have e3 := (h₁ k N l' z').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) (torusDist_nonneg' _ _)))) (by positivity))
      rw [torusDist_comm _ z'] at e3
      calc |P l z| * |Kinv z z'| * |P l' z'|
          ≤ (B₁ * ℓ / ℓ ^ Fintype.card ι *
              Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N l.site) z))) *
            (B₂ * ℓ ^ Fintype.card ι / ℓ ^ 4 * Real.exp (-(δ₀ * torusDist z z'))) *
            (B₁ * ℓ / ℓ ^ Fintype.card ι *
              Real.exp (-(δ₀ * torusDist z' (torusBlockIndex (L ^ k) N l'.site)))) := by
            gcongr
        _ = _ := by field_simp
    have hsum := sum_sum_exp_neg_mul_torusDist_le (ι := ι) hδ₀
      (torusBlockIndex (L ^ k) N l.site) (torusBlockIndex (L ^ k) N l'.site)
    have hconv := exp_neg_mul_torusDist_torusBlockIndex_le (n := L ^ k) (N := N)
      (half_pos (half_pos hδ₀)).le l.site l'.site
    rw [hcast] at hconv
    have hEδ : Real.exp (-(δ₀ / 2 / 2 / ℓ * torusDist l.site l'.site)) ≤ E := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ4 hℓ.le)
        (torusDist_nonneg' _ _)
    have hentry : (P * Kinv * Pᵀ) l l' = ∑ z', ∑ z, P l z * Kinv z z' * P l' z' := by
      simp only [mul_apply, transpose_apply, sum_mul]
    rw [hentry]
    calc |∑ z', ∑ z, P l z * Kinv z z' * P l' z'|
        ≤ ∑ z', ∑ z, |P l z| * |Kinv z z'| * |P l' z'| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z' _ ↦ ?_)
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_))
          rw [abs_mul, abs_mul]
      _ ≤ ∑ z', ∑ z, B₁ ^ 2 * B₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) *
            (Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N l.site) z)) *
              Real.exp (-(δ₀ * torusDist z z')) *
              Real.exp (-(δ₀ * torusDist z' (torusBlockIndex (L ^ k) N l'.site)))) :=
          sum_le_sum fun z' _ ↦ sum_le_sum fun z _ ↦ hexp z z'
      _ = B₁ ^ 2 * B₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) *
            ∑ z, ∑ z', Real.exp (-(δ₀ * torusDist (torusBlockIndex (L ^ k) N l.site) z)) *
              Real.exp (-(δ₀ * torusDist z z')) *
              Real.exp (-(δ₀ * torusDist z' (torusBlockIndex (L ^ k) N l'.site))) := by
          rw [sum_comm, mul_sum]
          simp only [mul_sum]
      _ ≤ B₁ ^ 2 * B₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * (T₁ * T₂ *
            (Real.exp (δ₀ / 2 / 2 * d) *
              Real.exp (-(δ₀ / 2 / 2 / ℓ * torusDist l.site l'.site)))) := by
          gcongr
          exact hsum.trans (mul_le_mul_of_nonneg_left hconv (mul_nonneg hT₁ hT₂))
      _ ≤ B₁ ^ 2 * B₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * (T₁ * T₂ *
            (Real.exp (δ₀ / 2 / 2 * d) * E)) := by gcongr
      _ = C₁ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := by simp only [C₁]; ring
  -- the block-mean part
  have hM : |(meanWeight ι a (L ^ k) • linkDiag ι (Q'ᵀ * Q')) l l'| ≤
      C₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := by
    have h := abs_meanWeight_smul_linkDiag_apply_le (n := L ^ k) (N := N) ha.le hδ.le l l'
    rw [hcast] at h
    exact h.trans (le_of_eq (by simp only [C₂, E, d]))
  -- the line part
  have hQ : |((a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) • (Qᵀ * Q)) l l'| ≤
      C₃ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, hcast]
    by_cases h0 : (Qᵀ * Q) l l' = 0
    · rw [h0, abs_zero, mul_zero]
      positivity
    have hdist := torusDist_le_of_transpose_mul_torusLineAverage_ne_zero h0
    have h1 := one_le_exp_mul_exp_neg_of_le (n := L ^ k) hδ.le (R := 2 * (d + 1))
      (t := torusDist l.site l'.site) (by rw [hcast] at hdist ⊢; nlinarith)
    rw [hcast] at h1
    have hQQ := toMatrix'_torusLineAverage_transpose_mul_apply_le (n := L ^ k) (N := N) l l'
    rw [hcast] at hQQ
    rw [abs_of_nonneg (by positivity)]
    calc a * ℓ ^ Fintype.card ι / ℓ ^ 4 * |(Qᵀ * Q) l l'|
        ≤ a * ℓ ^ Fintype.card ι / ℓ ^ 4 * (ℓ / ℓ ^ Fintype.card ι) ^ 2 := by gcongr
      _ = a / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * 1 := by field_simp
      _ ≤ a / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * (Real.exp (δ * (2 * (d + 1))) * E) := by gcongr
      _ = C₃ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := by simp only [C₃]; ring
  calc |(P * Kinv * Pᵀ) l l' + (meanWeight ι a (L ^ k) • linkDiag ι (Q'ᵀ * Q')) l l' -
        ((a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) • (Qᵀ * Q)) l l'|
      ≤ |(P * Kinv * Pᵀ) l l'| + |(meanWeight ι a (L ^ k) • linkDiag ι (Q'ᵀ * Q')) l l'| +
        |((a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) • (Qᵀ * Q)) l l'| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ C₁ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E + C₂ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E +
        C₃ / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * E := add_le_add (add_le_add hV hM) hQ
    _ = _ := by ring

variable (ι) in
/-- **The Landau form is the componentwise Laplacian up to block-scale terms**:
`|(𝒜 - linkDiag (∇ᵀ∇))(l, l')| ≤ C ℓ^{-2-d} e^{-δ d(l, l') / ℓ}`, `ℓ = L^k`, uniformly in the
level. -/
theorem exists_abs_lineLandauForm_sub_linkDiag_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l l' : LatticeLink (ι → ZMod (L ^ k * N)) ι),
      |(lineLandauForm ι (L ^ k) N a - linkDiag ι
          ((LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1)))ᵀ *
            LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
              (Pi.single · 1)))) l l'| ≤
        C / (((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ k) ^ Fintype.card ι) *
          Real.exp (-(δ / (L : ℝ) ^ k * torusDist l.site l'.site)) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_abs_linkDiag_meanForm_sub_lineLandauForm_apply_le ι hL hLo ha
  refine ⟨C + a * Real.exp (δ * Fintype.card ι), δ, by positivity, hδ, fun k N _ l l' ↦ ?_⟩
  have hcast : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := by push_cast; rfl
  set D := LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1))
  set Q' := LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N)
  have hsplit : linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))) =
      linkDiag ι (Dᵀ * D) + meanWeight ι a (L ^ k) • linkDiag ι (Q'ᵀ * Q') := by
    rw [← linkDiag_smul, ← linkDiag_add]
    rfl
  have he : lineLandauForm ι (L ^ k) N a - linkDiag ι (Dᵀ * D) =
      meanWeight ι a (L ^ k) • linkDiag ι (Q'ᵀ * Q') -
        (linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))) -
          lineLandauForm ι (L ^ k) N a) := by
    rw [hsplit]
    abel
  have hM := abs_meanWeight_smul_linkDiag_apply_le (n := L ^ k) (N := N) ha.le hδ.le l l'
  rw [hcast] at hM
  rw [he, Matrix.sub_apply]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ a * Real.exp (δ * Fintype.card ι) /
          (((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ k) ^ Fintype.card ι) *
          Real.exp (-(δ / (L : ℝ) ^ k * torusDist l.site l'.site)) +
        C / (((L : ℝ) ^ k) ^ 2 * ((L : ℝ) ^ k) ^ Fintype.card ι) *
          Real.exp (-(δ / (L : ℝ) ^ k * torusDist l.site l'.site)) := add_le_add hM (h k N l l')
    _ = _ := by ring

end DiffEntries

end LatticeGauge.Abelian
