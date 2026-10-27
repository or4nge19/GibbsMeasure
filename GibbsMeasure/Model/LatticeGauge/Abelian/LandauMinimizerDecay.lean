/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauGreenPointwise

/-!
# The Landau minimiser and the constrained Green function of block means, uniformly in the level

On the fine torus `(ℤ/L^k N)^ι` (`d = #ι`, `L` odd, `L ≥ 3`) with blocks of side `ℓ = L^k`, the
straight-line average `Q` (`torusLineAverage`) and the Landau form `𝒜` (`lineLandauForm`), let

* `P = Q 𝒜⁻¹ Qᵀ` (the coarse propagator, T. Bałaban, CMP 99 (1985), 389, (3.126)–(3.132) at
  `U = 1`, one layer);
* `H = 𝒜⁻¹ Qᵀ P⁻¹ = Matrix.constrainedMinimizer 𝒜⁻¹ Q` (the Landau minimiser, (3.126));
* `𝔊 = (1 - H Q) 𝒜⁻¹ = 𝒜⁻¹ - 𝒜⁻¹ Qᵀ P⁻¹ Q 𝒜⁻¹` (the Green function of the constrained problem,
  the compression of `𝒜⁻¹` to `ker Q`).

Then `Q H = 1` (`mul_constrainedMinimizer_inv_lineLandauForm`), `Q 𝔊 = 0`
(`mul_one_sub_constrainedMinimizer_mul_inv_lineLandauForm`), and, with constants depending on `d`,
`L` and `a` only:

* `exists_abs_inv_lineLandauForm_mul_transpose_apply_le`:
  `|(𝒜⁻¹ Qᵀ)(l, c)| ≤ B ℓ^{3-d} e^{-δ d(⌊l⌋, c)}`;
* `exists_abs_lineLandauCoarse_apply_le`: `|P(c, c')| ≤ B ℓ^{4-d} e^{-δ d(c, c')}`;
* `exists_abs_inv_lineLandauCoarse_apply_le`: **(3.132) at `U = 1`**,
  `|P⁻¹(c, c')| ≤ B ℓ^{d-4} e^{-δ d(c, c')}`, from the lower bound `γ ℓ^{4-d}` of `P`
  (`landauPropagatorConst_mul_le`, CMP 95 (1.100)) and `Matrix.abs_inv_apply_le_of_decay`;
* `exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le`:
  `|H(l, c)| ≤ B ℓ^{-1} e^{-δ d(⌊l⌋, c)}`;
* `exists_abs_one_sub_constrainedMinimizer_mul_inv_lineLandauForm_mulVec_le_of_block`: `𝔊` has
  the block form `|(𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` of `𝒜⁻¹`.

These are the bounds of the operators `H` and `𝔊` of CMP 99 (3.126) and (3.153) at `U = 1` for
one layer of blocks, in the units of the fine lattice.

**Not here:** the derivative bounds (`|∇ H B|`, `|∇ 𝔊 f|`, the curl-aware norm), several layers
(CMP 96 (1984), 223, Sect. A: local inverses on cubes of side `4M` meeting at most two layers),
and `U ≠ 1`.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### Rows and support of the straight-line average -/

section LineRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

/-- Each site starts one line in each direction through a given step. -/
theorem sum_lineHit_link (μ : ι) (j : ℕ) (x : ι → ZMod (n * N)) :
    ∑ l, lineHit n N l μ j x = 1 := by
  unfold lineHit
  rw [sum_ite_eq]
  simp

/-- **The row sums of the straight-line average**: `∑_l Q(c, l) = n`. -/
theorem sum_toMatrix'_torusLineAverage_apply_row (c : LatticeLink (ι → ZMod N) ι) :
    ∑ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l = n := by
  simp only [toMatrix'_torusLineAverage_apply_eq]
  rw [sum_comm]
  have h : ∀ m ∈ blockOffsets n, ∑ l : LatticeLink (ι → ZMod (n * N)) ι,
      ((n : ℝ) ^ Fintype.card ι)⁻¹ * ∑ j ∈ range n,
        lineHit n N l c.dir j (torusBlockCenter n N c.site + ∑ ν, m ν • Pi.single ν 1) =
      ((n : ℝ) ^ Fintype.card ι)⁻¹ * n := fun m _ ↦ by
    rw [← mul_sum, sum_comm]
    simp only [sum_lineHit_link, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl h, sum_const, card_blockOffsets, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  push_cast
  field_simp

/-- The straight-line average at `c` reads links based within `2 d + 1` blocks of `c`. -/
theorem torusDist_linkBlock_le_of_toMatrix'_torusLineAverage_apply_ne_zero
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (n * N)) ι}
    (h : LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l ≠ 0) :
    torusDist (linkBlock n N l) c.site ≤ 2 * Fintype.card ι + 1 := by
  have h1 := torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero h
  have h2 := mul_torusDist_torusBlockIndex_le (n := n) (N := N) (torusBlockCenter n N c.site)
    l.site
  rw [torusBlockIndex_torusBlockCenter] at h2
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [linkBlock, torusDist_comm]
  have h3 : (n : ℝ) * torusDist c.site (torusBlockIndex n N l.site) ≤
      (n : ℝ) * (2 * Fintype.card ι + 1) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn

/-- The entries of the straight-line average in a coarse decaying form:
`|Q(c, l)| ≤ n^{1-d} e^{δ (2d + 1)} e^{-δ d(⌊l⌋, c)}` for `δ ≥ 0`. -/
theorem abs_toMatrix'_torusLineAverage_apply_le_exp {δ : ℝ} (hδ : 0 ≤ δ)
    (c : LatticeLink (ι → ZMod N) ι) (l : LatticeLink (ι → ZMod (n * N)) ι) :
    |LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l| ≤
      (n : ℝ) / (n : ℝ) ^ Fintype.card ι * Real.exp (δ * (2 * Fintype.card ι + 1)) *
        Real.exp (-(δ * torusDist (linkBlock n N l) c.site)) := by
  by_cases h0 : LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l = 0
  · rw [h0, abs_zero]
    positivity
  have hd := torusDist_linkBlock_le_of_toMatrix'_torusLineAverage_apply_ne_zero h0
  rw [abs_of_nonneg (toMatrix'_torusLineAverage_apply_nonneg c l)]
  have h1 : 1 ≤ Real.exp (δ * (2 * Fintype.card ι + 1)) *
      Real.exp (-(δ * torusDist (linkBlock n N l) c.site)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hd hδ])
  calc LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) c l
      ≤ (n : ℝ) / (n : ℝ) ^ Fintype.card ι * 1 := by
        rw [mul_one]
        exact toMatrix'_torusLineAverage_apply_le c l
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- Sums over the coarse links are `d` times sums over the coarse sites. -/
theorem sum_latticeLink_site (F : (ι → ZMod N) → ℝ) :
    ∑ c : LatticeLink (ι → ZMod N) ι, F c.site = Fintype.card ι * ∑ z, F z := by
  rw [sum_latticeLink_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]

end LineRows

/-! ### The coarse propagator, the minimiser and the constrained Green function -/

section Minimizer

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The block indicators of the lines under `𝒜⁻¹`**: `|(𝒜⁻¹ Qᵀ)(l, c)| ≤ B ℓ^{3-d}
e^{-δ d(⌊l⌋, c)}`, `ℓ = L^k`, uniformly in `k` and `N`. -/
theorem exists_abs_inv_lineLandauForm_mul_transpose_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) (c : LatticeLink (ι → ZMod N) ι),
      |((lineLandauForm ι (L ^ k) N a)⁻¹ *
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))ᵀ) l c| ≤
        B * ((L : ℝ) ^ k) ^ 3 / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) c.site)) := by
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_lineLandauForm_mulVec_le_of_block ι hL hLo ha
  set E := Real.exp (δ₃ * (2 * Fintype.card ι + 1))
  set T := (2 / (1 - Real.exp (-(δ₃ / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ (half_pos hδ₃)).le
  refine ⟨B₃ * E * T, δ₃ / 2, by positivity, half_pos hδ₃, fun k N _ l c ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  have hcol : ((lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ) l c =
      ((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ fun l' ↦ Q c l') l := by
    rw [mul_apply, mulVec, dotProduct]
    rfl
  have hQc : ∀ l', |Q c l'| ≤ ℓ / ℓ ^ Fintype.card ι * E *
      Real.exp (-(δ₃ * torusDist (linkBlock (L ^ k) N l') c.site)) := fun l' ↦ by
    have h := abs_toMatrix'_torusLineAverage_apply_le_exp (n := L ^ k) (N := N) hδ₃.le c l'
    rw [hcast] at h
    exact h
  have hG : ∀ (z : ι → ZMod N) (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ j, f j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |f j| ≤ m) →
      ∀ i, |((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) i| ≤
        (B₃ * ℓ ^ 2) * Real.exp (-(δ₃ * torusDist (linkBlock (L ^ k) N i) z)) * m :=
    fun z f m hf hm i ↦ h₃ k N z f m hf hm i
  have h := abs_mulVec_le_of_block_of_coarse hδ₃ (by positivity) (by positivity) hG c.site _
    hQc l
  rw [hcol]
  refine h.trans (le_of_eq ?_)
  simp only [T, ℓ]
  field_simp

variable (ι) in
/-- **The entries of the coarse propagator** `P = Q 𝒜⁻¹ Qᵀ`:
`|P(c, c')| ≤ B ℓ^{4-d} e^{-δ d(c, c')}`, uniformly in `k` and `N`. -/
theorem exists_abs_lineLandauCoarse_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (c c' : LatticeLink (ι → ZMod N) ι),
      |(LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N) *
          (lineLandauForm ι (L ^ k) N a)⁻¹ *
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))ᵀ) c c'| ≤
        B * ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι *
          Real.exp (-(δ * torusDist c.site c'.site)) := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_lineLandauForm_mul_transpose_apply_le ι hL hLo ha
  set E := Real.exp (δ₁ * (2 * Fintype.card ι + 1))
  refine ⟨B₁ * E, δ₁, by positivity, hδ₁, fun k N _ c c' ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  set M := (lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ
  have he : (Q * (lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ) c c' = ∑ l, Q c l * M l c' := by
    rw [Matrix.mul_assoc, mul_apply]
  have hterm : ∀ l, |Q c l * M l c'| ≤
      Q c l * (B₁ * ℓ ^ 3 / ℓ ^ Fintype.card ι * E * Real.exp (-(δ₁ * torusDist c.site c'.site))) :=
    fun l ↦ by
      by_cases h0 : Q c l = 0
      · simp [h0]
      rw [abs_mul, abs_of_nonneg (toMatrix'_torusLineAverage_apply_nonneg c l)]
      refine mul_le_mul_of_nonneg_left ((h₁ k N l c').trans ?_)
        (toMatrix'_torusLineAverage_apply_nonneg c l)
      have hd := torusDist_linkBlock_le_of_toMatrix'_torusLineAverage_apply_ne_zero h0
      have htri : torusDist c.site c'.site ≤
          torusDist (linkBlock (L ^ k) N l) c.site + torusDist (linkBlock (L ^ k) N l) c'.site := by
        have := torusDist_triangle c.site (linkBlock (L ^ k) N l) c'.site
        rwa [torusDist_comm c.site (linkBlock (L ^ k) N l)] at this
      rw [mul_assoc (B₁ * ℓ ^ 3 / ℓ ^ Fintype.card ι)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left htri hδ₁.le, mul_le_mul_of_nonneg_left hd hδ₁.le]
  rw [he]
  calc |∑ l, Q c l * M l c'| ≤ ∑ l, |Q c l * M l c'| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, Q c l * (B₁ * ℓ ^ 3 / ℓ ^ Fintype.card ι * E *
          Real.exp (-(δ₁ * torusDist c.site c'.site))) := sum_le_sum fun l _ ↦ hterm l
    _ = ℓ * (B₁ * ℓ ^ 3 / ℓ ^ Fintype.card ι * E *
          Real.exp (-(δ₁ * torusDist c.site c'.site))) := by
        rw [← sum_mul, sum_toMatrix'_torusLineAverage_apply_row, hcast]
    _ = _ := by ring

variable (ι) in
/-- **The lower bound of the coarse propagator** (CMP 95 (1.100)–(1.101), uniformly in `k`):
`γ ℓ^{4-d} ‖b‖² ≤ ⟨b, P b⟩`, `γ = landauPropagatorConst ι a`. -/
theorem landauPropagatorConst_mul_le_lineLandauCoarse {a : ℝ} (ha : 0 < a) {n N : ℕ}
    [NeZero n] [NeZero N] (b : LatticeLink (ι → ZMod N) ι → ℝ) :
    landauPropagatorConst ι a * (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι * (b ⬝ᵥ b) ≤
      b ⬝ᵥ ((LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) *
        (lineLandauForm ι n N a)⁻¹ *
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ) *ᵥ b) := by
  have h := landauPropagatorConst_mul_le (ℓ := n) (N := N) (ι := ι) ha b
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 4 := by positivity
  set X := b ⬝ᵥ ((LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) *
    (lineLandauForm ι n N a)⁻¹ * (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ) *ᵥ b)
  have h' : landauPropagatorConst ι a * (b ⬝ᵥ b) ≤ (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 4 * X :=
    h
  calc landauPropagatorConst ι a * (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι * (b ⬝ᵥ b)
      = (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι * (landauPropagatorConst ι a * (b ⬝ᵥ b)) := by
        ring
    _ ≤ (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι *
          ((n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 4 * X) := by gcongr
    _ = X := by field_simp

variable (ι) in
/-- **(3.132) at `U = 1`, one layer**: the inverse of the coarse propagator decays,
`|P⁻¹(c, c')| ≤ B ℓ^{d-4} e^{-δ d(c, c')}`, uniformly in `k` and `N`. -/
theorem exists_abs_inv_lineLandauCoarse_apply_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (c c' : LatticeLink (ι → ZMod N) ι),
      |(LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N) *
          (lineLandauForm ι (L ^ k) N a)⁻¹ *
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))ᵀ)⁻¹ c c'| ≤
        B * ((L : ℝ) ^ k) ^ Fintype.card ι / ((L : ℝ) ^ k) ^ 4 *
          Real.exp (-(δ * torusDist c.site c'.site)) := by
  classical
  obtain ⟨B₂, δ₂, hB₂, hδ₂, h₂⟩ := exists_abs_lineLandauCoarse_apply_le ι hL hLo ha
  set γ := landauPropagatorConst ι a
  have hγ : 0 < γ := landauPropagatorConst_pos ι ha
  set R := B₂ / γ
  have hR : 0 ≤ R := by positivity
  set S₀ := Fintype.card ι * (2 / (1 - Real.exp (-(δ₂ / 2)))) ^ Fintype.card ι
  have hS₀ : 0 ≤ S₀ := by
    have := torusExpSum_pos (Fintype.card ι) (half_pos hδ₂)
    positivity
  refine ⟨2 / γ, δ₂ / 4 * min 1 (2 * (R * S₀ + 1))⁻¹, by positivity,
    mul_pos (by positivity) (lt_min one_pos (by positivity)), fun k N _ c c' ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  set P := Q * (lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ
  have ha' : 0 < a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4 := by
    rw [hcast]
    positivity
  have h𝒜 := (isAveragedComplex_torusLineAverage (ι := ι) (L := L ^ k) (N := N)).posDef_landauFormOf
    ha'
  have hsymm : P.IsSymm := by
    have hs : ((lineLandauForm ι (L ^ k) N a)⁻¹)ᵀ = (lineLandauForm ι (L ^ k) N a)⁻¹ :=
      PosDef.isSymm_inv h𝒜
    rw [IsSymm]
    simp only [P, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
  set c₀ := γ * ℓ ^ 4 / ℓ ^ Fintype.card ι
  have hc₀ : 0 < c₀ := by positivity
  have hlow : ∀ v, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦ by
    have h := landauPropagatorConst_mul_le_lineLandauCoarse ι ha (n := L ^ k) (N := N) v
    rw [hcast] at h
    exact h
  have hent : ∀ x y : LatticeLink (ι → ZMod N) ι, |P x y| ≤
      R * c₀ * Real.exp (-(δ₂ * torusDist x.site y.site)) := fun x y ↦ by
    refine (h₂ k N x y).trans (le_of_eq ?_)
    simp only [R, c₀, ℓ]
    field_simp
  have hsum : ∀ x : LatticeLink (ι → ZMod N) ι,
      ∑ y : LatticeLink (ι → ZMod N) ι, Real.exp (-(δ₂ / 2 * torusDist x.site y.site)) ≤ S₀ :=
    fun x ↦ by
      rw [sum_latticeLink_site (fun z ↦ Real.exp (-(δ₂ / 2 * torusDist x.site z)))]
      exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le _ (half_pos hδ₂))
        (Nat.cast_nonneg _)
  have h := Matrix.abs_inv_apply_le_of_decay hsymm (δ := fun x y ↦ torusDist x.site y.site)
    (fun x y ↦ torusDist_nonneg' _ _) (fun x y ↦ torusDist_comm _ _)
    (fun x y z ↦ torusDist_triangle _ _ _) (fun x ↦ torusDist_self _) hc₀ hR hδ₂ hS₀ hlow hent
    hsum c c'
  refine h.trans (le_of_eq ?_)
  simp only [c₀, ℓ]
  field_simp

variable (ι) in
/-- The coarse propagator is invertible. -/
theorem isUnit_det_lineLandauCoarse {a : ℝ} (ha : 0 < a) {n N : ℕ} [NeZero n] [NeZero N] :
    IsUnit (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) *
      (lineLandauForm ι n N a)⁻¹ * (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N))ᵀ).det := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hγ := landauPropagatorConst_pos ι ha
  refine (isUnit_iff_isUnit_det _).1 (Matrix.isUnit_of_sum_mul_norm_sq_le (𝕜 := ℝ)
    (Γ := fun _ ↦ landauPropagatorConst ι a * (n : ℝ) ^ 4 / (n : ℝ) ^ Fintype.card ι)
    (fun _ ↦ by positivity) fun v ↦ ?_)
  have h := landauPropagatorConst_mul_le_lineLandauCoarse ι ha (n := n) (N := N) v
  simp only [Real.norm_eq_abs, sq_abs, star_trivial, RCLike.re_to_real]
  rw [← mul_sum]
  have hvv : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp [dotProduct, sq]
  rw [← hvv]
  exact h

variable (ι) in
/-- **The Landau minimiser is a right inverse of the average**: `Q H = 1`. -/
theorem mul_constrainedMinimizer_inv_lineLandauForm {a : ℝ} (ha : 0 < a) {n N : ℕ} [NeZero n]
    [NeZero N] :
    LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) *
      constrainedMinimizer (lineLandauForm ι n N a)⁻¹
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) = 1 :=
  mul_constrainedMinimizer (isUnit_det_lineLandauCoarse ι ha)

variable (ι) in
/-- **The constrained Green function has values in `ker Q`**: `Q (1 - H Q) 𝒜⁻¹ = 0`. -/
theorem mul_one_sub_constrainedMinimizer_mul_inv_lineLandauForm {a : ℝ} (ha : 0 < a) {n N : ℕ}
    [NeZero n] [NeZero N] :
    LinearMap.toMatrix' (torusLineAverage (ι := ι) n N) *
      ((1 - constrainedMinimizer (lineLandauForm ι n N a)⁻¹
        (LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) *
          LinearMap.toMatrix' (torusLineAverage (ι := ι) n N)) * (lineLandauForm ι n N a)⁻¹) =
      0 := by
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    mul_constrainedMinimizer_inv_lineLandauForm ι ha, Matrix.one_mul, sub_self, Matrix.zero_mul]

variable (ι) in
/-- **The Landau minimiser decays at the block scale** (CMP 99 (3.126) at `U = 1`, one layer):
`|H(l, c)| ≤ B ℓ^{-1} e^{-δ d(⌊l⌋, c)}`, `H = constrainedMinimizer 𝒜⁻¹ Q`, uniformly in `k`
and `N`. -/
theorem exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (l : LatticeLink (ι → ZMod (L ^ k * N)) ι) (c : LatticeLink (ι → ZMod N) ι),
      |constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) l c| ≤
        B / (L : ℝ) ^ k * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) c.site)) := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_lineLandauForm_mul_transpose_apply_le ι hL hLo ha
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_lineLandauCoarse_apply_le ι hL hLo ha
  set δ₀ := min δ₁ δ₃
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₃
  set T := (2 / (1 - Real.exp (-(δ₀ / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ (half_pos hδ₀)).le
  refine ⟨B₁ * B₃ * Fintype.card ι * T, δ₀ / 2, by positivity, half_pos hδ₀,
    fun k N _ l c ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  set M := (lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ
  set Pinv := (Q * (lineLandauForm ι (L ^ k) N a)⁻¹ * Qᵀ)⁻¹
  have he : constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹ Q l c =
      ∑ c', M l c' * Pinv c' c := by
    rw [constrainedMinimizer, mul_apply]
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  have hterm : ∀ c', |M l c' * Pinv c' c| ≤ B₁ * B₃ / ℓ *
      (Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c'.site)) *
        Real.exp (-(δ₀ * torusDist c'.site c.site))) := fun c' ↦ by
    rw [abs_mul]
    calc |M l c'| * |Pinv c' c|
        ≤ (B₁ * ℓ ^ 3 / ℓ ^ Fintype.card ι *
            Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c'.site))) *
          (B₃ * ℓ ^ Fintype.card ι / ℓ ^ 4 * Real.exp (-(δ₀ * torusDist c'.site c.site))) := by
          refine mul_le_mul ((h₁ k N l c').trans ?_) ((h₃ k N c' c).trans ?_) (abs_nonneg _)
            (by positivity)
          · exact mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (min_le_left _ _))
              (by positivity)
          · exact mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (min_le_right _ _))
              (by positivity)
      _ = _ := by field_simp
  rw [he]
  calc |∑ c', M l c' * Pinv c' c| ≤ ∑ c', |M l c' * Pinv c' c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c' : LatticeLink (ι → ZMod N) ι, B₁ * B₃ / ℓ *
          (Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c'.site)) *
            Real.exp (-(δ₀ * torusDist c'.site c.site))) := sum_le_sum fun c' _ ↦ hterm c'
    _ = B₁ * B₃ / ℓ * (Fintype.card ι * ∑ z, Real.exp (-(δ₀ * torusDist
          (linkBlock (L ^ k) N l) z)) * Real.exp (-(δ₀ * torusDist z c.site))) := by
        rw [← mul_sum, sum_latticeLink_site (fun z ↦ Real.exp (-(δ₀ * torusDist
          (linkBlock (L ^ k) N l) z)) * Real.exp (-(δ₀ * torusDist z c.site)))]
    _ ≤ B₁ * B₃ / ℓ * (Fintype.card ι * (T *
          Real.exp (-(δ₀ / 2 * torusDist (linkBlock (L ^ k) N l) c.site)))) := by
        gcongr
        exact sum_exp_mul_exp_le hδ₀ _ _
    _ = _ := by ring

variable (ι) in
/-- **The constrained Green function has the block form** (CMP 99 (3.153) at `U = 1`, one layer):
`𝔊 = (1 - H Q) 𝒜⁻¹` satisfies `|(𝔊 f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` for `f` supported on the
links based in the block `z'` with `|f| ≤ m`, uniformly in `k` and `N`. -/
theorem exists_abs_one_sub_constrainedMinimizer_mul_inv_lineLandauForm_mulVec_le_of_block
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |(((1 - constrainedMinimizer (lineLandauForm ι (L ^ k) N a)⁻¹
          (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
            LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) *
            (lineLandauForm ι (L ^ k) N a)⁻¹) *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  obtain ⟨B₃, δ₃, hB₃, hδ₃, h₃⟩ := exists_abs_inv_lineLandauForm_mulVec_le_of_block ι hL hLo ha
  obtain ⟨BH, δH, hBH, hδH, hH⟩ :=
    exists_abs_constrainedMinimizer_inv_lineLandauForm_apply_le ι hL hLo ha
  set δ₀ := min δ₃ δH
  have hδ₀ : 0 < δ₀ := lt_min hδ₃ hδH
  set E := Real.exp (δ₀ * (2 * Fintype.card ι + 1))
  set T := (2 / (1 - Real.exp (-(δ₀ / 2)))) ^ Fintype.card ι
  have hT : 0 ≤ T := (torusExpSum_pos _ (half_pos hδ₀)).le
  set δf := min δ₃ (δ₀ / 2)
  refine ⟨B₃ + BH * B₃ * E * Fintype.card ι * T, δf, by positivity,
    lt_min hδ₃ (half_pos hδ₀), fun k N _ z' f m hf hm l ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm l)
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  set Q := LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)
  set A := (lineLandauForm ι (L ^ k) N a)⁻¹
  set H := constrainedMinimizer A Q
  set u := A *ᵥ f
  have hu : ∀ l', |u l'| ≤ B₃ * ℓ ^ 2 * Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l') z')) *
      m := fun l' ↦ (h₃ k N z' f m hf hm l').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (min_le_left _ _))
          (by positivity)) hm0)
  -- the coarse vector `Q 𝒜⁻¹ f`
  have hQu : ∀ c, |(Q *ᵥ u) c| ≤ ℓ * (B₃ * ℓ ^ 2 * E * m) *
      Real.exp (-(δ₀ * torusDist c.site z')) := fun c ↦ by
    have hterm : ∀ l', |Q c l' * u l'| ≤ Q c l' * (B₃ * ℓ ^ 2 * E * m *
        Real.exp (-(δ₀ * torusDist c.site z'))) := fun l' ↦ by
      by_cases h0 : Q c l' = 0
      · simp [h0]
      rw [abs_mul, abs_of_nonneg (toMatrix'_torusLineAverage_apply_nonneg c l')]
      refine mul_le_mul_of_nonneg_left ((hu l').trans ?_)
        (toMatrix'_torusLineAverage_apply_nonneg c l')
      have hd := torusDist_linkBlock_le_of_toMatrix'_torusLineAverage_apply_ne_zero h0
      have htri : torusDist c.site z' ≤
          torusDist (linkBlock (L ^ k) N l') c.site + torusDist (linkBlock (L ^ k) N l') z' := by
        have := torusDist_triangle c.site (linkBlock (L ^ k) N l') z'
        rwa [torusDist_comm c.site (linkBlock (L ^ k) N l')] at this
      have hexp' : Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l') z')) ≤
          E * Real.exp (-(δ₀ * torusDist c.site z')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left htri hδ₀.le, mul_le_mul_of_nonneg_left hd hδ₀.le]
      calc B₃ * ℓ ^ 2 * Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l') z')) * m
          ≤ B₃ * ℓ ^ 2 * (E * Real.exp (-(δ₀ * torusDist c.site z'))) * m := by gcongr
        _ = _ := by ring
    rw [mulVec, dotProduct]
    calc |∑ l', Q c l' * u l'| ≤ ∑ l', |Q c l' * u l'| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', Q c l' * (B₃ * ℓ ^ 2 * E * m * Real.exp (-(δ₀ * torusDist c.site z'))) :=
          sum_le_sum fun l' _ ↦ hterm l'
      _ = _ := by
          rw [← sum_mul, sum_toMatrix'_torusLineAverage_apply_row, hcast]
          ring
  -- the minimiser on it
  have hHQu : |(H *ᵥ (Q *ᵥ u)) l| ≤ BH * B₃ * E * Fintype.card ι * T * ℓ ^ 2 * m *
      Real.exp (-(δ₀ / 2 * torusDist (linkBlock (L ^ k) N l) z')) := by
    have hterm : ∀ c : LatticeLink (ι → ZMod N) ι, |H l c * (Q *ᵥ u) c| ≤
        BH * B₃ * E * ℓ ^ 2 * m * (Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c.site)) *
          Real.exp (-(δ₀ * torusDist c.site z'))) := fun c ↦ by
      rw [abs_mul]
      calc |H l c| * |(Q *ᵥ u) c|
          ≤ (BH / ℓ * Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c.site))) *
            (ℓ * (B₃ * ℓ ^ 2 * E * m) * Real.exp (-(δ₀ * torusDist c.site z'))) := by
            refine mul_le_mul ((hH k N l c).trans ?_) (hQu c) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (min_le_right _ _))
              (by positivity)
        _ = _ := by field_simp
    rw [mulVec, dotProduct]
    calc |∑ c, H l c * (Q *ᵥ u) c| ≤ ∑ c, |H l c * (Q *ᵥ u) c| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : LatticeLink (ι → ZMod N) ι, BH * B₃ * E * ℓ ^ 2 * m *
            (Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) c.site)) *
              Real.exp (-(δ₀ * torusDist c.site z'))) := sum_le_sum fun c _ ↦ hterm c
      _ = BH * B₃ * E * ℓ ^ 2 * m * (Fintype.card ι * ∑ z,
            Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) z)) *
              Real.exp (-(δ₀ * torusDist z z'))) := by
          rw [← mul_sum, sum_latticeLink_site (fun z ↦
            Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N l) z)) *
              Real.exp (-(δ₀ * torusDist z z')))]
      _ ≤ BH * B₃ * E * ℓ ^ 2 * m * (Fintype.card ι * (T *
            Real.exp (-(δ₀ / 2 * torusDist (linkBlock (L ^ k) N l) z')))) := by
          gcongr
          exact sum_exp_mul_exp_le hδ₀ _ _
      _ = _ := by ring
  -- assembly
  have hsplit : (((1 - H * Q) * A) *ᵥ f) l = u l - (H *ᵥ (Q *ᵥ u)) l := by
    simp only [u, Matrix.sub_mul, Matrix.one_mul, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      Pi.sub_apply]
  rw [hsplit]
  set D₀ := torusDist (linkBlock (L ^ k) N l) z'
  have hD₀ : 0 ≤ D₀ := torusDist_nonneg' _ _
  calc |u l - (H *ᵥ (Q *ᵥ u)) l| ≤ |u l| + |(H *ᵥ (Q *ᵥ u)) l| := abs_sub _ _
    _ ≤ B₃ * ℓ ^ 2 * Real.exp (-(δf * D₀)) * m +
        BH * B₃ * E * Fintype.card ι * T * ℓ ^ 2 * m * Real.exp (-(δf * D₀)) := by
        refine add_le_add ((h₃ k N z' f m hf hm l).trans ?_) (hHQu.trans ?_)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hexp _ hD₀ (min_le_left _ _)) (by positivity)) hm0
        · exact mul_le_mul_of_nonneg_left (hexp _ hD₀ (min_le_right _ _)) (by positivity)
    _ = _ := by ring

end Minimizer

end LatticeGauge.Abelian
