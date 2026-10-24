/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleComparison
public import GibbsMeasure.Model.LatticeGauge.TorusCutoff

/-!
# Pointwise bounds of the multiscale Green function at `U = 1`

The first two bounds of T. Bałaban, CMP 99 (1985) (3.42) at the trivial gauge field, **for every
sequence of domains**, including the sites whose neighbourhoods cross layers: for `λ` supported
on a cell `Δ(y')` with `|λ| ≤ m₀` and `x` of layer `j`,

  `|(G' λ)(x)| ≤ B (L^j)² e^{-δ ρ(x)} m₀`,  `|(∇ G' λ)(x)| ≤ B L^j e^{-δ ρ(x)} m₀`

(`exists_abs_inv_flatMultiscaleOperator_mulVec_le`), `G' = B⁻¹` the inverse of the flat
multiscale operator (`LatticeGauge.Multiscale.flatMultiscaleOperator`), `ρ` the layer distance to
the cell, with `B`, `δ` and the separation `ϱ₀` of the domains depending on `d`, `L` and `a`
only.

**Local comparison.** Near `x` of layer `m`, `ℓ = L^m`, compare `B` with the single-layer
operator `B_m` of blocks of side `ℓ` (`LatticeGauge.Multiscale.layerForm`), whose Green function
`G_m` has the pointwise bounds of one layer. With the smooth cutoff `χ` of width `ℓ` around `x`
(`LatticeGauge.torusCutoff`) and a row `K` of `G_m` or of its fine difference, the exact identity
(`dotProduct_layerForm_mulVec_mul_eq`)

  `⟨K, B_m (χ u)⟩ = ⟨K, χ f⟩ + ⟨Mᵀ K + K B₀χ, u⟩ - ⟨(K ∘ s + K ∘ t) ∇χ, ∇ u⟩`,

`u = B⁻¹ f`, `B₀ = ∇ᵀ∇`, `M = P_m χ - χ P` the mismatch of the cell penalties, pairs `u` and
`∇ u` with test functions supported near `x` of sizes `ℓ^{p-2-d}` and `ℓ^{p-1-d}`; the weighted
`L²` decay of `B⁻¹` and `∇ B⁻¹` (`exists_abs_dotProduct_inv_flatMultiscaleOperator_mulVec_le`)
bounds these pairings by `ℓ^{p-1-d/2} e^{-ε (ρ(x) - R₀ L)} (∑ f² ℓ²)^{1/2}`
(`abs_dotProduct_layerForm_mulVec_mul_le`). Under the separation of the domains only the layers
`m - 1, m, m + 1` meet the support of the test functions, so the cells there have side at most
`L ℓ` and weight at most `a L^{2+d} ℓ^{-2-d}`. The left side is `u(x)` for the row of `G_m` and
`u(x + e_μ) - u(x)` for the row of its difference (`χ = 1` near `x`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### The comparison identity -/

section Identity

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- `⟨K, ∇ᵀ∇ w⟩ = ⟨∇K, ∇w⟩`. -/
theorem dotProduct_gradientGram_mulVec (K w : (ι → ZMod n) → ℝ) :
    K ⬝ᵥ (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ w) =
      (torusGradient ι n *ᵥ K) ⬝ᵥ (torusGradient ι n *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **The comparison identity.** For `P`, `P'` the penalties of `B = B₀ + P` and
`B' = B₀ + P'`, `B₀ = ∇ᵀ∇`, every `K`, `χ`, `u`:
`⟨K, B' (χ u)⟩ = ⟨K, χ (B u)⟩ + ⟨Mᵀ K + K B₀ χ, u⟩ - ⟨(K ∘ s + K ∘ t) ∇χ, ∇ u⟩`,
`M = P' χ - χ P`. -/
theorem dotProduct_add_mulVec_mul_eq (P P' : Matrix (ι → ZMod n) (ι → ZMod n) ℝ)
    (K χ u : (ι → ZMod n) → ℝ) :
    K ⬝ᵥ (((torusGradient ι n)ᵀ * torusGradient ι n + P') *ᵥ fun z ↦ χ z * u z) =
      K ⬝ᵥ (fun z ↦ χ z * ((((torusGradient ι n)ᵀ * torusGradient ι n + P) *ᵥ u) z)) +
        (((P' * diagonal χ - diagonal χ * P)ᵀ *ᵥ K) +
          fun z ↦ K z * ((((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) z)) ⬝ᵥ u -
        (fun l : LatticeLink (ι → ZMod n) ι ↦ (K l.site + K (l.site + Pi.single l.dir 1)) *
          (torusGradient ι n *ᵥ χ) l) ⬝ᵥ (torusGradient ι n *ᵥ u) := by
  set D := torusGradient ι n
  -- the penalty part
  have hpen : K ⬝ᵥ (P' *ᵥ fun z ↦ χ z * u z) - K ⬝ᵥ (fun z ↦ χ z * (P *ᵥ u) z) =
      ((P' * diagonal χ - diagonal χ * P)ᵀ *ᵥ K) ⬝ᵥ u := by
    have hd : ∀ w, diagonal χ *ᵥ w = fun z ↦ χ z * w z := fun w ↦
      funext fun z ↦ mulVec_diagonal _ _ _
    rw [mulVec_transpose, ← dotProduct_mulVec, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
      ← mulVec_mulVec, hd, hd]
  -- the Laplacian part, bond by bond
  have hlap : K ⬝ᵥ ((Dᵀ * D) *ᵥ fun z ↦ χ z * u z) - K ⬝ᵥ (fun z ↦ χ z * ((Dᵀ * D) *ᵥ u) z) =
      (fun z ↦ K z * ((Dᵀ * D) *ᵥ χ) z) ⬝ᵥ u -
        (fun l : LatticeLink (ι → ZMod n) ι ↦ (K l.site + K (l.site + Pi.single l.dir 1)) *
          (D *ᵥ χ) l) ⬝ᵥ (D *ᵥ u) := by
    have e1 : K ⬝ᵥ (fun z ↦ χ z * ((Dᵀ * D) *ᵥ u) z) =
        (fun z ↦ χ z * K z) ⬝ᵥ ((Dᵀ * D) *ᵥ u) := by
      simp only [dotProduct]
      exact sum_congr rfl fun z _ ↦ by ring
    have e2 : (fun z ↦ K z * ((Dᵀ * D) *ᵥ χ) z) ⬝ᵥ u =
        (fun z ↦ K z * u z) ⬝ᵥ ((Dᵀ * D) *ᵥ χ) := by
      simp only [dotProduct]
      exact sum_congr rfl fun z _ ↦ by ring
    rw [e1, e2, dotProduct_gradientGram_mulVec, dotProduct_gradientGram_mulVec,
      dotProduct_gradientGram_mulVec]
    simp only [dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [D, torusGradient_mulVec]
    ring
  rw [add_mulVec, dotProduct_add, add_mulVec, add_dotProduct]
  have e3 : K ⬝ᵥ (fun z ↦ χ z * (((Dᵀ * D) *ᵥ u + P *ᵥ u) z)) =
      K ⬝ᵥ (fun z ↦ χ z * ((Dᵀ * D) *ᵥ u) z) + K ⬝ᵥ (fun z ↦ χ z * (P *ᵥ u) z) := by
    rw [← dotProduct_add]
    congr 1
    funext z
    simp only [Pi.add_apply]
    ring
  rw [e3]
  linarith [hpen, hlap]

end Identity

/-! ### The cutoff of the comparison -/

section Cutoff

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- `∇ᵀ∇ w = -∑_μ (w(z + e_μ) + w(z - e_μ) - 2 w(z))`. -/
theorem gradientGram_mulVec_apply (w : (ι → ZMod n) → ℝ) (z : ι → ZMod n) :
    (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ w) z =
      -∑ μ, (w (z + Pi.single μ 1) + w (z + Pi.single μ (-1)) - 2 * w z) := by
  rw [← mulVec_mulVec, torusGradient, transpose_toMatrix'_gradient_mulVec, divergence_apply,
    ← sum_neg_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [← torusGradient, torusGradient_mulVec, torusGradient_mulVec]
  simp only [sub_add_cancel]
  rw [show z - Pi.single μ 1 = z + Pi.single μ (-1) by rw [Pi.single_neg, sub_eq_add_neg]]
  ring

theorem torusDist_add_single_neg_le (z : ι → ZMod n) (μ : ι) :
    torusDist z (z + Pi.single μ (-1)) ≤ 1 := by
  have h := torusDist_add_single_le (z + Pi.single μ (-1)) μ
  rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, torusDist_comm] at h
  exact h

/-- The cutoff of the comparison around `x` at the scale `L^m`. -/
noncomputable abbrev comparisonCutoff (L : ℕ) (x : ι → ZMod n) (m : ℕ) (z : ι → ZMod n) : ℝ :=
  torusCutoff (L ^ m) (3 * L ^ m) x z

variable {x : ι → ZMod n} {L m : ℕ}

omit [LinearOrder ι] in
theorem comparisonCutoff_eq_one (hL : 0 < L) {z : ι → ZMod n}
    (hz : torusDist x z ≤ 2 * (L : ℝ) ^ m + 1) : comparisonCutoff L x m z = 1 := by
  refine torusCutoff_eq_one (pow_pos hL m) ?_
  have h1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ hL
  push_cast [Nat.cast_sub h1]
  linarith

omit [LinearOrder ι] in
theorem torusDist_le_of_comparisonCutoff_ne_zero {z : ι → ZMod n}
    (hz : comparisonCutoff L x m z ≠ 0) :
    torusDist x z ≤ 4 * Fintype.card ι * (L : ℝ) ^ m := by
  refine (torusDist_le_of_torusCutoff_ne_zero hz).trans ?_
  have : ((3 * L ^ m + (L ^ m - 1) : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ m := by
    have : 3 * L ^ m + (L ^ m - 1) ≤ 4 * L ^ m := by omega
    exact_mod_cast this
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

omit [NeZero n] in
theorem abs_comparisonCutoff_add_single_sub_le (hL : 0 < L) (z : ι → ZMod n) (μ : ι) :
    |comparisonCutoff L x m (z + Pi.single μ 1) - comparisonCutoff L x m z| ≤
      ((L : ℝ) ^ m)⁻¹ := by
  have := abs_torusCutoff_add_single_sub_le (pow_pos hL m) (3 * L ^ m) x z μ
  exact_mod_cast this

/-- The gradient of the cutoff lives on the shell `2 ℓ < |z - x| ≤ 4 d ℓ + 1`. -/
theorem lt_torusDist_of_gradient_comparisonCutoff_ne_zero (hL : 0 < L)
    {l : LatticeLink (ι → ZMod n) ι}
    (hl : (torusGradient ι n *ᵥ comparisonCutoff L x m) l ≠ 0) :
    2 * (L : ℝ) ^ m < torusDist x l.site ∧
      2 * (L : ℝ) ^ m - 1 < torusDist x (l.site + Pi.single l.dir 1) ∧
      torusDist x l.site ≤ 4 * Fintype.card ι * (L : ℝ) ^ m + 1 := by
  rw [torusGradient_mulVec] at hl
  have hstep := torusDist_add_single_le l.site l.dir
  have htri := torusDist_triangle x l.site (l.site + Pi.single l.dir 1)
  have htri' := torusDist_triangle x (l.site + Pi.single l.dir 1) l.site
  rw [torusDist_comm (l.site + Pi.single l.dir 1) l.site] at htri'
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    apply hl
    rw [comparisonCutoff_eq_one hL (by linarith), comparisonCutoff_eq_one hL (by linarith),
      sub_self]
  · by_contra hle
    push Not at hle
    apply hl
    rw [comparisonCutoff_eq_one hL (by linarith), comparisonCutoff_eq_one hL (by linarith),
      sub_self]
  · by_cases h0 : comparisonCutoff L x m l.site = 0
    · have h1 : comparisonCutoff L x m (l.site + Pi.single l.dir 1) ≠ 0 := by
        intro h1; apply hl; rw [h0, h1, sub_self]
      have := torusDist_le_of_comparisonCutoff_ne_zero h1
      linarith
    · have := torusDist_le_of_comparisonCutoff_ne_zero h0
      linarith

/-- The Laplacian of the cutoff lives on the shell `2 ℓ < |z - x| ≤ 4 d ℓ + 1`, and is at most
`2 d ℓ⁻²`. -/
theorem gradientGram_mulVec_comparisonCutoff (hL : 0 < L) (z : ι → ZMod n) :
    |(((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ comparisonCutoff L x m) z| ≤
        Fintype.card ι * (2 * (((L : ℝ) ^ m) ^ 2)⁻¹) ∧
      ((((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ comparisonCutoff L x m) z ≠ 0 →
        2 * (L : ℝ) ^ m < torusDist x z ∧
          torusDist x z ≤ 4 * Fintype.card ι * (L : ℝ) ^ m + 1) := by
  rw [gradientGram_mulVec_apply]
  refine ⟨?_, fun hz ↦ ⟨?_, ?_⟩⟩
  · rw [abs_neg]
    have := abs_sum_torusCutoff_second_le (pow_pos hL m) (3 * L ^ m) x z
    exact_mod_cast this
  · by_contra hle
    push Not at hle
    apply hz
    rw [neg_eq_zero]
    refine sum_eq_zero fun μ _ ↦ ?_
    have h1 := torusDist_add_single_le z μ
    have h2 := torusDist_add_single_neg_le z μ
    have t1 := torusDist_triangle x z (z + Pi.single μ 1)
    have t2 := torusDist_triangle x z (z + Pi.single μ (-1))
    rw [comparisonCutoff_eq_one hL (by linarith), comparisonCutoff_eq_one hL (by linarith),
      comparisonCutoff_eq_one hL (by linarith)]
    ring
  · by_contra hlt
    push Not at hlt
    apply hz
    rw [neg_eq_zero]
    refine sum_eq_zero fun μ _ ↦ ?_
    have h1 := torusDist_add_single_le z μ
    have h2 := torusDist_add_single_neg_le z μ
    have t1 := torusDist_triangle x (z + Pi.single μ 1) z
    have t2 := torusDist_triangle x (z + Pi.single μ (-1)) z
    rw [torusDist_comm (z + Pi.single μ 1) z] at t1
    rw [torusDist_comm (z + Pi.single μ (-1)) z] at t2
    have e : ∀ w, 4 * Fintype.card ι * (L : ℝ) ^ m < torusDist x w →
        comparisonCutoff L x m w = 0 := fun w hw ↦ by
      by_contra hne
      exact absurd (torusDist_le_of_comparisonCutoff_ne_zero hne) (not_le.2 hw)
    rw [e z (by linarith), e _ (by linarith), e _ (by linarith)]
    ring

end Cutoff

/-! ### Sums over a ball -/

section Sums

variable {ι : Type*} [Fintype ι] {X : Type*} [Fintype X]

omit [Fintype ι] in
/-- A function bounded by `B` and supported in `S` has `∑ g² w² ≤ #S B² W²` if `0 ≤ w ≤ W`
on `S`. -/
theorem sum_sq_mul_sq_le_of_support {g w : X → ℝ} {S : Finset X} {B W : ℝ}
    (hS : ∀ y, g y ≠ 0 → y ∈ S) (hg : ∀ y ∈ S, |g y| ≤ B) (hw : ∀ y ∈ S, 0 ≤ w y ∧ w y ≤ W) :
    ∑ y, g y ^ 2 * w y ^ 2 ≤ #S * (B ^ 2 * W ^ 2) := by
  rw [← sum_subset (subset_univ S) fun y _ hy ↦ by
    have : g y = 0 := by by_contra h; exact hy (hS y h)
    rw [this]; ring]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy ↦ ?_
  have h1 : g y ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg y hy) 2
  have h2 : w y ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (hw y hy).1 (hw y hy).2 2
  exact mul_le_mul h1 h2 (by positivity) ((sq_nonneg _).trans h1)

/-- A function on the links bounded by `B` whose support has initial sites in `S` has
`∑ h² ≤ d #S B²`. -/
theorem sum_link_sq_le_of_support {h : LatticeLink X ι → ℝ} {S : Finset X} {B : ℝ}
    (hS : ∀ l, h l ≠ 0 → l.site ∈ S) (hh : ∀ l, |h l| ≤ B) :
    ∑ l, h l ^ 2 ≤ Fintype.card ι * #S * B ^ 2 := by
  have e : ∑ l, h l ^ 2 = ∑ p : X × ι, h (LatticeLink.equivProd.symm p) ^ 2 :=
    Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ by simp
  rw [e, Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ S) fun y _ hy ↦ sum_eq_zero fun μ _ ↦ by
    have : h ⟨y, μ⟩ = 0 := by by_contra hne; exact hy (hS _ hne)
    simp [LatticeLink.equivProd, this]]
  calc ∑ y ∈ S, ∑ μ, h (LatticeLink.equivProd.symm (y, μ)) ^ 2
      ≤ ∑ _y ∈ S, ∑ _μ : ι, B ^ 2 := sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hh _) 2
    _ = Fintype.card ι * #S * B ^ 2 := by
        rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

end Sums

/-! ### The local estimate -/

section Estimate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The radius of the local comparison** in units of the scale, `R₀ = 4 d + d L + 2`. -/
noncomputable abbrev comparisonRadius (d L : ℕ) : ℝ := 4 * d + d * L + 2

theorem comparisonRadius_pos (d L : ℕ) : 0 < comparisonRadius d L := by
  unfold comparisonRadius; positivity

theorem pow_le_mul_pow_sub_one {L : ℝ} (hL : 1 ≤ L) (m : ℕ) : L ^ m ≤ L * L ^ (m - 1) := by
  rcases m with _ | m
  · simpa using hL
  · rw [Nat.add_sub_cancel, pow_succ, mul_comm]

/-- **The layers near a site**: within `R₀ ℓ(x)` of `x` the layers are `j(x) - 1`, `j(x)`,
`j(x) + 1`, and the layer distance to `x` is at most `R₀ L`, if `ϱ ≥ 2 R₀ L`. -/
theorem local_layers (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) {x y : ι → ZMod n}
    (hy : torusDist x y ≤ comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x) :
    layer k Ω x - 1 ≤ layer k Ω y ∧ layer k Ω y ≤ layer k Ω x + 1 ∧
      layerDist 𝕋 (L : ℝ) k Ω x y ≤ comparisonRadius (Fintype.card ι) L * L := by
  set m := layer k Ω x
  set R := comparisonRadius (Fintype.card ι) L
  have hR := comparisonRadius_pos (Fintype.card ι) L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hϱ0 : 0 ≤ ϱ := le_trans (by positivity) hϱ
  have hℓ := pow_le_mul_pow_sub_one hL1 m
  have hLm1 : (0 : ℝ) ≤ (L : ℝ) ^ (m - 1) := by positivity
  have h2 : 2 * (R * (L : ℝ) ^ m) ≤ ϱ * (L : ℝ) ^ (m - 1) := by
    calc 2 * (R * (L : ℝ) ^ m) ≤ 2 * (R * (L * (L : ℝ) ^ (m - 1))) := by gcongr
      _ = 2 * R * L * (L : ℝ) ^ (m - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right hϱ hLm1
  have hy0 : 0 ≤ torusDist x y := torusDist_nonneg' x y
  have hy1 : torusDist x y ≤ ϱ * (L : ℝ) ^ (m - 1) := by nlinarith
  refine ⟨sub_one_le_layer_of_torusDist_le hΩ hsep hy1,
    layer_le_add_one_of_torusDist_le hΩ hsep (hy1.trans ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hϱ0
  · refine (layerDist_le_of_torusDist_le hL hΩ hsep hy h2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hℓ

/-- The constant of the local comparison: `e 4^d R₀^d (c_g² L² + 4 d)`,
`c_g = (1 + L^{2+d}) a + 2 d`. -/
noncomputable abbrev comparisonConst (d L : ℕ) (a : ℝ) : ℝ :=
  Real.exp 1 * 4 ^ d * comparisonRadius d L ^ d *
    ((((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) ^ 2 * (L : ℝ) ^ 2) + 4 * d)

omit [LinearOrder ι] in
/-- Two sites of one cell are within `ℓ¹` distance `d ℓ`. -/
theorem torusDist_le_of_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω) {z y : ι → ZMod n}
    (h : layerCorner L k Ω z = layerCorner L k Ω y) :
    torusDist z y ≤ Fintype.card ι * (L : ℝ) ^ layer k Ω z := by
  have hL0 : 0 < L := hgeom.one_le
  have hlz := layer_layerCorner hL0 hgeom.nested hgeom.block z
  have hly := layer_layerCorner hL0 hgeom.nested hgeom.block y
  have hl : layer k Ω z = layer k Ω y := by rw [← hlz, ← hly, h]
  refine torusDist_le_of_blockCorner_eq hL0 ?_
  have h' : blockCorner L (layer k Ω z) z = blockCorner L (layer k Ω y) y := h
  rwa [← hl] at h'

/-- **The site test function of the comparison**: `Mᵀ K + K ∇ᵀ∇χ`, `M = P_m χ - χ P` the
mismatch of the cell penalties. -/
noncomputable abbrev comparisonSiteTest (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ)
    (x : ι → ZMod n) (K : (ι → ZMod n) → ℝ) : (ι → ZMod n) → ℝ :=
  (layerPenalty ι n L (layer k Ω x) a * diagonal (comparisonCutoff L x (layer k Ω x)) -
      diagonal (comparisonCutoff L x (layer k Ω x)) * flatCellPenalty L k Ω a)ᵀ *ᵥ K +
    fun z ↦ K z * ((((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ
      comparisonCutoff L x (layer k Ω x)) z)

/-- **The link test function of the comparison**: `(K ∘ s + K ∘ t) ∇χ`. -/
noncomputable abbrev comparisonLinkTest (L : ℕ) (x : ι → ZMod n) (m : ℕ)
    (K : (ι → ZMod n) → ℝ) : LatticeLink (ι → ZMod n) ι → ℝ :=
  fun l ↦ (K l.site + K (l.site + Pi.single l.dir 1)) *
    (torusGradient ι n *ᵥ comparisonCutoff L x m) l

/-- **The test functions of the comparison are local and small**: within `R₀ ℓ` of `x`,
`∑ g² ℓ² ≤ c A² ℓ^{2p}/ℓ^{d+2}`, `∑ h² ≤ c A² ℓ^{2p}/ℓ^{d+2}` and `|h| ≤ 2 A ℓ^{p-d-1}`, for
`K` with `∑ |K| ≤ A ℓ^p` and `|K| ≤ A ℓ^{p-d}` beyond distance `ℓ`. -/
theorem comparisonTest_bounds (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) {a : ℝ} (ha : 0 < a)
    (x : ι → ZMod n) {K : (ι → ZMod n) → ℝ} {A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hKsum : ∑ z, |K z| ≤ A * ((L : ℝ) ^ layer k Ω x) ^ p)
    (hKfar : ∀ z, (L : ℝ) ^ layer k Ω x ≤ torusDist x z →
      |K z| ≤ A * (((L : ℝ) ^ layer k Ω x) ^ p / ((L : ℝ) ^ layer k Ω x) ^ Fintype.card ι)) :
    (∀ y, comparisonSiteTest L k Ω a x K y ≠ 0 →
        torusDist x y ≤ comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x) ∧
      ∑ y, comparisonSiteTest L k Ω a x K y ^ 2 * layerScale L k Ω y ^ 2 ≤
        comparisonConst (Fintype.card ι) L a * (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
          ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2)) ∧
      (∀ l, comparisonLinkTest L x (layer k Ω x) K l ≠ 0 →
        torusDist x l.site ≤ comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x) ∧
      ∑ l, comparisonLinkTest L x (layer k Ω x) K l ^ 2 ≤
        comparisonConst (Fintype.card ι) L a * (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
          ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2)) ∧
      ∀ l, |comparisonLinkTest L x (layer k Ω x) K l| ≤
        2 * A * ((L : ℝ) ^ layer k Ω x) ^ p / ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 1) := by
  have : NeZero L := ⟨by have := hgeom.one_le; omega⟩
  set d := Fintype.card ι
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  set χ := comparisonCutoff L x m
  set R := comparisonRadius d L
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hL1
  have hℓ0 : 0 < ℓ := by linarith
  have hR := comparisonRadius_pos d L
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hRℓ : 4 * d * ℓ + d * L * ℓ + 1 ≤ R * ℓ := by
    simp only [R, comparisonRadius]; nlinarith
  have hdLℓ : 0 ≤ (d : ℝ) * L * ℓ := by positivity
  have hdℓ : 0 ≤ (d : ℝ) * ℓ := by positivity
  set S := univ.filter fun y ↦ torusDist x y ≤ R * ℓ
  have hloc : ∀ y ∈ S, m - 1 ≤ layer k Ω y ∧ layer k Ω y ≤ m + 1 ∧
      layerDist 𝕋 (L : ℝ) k Ω x y ≤ R * L := fun y hy ↦
    local_layers hgeom.one_le hgeom.nested hsep hϱ (mem_filter.1 hy).2
  have hcard : (#S : ℝ) ≤ Real.exp 1 * 4 ^ d * (R * ℓ) ^ d :=
    card_filter_torusDist_le_pow x (by nlinarith)
  have hmemS : ∀ y, torusDist x y ≤ R * ℓ → y ∈ S := fun y hy ↦ mem_filter.2 ⟨mem_univ y, hy⟩
  set M := layerPenalty ι n L m a * diagonal χ - diagonal χ * flatCellPenalty L k Ω a
  set g : (ι → ZMod n) → ℝ := Mᵀ *ᵥ K +
    fun z ↦ K z * ((((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) z)
  set h : LatticeLink (ι → ZMod n) ι → ℝ := fun l ↦
    (K l.site + K (l.site + Pi.single l.dir 1)) * (torusGradient ι n *ᵥ χ) l
  have hχ0 : ∀ z, 0 ≤ χ z := fun z ↦ torusCutoff_nonneg _ _ _ _
  have hχ1 : ∀ z, χ z ≤ 1 := fun z ↦ torusCutoff_le_one (pow_pos hL0 m) _ _ _
  have hχS : ∀ z, χ z ≠ 0 → torusDist x z ≤ 4 * d * ℓ := fun z hz ↦
    torusDist_le_of_comparisonCutoff_ne_zero hz
  -- the entries of the mismatch
  have hMapply : ∀ z y, M z y = layerPenalty ι n L m a z y * χ y -
      χ z * flatCellPenalty L k Ω a z y := fun z y ↦ by
    simp only [M, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  have hW : ∀ z y, χ z ≠ 0 → |flatCellPenalty L k Ω a z y| ≤
      (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) := fun z y hz ↦ by
    have hzS : z ∈ S := hmemS z (by linarith [hχS z hz])
    have hlz := (hloc z hzS).1
    simp only [flatCellPenalty, of_apply]
    split_ifs
    · rw [cellWeight, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block,
        abs_of_nonneg (by positivity)]
      have hb : ℓ ≤ L * (L : ℝ) ^ layer k Ω z :=
        (pow_le_mul_pow_sub_one hL1 m).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hlz) hLr0.le)
      have hb' : ℓ ^ (2 + d) ≤ ((L : ℝ) * (L : ℝ) ^ layer k Ω z) ^ (2 + d) :=
        pow_le_pow_left₀ hℓ0.le hb _
      rw [mul_pow] at hb'
      have hpos : 0 < ((L : ℝ) ^ layer k Ω z) ^ (2 + d) := by positivity
      change a / ((L : ℝ) ^ layer k Ω z) ^ (2 + d) ≤ (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d)
      rw [div_le_div_iff₀ hpos (by positivity)]
      calc a * ℓ ^ (2 + d) ≤ a * ((L : ℝ) ^ (2 + d) * ((L : ℝ) ^ layer k Ω z) ^ (2 + d)) :=
            mul_le_mul_of_nonneg_left hb' ha.le
        _ = (L : ℝ) ^ (2 + d) * a * ((L : ℝ) ^ layer k Ω z) ^ (2 + d) := by ring
    · rw [abs_zero]; positivity
  have hMle : ∀ z y, |M z y| ≤ (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) := fun z y ↦ by
    rw [hMapply]
    have h1 : |layerPenalty ι n L m a z y * χ y| ≤ a / ℓ ^ (2 + d) := by
      simp only [layerPenalty, of_apply]
      rw [abs_mul, abs_of_nonneg (hχ0 y)]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hχ1 y)
      · simp only [abs_zero, zero_mul]; positivity
    have h2 : |χ z * flatCellPenalty L k Ω a z y| ≤ (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) := by
      by_cases hz : χ z = 0
      · rw [hz, zero_mul, abs_zero]; positivity
      · rw [abs_mul, abs_of_nonneg (hχ0 z)]
        calc χ z * |flatCellPenalty L k Ω a z y| ≤ 1 * ((L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d)) :=
              mul_le_mul (hχ1 z) (hW z y hz) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    calc |layerPenalty ι n L m a z y * χ y - χ z * flatCellPenalty L k Ω a z y|
        ≤ |layerPenalty ι n L m a z y * χ y| + |χ z * flatCellPenalty L k Ω a z y| :=
          abs_sub _ _
      _ ≤ a / ℓ ^ (2 + d) + (L : ℝ) ^ (2 + d) * a / ℓ ^ (2 + d) := add_le_add h1 h2
      _ = (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) := by ring
  -- the support of the mismatch
  have hMS : ∀ z y, M z y ≠ 0 → y ∈ S := fun z y hzy ↦ by
    rw [hMapply] at hzy
    by_cases hy : χ y = 0
    · rw [hy, mul_zero, zero_sub, neg_ne_zero] at hzy
      have hz : χ z ≠ 0 := left_ne_zero_of_mul hzy
      have hP : flatCellPenalty L k Ω a z y ≠ 0 := right_ne_zero_of_mul hzy
      have hc : layerCorner L k Ω z = layerCorner L k Ω y := by
        by_contra hne
        exact hP (by simp [flatCellPenalty, hne])
      have hzS : z ∈ S := hmemS z (by linarith [hχS z hz])
      have hzl := (hloc z hzS).2.1
      have h1 := torusDist_le_of_layerCorner_eq hgeom hc
      have h2 : (L : ℝ) ^ layer k Ω z ≤ L * ℓ := by
        calc (L : ℝ) ^ layer k Ω z ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 hzl
          _ = L * ℓ := by rw [pow_succ, mul_comm]
      have h3 := torusDist_triangle x z y
      refine hmemS y ?_
      have := hχS z hz
      nlinarith
    · exact hmemS y (by linarith [hχS y hy])
  -- the test function `g`
  have hgS : ∀ y, g y ≠ 0 → y ∈ S := fun y hy ↦ by
    simp only [g, Pi.add_apply] at hy
    by_cases h1 : (Mᵀ *ᵥ K) y = 0
    · rw [h1, zero_add] at hy
      have h2 : 2 * ℓ < torusDist x y ∧ torusDist x y ≤ 4 * d * ℓ + 1 :=
        (gradientGram_mulVec_comparisonCutoff (x := x) (m := m) hL0 y).2
          (right_ne_zero_of_mul hy)
      exact hmemS y (by linarith [h2.2])
    · simp only [mulVec, dotProduct, transpose_apply] at h1
      obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero h1
      exact hMS z y (left_ne_zero_of_mul hz)
  have hgB : ∀ y, |g y| ≤ ((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) * A * ℓ ^ p / ℓ ^ (d + 2) :=
    fun y ↦ by
    simp only [g, Pi.add_apply]
    have h1 : |(Mᵀ *ᵥ K) y| ≤ (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) * (A * ℓ ^ p) := by
      simp only [mulVec, dotProduct, transpose_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z, |M z y * K z| ≤ ∑ z, (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) * |K z| :=
            sum_le_sum fun z _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hMle z y) (abs_nonneg _)
        _ = (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) * ∑ z, |K z| := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hKsum (by positivity)
    have h2 : |K y * (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y| ≤
        2 * d * A * ℓ ^ p / ℓ ^ (d + 2) := by
      obtain ⟨hb, hs⟩ := gradientGram_mulVec_comparisonCutoff (x := x) (m := m) hL0 y
      by_cases h0 : (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y = 0
      · rw [h0, mul_zero, abs_zero]; positivity
      · have hs' : 2 * ℓ < torusDist x y := (hs h0).1
        have hfar := hKfar y (by linarith)
        rw [abs_mul]
        calc |K y| * |(((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y|
            ≤ A * (ℓ ^ p / ℓ ^ d) * (d * (2 * (ℓ ^ 2)⁻¹)) :=
              mul_le_mul hfar hb (abs_nonneg _) (by positivity)
          _ = 2 * d * A * ℓ ^ p / ℓ ^ (d + 2) := by
              field_simp
              ring_nf
    calc |(Mᵀ *ᵥ K) y + K y * (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y|
        ≤ |(Mᵀ *ᵥ K) y| + |K y * (((torusGradient ι n)ᵀ * torusGradient ι n) *ᵥ χ) y| :=
          abs_add_le _ _
      _ ≤ (1 + (L : ℝ) ^ (2 + d)) * a / ℓ ^ (2 + d) * (A * ℓ ^ p) +
            2 * d * A * ℓ ^ p / ℓ ^ (d + 2) := add_le_add h1 h2
      _ = ((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) * A * ℓ ^ p / ℓ ^ (d + 2) := by
          rw [add_comm 2 d]
          field_simp
  -- the test function `h`
  have hhS : ∀ l, h l ≠ 0 → l.site ∈ S := fun l hl ↦ by
    have h0 := right_ne_zero_of_mul hl
    have : torusDist x l.site ≤ 4 * d * ℓ + 1 :=
      (lt_torusDist_of_gradient_comparisonCutoff_ne_zero (x := x) (m := m) hL0 h0).2.2
    exact hmemS _ (by linarith)
  have hhB : ∀ l, |h l| ≤ 2 * A * ℓ ^ p / ℓ ^ (d + 1) := fun l ↦ by
    simp only [h]
    by_cases h0 : (torusGradient ι n *ᵥ χ) l = 0
    · rw [h0, mul_zero, abs_zero]; positivity
    · have h12 : 2 * ℓ < torusDist x l.site ∧
          2 * ℓ - 1 < torusDist x (l.site + Pi.single l.dir 1) :=
        ⟨(lt_torusDist_of_gradient_comparisonCutoff_ne_zero (x := x) (m := m) hL0 h0).1,
          (lt_torusDist_of_gradient_comparisonCutoff_ne_zero (x := x) (m := m) hL0 h0).2.1⟩
      obtain ⟨h1, h2⟩ := h12
      have hK1 := hKfar l.site (by linarith)
      have hK2 := hKfar (l.site + Pi.single l.dir 1) (by linarith)
      have hD : |(torusGradient ι n *ᵥ χ) l| ≤ ℓ⁻¹ := by
        rw [torusGradient_mulVec]
        exact abs_comparisonCutoff_add_single_sub_le hL0 _ _
      rw [abs_mul]
      calc |K l.site + K (l.site + Pi.single l.dir 1)| * |(torusGradient ι n *ᵥ χ) l|
          ≤ (A * (ℓ ^ p / ℓ ^ d) + A * (ℓ ^ p / ℓ ^ d)) * ℓ⁻¹ :=
            mul_le_mul ((abs_add_le _ _).trans (add_le_add hK1 hK2)) hD (abs_nonneg _)
              (by positivity)
        _ = 2 * A * ℓ ^ p / ℓ ^ (d + 1) := by field_simp; ring_nf
  -- the weighted norms
  set X : ℝ := A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)
  have hX0 : 0 ≤ X := by positivity
  have hcg := ((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d)
  have hg2 : ∑ y, g y ^ 2 * layerScale L k Ω y ^ 2 ≤ comparisonConst d L a * X := by
    have hw : ∀ y ∈ S, 0 ≤ layerScale L k Ω y ∧ layerScale L k Ω y ≤ L * ℓ := fun y hy ↦
      ⟨(layerScale_pos hL0 y).le, by
        calc layerScale L k Ω y = (L : ℝ) ^ layer k Ω y := rfl
          _ ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 (hloc y hy).2.1
          _ = L * ℓ := by rw [pow_succ, mul_comm]⟩
    refine (sum_sq_mul_sq_le_of_support hgS (fun y _ ↦ hgB y) hw).trans ?_
    calc (#S : ℝ) * ((((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) * A * ℓ ^ p / ℓ ^ (d + 2)) ^ 2 *
          (L * ℓ) ^ 2)
        ≤ Real.exp 1 * 4 ^ d * (R * ℓ) ^ d *
          ((((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) * A * ℓ ^ p / ℓ ^ (d + 2)) ^ 2 *
            (L * ℓ) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Real.exp 1 * 4 ^ d * R ^ d *
          ((((1 + (L : ℝ) ^ (2 + d)) * a + 2 * d) ^ 2 * (L : ℝ) ^ 2)) * X := by
          simp only [X]
          field_simp
          ring_nf
      _ ≤ comparisonConst d L a * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          simp only [comparisonConst]
          refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (by positivity)
  have hh2 : ∑ l, h l ^ 2 ≤ comparisonConst d L a * X := by
    refine (sum_link_sq_le_of_support hhS hhB).trans ?_
    calc (d : ℝ) * #S * (2 * A * ℓ ^ p / ℓ ^ (d + 1)) ^ 2
        ≤ d * (Real.exp 1 * 4 ^ d * (R * ℓ) ^ d) * (2 * A * ℓ ^ p / ℓ ^ (d + 1)) ^ 2 := by
          gcongr
      _ = Real.exp 1 * 4 ^ d * R ^ d * (4 * d) * X := by
          simp only [X]
          field_simp
          ring_nf
      _ ≤ comparisonConst d L a * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          simp only [comparisonConst]
          refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
            (by positivity)
  exact ⟨fun y hy ↦ (mem_filter.1 (hgS y hy)).2, hg2, fun l hl ↦ (mem_filter.1 (hhS l hl)).2,
    hh2, hhB⟩

/-- **The local estimate of the comparison.** Let `u` solve `B u = f`, with the weighted `L²`
bounds of `B⁻¹` and `∇ B⁻¹` at rate `ε` and constant `C`, and let `K` be a function with
`∑ |K| ≤ A ℓ^p` and `|K| ≤ A ℓ^{p-d}` beyond distance `ℓ = L^{j(x)}` from `x`. Then, with the
cutoff `χ` around `x`,
`|⟨K, B_m (χ u)⟩| ≤ ∑ |K| χ |f| + 2 C e^{-ε (ρ(x) - R₀ L)} (c A² ℓ^{2p-d-2})^{1/2} ‖f‖_ℓ`. -/
theorem abs_dotProduct_layerForm_mulVec_mul_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) {a : ℝ} (ha : 0 < a) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    {f u : (ι → ZMod n) → ℝ} (hu : flatMultiscaleOperator L k Ω a *ᵥ u = f)
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) → ℝ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF y) →
      |g ⬝ᵥ u| ≤ C * Real.exp (-D₀) * (Real.sqrt (∑ y, g y ^ 2 * layerScale L k Ω y ^ 2) *
        Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : LatticeLink (ι → ZMod n) ι → ℝ),
      (∀ l, h l ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF l.site) →
      |h ⬝ᵥ (torusGradient ι n *ᵥ u)| ≤ C * Real.exp (-D₀) * (Real.sqrt (∑ l, h l ^ 2) *
        Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2)))
    (x : ι → ZMod n) {N : ℕ} [NeZero N] (hN : n = L ^ layer k Ω x * N)
    {K : (ι → ZMod n) → ℝ} {A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hKsum : ∑ z, |K z| ≤ A * ((L : ℝ) ^ layer k Ω x) ^ p)
    (hKfar : ∀ z, (L : ℝ) ^ layer k Ω x ≤ torusDist x z →
      |K z| ≤ A * (((L : ℝ) ^ layer k Ω x) ^ p / ((L : ℝ) ^ layer k Ω x) ^ Fintype.card ι)) :
    haveI : NeZero L := ⟨by have := hgeom.one_le; omega⟩
    |K ⬝ᵥ (layerForm ι L (layer k Ω x) N hN a *ᵥ
        fun z ↦ comparisonCutoff L x (layer k Ω x) z * u z)| ≤
      ∑ z, |K z| * (comparisonCutoff L x (layer k Ω x) z * |f z|) +
        2 * C * Real.exp (-(ε * (infLayerDist L k Ω F hF x -
          comparisonRadius (Fintype.card ι) L * L))) *
          (Real.sqrt (comparisonConst (Fintype.card ι) L a *
            (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
              ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2))) *
            Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2)) := by
  have : NeZero L := ⟨by have := hgeom.one_le; omega⟩
  set d := Fintype.card ι
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  set χ := comparisonCutoff L x m
  set R := comparisonRadius d L
  set ρ := infLayerDist L k Ω F hF
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hL1
  have hℓ0 : 0 < ℓ := by linarith
  have hR := comparisonRadius_pos d L
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hRℓ : 4 * d * ℓ + d * L * ℓ + 1 ≤ R * ℓ := by
    simp only [R, comparisonRadius]; nlinarith
  have hdLℓ : 0 ≤ (d : ℝ) * L * ℓ := by positivity
  have hdℓ : 0 ≤ (d : ℝ) * ℓ := by positivity
  set S := univ.filter fun y ↦ torusDist x y ≤ R * ℓ
  have hloc : ∀ y ∈ S, m - 1 ≤ layer k Ω y ∧ layer k Ω y ≤ m + 1 ∧
      layerDist 𝕋 (L : ℝ) k Ω x y ≤ R * L := fun y hy ↦
    local_layers hgeom.one_le hgeom.nested hsep hϱ (mem_filter.1 hy).2
  have hcard : (#S : ℝ) ≤ Real.exp 1 * 4 ^ d * (R * ℓ) ^ d :=
    card_filter_torusDist_le_pow x (by nlinarith)
  have hdecay : ∀ y ∈ S, ε * (ρ x - R * L) ≤ ε * ρ y := fun y hy ↦ by
    have h1 := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω) hF x y
    have h2 := (hloc y hy).2.2
    refine mul_le_mul_of_nonneg_left ?_ hε
    rw [abs_le] at h1
    simp only [ρ]
    linarith [h1.2]
  have hmemS : ∀ y, torusDist x y ≤ R * ℓ → y ∈ S := fun y hy ↦ mem_filter.2 ⟨mem_univ y, hy⟩
  -- the comparison identity
  rw [layerForm_eq, dotProduct_add_mulVec_mul_eq (flatCellPenalty L k Ω a)
    (layerPenalty ι n L m a) K χ u,
    show (torusGradient ι n)ᵀ * torusGradient ι n + flatCellPenalty L k Ω a =
      flatMultiscaleOperator L k Ω a from rfl, hu]
  obtain ⟨hgS', hg2, hhS', hh2, -⟩ :=
    comparisonTest_bounds hgeom hsep hϱ ha x hA hKsum hKfar
  set g := comparisonSiteTest L k Ω a x K
  set h := comparisonLinkTest L x m K
  have hgS : ∀ y, g y ≠ 0 → y ∈ S := fun y hy ↦ hmemS y (hgS' y hy)
  have hhS : ∀ l, h l ≠ 0 → l.site ∈ S := fun l hl ↦ hmemS _ (hhS' l hl)
  have hχ0 : ∀ z, 0 ≤ χ z := fun z ↦ torusCutoff_nonneg _ _ _ _
  set X : ℝ := A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)
  -- the pairings
  have hgD : ∀ y, g y ≠ 0 → ε * (ρ x - R * L) ≤ ε * infLayerDist L k Ω F hF y := fun y hy ↦
    hdecay y (hgS y hy)
  have hhD : ∀ l, h l ≠ 0 → ε * (ρ x - R * L) ≤ ε * infLayerDist L k Ω F hF l.site :=
    fun l hl ↦ hdecay _ (hhS l hl)
  have hT1 : |K ⬝ᵥ (fun z ↦ χ z * f z)| ≤ ∑ z, |K z| * (χ z * |f z|) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ ↦ ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ0 z)]
  have hT2 := hR1 _ g hgD
  have hT3 := hR2 _ h hhD
  have hsg : Real.sqrt (∑ y, g y ^ 2 * layerScale L k Ω y ^ 2) ≤
      Real.sqrt (comparisonConst d L a * X) := Real.sqrt_le_sqrt hg2
  have hsh : Real.sqrt (∑ l, h l ^ 2) ≤ Real.sqrt (comparisonConst d L a * X) :=
    Real.sqrt_le_sqrt hh2
  have hF0 : 0 ≤ Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2) := Real.sqrt_nonneg _
  have hCe : 0 ≤ C * Real.exp (-(ε * (ρ x - R * L))) := by positivity
  calc |K ⬝ᵥ (fun z ↦ χ z * f z) + g ⬝ᵥ u - h ⬝ᵥ (torusGradient ι n *ᵥ u)|
      ≤ |K ⬝ᵥ (fun z ↦ χ z * f z)| + |g ⬝ᵥ u| + |h ⬝ᵥ (torusGradient ι n *ᵥ u)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ∑ z, |K z| * (χ z * |f z|) +
          C * Real.exp (-(ε * (ρ x - R * L))) *
            (Real.sqrt (comparisonConst d L a * X) *
              Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2)) +
          C * Real.exp (-(ε * (ρ x - R * L))) *
            (Real.sqrt (comparisonConst d L a * X) *
              Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2)) := by
        gcongr
        · exact hT2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsg hF0) hCe)
        · exact hT3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsh hF0) hCe)
    _ = _ := by ring

end Estimate

/-! ### The pointwise bounds -/

section Pointwise

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable (L k Ω) in
/-- The sites of the cell of corner `c`. -/
def cellSites (c : ι → ZMod n) : Finset (ι → ZMod n) :=
  univ.filter fun y ↦ layerCorner L k Ω y = c

theorem cellSites_nonempty {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    (cellSites L k Ω c).Nonempty :=
  ⟨c, mem_filter.2 ⟨mem_univ c, hc⟩⟩

/-- A row of the comparison Green function inverts the comparison form. -/
theorem dotProduct_layerGreen_row [NeZero L] {m N : ℕ} [NeZero N] {h : n = L ^ m * N} {a : ℝ}
    (ha : 0 < a) (w : (ι → ZMod n) → ℝ) (y : ι → ZMod n) :
    (fun z ↦ layerGreen ι L m N h a y z) ⬝ᵥ (layerForm ι L m N h a *ᵥ w) = w y := by
  have := congrFun (congrArg (· *ᵥ w) (layerGreen_mul_layerForm (h := h) ha)) y
  simp only [← mulVec_mulVec, one_mulVec] at this
  exact this

/-- **Assembly of the local estimate for a source on one cell**: if `|f| ≤ m₀` is supported on
the cell of corner `c` and `Λ` obeys the bound of `abs_dotProduct_layerForm_mulVec_mul_le`, then
`|Λ| ≤ A (e^{ε R₀ L / 2} + 2 C c^{1/2} L^{d+2} e^{ε R₀ L}) ℓ(x)^p e^{-ε ρ(x) / 2} m₀`, for a
separation `ϱ` with `(d + 2) log L ≤ (ε / 2)(ϱ - 1)`. -/
theorem abs_le_of_comparison (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * comparisonRadius (Fintype.card ι) L * L ≤ ϱ) (hϱ1 : 1 < ϱ) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1)) {a : ℝ}
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : (ι → ZMod n) → ℝ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y = c) (hm : ∀ y, |f y| ≤ m₀) (x : ι → ZMod n)
    {K : (ι → ZMod n) → ℝ} {A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hKsum : ∑ z, |K z| ≤ A * ((L : ℝ) ^ layer k Ω x) ^ p) {Λ : ℝ}
    (hΛ : |Λ| ≤ ∑ z, |K z| * (comparisonCutoff L x (layer k Ω x) z * |f z|) +
        2 * C * Real.exp (-(ε * (infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x - comparisonRadius (Fintype.card ι) L * L))) *
          (Real.sqrt (comparisonConst (Fintype.card ι) L a *
            (A ^ 2 * (((L : ℝ) ^ layer k Ω x) ^ p) ^ 2 /
              ((L : ℝ) ^ layer k Ω x) ^ (Fintype.card ι + 2))) *
            Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2))) :
    |Λ| ≤ A * (Real.exp (ε / 2 * (comparisonRadius (Fintype.card ι) L * L)) +
        2 * C * Real.sqrt (comparisonConst (Fintype.card ι) L a) *
          (L : ℝ) ^ (Fintype.card ι + 2) *
            Real.exp (ε * (comparisonRadius (Fintype.card ι) L * L))) *
        ((L : ℝ) ^ layer k Ω x) ^ p *
        Real.exp (-(ε / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
        m₀ := by
  set d := Fintype.card ι
  set m := layer k Ω x
  set ℓ : ℝ := (L : ℝ) ^ m
  set R := comparisonRadius d L
  set cc := comparisonConst d L a
  set ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
  set F := cellSites L k Ω c
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hL1
  have hℓ0 : 0 < ℓ := by linarith
  have hR := comparisonRadius_pos d L
  have hm0 : 0 ≤ m₀ := (abs_nonneg _).trans (hm c)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hρ0 : 0 ≤ ρ := infLayerDist_nonneg _ x
  have hcc : 0 ≤ cc := by simp only [cc, comparisonConst]; positivity
  -- the source term
  have hT1 : ∑ z, |K z| * (comparisonCutoff L x m z * |f z|) ≤
      A * ℓ ^ p * Real.exp (ε / 2 * (R * L)) * Real.exp (-(ε / 2 * ρ)) * m₀ := by
    by_cases hex : ∃ z, comparisonCutoff L x m z ≠ 0 ∧ f z ≠ 0
    · obtain ⟨z, hχz, hfz⟩ := hex
      have hzF : z ∈ F := mem_filter.2 ⟨mem_univ z, hfc z hfz⟩
      have hxz : torusDist x z ≤ R * ℓ := by
        have h1 : torusDist x z ≤ 4 * d * ℓ := torusDist_le_of_comparisonCutoff_ne_zero hχz
        have : 4 * d * ℓ ≤ R * ℓ := by
          simp only [R, comparisonRadius]
          have : 0 ≤ (d : ℝ) * L * ℓ := by positivity
          nlinarith
        linarith
      have hloc := (local_layers hgeom.one_le hgeom.nested hsep hϱ hxz).2.2
      have hρ : ρ ≤ R * L := by
        calc ρ ≤ layerDist 𝕋 (L : ℝ) k Ω z x := inf'_le _ hzF
          _ = layerDist 𝕋 (L : ℝ) k Ω x z := layerDist_comm (Nat.cast_nonneg L) _ _
          _ ≤ R * L := hloc
      have he : 1 ≤ Real.exp (ε / 2 * (R * L)) * Real.exp (-(ε / 2 * ρ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ∑ z, |K z| * (comparisonCutoff L x m z * |f z|) ≤ ∑ z, |K z| * m₀ :=
            sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (by
              calc comparisonCutoff L x m z * |f z| ≤ 1 * m₀ :=
                    mul_le_mul (torusCutoff_le_one (pow_pos hL0 m) _ _ _) (hm z) (abs_nonneg _)
                      zero_le_one
                _ = m₀ := one_mul _) (abs_nonneg _)
        _ = (∑ z, |K z|) * m₀ := by rw [sum_mul]
        _ ≤ A * ℓ ^ p * m₀ := mul_le_mul_of_nonneg_right hKsum hm0
        _ ≤ A * ℓ ^ p * m₀ * (Real.exp (ε / 2 * (R * L)) * Real.exp (-(ε / 2 * ρ))) :=
            le_mul_of_one_le_right (by positivity) he
        _ = _ := by ring
    · push Not at hex
      have h0 : ∑ z, |K z| * (comparisonCutoff L x m z * |f z|) = 0 := sum_eq_zero fun z _ ↦ by
        by_cases hz : comparisonCutoff L x m z = 0
        · rw [hz, zero_mul, mul_zero]
        · rw [hex z hz, abs_zero, mul_zero, mul_zero]
      rw [h0]
      positivity
  -- the source norm
  set ℓc : ℝ := (L : ℝ) ^ layer k Ω c
  have hℓc0 : 0 < ℓc := by positivity
  have hf2 : ∑ y, f y ^ 2 * layerScale L k Ω y ^ 2 ≤ m₀ ^ 2 * ℓc ^ (d + 2) := by
    have hS : ∀ y, f y ≠ 0 → y ∈ F := fun y hy ↦ mem_filter.2 ⟨mem_univ y, hfc y hy⟩
    have hw : ∀ y ∈ F, 0 ≤ layerScale L k Ω y ∧ layerScale L k Ω y ≤ ℓc := fun y hy ↦ by
      have hy' : layerCorner L k Ω y = c := (mem_filter.1 hy).2
      have : layer k Ω y = layer k Ω c := by
        rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y, hy']
      exact ⟨(layerScale_pos hL0 y).le, by rw [layerScale, this]⟩
    refine (sum_sq_mul_sq_le_of_support hS (fun y _ ↦ hm y) hw).trans (le_of_eq ?_)
    have hcard : (#F : ℝ) = ℓc ^ d :=
      card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc
    rw [hcard]
    ring
  -- the scale of the source cell
  obtain ⟨y', hy'F, hρy'⟩ := exists_mem_eq_inf' (cellSites_nonempty hc)
    fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x
  have hρeq : ρ = layerDist 𝕋 (L : ℝ) k Ω y' x := hρy'
  have hly' : layer k Ω y' = layer k Ω c := by
    rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y', (mem_filter.1 hy'F).2]
  set nd := Nat.dist (layer k Ω c) m
  have hnd := mul_sub_one_le_layerDist torus_connected hL1 hϱ1.le hgeom.nested hsep y' x
  rw [hly', ← hρeq] at hnd
  have hℓc : ℓc ≤ ℓ * (L : ℝ) ^ nd := by
    rw [← pow_add]
    have : layer k Ω c ≤ m + nd := by simp only [nd, Nat.dist]; omega
    exact pow_le_pow_right₀ hL1 this
  have hLnd : (L : ℝ) ^ ((d + 2) * nd) ≤ (L : ℝ) ^ (d + 2) * Real.exp (ε / 2 * ρ) := by
    have h1 : nd ≤ 1 + (nd - 1) := by omega
    calc (L : ℝ) ^ ((d + 2) * nd) ≤ (L : ℝ) ^ ((d + 2) * (1 + (nd - 1))) :=
          pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left _ h1)
      _ = (L : ℝ) ^ (d + 2) * (L : ℝ) ^ ((d + 2) * (nd - 1)) := by
          rw [mul_add, mul_one, pow_add]
      _ ≤ (L : ℝ) ^ (d + 2) * Real.exp (ε / 2 * ρ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr0]
          refine Real.exp_le_exp.2 ?_
          push_cast
          have hk : (0 : ℝ) ≤ ((nd - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
          calc Real.log L * (((d : ℝ) + 2) * ((nd - 1 : ℕ) : ℝ))
              = ((d : ℝ) + 2) * Real.log L * ((nd - 1 : ℕ) : ℝ) := by ring
            _ ≤ ε / 2 * (ϱ - 1) * ((nd - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hϱε hk
            _ = ε / 2 * ((ϱ - 1) * ((nd - 1 : ℕ) : ℝ)) := by ring
            _ ≤ ε / 2 * ρ := mul_le_mul_of_nonneg_left hnd (by positivity)
  -- the `L²` term
  have hT2 : Real.sqrt (cc * (A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2))) *
      Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2) ≤
        Real.sqrt cc * A * ℓ ^ p * (L : ℝ) ^ ((d + 2) * nd) * m₀ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hZ : 0 ≤ Real.sqrt cc * A * ℓ ^ p * (L : ℝ) ^ ((d + 2) * nd) * m₀ := by positivity
    rw [Real.sqrt_le_left hZ]
    have hratio : ℓc ^ (d + 2) ≤ ℓ ^ (d + 2) * ((L : ℝ) ^ ((d + 2) * nd)) ^ 2 := by
      have h1 : ℓc ^ (d + 2) ≤ (ℓ * (L : ℝ) ^ nd) ^ (d + 2) := pow_le_pow_left₀ hℓc0.le hℓc _
      have h2 : (1 : ℝ) ≤ (L : ℝ) ^ ((d + 2) * nd) := one_le_pow₀ hL1
      calc ℓc ^ (d + 2) ≤ (ℓ * (L : ℝ) ^ nd) ^ (d + 2) := h1
        _ = ℓ ^ (d + 2) * (L : ℝ) ^ ((d + 2) * nd) := by
            rw [mul_pow, ← pow_mul (L : ℝ) nd (d + 2), mul_comm nd (d + 2)]
        _ ≤ ℓ ^ (d + 2) * ((L : ℝ) ^ ((d + 2) * nd)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
    calc cc * (A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)) * ∑ y, f y ^ 2 * layerScale L k Ω y ^ 2
        ≤ cc * (A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)) * (m₀ ^ 2 * ℓc ^ (d + 2)) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ ≤ cc * (A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2)) *
            (m₀ ^ 2 * (ℓ ^ (d + 2) * ((L : ℝ) ^ ((d + 2) * nd)) ^ 2)) := by
          gcongr
      _ = (Real.sqrt cc * A * ℓ ^ p * (L : ℝ) ^ ((d + 2) * nd) * m₀) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hcc]
          field_simp
  -- assembly
  have hexp : Real.exp (-(ε * (ρ - R * L))) * Real.exp (ε / 2 * ρ) =
      Real.exp (ε * (R * L)) * Real.exp (-(ε / 2 * ρ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE0 : 0 ≤ Real.exp (-(ε * (ρ - R * L))) := (Real.exp_pos _).le
  refine hΛ.trans ?_
  calc ∑ z, |K z| * (comparisonCutoff L x m z * |f z|) +
        2 * C * Real.exp (-(ε * (ρ - R * L))) *
          (Real.sqrt (cc * (A ^ 2 * (ℓ ^ p) ^ 2 / ℓ ^ (d + 2))) *
            Real.sqrt (∑ y, f y ^ 2 * layerScale L k Ω y ^ 2))
      ≤ A * ℓ ^ p * Real.exp (ε / 2 * (R * L)) * Real.exp (-(ε / 2 * ρ)) * m₀ +
          2 * C * Real.exp (-(ε * (ρ - R * L))) *
            (Real.sqrt cc * A * ℓ ^ p * ((L : ℝ) ^ (d + 2) * Real.exp (ε / 2 * ρ)) * m₀) := by
        refine add_le_add hT1 (mul_le_mul_of_nonneg_left (hT2.trans ?_) (by positivity))
        refine mul_le_mul_of_nonneg_right ?_ hm0
        exact mul_le_mul_of_nonneg_left hLnd (by positivity)
    _ = A * (Real.exp (ε / 2 * (R * L)) + 2 * C * Real.sqrt cc * (L : ℝ) ^ (d + 2) *
          (Real.exp (-(ε * (ρ - R * L))) * Real.exp (ε / 2 * ρ)) *
            (Real.exp (-(ε / 2 * ρ)))⁻¹) * ℓ ^ p * Real.exp (-(ε / 2 * ρ)) * m₀ := by
        field_simp
    _ = _ := by
        rw [hexp]
        field_simp

end Pointwise

/-! ### (3.42) at `U = 1` -/

section Main

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- **The first two bounds of (3.42) at `U = 1`, for every sequence of domains** (T. Bałaban,
CMP 99 (1985) (3.42), first and second bounds, at the trivial gauge field; in units of the fine
spacing): for odd `L ≥ 3` and `a > 0` there are `B`, `δ > 0` and a separation `ϱ₀` such that for
every torus `(ℤ/n)^ι`, every multiscale geometry separated by `ϱ₀`, every `f` supported on the
cell of a corner `c` with `|f| ≤ m₀` and every site `x` of scale `ℓ(x) = L^{j(x)}`,

  `|(B⁻¹ f)(x)| ≤ B ℓ(x)² e^{-δ ρ(x)} m₀`,
  `|(B⁻¹ f)(x + e_μ) - (B⁻¹ f)(x)| ≤ B ℓ(x) e^{-δ ρ(x)} m₀`,

`B` the flat multiscale operator and `ρ` the layer distance to the cell. The bounds hold at
every site, including those whose neighbourhoods cross layers. -/
theorem exists_abs_inv_flatMultiscaleOperator_mulVec_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ ϱ₀ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) → ℝ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y = c) → (∀ y, |f y| ≤ m₀) → ∀ x : ι → ZMod n,
      |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) x| ≤ B * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ ∧
      ∀ μ : ι, |((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) (x + Pi.single μ 1) -
          ((flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f) x| ≤ B * layerScale L k Ω x *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨ε, C, hε, hC, hflat⟩ := exists_abs_dotProduct_inv_flatMultiscaleOperator_mulVec_le ι ha
  obtain ⟨K₂, γ₂, hK₂, hγ₂, hb₂⟩ := exists_isScaleBounded ι hL hLo ha
  obtain ⟨K₁, γ₁, hK₁, hγ₁, hb₁⟩ := exists_isScaleDiffBounded ι hL hLo ha
  set d := Fintype.card ι
  set R := comparisonRadius d L
  set cc := comparisonConst d L a
  set A₂ := max (2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ d) (2 * K₂ * d.factorial / γ₂ ^ d)
  set A₁ := max (2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ d) (2 * K₁ * d.factorial / γ₁ ^ d)
  set A := max A₂ A₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hR := comparisonRadius_pos d L
  set ϱ₀ := 2 * R * L + 2 * ((d + 2) * Real.log L) / ε + 2
  have hA₂ : 0 ≤ A₂ := le_max_of_le_left (by positivity)
  have hA : 0 ≤ A := le_max_of_le_left hA₂
  have hϱ : 2 * R * L ≤ ϱ₀ := by
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    linarith
  have hϱ1 : 1 < ϱ₀ := by
    have : 0 ≤ 2 * R * L := by positivity
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    linarith
  have hϱε : ((d : ℝ) + 2) * Real.log L ≤ ε / 2 * (ϱ₀ - 1) := by
    have h1 : ε / 2 * (2 * ((d + 2) * Real.log L) / ε) = (d + 2) * Real.log L := by
      field_simp
    have h2 : 0 ≤ ε / 2 * (2 * R * L + 1) := by positivity
    have : ε / 2 * (ϱ₀ - 1) = ε / 2 * (2 * ((d + 2) * Real.log L) / ε) +
        ε / 2 * (2 * R * L + 1) := by simp only [ϱ₀]; ring
    rw [this, h1]
    linarith
  refine ⟨A * (Real.exp (ε / 2 * (R * L)) + 2 * C * Real.sqrt cc * (L : ℝ) ^ (d + 2) *
      Real.exp (ε * (R * L))), ε / 2, ϱ₀, by positivity, by positivity,
    fun n _ k Ω hgeom hsep c hc f m₀ hfc hm x ↦ ?_⟩
  set m := layer k Ω x
  have hdvd : L ^ m ∣ n := (pow_dvd_pow L (layer_le k Ω x)).trans hgeom.pow_dvd
  set N := n / L ^ m
  have hN : n = L ^ m * N := (Nat.mul_div_cancel' hdvd).symm
  have : NeZero N := ⟨fun h0 ↦ NeZero.ne n (by rw [hN, h0, mul_zero])⟩
  set F := cellSites L k Ω c
  have hF := cellSites_nonempty hc
  have hfF : ∀ y, f y ≠ 0 → y ∈ F := fun y hy ↦ mem_filter.2 ⟨mem_univ y, hfc y hy⟩
  set u := (flatMultiscaleOperator L k Ω a)⁻¹ *ᵥ f
  have hu : flatMultiscaleOperator L k Ω a *ᵥ u = f := by
    simp only [u, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_flatMultiscaleOperator hgeom ha), one_mulVec]
  have hR1 := fun D₀ ↦ (hflat n L k Ω hgeom F hF f hfF D₀).1
  have hR2 := fun D₀ ↦ (hflat n L k Ω hgeom F hF f hfF D₀).2
  set ℓ : ℝ := (L : ℝ) ^ m
  have hℓ : layerScale L k Ω x = ℓ := rfl
  have hχx : ∀ y, torusDist x y ≤ 1 → comparisonCutoff L x m y = 1 := fun y hy ↦
    comparisonCutoff_eq_one (by omega)
      (by linarith [show (0 : ℝ) ≤ 2 * (L : ℝ) ^ m by positivity])
  have hx0 : torusDist x x ≤ 1 := by rw [torusDist_self]; norm_num
  rw [hℓ]
  constructor
  · -- the Green function
    set K := fun z ↦ layerGreen ι L m N hN a x z
    have hK : ∀ z, |K z| ≤ scaleSumBound ι L 2 K₂ γ₂ m (torusDist x z) := fun z ↦
      abs_layerGreen_le (hb₂ m) x z
    have hKsum : ∑ z, |K z| ≤ A * ℓ ^ 2 :=
      (sum_le_sum fun z _ ↦ hK z).trans ((sum_scaleSumBound_le hL one_le_two hK₂ hγ₂ m x).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
    have hKfar : ∀ z, ℓ ≤ torusDist x z → |K z| ≤ A * (ℓ ^ 2 / ℓ ^ d) := fun z hz ↦
      (hK z).trans ((scaleSumBound_le_of_le hL one_le_two hK₂ hγ₂ m hz).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
          (by positivity)))
    have hest := abs_dotProduct_layerForm_mulVec_mul_le hgeom hsep hϱ ha hε.le hC hF hu hR1 hR2
      x hN hA hKsum hKfar
    rw [dotProduct_layerGreen_row ha, hχx x hx0, one_mul] at hest
    exact abs_le_of_comparison hgeom hsep hϱ hϱ1 hε.le hC hϱε hc hfc hm x hA hKsum hest
  · -- its fine differences
    intro μ
    set K := fun z ↦ layerGreen ι L m N hN a (x + Pi.single μ 1) z - layerGreen ι L m N hN a x z
    have hK : ∀ z, |K z| ≤ scaleSumBound ι L 1 K₁ γ₁ m (torusDist x z) := fun z ↦
      abs_layerGreen_add_single_sub_le (hb₁ m) x z μ
    have hKsum : ∑ z, |K z| ≤ A * ℓ ^ 1 :=
      (sum_le_sum fun z _ ↦ hK z).trans ((sum_scaleSumBound_le hL le_rfl hK₁ hγ₁ m x).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
    have hKfar : ∀ z, ℓ ≤ torusDist x z → |K z| ≤ A * (ℓ ^ 1 / ℓ ^ d) := fun z hz ↦
      (hK z).trans ((scaleSumBound_le_of_le hL le_rfl hK₁ hγ₁ m hz).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)))
    have hest := abs_dotProduct_layerForm_mulVec_mul_le hgeom hsep hϱ ha hε.le hC hF hu hR1 hR2
      x hN hA hKsum hKfar
    have hrow : K ⬝ᵥ (layerForm ι L m N hN a *ᵥ fun z ↦ comparisonCutoff L x m z * u z) =
        u (x + Pi.single μ 1) - u x := by
      have e : K = (fun z ↦ layerGreen ι L m N hN a (x + Pi.single μ 1) z) -
          fun z ↦ layerGreen ι L m N hN a x z := rfl
      rw [e, sub_dotProduct, dotProduct_layerGreen_row ha, dotProduct_layerGreen_row ha,
        hχx x hx0, hχx _ (torusDist_add_single_le x μ), one_mul, one_mul]
    rw [hrow] at hest
    have := abs_le_of_comparison hgeom hsep hϱ hϱ1 hε.le hC hϱε hc hfc hm x hA hKsum hest
    rwa [pow_one] at this

end Main

end LatticeGauge.Multiscale
