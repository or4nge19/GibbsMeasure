/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchLayerZero

/-!
# The weak covariant multiscale slice at a background with small plaquettes

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); a volume hypothesis
`4 L^k ≤ n` (at the sizes of the tower, `N ≥ 4`; the coarse tori of side `2` and `3` are excluded)
and the separation `ϱ ≥ sliceSeparation d L` stand for the print's `M ≥ M₁`. On such a geometry,
at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and `2 d⁴ L⁴ κ₀² ≤ 1/2`, every `1`-form `v` has
(`exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak`) a gauge
function `Λ` with vanishing covariant cell sums and

  `∑ ℓ⁻² ‖v - D_U Λ‖² ≤ K (∑ ‖C_U v‖² + lineAverageEnergy U 1 v) + δ ∑ ℓ⁻² ‖v‖²`,

`K = 72 · 3^d K_g ā L² K_p`, `δ = C(d, L) κ₀²` (explicit): the weak slice, an input of the
absorption `Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`. The pieces:

* `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner`: the local field of an
  admissible patch with its line terms bounded by the near-block sums of a bond term `G` dominating
  the covariant comparison (`MultiscalePatchBox`);
* `sum_patch_ite_sum_sum_ite_isNearBlock_le`, `sum_range_sum_corner_lineTerm_le`,
  `sum_range_sum_corner_fineTerm_le`: the counts of the near bonds of the patches and of the level
  arithmetic of the line terms;
* `sum_patch_sum_sum_ite_patchNear_div_le`: the near errors of the local fields, summed;
* the cover `isPatchCover_patchBump` of the framed fields `T λ_p` and the covariant glue
  `IsPatchCover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le`.

Every constant depends on `d` and `L` only (not on the colour space). The hypothesis on the
background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one` (a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Counting -/

/-- **The near bonds of the admissible patches count each bond at most `2 · 3^d` times**, for
every nonnegative function of the bonds. -/
theorem sum_patch_ite_sum_sum_ite_isNearBlock_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) (F : ι → (ι → ZMod n) → ℝ) (hF : ∀ μ x, 0 ≤ F μ x) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
        IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then F μ x else 0)
      else 0) ≤
      2 * 3 ^ Fintype.card ι * ∑ μ, ∑ x, F μ x := by
  calc _ ≤ ∑ p : Fin (k + 1) × (ι → ZMod n), ∑ μ, ∑ x,
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then F μ x else 0) := by
        refine sum_le_sum fun p _ ↦ ?_
        by_cases hp : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2
        · rw [ite_eq_left hp]
          refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
          by_cases hn : IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
              IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1))
          · rw [ite_eq_left hn, ite_eq_left (⟨hp.1, hp.2, hn.1⟩ : blockCorner L p.1 p.2 = p.2 ∧
              IsAdmissiblePatch L k Ω p.1 p.2 ∧ IsNearBlock L p.1 p.2 (blockCorner L p.1 x))]
          · rw [ite_eq_right hn]
            split_ifs
            · exact hF μ x
            · exact le_rfl
        · rw [ite_eq_right hp]
          exact sum_nonneg fun μ _ ↦ sum_nonneg fun x _ ↦ by
            split_ifs
            · exact hF μ x
            · exact le_rfl
    _ = ∑ μ, ∑ x, ∑ p : Fin (k + 1) × (ι → ZMod n),
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then F μ x else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ μ, ∑ x, 2 * 3 ^ Fintype.card ι * F μ x := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hF μ x)
        exact_mod_cast card_filter_isAdmissiblePatch_le hgeom h3 x
    _ = _ := by simp only [mul_sum]

/-- **The near bonds of a patch, read through `patchNear`**: for every function `f` of the
patches and the bonds, `∑_p ∑_{μ, x} [patchNear p x μ] f = ∑_p [p admissible]
∑_{μ, x} [both ends near p] f`. -/
theorem sum_patch_sum_sum_ite_patchNear_eq (f : Fin (k + 1) × (ι → ZMod n) → ι →
    (ι → ZMod n) → ℝ) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), ∑ μ, ∑ x,
      (if patchNear L k Ω p x μ then f p μ x else 0) =
      ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
          IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then f p μ x else 0)
        else 0) := by
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2
  · rw [ite_eq_left hp]
    exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun x _ ↦ by simp only [patchNear, hp, true_and]
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun μ _ ↦ sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hp h.1

/-- **The line terms of the near blocks, summed over the levels**: for every bond term `G ≥ 0`,
`∑_{j ≤ k} ∑_{corners c₀ of level j} ∑_μ (G j c₀ μ + [1 ≤ j] L⁻³ ∑_{s < L} ∑_{y'}
G (j - 1) (y' + s L^{j - 1} e_μ) μ) ≤ 2 ∑_{j ≤ k} ∑_{y, μ} G j y μ` (the descent counted by
`sum_corner_sum_inv_pow_three_sum_sum_subCorner_le`). -/
theorem sum_range_sum_corner_lineTerm_le (hL : 1 ≤ L) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 0 ≤ G i y μ) :
    ∑ j ∈ range (k + 1), ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
      ∑ μ, (G j c₀ μ + (if 1 ≤ j then ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter
          (fun y' : ι → ZMod n ↦ blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
          G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ else 0)) ≤
      2 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ := by
  have hT0 : ∀ j, 0 ≤ ∑ y, ∑ μ, G j y μ := fun j ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _ _
  have hlev : ∀ j ∈ range (k + 1),
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀), ∑ μ, G j c₀ μ ≤
        ∑ y, ∑ μ, G j y μ := fun j _ ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _ _
  have hdesc : ∀ j ∈ range (k + 1),
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
        ∑ μ, (if 1 ≤ j then ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter
          (fun y' : ι → ZMod n ↦ blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
          G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ else 0) ≤
        if 1 ≤ j then ∑ y, ∑ μ, G (j - 1) y μ else 0 := by
    intro j _
    rcases j with _ | i
    · simp only [ite_eq_right (show ¬ (1 ≤ 0) by omega), sum_const_zero, le_refl]
    · simp only [ite_eq_left (show 1 ≤ i + 1 by omega), add_tsub_cancel_right]
      exact sum_corner_sum_inv_pow_three_sum_sum_subCorner_le hL i (G i) (hG i)
  have hshift : ∑ j ∈ range (k + 1), (if 1 ≤ j then ∑ y, ∑ μ, G (j - 1) y μ else 0) =
      ∑ i ∈ range k, ∑ y, ∑ μ, G i y μ := by
    rw [sum_range_succ']
    simp only [ite_eq_right (show ¬ (1 ≤ 0) by omega), add_zero, Nat.le_add_left, ↓reduceIte,
      add_tsub_cancel_right]
  have hsub : ∑ i ∈ range k, ∑ y, ∑ μ, G i y μ ≤ ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ ↦ hT0 j
  simp only [sum_add_distrib]
  refine (add_le_add (sum_le_sum hlev) (sum_le_sum hdesc)).trans ?_
  rw [hshift]
  linarith

/-- **The fine terms of the near blocks, summed over the levels**: for every bond term `G ≥ 0`,
`∑_{j ≤ k} ∑_{corners c₀ of level j} [1 ≤ j] ∑_μ ∑_{c'} G (j - 1) c' μ ≤ ∑_{j ≤ k} ∑_{y, μ} G j y μ`
(`sum_corner_sum_sum_subCorner_le`). -/
theorem sum_range_sum_corner_fineTerm_le (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 0 ≤ G i y μ) :
    ∑ j ∈ range (k + 1), ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
      (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L (j - 1) c' = c' ∧ blockCorner L j c' = c₀), G (j - 1) c' μ else 0) ≤
      ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ := by
  rw [sum_range_succ']
  simp only [ite_eq_right (show ¬ (1 ≤ 0) by omega), sum_const_zero, add_zero, Nat.le_add_left,
    ↓reduceIte, add_tsub_cancel_right]
  refine (sum_le_sum fun i _ ↦ sum_corner_sum_sum_subCorner_le i (G i) (hG i)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _ _

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The local field of a patch with its line terms bounded by a bond term -/

/-- `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner` from the plaquettes within
`rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 4 d L`: a patch whose cube has layer `0` takes the
field `0`, any other reads the plaquettes of its corner box, near a site of positive layer. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 4 * (Fintype.card ι : ℝ) * L ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                  IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then ∑ μ, (G j c₀ μ + (if 1 ≤ j then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
                    G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (j - 1) c' = c' ∧
                    blockCorner L j c' = c₀), G (j - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) := by
  have h3 : 3 * L ^ k < n := by
    have := Nat.one_le_pow k L hgeom.one_le
    omega
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · exact exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_level_zero hgeom h4
      hj0 hc hadm A G hG
  by_cases hpos : ∃ y₀ : ι → ZMod n, (∀ ν, (y₀ ν - nearBase L j c ν).val < 4 * L ^ j) ∧
      0 < layer k Ω y₀
  swap
  · have hz : ∀ y : ι → ZMod n, (∀ ν, (y ν - nearBase L j c ν).val < 4 * L ^ j) →
        layer k Ω y = 0 := fun y hy ↦ by
      by_contra h
      exact hpos ⟨y, hy, Nat.pos_of_ne_zero h⟩
    have hb0 : ∀ ν, (nearBase L j c ν - nearBase L j c ν).val < 4 * L ^ j := fun ν ↦ by
      rw [sub_self, ZMod.val_zero]
      have := Nat.one_le_pow j L hgeom.one_le
      omega
    have hj1' : j = 1 := by
      have h1 := (hadm _ hb0).2
      rw [hz _ hb0] at h1
      omega
    exact exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_layer_zero hgeom h4
      hj1' hj hc hz A G hG
  obtain ⟨y₀, hy₀c, hy₀l⟩ := hpos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hUb : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox (nearBase L j c) (4 * L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p hp ↦ hU p (by
    have hps : ∀ ν, (p.site ν - nearBase L j c ν).val < 4 * L ^ j := by
      obtain ⟨i, hi, -, -⟩ := hp
      intro ν
      rw [← hi]
      simp only [cornerBoxSite, add_sub_cancel_left, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (i ν).2
    refine ⟨y₀, hy₀l, (torusDist_le_mul_of_val_sub_lt hps hy₀c).trans ?_⟩
    have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω y₀ := by
      rw [layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 (hadm y₀ hy₀c).2
    have hcast : ((4 * L ^ j - 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ j := by
      have h := Nat.sub_le (4 * L ^ j) 1
      exact_mod_cast h
    have hℓ0 : 0 ≤ layerScale L k Ω y₀ := (layerScale_pos hgeom.one_le y₀).le
    have h4d := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 4 * Fintype.card ι)
    calc (Fintype.card ι : ℝ) * ((4 * L ^ j - 1 : ℕ) : ℝ) ≤ Fintype.card ι * (4 * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)
      _ ≤ 4 * Fintype.card ι * L * layerScale L k Ω y₀ := by linarith
      _ ≤ rP * layerScale L k Ω y₀ := mul_le_mul_of_nonneg_right hrP hℓ0)
  obtain ⟨g, hg, hv⟩ := exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch_of_near
    hgeom h4 ho ho' hsep hϱ hκ₀ (le_trans (by nlinarith [(Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι)]) hrP) hU hsmall hadj hj hc hadm hUb
  obtain ⟨lam, hlam0, hlamE⟩ := hv fun μ x ↦ euclideanField A (x, μ)
  refine ⟨lam, hlam0, hlamE.trans ?_⟩
  have hGp : ∀ i, i ≤ j → ∀ y μ,
      (∀ ν, (y ν - nearBase L j c ν).val + 2 * L ^ i ≤ 4 * L ^ j) →
      levelLineTerm L k Ω (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField A (x, μ))) i y μ ≤ G i y μ := fun i hi y μ hy ↦
    (levelLineTerm_gaugeField_le_of_isAdmissiblePatch ho ho' hgeom h4 hj hκ₀ hg A hi y μ
      hy).trans (hG i y μ)
  have hLine := levelBondWeight_mul_nearLine_le_of_le hgeom h3 hj hc hadm _ G hGp
  have hFine := inv_sq_mul_patchFine_le_of_le hgeom h3 hj hc hadm _ G hGp
  have ha : 0 ≤ 4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) := by positivity
  have hLP : 0 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L :=
    mul_nonneg (by positivity) (patchConst_nonneg _ _)
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hLine) hFine) hLP) ha) le_rfl

/-- **The local field of an admissible patch, its line terms bounded by a bond term** (the covariant
model of the averages, weaker than CMP 99 (3.19) in the object): under the hypotheses of
`exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch`, for every bond term `G` with
`2 [bond] W_i ‖Q_i(U) v‖² + 2 ε₀² [bond] (L^i)⁻³ ∑_{lines} ‖v‖² ≤ G i y μ`
(`ε₀ = 4 d (d + 1) L² κ₀`), every `1`-form `v` has a field `λ` with vanishing covariant cell sums on
the near cells and, on the near bonds,
`∑ ℓ⁻² ‖v - D_U λ‖² ≤ a (L² K (2 ∑_{near} ‖C_U v‖² + 8 d η² ∑_{near} ‖v‖² + LH + LF)) + b V`,
`LH`, `LF` the near-block sums of `G` of `levelBondWeight_mul_nearLine_le_of_le` and
`inv_sq_mul_patchFine_le_of_le`, `a = 4 + 2 c₁ κ₀²`, `b = 2 c₁ κ₀²`, `K = patchConst d L`. The
hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                  IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then ∑ μ, (G j c₀ μ + (if 1 ≤ j then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
                    G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (j - 1) c' = c' ∧
                    blockCorner L j c' = c₀), G (j - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) :=
  exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near hgeom h4 ho ho' hsep
    hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall hadj hj hc hadm A G hG

/-- `exists_forall_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner` from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 4 d L`. -/
theorem exists_forall_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 4 * (Fintype.card ι : ℝ) * L ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : Fin (k + 1) × (ι → ZMod n) → (ι → ZMod n) → 𝔼, ∀ p : Fin (k + 1) × (ι → ZMod n),
      blockCorner L p.1 p.2 = p.2 → IsAdmissiblePatch L k Ω p.1 p.2 →
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L p.1 p.2 (blockCorner L p.1 c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
                (IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) ∧
                  IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι *
                (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ (p.1 : ℕ)) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then ∑ μ, (G p.1 c₀ μ + (if 1 ≤ (p.1 : ℕ) then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (p.1 - 1) y' = y' ∧ blockCorner L p.1 y' = c₀),
                    G (p.1 - 1) (y' + (s * L ^ ((p.1 : ℕ) - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then (if 1 ≤ (p.1 : ℕ) then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (p.1 - 1) c' = c' ∧
                    blockCorner L p.1 c' = c₀), G (p.1 - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
              IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) := by
  refine ⟨fun p ↦ if h : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
    Classical.choose (exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near hgeom
      h4 ho ho' hsep hϱ hκ₀ hrP hU hsmall hadj (Nat.le_of_lt_succ p.1.2) h.1 h.2 A G hG) else 0,
    fun p hc hadm ↦ ?_⟩
  beta_reduce
  rw [dite_eq_left (⟨hc, hadm⟩ : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2)]
  exact Classical.choose_spec
    (exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near hgeom h4 ho ho' hsep
      hϱ hκ₀ hrP hU hsmall hadj (Nat.le_of_lt_succ p.1.2) hc hadm A G hG)

/-- **The local fields of all the admissible patches** (the covariant model of the averages, weaker
than CMP 99 (3.19) in the object): `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner`
chosen at every admissible patch `p = (j, c)`. The hypothesis on the background has the compiled
non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_forall_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : Fin (k + 1) × (ι → ZMod n) → (ι → ZMod n) → 𝔼, ∀ p : Fin (k + 1) × (ι → ZMod n),
      blockCorner L p.1 p.2 = p.2 → IsAdmissiblePatch L k Ω p.1 p.2 →
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L p.1 p.2 (blockCorner L p.1 c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
                (IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) ∧
                  IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι *
                (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ (p.1 : ℕ)) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then ∑ μ, (G p.1 c₀ μ + (if 1 ≤ (p.1 : ℕ) then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (p.1 - 1) y' = y' ∧ blockCorner L p.1 y' = c₀),
                    G (p.1 - 1) (y' + (s * L ^ ((p.1 : ℕ) - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then (if 1 ≤ (p.1 : ℕ) then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (p.1 - 1) c' = c' ∧
                    blockCorner L p.1 c' = c₀), G (p.1 - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
              IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) :=
  exists_forall_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near hgeom h4 ho ho'
    hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall hadj A G hG

/-! ### The near errors of the local fields, summed over the patches -/

/-- **The near errors of the local fields of the admissible patches, summed** (the covariant model
of the averages, weaker than CMP 99 (3.19) in the object): if every admissible patch `p = (j, c)`
carries a field `λ_p` with the bound of
`exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner` (constants `a`, `b ≥ 0`, a bond
term `G ≥ 0`), then
`∑_p ∑_{near bonds of p} ℓ⁻² ‖v - D_U λ_p‖² ≤ a L² K 3^d (4 ∑ ‖C_U v‖² +
256 d³ L⁴ κ₀² ∑ ℓ⁻² ‖v‖² + 3 ∑_{j ≤ k} ∑_{y, μ} G j y μ) + 2 · 3^d b ∑ ℓ⁻² ‖v‖²`,
`K = patchConst d L`: each bond, plaquette and near block is counted by at most `2 · 3^d`
admissible patches. -/
theorem sum_patch_sum_sum_ite_patchNear_div_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (A : ((ι → ZMod n) × ι) × κ → ℂ)
    (G : ℕ → (ι → ZMod n) → ι → ℝ) (hG : ∀ i y μ, 0 ≤ G i y μ)
    (lam : Fin (k + 1) × (ι → ZMod n) → (ι → ZMod n) → 𝔼)
    (hlam : ∀ p : Fin (k + 1) × (ι → ZMod n), blockCorner L p.1 p.2 = p.2 →
      IsAdmissiblePatch L k Ω p.1 p.2 →
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0) ≤
        a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
                (IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) ∧
                  IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι *
                (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ (p.1 : ℕ)) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then ∑ μ, (G p.1 c₀ μ + (if 1 ≤ (p.1 : ℕ) then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (p.1 - 1) y' = y' ∧ blockCorner L p.1 y' = c₀),
                    G (p.1 - 1) (y' + (s * L ^ ((p.1 : ℕ) - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
                (if IsNearBlock L p.1 p.2 c₀ then (if 1 ≤ (p.1 : ℕ) then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (p.1 - 1) c' = c' ∧
                    blockCorner L p.1 c' = c₀), G (p.1 - 1) c' μ else 0) else 0))) +
        b * ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
              IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0)) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0)
      else 0) ≤
      a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L * 3 ^ Fintype.card ι *
        (4 * ∑ μ, ∑ ν, ∑ x, ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
            euclideanField A (x, ν)) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
            euclideanField A (x, μ))‖ ^ 2 +
          256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
            ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 +
          3 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ)) +
      2 * 3 ^ Fintype.card ι * b *
        ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hLP : 0 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L :=
    mul_nonneg (by positivity) (patchConst_nonneg _ _)
  obtain ⟨N, hN⟩ : ∃ N : Fin (k + 1) × (ι → ZMod n) → ℝ, ∀ p, N p =
      if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
            (IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) ∧
              IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single ν 1))) then
          ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
              euclideanField A (x, ν)) -
            ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
              euclideanField A (x, μ))‖ ^ 2 else 0) else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin (k + 1) × (ι → ZMod n) → ℝ, ∀ p, S p =
      if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        (((L : ℝ) ^ (p.1 : ℕ)) ^ 2)⁻¹ * ∑ ν, ∑ y,
          (if IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
            ‖euclideanField A (y, ν)‖ ^ 2 else 0) else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin (k + 1) × (ι → ZMod n) → ℝ, ∀ p, H p =
      if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
          (if IsNearBlock L p.1 p.2 c₀ then ∑ μ, (G p.1 c₀ μ + (if 1 ≤ (p.1 : ℕ) then
            ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
              blockCorner L (p.1 - 1) y' = y' ∧ blockCorner L p.1 y' = c₀),
              G (p.1 - 1) (y' + (s * L ^ ((p.1 : ℕ) - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
            else 0)) else 0) else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin (k + 1) × (ι → ZMod n) → ℝ, ∀ p, F p =
      if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
          (if IsNearBlock L p.1 p.2 c₀ then (if 1 ≤ (p.1 : ℕ) then ∑ μ, ∑ c' ∈ univ.filter
            (fun c' : ι → ZMod n ↦ blockCorner L (p.1 - 1) c' = c' ∧
              blockCorner L p.1 c' = c₀), G (p.1 - 1) c' μ else 0) else 0) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Fin (k + 1) × (ι → ZMod n) → ℝ, ∀ p, V p =
      if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
            IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hpt : ∀ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam p (x + Pi.single μ 1)) - lam p x)‖ ^ 2 else 0)
      else 0) ≤
      a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * 2 * N p +
        a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
          (128 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * κ₀ ^ 2) * S p +
        a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * H p +
        a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * F p + b * V p := by
    intro p
    by_cases hp : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2
    · rw [hN, hS, hH, hF, hV, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, ite_eq_left hp,
        ite_eq_left hp, ite_eq_left hp]
      have h := hlam p hp.1 hp.2
      have hη : (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ (p.1 : ℕ)) ^ 2 =
          16 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
            (((L : ℝ) ^ (p.1 : ℕ)) ^ 2)⁻¹ := by ring
      rw [hη] at h
      linarith
    · rw [hN, hS, hH, hF, hV, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, ite_eq_right hp,
        ite_eq_right hp, ite_eq_right hp]
      simp
  have hs := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin (k + 1) × (ι → ZMod n)))) ↦ hpt p
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hNs : ∑ p, N p ≤ 2 * 3 ^ Fintype.card ι * ∑ μ, ∑ ν, ∑ x,
      ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ))‖ ^ 2 :=
    (sum_congr rfl fun p _ ↦ hN p).trans_le (sum_patch_ite_sum_ite_nearPlaquette_le hgeom h3
      (fun μ ν x ↦ ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ))‖ ^ 2) fun _ _ _ ↦ sq_nonneg _)
  have hSs : ∑ p, S p ≤ 2 * 3 ^ Fintype.card ι *
      ∑ ν, ∑ y, (layerScale L k Ω y ^ 2)⁻¹ * ‖euclideanField A (y, ν)‖ ^ 2 :=
    (sum_congr rfl fun p _ ↦ hS p).trans_le (sum_patch_ite_inv_sq_sum_ite_isNearBlock_le hgeom h3
      (fun ν y ↦ ‖euclideanField A (y, ν)‖ ^ 2) fun _ _ ↦ sq_nonneg _)
  have hHs : ∑ p, H p ≤ 3 ^ Fintype.card ι * (2 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ) :=
    ((sum_congr rfl fun p _ ↦ hH p).trans_le (sum_patch_ite_sum_ite_isNearBlock_le
      (fun j c₀ ↦ ∑ μ, (G j c₀ μ + (if 1 ≤ j then ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L,
        ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
          G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ else 0)))
      fun j c₀ ↦ sum_nonneg fun μ _ ↦ add_nonneg (hG _ _ _) (by
        split_ifs
        · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _ _)
        · exact le_rfl))).trans
      (mul_le_mul_of_nonneg_left (sum_range_sum_corner_lineTerm_le hL G hG) (by positivity))
  have hFs : ∑ p, F p ≤ 3 ^ Fintype.card ι * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ :=
    ((sum_congr rfl fun p _ ↦ hF p).trans_le (sum_patch_ite_sum_ite_isNearBlock_le
      (fun j c₀ ↦ if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L (j - 1) c' = c' ∧ blockCorner L j c' = c₀), G (j - 1) c' μ else 0)
      fun j c₀ ↦ by
        split_ifs
        · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _ _
        · exact le_rfl)).trans
      (mul_le_mul_of_nonneg_left (sum_range_sum_corner_fineTerm_le G hG) (by positivity))
  have hVs : ∑ p, V p ≤ 2 * 3 ^ Fintype.card ι *
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 :=
    (sum_congr rfl fun p _ ↦ hV p).trans_le (sum_patch_ite_sum_sum_ite_isNearBlock_le hgeom h3
      (fun μ x ↦ (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2)
      fun μ x ↦ by positivity)
  have hc : 0 ≤ a * ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) := mul_nonneg ha hLP
  have e1 := mul_le_mul_of_nonneg_left hNs (mul_nonneg hc (by norm_num : (0 : ℝ) ≤ 2))
  have e2 := mul_le_mul_of_nonneg_left hSs (mul_nonneg hc
    (by positivity : (0 : ℝ) ≤ 128 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * κ₀ ^ 2))
  have e3 := mul_le_mul_of_nonneg_left hHs hc
  have e4 := mul_le_mul_of_nonneg_left hFs hc
  have e5 := mul_le_mul_of_nonneg_left hVs hb
  linarith

/-! ### The weak slice -/

/-- `exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak` from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 4 d L`. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 4 * (Fintype.card ι : ℝ) * L ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ Λ : (ι → ZMod n) → 𝔼,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (Λ x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖euclideanField A (x, μ) - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x)‖ ^ 2 ≤
        72 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
          (∑ μ, ∑ ν, ∑ x,
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U 1 A) +
        12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
                (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
                (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
                  192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
              256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
                (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) * κ₀ ^ 2 *
          ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 := by
  have hL : 0 < L := by omega
  have h1L := Nat.one_le_pow k L hL
  have h3 : 3 * L ^ k < n := by omega
  have hn : L ^ k < n := by omega
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ4 : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ := by
    refine le_trans ?_ hϱ
    unfold sliceSeparation
    linarith
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    linarith
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := fun x μ ↦
    layer_add_single_le hgeom hsep hϱ1 x μ
  obtain ⟨G, hG⟩ : ∃ G : ℕ → (ι → ZMod n) → ι → ℝ, ∀ i y μ, G i y μ =
      2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hG0 : ∀ i y μ, 0 ≤ G i y μ := fun i y μ ↦ by
    rw [hG]
    unfold levelBondWeight
    positivity
  obtain ⟨lam, hlam⟩ :=
    exists_forall_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_near hgeom h4 ho ho'
      hsep hϱ4 hκ₀ hrP hU hsmall hadj A G fun i y μ ↦ (hG i y μ).ge
  have hcover := isPatchCover_patchBump hgeom h3 hsep hϱ
    (fun p x ↦ ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam p x))
    fun p hc hadm ↦ (hlam p hc hadm).1
  obtain ⟨Λ, hΛ, hbound⟩ :=
    hcover.exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_of_near
      hgeom hn ho ho' hsep hϱ4 hκ₀ (le_trans (by
        have : (1 : ℝ) ≤ L := by exact_mod_cast hL
        nlinarith) hrP) hU hsmall hadj (fun μ x ↦ euclideanField A (x, μ)) (patchNear L k Ω)
      (fun p x μ h ↦ patchNear_of_patchBump_ne_zero hgeom h3 hsep hϱ h μ)
      (fun p c x μ _ hcp hx hx' ↦ patchNear_of_patchCov hgeom h3 hcp hx hx')
  refine ⟨Λ, hΛ, hbound.trans ?_⟩
  have ha : 0 ≤ 4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) := by positivity
  have hb : 0 ≤ 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) := by positivity
  have hsum := sum_patch_sum_sum_ite_patchNear_div_le hgeom h3 ha hb A G hG0 lam
    fun p hc hadm ↦ (hlam p hc hadm).2
  have hTD := sum_sum_sum_ite_isLevelBond_inv_pow_three_le hgeom hL2 univ
    (fun μ z ↦ ‖euclideanField A (z, μ)‖ ^ 2) fun _ _ ↦ sq_nonneg _
  have hGs : ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ =
      2 * lineAverageEnergy univ o L k Ω U 1 A +
        2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
          ∑ i ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω i y μ then
            (((L : ℝ) ^ i) ^ 3)⁻¹ * ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y),
              ∑ t ∈ range (L ^ i),
                ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) := by
    rw [lineAverageEnergy]
    simp only [hG, sum_add_distrib, mul_sum]
  have hKg := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  have hKp := patchConst_nonneg (Fintype.card ι) L
  have hX : 0 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L * 3 ^ Fintype.card ι :=
    mul_nonneg (mul_nonneg (by positivity) hKp) (by positivity)
  have hNC0 : 0 ≤ ∑ μ, ∑ ν, ∑ x,
      ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ))‖ ^ 2 := by positivity
  have hLAE0 : 0 ≤ lineAverageEnergy univ o L k Ω U 1 A := by
    unfold lineAverageEnergy levelBondWeight
    positivity
  have hSV0 : 0 ≤ ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 := by
    positivity
  have hGs0 : 0 ≤ ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG0 _ _ _
  have hε : 0 ≤ 2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 := by
    positivity
  have hY : 3 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ ≤
      3 * (2 * lineAverageEnergy univ o L k Ω U 1 A +
        2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
          (2 * ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2)) := by
    rw [hGs]
    have := mul_le_mul_of_nonneg_left hTD hε
    linarith
  have hā : 4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) ≤
      4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) := by
    have := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ 64 * (L : ℝ) ^ 2 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) by positivity)
    linarith
  have hā0 : 0 ≤ 4 + 32 * (L : ℝ) ^ 2 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) := by positivity
  have hYs := add_le_add (le_refl (4 * ∑ μ, ∑ ν, ∑ x,
      ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ))‖ ^ 2 +
      256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
        ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2)) hY
  have hY0 : 0 ≤ 4 * ∑ μ, ∑ ν, ∑ x,
      ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ))‖ ^ 2 +
      256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
        ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 +
      3 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, G j y μ :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hNC0) (mul_nonneg (by positivity) hSV0))
      (mul_nonneg (by norm_num) hGs0)
  have h2 := mul_le_mul hā (mul_le_mul_of_nonneg_left hYs hX) (mul_nonneg hX hY0) hā0
  have h12 : (0 : ℝ) ≤ 12 * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) :=
    mul_nonneg (by norm_num) hKg
  refine (mul_le_mul_of_nonneg_left (le_of_eq (sum_patch_sum_sum_ite_patchNear_eq _)) h12).trans
    ((mul_le_mul_of_nonneg_left hsum h12).trans ?_)
  have h2' := mul_le_mul_of_nonneg_left h2 h12
  have hM := mul_nonneg (mul_nonneg (mul_nonneg h12 hā0) hX) hNC0
  linarith

/-- **The weak covariant multiscale slice** (THE VOLUME HYPOTHESIS `4 L^k ≤ n` FIRST: at the sizes
of the tower `n = L^k N` it is `N ≥ 4`, the condition of the flat slice, and it excludes the coarse
tori of side `2` and `3`; the covariant model of the averages, weaker than CMP 99 (3.19) in the
object; the separation `ϱ ≥ sliceSeparation d L` in place of `M ≥ M₁`; the plaquettes only). On a
multiscale geometry with `L ≥ 2`, at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and
`2 d⁴ L⁴ κ₀² ≤ 1/2`, every `1`-form `v` has a gauge function `Λ` with vanishing covariant sums on
every cell and
`∑_{μ, x} ℓ⁻² ‖v - D_U Λ‖² ≤ K (∑ ‖C_U v‖² + lineAverageEnergy univ o L k Ω U 1 v) +
δ ∑_{μ, x} ℓ⁻² ‖v‖²`, `K = 72 · 3^d K_g ā L² K_p`,
`δ = 12 · 3^d K_g (ā L² K_p (256 d³ L⁴ + 192 d² (d + 1)² L⁴) + 256 d⁴ L⁶ (1 + 6 d² 36^d)) κ₀²`,
`K_g = layerGlueConst d L 4 (2 · 3^d)`, `K_p = patchConst d L`, `ā = 4 + 32 L² (1 + 6 d² 36^d)`:
constants of `d` and `L` only. The hypothesis `hweak` of
`Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`. The hypothesis on the background has the
compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ Λ : (ι → ZMod n) → 𝔼,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (Λ x) = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖euclideanField A (x, μ) - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x)‖ ^ 2 ≤
        72 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
          (∑ μ, ∑ ν, ∑ x,
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U 1 A) +
        12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
                (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
                (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
                  192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
              256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
                (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) * κ₀ ^ 2 *
          ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 :=
  exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak_of_near hgeom
    hL2 h4 ho ho' hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall A

end LatticeGauge.Multiscale
