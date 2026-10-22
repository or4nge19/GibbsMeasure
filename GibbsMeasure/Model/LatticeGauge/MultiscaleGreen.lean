/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Multiscale
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# Multiscale covariant Green functions in `L²`

On the fine torus `(ℤ/n)^ι` with nested domains `Ω 1 ⊇ ⋯ ⊇ Ω k`, each a union of blocks of
side `L ^ j` (`LatticeGauge.Multiscale`), a site `x` lies in the cell of side
`ℓ(x) = L ^ j(x)` of its layer `j(x)` (`layerScale`), with corner `layerCorner L k Ω x`. The
multiscale covariant operator on fields with values in `ℂ^κ` transported by a unitary gauge field
`U` is `B = Dᴴ D + Qᴴ W Q`: `D` the covariant difference along all bonds and `Q` an averaging
operation on the cells, weighted on the cell of corner `c` by `W c = a ℓ(c)^{-2-d}`. This is the
operator `Δ_U + Q'* a Q'` of T. Bałaban, CMP 99 (1985) (3.24), in units of the fine spacing, with
the averaging of order `j` on the layer `j` (the cells of layer `0` are single sites).

**Weights.** The distance to a set in the layer distance is `1`-Lipschitz
(`abs_infLayerDist_sub_infLayerDist_le`); along a bond it moves by at most the bond cost
`L ^ {-max (j(x), j(y))}` (`layerDist_add_single_le`), and inside a cell by at most `2 d`.

**The conjugation cost** (`multiscale` section). With `Γ x = γ ℓ(x)^{-2}`, the second-order
cost of conjugating `Dᴴ D` by `exp a`, `a = ε ρ` with `ρ` `1`-Lipschitz in the layer distance, is
at most `s Γ x` in every row, `s` of order `ε²`; the averaging term costs at most
`a m² (cosh (2 d ε) - 1) ℓ(x)^{-2}`.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The layer distance on the torus -/

section Distance

variable {L : ℕ}

omit [Fintype ι] [NeZero n] in
theorem torus_connected [Finite ι] : (𝕋 : SimpleGraph (ι → ZMod n)).Connected :=
  addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)

omit [DecidableEq ι] [NeZero n] in
theorem layerCost_nonneg' (x y : ι → ZMod n) : 0 ≤ layerCost (L : ℝ) k Ω x y :=
  layerCost_nonneg (Nat.cast_nonneg L) x y

/-- The **scale of the cell of `x`**: `ℓ(x) = L ^ j(x)`. -/
noncomputable def layerScale (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) : ℝ :=
  (L : ℝ) ^ layer k Ω x

omit [DecidableEq ι] [NeZero n] in
theorem layerScale_pos (hL : 0 < L) (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
  pow_pos (Nat.cast_pos.2 hL) _

omit [DecidableEq ι] [NeZero n] in
theorem one_le_layerScale (hL : 1 ≤ L) (x : ι → ZMod n) : 1 ≤ layerScale L k Ω x :=
  one_le_pow₀ (by exact_mod_cast hL)

omit [NeZero n] in
/-- **A bond costs at most the inverse scale of either end.** -/
theorem layerDist_add_single_le (hL : 1 ≤ L) (x : ι → ZMod n) (μ : ι) :
    layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤ (layerScale L k Ω x)⁻¹ ∧
      layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤
        (layerScale L k Ω (x + Pi.single μ 1))⁻¹ := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : ∀ u v, 0 ≤ layerCost (L : ℝ) k Ω u v := fun u v ↦ layerCost_nonneg' u v
  by_cases hx : x = x + Pi.single μ 1
  · rw [← hx, layerDist, weightedDist_self hc]
    exact ⟨inv_nonneg.2 (layerScale_pos hL x).le,
      inv_nonneg.2 (layerScale_pos hL _).le⟩
  · have hadj : (𝕋 : SimpleGraph (ι → ZMod n)).Adj x (x + Pi.single μ 1) :=
      (addCayley_adj_iff_neg_add_mem _).2 ⟨Ne.symm hx, Or.inl ⟨μ, by simp⟩⟩
    have h := weightedDist_le_of_adj hc hadj
    have hcost : layerCost (L : ℝ) k Ω x (x + Pi.single μ 1) =
        (L : ℝ)⁻¹ ^ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) := rfl
    have hinv : ∀ j, j ≤ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) →
        (L : ℝ)⁻¹ ^ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) ≤ ((L : ℝ) ^ j)⁻¹ :=
      fun j hj ↦ by
        rw [← inv_pow]
        exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hL') hj
    refine ⟨h.trans ?_, h.trans ?_⟩
    · rw [hcost]; exact hinv _ (le_max_left _ _)
    · rw [hcost]; exact hinv _ (le_max_right _ _)

/-- The layer distance from the nearest point of a nonempty set `F`. -/
noncomputable def infLayerDist (L : ℕ) (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (x : ι → ZMod n) : ℝ :=
  F.inf' hF fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x

omit [NeZero n] in
theorem infLayerDist_eq_zero {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {x : ι → ZMod n}
    (hx : x ∈ F) : infLayerDist L k Ω F hF x = 0 := by
  have hc : ∀ u v, 0 ≤ layerCost (L : ℝ) k Ω u v := fun u v ↦ layerCost_nonneg' u v
  refine le_antisymm ?_ (le_inf' hF _ fun z _ ↦ layerDist_nonneg (Nat.cast_nonneg L) z x)
  exact (inf'_le _ hx).trans_eq (by rw [layerDist, weightedDist_self hc])

omit [NeZero n] in
theorem infLayerDist_nonneg {F : Finset (ι → ZMod n)} (hF : F.Nonempty) (x : ι → ZMod n) :
    0 ≤ infLayerDist L k Ω F hF x :=
  le_inf' hF _ fun z _ ↦ layerDist_nonneg (Nat.cast_nonneg L) z x

omit [NeZero n] in
/-- **The distance to a set is `1`-Lipschitz** in the layer distance. -/
theorem abs_infLayerDist_sub_infLayerDist_le {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    (x y : ι → ZMod n) :
    |infLayerDist L k Ω F hF x - infLayerDist L k Ω F hF y| ≤ layerDist 𝕋 (L : ℝ) k Ω x y := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ x y, infLayerDist L k Ω F hF x ≤
      infLayerDist L k Ω F hF y + layerDist 𝕋 (L : ℝ) k Ω y x := fun x y ↦ by
    obtain ⟨z, hz, hzy⟩ := exists_mem_eq_inf' hF fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z y
    calc infLayerDist L k Ω F hF x ≤ layerDist 𝕋 (L : ℝ) k Ω z x := inf'_le _ hz
      _ ≤ layerDist 𝕋 (L : ℝ) k Ω z y + layerDist 𝕋 (L : ℝ) k Ω y x :=
          layerDist_triangle torus_connected hL0 z y x
      _ = infLayerDist L k Ω F hF y + layerDist 𝕋 (L : ℝ) k Ω y x := by
          rw [infLayerDist, hzy]
  rw [abs_le]
  have h1 := key x y
  have h2 := key y x
  rw [layerDist_comm hL0 y x] at h1
  constructor <;> linarith

end Distance

/-! ### The multiscale operator -/

section Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The covariant difference along all bonds of the torus. -/
noncomputable abbrev torusDiffMatrix
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ :=
  covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U

/-- The weight `a ℓ(c)^{-2-d}` of the averaging term on the cell of corner `c`. -/
noncomputable def cellWeight (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) (c : ι → ZMod n) :
    ℝ :=
  a / layerScale L k Ω c ^ (2 + Fintype.card ι)

/-- **The multiscale covariant operator** `B = Dᴴ D + Qᴴ W Q` for an averaging matrix `Q` whose
rows are indexed by the cell corners (and colours), with the weights `W = cellWeight`. -/
noncomputable def multiscaleOperator (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  (torusDiffMatrix U)ᴴ * torusDiffMatrix U +
    Qᴴ * diagonal (fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * Q

variable {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

theorem isHermitian_multiscaleOperator :
    (multiscaleOperator L k Ω U Q a).IsHermitian := by
  refine (isHermitian_conjTranspose_mul_self _).add (isHermitian_conjTranspose_mul_mul Q ?_)
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext b
  simp

/-- **The quadratic form of the multiscale operator**: the covariant energy plus the weighted
squared averages. -/
theorem re_star_dotProduct_multiscaleOperator_mulVec (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) =
      covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (euclideanField v) +
        ∑ b, cellWeight L k Ω a b.1 * ‖(Q *ᵥ v) b‖ ^ 2 := by
  rw [multiscaleOperator, add_mulVec, dotProduct_add, map_add, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec, re_star_dotProduct_covariantDiffMatrix_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
  congr 1
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.ofReal_pow, ← RCLike.re_to_complex, RCLike.ofReal_re]

/-- The covariant difference is controlled by the multiscale operator for `a ≥ 0`. -/
theorem sum_norm_torusDiffMatrix_mulVec_sq_le (ha : 0 ≤ a) (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖(torusDiffMatrix U *ᵥ v) b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) := by
  rw [re_star_dotProduct_multiscaleOperator_mulVec, ← re_star_dotProduct_self,
    re_star_dotProduct_covariantDiffMatrix_mulVec]
  have : 0 ≤ ∑ b, cellWeight L k Ω a b.1 * ‖(Q *ᵥ v) b‖ ^ 2 :=
    sum_nonneg fun b _ ↦ mul_nonneg (div_nonneg ha (pow_nonneg (pow_nonneg
      (Nat.cast_nonneg L) _) _)) (by positivity)
  linarith

end Operator

/-! ### The lower bound from the cells -/

section LowerBound

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **The covariant energy of the cell of corner `c`**: the bonds with both ends in the cell. -/
noncomputable def cellEnergy (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (φ : (ι → ZMod n) → H) : ℝ :=
  ∑ x, ∑ μ, if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
    ‖(U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + Pi.single μ 1)) - φ x‖ ^ 2 else 0

theorem cellEnergy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (φ : (ι → ZMod n) → H) : 0 ≤ cellEnergy L k Ω U c φ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- **The cells share no bond**: their energies add up to at most the covariant energy. -/
theorem sum_cellEnergy_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (φ : (ι → ZMod n) → H) :
    ∑ c, cellEnergy L k Ω U c φ ≤ covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U φ := by
  rw [covariantEnergy]
  simp only [cellEnergy, ite_true]
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [Fintype.sum_eq_single (layerCorner L k Ω x) fun c hc ↦
    ite_eq_right_iff.2 fun h ↦ absurd h.1.symm hc]
  split_ifs
  · exact le_rfl
  · positivity

/-- **The lower bound from the cells.** Let `Ω j` be nested unions of blocks of side `L ^ j`.
If on every cell of corner `c`,
`γ ℓ(c)^{-2} ∑_{x ∈ cell} ‖v x‖² ≤ cellEnergy c v + W c ∑_i ‖(Q v) (c, i)‖²`, then
`∑_x γ ℓ(x)^{-2} ‖v x‖² ≤ Re ⟨v, B v⟩`. -/
theorem sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a) {γ : ℝ}
    (hcell : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
      γ / layerScale L k Ω c ^ 2 *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
        cellEnergy L k Ω U c (euclideanField v) +
          cellWeight L k Ω a c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2)
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, γ / layerScale L k Ω b.1 ^ 2 * ‖v b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) := by
  set φ := euclideanField v
  have hφ : ∀ x, ‖φ x‖ ^ 2 = ∑ i, ‖v (x, i)‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hscale : ∀ x, layerScale L k Ω (layerCorner L k Ω x) = layerScale L k Ω x := fun x ↦ by
    rw [layerScale, layerScale, layer_layerCorner hL hΩ hblock]
  have hW : ∀ c, 0 ≤ cellWeight L k Ω a c := fun c ↦
    div_nonneg ha (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  -- regroup by cells
  have h1 : ∑ b, γ / layerScale L k Ω b.1 ^ 2 * ‖v b‖ ^ 2 =
      ∑ c, γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← hφ]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := layerCorner L k Ω)
      (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_filter] at hx
    rw [← hscale x, hx.2]
  have h2 : ∀ c, γ / layerScale L k Ω c ^ 2 *
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2 ≤
        cellEnergy L k Ω U c φ + cellWeight L k Ω a c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2 := fun c ↦ by
    by_cases hc : layerCorner L k Ω c = c
    · exact hcell v c hc
    · have hempty : univ.filter (fun x ↦ layerCorner L k Ω x = c) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x _ hx
        apply hc
        rw [← hx, layerCorner_layerCorner hL hΩ hblock]
      rw [hempty, sum_empty, mul_zero]
      exact add_nonneg (cellEnergy_nonneg U c φ)
        (mul_nonneg (hW c) (sum_nonneg fun _ _ ↦ by positivity))
  rw [h1, re_star_dotProduct_multiscaleOperator_mulVec]
  calc ∑ c, γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2
      ≤ ∑ c, (cellEnergy L k Ω U c φ + cellWeight L k Ω a c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) :=
        sum_le_sum fun c _ ↦ h2 c
    _ = ∑ c, cellEnergy L k Ω U c φ + ∑ b, cellWeight L k Ω a b.1 * ‖(Q *ᵥ v) b‖ ^ 2 := by
        rw [sum_add_distrib, Fintype.sum_prod_type]
        simp only [mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_cellEnergy_le U φ

end LowerBound

end LatticeGauge.Multiscale
