/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartLocalOperator

/-!
# Bounds of the remainder of a parametrix from local inverses

The remainder `R` of the parametrix `C₀ = ∑ᵢ hᵢ Cᵢ hᵢ` of `K` (Bałaban, Comm. Math. Phys. 99
(1985), 389, (3.95)) is a sum over the pieces `i` of products. Its weighted row norm is bounded by
summing first over the middle index of each product
(`Matrix.weightedRowNorm_sum_mul_le`): for weights with `w₁ a b ≤ w₂ᵢ a y w₃ᵢ y b`,
`‖∑ᵢ Aᵢ Bᵢ‖_{w₁} ≤ sup_a ∑ᵢ ∑_y w₂ᵢ a y ‖Aᵢ a y‖ ∑_b w₃ᵢ y b ‖Bᵢ y b‖`; the middle index set
may depend on `i` (the local index set of a chart).

* `Matrix.weightedRowNorm_sum_mul_le`: the bound above; its majorant form
  `Matrix.weightedRowNorm_sum_map_norm_mul_le` (`∑ᵢ |Aᵢ Bᵢ|`, for walk expansions);
* `Matrix.weightedRowNorm_sum_one_sub_cutoffDiagonal_mul_mul_le`: **the separation term** of
  (3.95). In the weight `w x y ≤ s(y) / s(x) · e^{t ρ(x, y)}`, if
  `‖K x z‖ ≤ c s(x) s(z) e^{-r ρ(x, z)}`, `‖Cᵢ z w‖ ≤ B / (s(z) s(w)) e^{-b ρ(z, w)}` on the support
  of `fᵢ`, `ρ(x, z) ≥ D` whenever `eᵢ x ≠ 1` and `fᵢ z ≠ 0`, at most `N` of the `fᵢ` are nonzero
  at a point, and the sums of `e^{-((r - t) / 2) ρ}` and `e^{-(b - t) ρ}` over a row are at most
  `S₁` and `S₂`, then `‖∑ᵢ (1 - Eᵢ) K hᵢ Cᵢ hᵢ‖_w ≤ c B N S₁ S₂ e^{-((r - t) / 2) D}`; its
  majorant form `Matrix.weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le`;
* `Matrix.weightedRowNorm_sum_le_of_norm_apply_le_ite`: a family whose entries have a common
  majorant `G` on the supports of their columns, at most `N` pieces per column:
  `‖∑ᵢ Mᵢ‖_w ≤ N sup_x ∑_y w x y G x y` (the commutator sum of (3.95)); its majorant form
  `Matrix.weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite` (`∑ᵢ |Mᵢ|`, for walk expansions);
* `Matrix.weightedRowNorm_sum_map_norm_add_le`: `‖∑ᵢ |Aᵢ + Bᵢ|‖_w ≤ ‖∑ᵢ |Aᵢ|‖_w + ‖∑ᵢ |Bᵢ|‖_w`;
* `Matrix.mul_cutoffDiagonal_apply`, `Matrix.lie_cutoffDiagonal_mul_cutoffDiagonal_apply`: the
  entries of `A H` and of `⁅E K, H⁆ = E K (h(v) - h(x))`;
* `Matrix.ringInverse_mul_sub_chartInverse_eq`: **the boundary resolvent identity**
  `Δ⁻¹ P - res Δ'⁻¹ ext = -Δ⁻¹ (1 - 1_S) (Δ res Δ'⁻¹ ext - P)` when `Δ` read along the chart agrees
  with `Δ'` on the rows of `S` (the change of domain of (3.97)), and
  `Matrix.mul_mul_sub_mul_eq`: `G² P - Gₑ² = G D + D Gₑ`, `D = G P - Gₑ`, when `P Gₑ = Gₑ`;
* `Matrix.norm_star_dotProduct_le_sum_sqrt_mul_sqrt`: a pairing bounded cell by cell
  (Cauchy–Schwarz on the fibres of a map to the cells);
* `Matrix.ringInverse_mulVec_sub_chartInverse_mulVec_eq`: the boundary resolvent identity on a
  field supported in the agreement rows, `Δ⁻¹ g - Gₑ g = -Δ⁻¹ ((1 - 1_S) Δ Gₑ g)`;
* `Matrix.ringInverse_mul_cutoffDiagonal_mul_self_sub_eq`: one piece of the parametrix,
  `A⁻¹ h² - h S h = A⁻¹ ⁅h, A⁆ S h` when `h A S h = h²`;
* `Matrix.mul_mul_sub_mul_mul_eq_of_cutoff`: `Z (G² - Gₑ²) Y` through `T = G χ² - χ Gₑ χ` and
  factors `1 - χ` only, when `χ Y = Y` and `Z (1 - χ) = 0`;
* `Matrix.weightedRowNorm_le_exp_neg_mul_of_apply_ne_zero`: separated supports give a factor
  `e^{-τ D}` against a larger exponential weight;
* `Real.mul_exp_neg_mul_exp_neg_le`: `ρ₁ e^{-r ρ₁} e^{-b ρ₂} ≤ 2 / r · e^{-(q/2) ρ₃} e^{-(q/2) ρ₁}`
  for `ρ₃ ≤ ρ₁ + ρ₂` and `q ≤ min (r / 2) b`;
* `Matrix.norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le`: one entry of a commutator piece
  `⁅E K, H⁆ K⁻¹ H` is at most `c B l (2 / r) S (s(x) / s(w)) e^{-(q/2) ρ(x, w)}` under the decay of
  `K` and `K⁻¹` and a cutoff `H` that is `l`-Lipschitz in `ρ` (the commutator sum of (3.95)).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.95)–(3.97).
-/

@[expose] public section

noncomputable section

open Finset
open scoped NNReal

namespace Matrix

section SumMul

variable {ι l n : Type*} [Fintype ι] [Fintype l] [Fintype n] {X : ι → Type*}
  [∀ i, Fintype (X i)] {R : Type*} [NonUnitalSeminormedRing R]

/-- **The weighted row norm of the majorant of a sum of products**, summed over the middle index
first: if `w₁ a b ≤ w₂ᵢ a y * w₃ᵢ y b` and
`∑ᵢ ∑_y w₂ᵢ a y ‖Aᵢ a y‖ ∑_b w₃ᵢ y b ‖Bᵢ y b‖ ≤ c` for every row `a`, then the majorant
`∑ᵢ |Aᵢ Bᵢ|` (entrywise norms) has `‖∑ᵢ |Aᵢ Bᵢ|‖_{w₁} ≤ c` (the form read by the walk
expansions, `weightedRowNorm_sum_map_norm_walkProd_le`). The middle index set `X i` may depend
on `i`. -/
theorem weightedRowNorm_sum_map_norm_mul_le {w₁ : l → n → ℝ≥0} {w₂ : ∀ i, l → X i → ℝ≥0}
    {w₃ : ∀ i, X i → n → ℝ≥0} (hw : ∀ i a y b, w₁ a b ≤ w₂ i a y * w₃ i y b)
    (A : ∀ i, Matrix l (X i) R) (B : ∀ i, Matrix (X i) n R) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ a, ∑ i, ∑ y, (w₂ i a y : ℝ) * ‖A i a y‖ * ∑ b, (w₃ i y b : ℝ) * ‖B i y b‖ ≤ c) :
    (weightedRowNorm w₁ (∑ i, (A i * B i).map (‖·‖)) : ℝ) ≤ c := by
  rw [← Real.le_toNNReal_iff_coe_le hc0]
  refine weightedRowNorm_le_iff.2 fun a ↦ (Real.le_toNNReal_iff_coe_le hc0).2 ?_
  have h1 : ∀ b, ‖(∑ i, (A i * B i).map (‖·‖)) a b‖ ≤ ∑ i, ∑ y, ‖A i a y‖ * ‖B i y b‖ := by
    intro b
    have hb : (∑ i, (A i * B i).map (‖·‖)) a b = ∑ i, ‖(A i * B i) a b‖ := by
      simp only [Matrix.sum_apply, map_apply]
    rw [hb, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ norm_mul_le _ _)
  push_cast
  calc ∑ b, (w₁ a b : ℝ) * ‖(∑ i, (A i * B i).map (‖·‖)) a b‖
      ≤ ∑ b, ∑ i, ∑ y, (w₂ i a y : ℝ) * ‖A i a y‖ * ((w₃ i y b : ℝ) * ‖B i y b‖) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        calc (w₁ a b : ℝ) * ‖(∑ i, (A i * B i).map (‖·‖)) a b‖
            ≤ (w₁ a b : ℝ) * ∑ i, ∑ y, ‖A i a y‖ * ‖B i y b‖ :=
              mul_le_mul_of_nonneg_left (h1 b) (NNReal.coe_nonneg _)
          _ = ∑ i, ∑ y, (w₁ a b : ℝ) * (‖A i a y‖ * ‖B i y b‖) := by
              simp only [Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun y _ ↦ by
              have hw' : (w₁ a b : ℝ) ≤ (w₂ i a y : ℝ) * w₃ i y b := by
                exact_mod_cast hw i a y b
              calc (w₁ a b : ℝ) * (‖A i a y‖ * ‖B i y b‖)
                  ≤ ((w₂ i a y : ℝ) * w₃ i y b) * (‖A i a y‖ * ‖B i y b‖) :=
                    mul_le_mul_of_nonneg_right hw' (by positivity)
                _ = _ := by ring
    _ = ∑ i, ∑ y, (w₂ i a y : ℝ) * ‖A i a y‖ * ∑ b, (w₃ i y b : ℝ) * ‖B i y b‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ c := hc a

/-- **The weighted row norm of a sum of products**, summed over the middle index first: if
`w₁ a b ≤ w₂ᵢ a y * w₃ᵢ y b` and `∑ᵢ ∑_y w₂ᵢ a y ‖Aᵢ a y‖ ∑_b w₃ᵢ y b ‖Bᵢ y b‖ ≤ c` for every row
`a`, then `‖∑ᵢ Aᵢ Bᵢ‖_{w₁} ≤ c`. The middle index set `X i` may depend on `i` (the majorant form
`weightedRowNorm_sum_map_norm_mul_le` with `weightedRowNorm_sum_le_sum_map_norm`). -/
theorem weightedRowNorm_sum_mul_le {w₁ : l → n → ℝ≥0} {w₂ : ∀ i, l → X i → ℝ≥0}
    {w₃ : ∀ i, X i → n → ℝ≥0} (hw : ∀ i a y b, w₁ a b ≤ w₂ i a y * w₃ i y b)
    (A : ∀ i, Matrix l (X i) R) (B : ∀ i, Matrix (X i) n R) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ a, ∑ i, ∑ y, (w₂ i a y : ℝ) * ‖A i a y‖ * ∑ b, (w₃ i y b : ℝ) * ‖B i y b‖ ≤ c) :
    (weightedRowNorm w₁ (∑ i, A i * B i) : ℝ) ≤ c :=
  (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (weightedRowNorm_sum_map_norm_mul_le hw A B hc0 hc)

end SumMul

end Matrix

namespace Matrix

section Separation

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]

/-- The entries of `(1 - E) K H` for cutoffs `E = diag e`, `H = diag f`. -/
theorem one_sub_cutoffDiagonal_mul_mul_cutoffDiagonal_apply (e f : m → ℝ) (K : Matrix m m ℂ)
    (x z : m) : ((1 - cutoffDiagonal e) * K * cutoffDiagonal f) x z =
      ((1 - e x : ℝ) : ℂ) * K x z * (f z : ℂ) := by
  simp only [cutoffDiagonal, mul_diagonal, sub_mul, Matrix.one_mul, diagonal_mul, Matrix.sub_apply]
  push_cast
  ring

/-- **The separation term of the parametrix identity (3.95) is small, majorant form** (Bałaban,
Comm. Math. Phys. 99 (1985), 389, p. 411: the cutoffs `1 - □̃` and `h_□` restrict the kernel to
points at distance at least `D`; the majorant `∑ᵢ |(1 - Eᵢ) K Hᵢ Cᵢ Hᵢ|` (entrywise norms) is
the form read by the walk expansions, `weightedRowNorm_sum_map_norm_walkProd_le`).
For a pseudo-distance `ρ` and positive scales `s`, a weight
`w x y ≤ s(y) / s(x) · e^{t ρ(x, y)}`, `0 ≤ t ≤ r`, an operator with
`‖K x z‖ ≤ c s(x) s(z) e^{-r ρ(x, z)}`, local inverses with
`‖Cᵢ z y‖ ≤ B / (s(z) s(y)) e^{-b ρ(z, y)}` on the support of `fᵢ`, `|fᵢ| ≤ 1`, `0 ≤ eᵢ ≤ 1`,
`D ≤ ρ(x, z)` whenever `eᵢ x ≠ 1` and `fᵢ z ≠ 0`, at most `N` indices with `fᵢ z ≠ 0` at each
`z`, and row sums `∑_z e^{-((r - t) / 2) ρ(x, z)} ≤ S₁`, `∑_y e^{-(b - t) ρ(z, y)} ≤ S₂`:
`‖∑ᵢ |(1 - Eᵢ) K Hᵢ Cᵢ Hᵢ|‖_w ≤ c B N S₁ S₂ e^{-((r - t) / 2) D}`. -/
theorem weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le {ρ : m → m → ℝ}
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {s : m → ℝ} (hs : ∀ x, 0 < s x) {t : ℝ}
    (ht : 0 ≤ t) {w : m → m → ℝ≥0} (hw : ∀ x y, (w x y : ℝ) ≤ s y / s x * Real.exp (t * ρ x y))
    (K : Matrix m m ℂ) (C : ι → Matrix m m ℂ) (f e : ι → m → ℝ) {c r B b D S₁ S₂ : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hS₁0 : 0 ≤ S₁) (hS₂0 : 0 ≤ S₂) (htr : t ≤ r)
    (hK : ∀ x z, ‖K x z‖ ≤ c * (s x * s z) * Real.exp (-(r * ρ x z)))
    (hC : ∀ i z y, f i z ≠ 0 → f i y ≠ 0 →
      ‖C i z y‖ ≤ B / (s z * s y) * Real.exp (-(b * ρ z y)))
    (hf : ∀ i z, |f i z| ≤ 1) (he : ∀ i x, 0 ≤ e i x ∧ e i x ≤ 1)
    (hsep : ∀ i x z, e i x ≠ 1 → f i z ≠ 0 → D ≤ ρ x z)
    (hN : ∀ z, #(univ.filter fun i ↦ f i z ≠ 0) ≤ N)
    (hS₁ : ∀ x, ∑ z, Real.exp (-((r - t) / 2 * ρ x z)) ≤ S₁)
    (hS₂ : ∀ z, ∑ y, Real.exp (-((b - t) * ρ z y)) ≤ S₂) :
    (weightedRowNorm w (∑ i, ((1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) * C i *
      cutoffDiagonal (f i)).map (‖·‖)) : ℝ) ≤
      c * B * N * S₁ * S₂ * Real.exp (-((r - t) / 2 * D)) := by
  have hrw : ∑ i, ((1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) * C i *
      cutoffDiagonal (f i)).map (‖·‖) = ∑ i, (((1 - cutoffDiagonal (e i)) * K *
        cutoffDiagonal (f i)) * (C i * cutoffDiagonal (f i))).map (‖·‖) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.mul_assoc]
  rw [hrw]
  set a := (r - t) / 2 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hw2 : ∀ x z, 0 ≤ Real.exp (t * ρ x z) / (s x * s z) := fun x z ↦
    div_nonneg (Real.exp_pos _).le (mul_pos (hs x) (hs z)).le
  have hw3 : ∀ z y, 0 ≤ s z * s y * Real.exp (t * ρ z y) := fun z y ↦
    mul_nonneg (mul_pos (hs z) (hs y)).le (Real.exp_pos _).le
  -- the entries of the second factors on the support of `fᵢ`
  have hCy : ∀ i z y, f i z ≠ 0 → f i y ≠ 0 → s z * s y * Real.exp (t * ρ z y) *
      (‖C i z y‖ * |f i y|) ≤ B * Real.exp (-((b - t) * ρ z y)) := fun i z y hz hy ↦ by
    have h1 := hC i z y hz hy
    have hfy := hf i y
    have hsz := hs z
    have hsy := hs y
    calc s z * s y * Real.exp (t * ρ z y) * (‖C i z y‖ * |f i y|)
        ≤ s z * s y * Real.exp (t * ρ z y) *
            (B / (s z * s y) * Real.exp (-(b * ρ z y)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 hfy (abs_nonneg _) (by positivity))
            (hw3 z y)
      _ = B * Real.exp (-((b - t) * ρ z y)) := by
          rw [mul_one, show -((b - t) * ρ z y) = t * ρ z y + -(b * ρ z y) by ring, Real.exp_add]
          field_simp
  -- the row sums of the second factors on the support of `fᵢ`
  have hrow : ∀ i z, f i z ≠ 0 → ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
      ‖(C i * cutoffDiagonal (f i)) z y‖ ≤ B * S₂ := fun i z hz ↦ by
    have hy' : ∀ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
        ‖(C i * cutoffDiagonal (f i)) z y‖ ≤ B * Real.exp (-((b - t) * ρ z y)) := fun y ↦ by
      rw [Real.coe_toNNReal _ (hw3 z y), cutoffDiagonal, mul_diagonal, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      by_cases hy : f i y = 0
      · rw [hy, abs_zero, mul_zero, mul_zero]
        positivity
      exact hCy i z y hz hy
    calc ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
          ‖(C i * cutoffDiagonal (f i)) z y‖
        ≤ ∑ y, B * Real.exp (-((b - t) * ρ z y)) := Finset.sum_le_sum fun y _ ↦ hy' y
      _ = B * ∑ y, Real.exp (-((b - t) * ρ z y)) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * S₂ := mul_le_mul_of_nonneg_left (hS₂ z) hB
  refine weightedRowNorm_sum_map_norm_mul_le
    (w₂ := fun _ x z ↦ (Real.exp (t * ρ x z) / (s x * s z)).toNNReal)
    (w₃ := fun _ z y ↦ (s z * s y * Real.exp (t * ρ z y)).toNNReal) (fun i x z y ↦ ?_) _ _
    (by positivity) (fun x ↦ ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (hw2 x z),
      Real.coe_toNNReal _ (hw3 z y)]
    refine (hw x y).trans (le_of_le_of_eq (b := s y / s x * Real.exp (t * ρ x z + t * ρ z y))
      ?_ ?_)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (div_nonneg (hs y).le (hs x).le)
      have := mul_le_mul_of_nonneg_left (hρ x z y) ht
      linarith
    · have := (hs x).ne'
      have := (hs z).ne'
      rw [Real.exp_add]
      field_simp
  -- each term vanishes off the support of `fᵢ` and is small on it
  have hterm : ∀ i z, ((Real.exp (t * ρ x z) / (s x * s z)).toNNReal : ℝ) *
      ‖((1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i)) x z‖ *
        ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
          ‖(C i * cutoffDiagonal (f i)) z y‖ ≤
      (if f i z ≠ 0 then (1 : ℝ) else 0) *
        (c * B * S₂ * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z))) := fun i z ↦ by
    rw [Real.coe_toNNReal _ (hw2 x z), one_sub_cutoffDiagonal_mul_mul_cutoffDiagonal_apply,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    by_cases hz : f i z = 0
    · simp [hz]
    simp only [Ne, hz, not_false_eq_true, ↓reduceIte, one_mul]
    have hS : 0 ≤ ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
        ‖(C i * cutoffDiagonal (f i)) z y‖ :=
      Finset.sum_nonneg fun y _ ↦ by positivity
    by_cases hex : e i x = 1
    · rw [hex, sub_self, abs_zero, zero_mul, zero_mul, mul_zero, zero_mul]
      positivity
    have hD := hsep i x z hex hz
    have he1 : |1 - e i x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(he i x).1, (he i x).2]
    have hfz := hf i z
    have hKxz := hK x z
    have hsx := hs x
    have hsz := hs z
    have hA : Real.exp (t * ρ x z) / (s x * s z) * (|1 - e i x| * ‖K x z‖ * |f i z|) ≤
        c * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z)) := by
      calc Real.exp (t * ρ x z) / (s x * s z) * (|1 - e i x| * ‖K x z‖ * |f i z|)
          ≤ Real.exp (t * ρ x z) / (s x * s z) *
              (1 * (c * (s x * s z) * Real.exp (-(r * ρ x z))) * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul he1 hKxz (norm_nonneg _)
              zero_le_one) hfz (abs_nonneg _) (by positivity)) (hw2 x z)
        _ = c * Real.exp (-(a * ρ x z + a * ρ x z)) := by
            rw [show -(a * ρ x z + a * ρ x z) = t * ρ x z + -(r * ρ x z) by rw [ha]; ring,
              Real.exp_add]
            field_simp
        _ ≤ c * Real.exp (-(a * D + a * ρ x z)) := by
            gcongr
        _ = c * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z)) := by
            rw [neg_add, Real.exp_add, mul_assoc]
    calc Real.exp (t * ρ x z) / (s x * s z) * (|1 - e i x| * ‖K x z‖ * |f i z|) *
          ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
            ‖(C i * cutoffDiagonal (f i)) z y‖
        ≤ c * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z)) * (B * S₂) :=
          mul_le_mul hA (hrow i z hz) hS (by positivity)
      _ = c * B * S₂ * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z)) := by ring
  calc ∑ i, ∑ z, ((Real.exp (t * ρ x z) / (s x * s z)).toNNReal : ℝ) *
        ‖((1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i)) x z‖ *
          ∑ y, ((s z * s y * Real.exp (t * ρ z y)).toNNReal : ℝ) *
            ‖(C i * cutoffDiagonal (f i)) z y‖
      ≤ ∑ i, ∑ z, (if f i z ≠ 0 then (1 : ℝ) else 0) *
          (c * B * S₂ * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦ hterm i z
    _ = ∑ z, (#(univ.filter fun i ↦ f i z ≠ 0) : ℝ) *
          (c * B * S₂ * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_mul, Finset.sum_boole]
    _ ≤ ∑ z, (N : ℝ) * (c * B * S₂ * Real.exp (-(a * D)) * Real.exp (-(a * ρ x z))) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hN z)
          (by positivity)
    _ = c * B * N * S₂ * Real.exp (-(a * D)) * ∑ z, Real.exp (-(a * ρ x z)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
    _ ≤ c * B * N * S₂ * Real.exp (-(a * D)) * S₁ :=
        mul_le_mul_of_nonneg_left (hS₁ x) (by positivity)
    _ = c * B * N * S₁ * S₂ * Real.exp (-(a * D)) := by ring

/-- **The separation term of the parametrix identity (3.95) is small** (Bałaban, Comm. Math.
Phys. 99 (1985), 389, p. 411: the cutoffs `1 - □̃` and `h_□` restrict the kernel to points at
distance at least `D`). For a pseudo-distance `ρ` and positive scales `s`, a weight
`w x y ≤ s(y) / s(x) · e^{t ρ(x, y)}`, `0 ≤ t ≤ r`, an operator with
`‖K x z‖ ≤ c s(x) s(z) e^{-r ρ(x, z)}`, local inverses with
`‖Cᵢ z y‖ ≤ B / (s(z) s(y)) e^{-b ρ(z, y)}` on the support of `fᵢ`, `|fᵢ| ≤ 1`, `0 ≤ eᵢ ≤ 1`,
`D ≤ ρ(x, z)` whenever `eᵢ x ≠ 1` and `fᵢ z ≠ 0`, at most `N` indices with `fᵢ z ≠ 0` at each
`z`, and row sums `∑_z e^{-((r - t) / 2) ρ(x, z)} ≤ S₁`, `∑_y e^{-(b - t) ρ(z, y)} ≤ S₂`:
`‖∑ᵢ (1 - Eᵢ) K Hᵢ Cᵢ Hᵢ‖_w ≤ c B N S₁ S₂ e^{-((r - t) / 2) D}` (the majorant form
`weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le` with
`weightedRowNorm_sum_le_sum_map_norm`). -/
theorem weightedRowNorm_sum_one_sub_cutoffDiagonal_mul_mul_le {ρ : m → m → ℝ}
    (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {s : m → ℝ} (hs : ∀ x, 0 < s x) {t : ℝ}
    (ht : 0 ≤ t) {w : m → m → ℝ≥0} (hw : ∀ x y, (w x y : ℝ) ≤ s y / s x * Real.exp (t * ρ x y))
    (K : Matrix m m ℂ) (C : ι → Matrix m m ℂ) (f e : ι → m → ℝ) {c r B b D S₁ S₂ : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hS₁0 : 0 ≤ S₁) (hS₂0 : 0 ≤ S₂) (htr : t ≤ r)
    (hK : ∀ x z, ‖K x z‖ ≤ c * (s x * s z) * Real.exp (-(r * ρ x z)))
    (hC : ∀ i z y, f i z ≠ 0 → f i y ≠ 0 →
      ‖C i z y‖ ≤ B / (s z * s y) * Real.exp (-(b * ρ z y)))
    (hf : ∀ i z, |f i z| ≤ 1) (he : ∀ i x, 0 ≤ e i x ∧ e i x ≤ 1)
    (hsep : ∀ i x z, e i x ≠ 1 → f i z ≠ 0 → D ≤ ρ x z)
    (hN : ∀ z, #(univ.filter fun i ↦ f i z ≠ 0) ≤ N)
    (hS₁ : ∀ x, ∑ z, Real.exp (-((r - t) / 2 * ρ x z)) ≤ S₁)
    (hS₂ : ∀ z, ∑ y, Real.exp (-((b - t) * ρ z y)) ≤ S₂) :
    (weightedRowNorm w (∑ i, (1 - cutoffDiagonal (e i)) * K * cutoffDiagonal (f i) * C i *
      cutoffDiagonal (f i)) : ℝ) ≤ c * B * N * S₁ * S₂ * Real.exp (-((r - t) / 2 * D)) :=
  (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le hρ hs ht hw K C f e hc hB hS₁0
      hS₂0 htr hK hC hf he hsep hN hS₁ hS₂)

end Separation

end Matrix

/-- info: 'Matrix.weightedRowNorm_sum_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_mul_le

/-- info: 'Matrix.weightedRowNorm_sum_map_norm_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_map_norm_mul_le

/-- info: 'Matrix.one_sub_cutoffDiagonal_mul_mul_cutoffDiagonal_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_cutoffDiagonal_mul_mul_cutoffDiagonal_apply

/-- info: 'Matrix.weightedRowNorm_sum_one_sub_cutoffDiagonal_mul_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_one_sub_cutoffDiagonal_mul_mul_le

/-- info: 'Matrix.weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le

namespace Matrix

section ColumnOverlap

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] {R : Type*}
  [SeminormedAddCommGroup R]

/-- **A family with a common majorant on the supports of its columns**: if
`‖Mᵢ x y‖ ≤ G x y` when `fᵢ y ≠ 0` and `Mᵢ x y = 0` otherwise, at most `N` of the `fᵢ` are nonzero
at each `y`, `G ≥ 0` and `∑_y w x y G x y ≤ c` for every row, then `‖∑ᵢ Mᵢ‖_w ≤ N c` (the overlap
of the pieces of a parametrix taken in the columns). -/
theorem weightedRowNorm_sum_le_of_norm_apply_le_ite {w : m → n → ℝ≥0} (M : ι → Matrix m n R)
    (f : ι → n → ℝ) {G : m → n → ℝ} {N : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hG0 : ∀ x y, 0 ≤ G x y)
    (hM : ∀ i x y, ‖M i x y‖ ≤ if f i y ≠ 0 then G x y else 0)
    (hN : ∀ y, #(univ.filter fun i ↦ f i y ≠ 0) ≤ N)
    (hG : ∀ x, ∑ y, (w x y : ℝ) * G x y ≤ c) :
    (weightedRowNorm w (∑ i, M i) : ℝ) ≤ N * c := by
  have hNc : 0 ≤ (N : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc0
  rw [← Real.le_toNNReal_iff_coe_le hNc]
  refine weightedRowNorm_le_iff.2 fun x ↦ (Real.le_toNNReal_iff_coe_le hNc).2 ?_
  push_cast
  calc ∑ y, (w x y : ℝ) * ‖(∑ i, M i) x y‖
      ≤ ∑ y, (w x y : ℝ) * ((N : ℝ) * G x y) := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        rw [Matrix.sum_apply]
        calc ‖∑ i, M i x y‖ ≤ ∑ i, ‖M i x y‖ := norm_sum_le _ _
          _ ≤ ∑ i, (if f i y ≠ 0 then (1 : ℝ) else 0) * G x y :=
              Finset.sum_le_sum fun i _ ↦ (hM i x y).trans (by split_ifs <;> simp)
          _ = (#(univ.filter fun i ↦ f i y ≠ 0) : ℝ) * G x y := by
              rw [← Finset.sum_mul, Finset.sum_boole]
          _ ≤ (N : ℝ) * G x y :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hN y) (hG0 x y)
    _ = (N : ℝ) * ∑ y, (w x y : ℝ) * G x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
    _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_left (hG x) (Nat.cast_nonneg _)

/-- **A family with a common majorant on the supports of its columns, majorant form**: under the
hypotheses of `weightedRowNorm_sum_le_of_norm_apply_le_ite`, the majorant `∑ᵢ |Mᵢ|` (entrywise
norms) has `‖∑ᵢ |Mᵢ|‖_w ≤ N c` (the form read by the walk expansions,
`weightedRowNorm_sum_map_norm_walkProd_le`). -/
theorem weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite {w : m → n → ℝ≥0}
    (M : ι → Matrix m n R) (f : ι → n → ℝ) {G : m → n → ℝ} {N : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hG0 : ∀ x y, 0 ≤ G x y) (hM : ∀ i x y, ‖M i x y‖ ≤ if f i y ≠ 0 then G x y else 0)
    (hN : ∀ y, #(univ.filter fun i ↦ f i y ≠ 0) ≤ N)
    (hG : ∀ x, ∑ y, (w x y : ℝ) * G x y ≤ c) :
    (weightedRowNorm w (∑ i, (M i).map (‖·‖)) : ℝ) ≤ N * c :=
  weightedRowNorm_sum_le_of_norm_apply_le_ite (fun i ↦ (M i).map (‖·‖)) f hc0 hG0
    (fun i x y ↦ by simpa only [map_apply, norm_norm] using hM i x y) hN hG

/-- **The majorant of a sum of two families**: `‖∑ᵢ |Aᵢ + Bᵢ|‖_w ≤ ‖∑ᵢ |Aᵢ|‖_w + ‖∑ᵢ |Bᵢ|‖_w`
(entrywise norms; the triangle inequality for the majorants read by the walk expansions,
`weightedRowNorm_sum_map_norm_walkProd_le`). -/
theorem weightedRowNorm_sum_map_norm_add_le {w : m → n → ℝ≥0} (A B : ι → Matrix m n R) :
    weightedRowNorm w (∑ i, (A i + B i).map (‖·‖)) ≤
      weightedRowNorm w (∑ i, (A i).map (‖·‖)) + weightedRowNorm w (∑ i, (B i).map (‖·‖)) := by
  refine (weightedRowNorm_mono (B := ∑ i, (A i).map (‖·‖) + ∑ i, (B i).map (‖·‖))
    (fun _ _ ↦ le_rfl) fun x y ↦ ?_).trans weightedRowNorm_add_le
  rw [nnnorm_sum_map_norm_apply, ← NNReal.coe_le_coe, NNReal.coe_sum]
  simp only [coe_nnNorm, Matrix.add_apply, Matrix.sum_apply, map_apply]
  rw [Real.norm_of_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le _ _

end ColumnOverlap

end Matrix

/-- info: 'Matrix.weightedRowNorm_sum_le_of_norm_apply_le_ite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_le_of_norm_apply_le_ite

/-- info: 'Matrix.weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite

/-- info: 'Matrix.weightedRowNorm_sum_map_norm_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_sum_map_norm_add_le

namespace Matrix

section CutoffEntries

variable {l m : Type*} [Fintype m] [DecidableEq m]

/-- The entries of `A H` for a cutoff `H = diag f`. -/
theorem mul_cutoffDiagonal_apply (A : Matrix l m ℂ) (f : m → ℝ) (i : l) (j : m) :
    (A * cutoffDiagonal f) i j = A i j * (f j : ℂ) :=
  mul_diagonal _ _ _ _

/-- The entries of the commutator `⁅E K, H⁆` for cutoffs `E = diag e`, `H = diag f`:
`e(x) K(x, v) (f(v) - f(x))`. -/
theorem lie_cutoffDiagonal_mul_cutoffDiagonal_apply (e f : m → ℝ) (K : Matrix m m ℂ) (x v : m) :
    ⁅cutoffDiagonal e * K, cutoffDiagonal f⁆ x v = (e x : ℂ) * K x v * ((f v : ℂ) - f x) := by
  rw [Ring.lie_def]
  simp only [Matrix.sub_apply, cutoffDiagonal, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
  ring

end CutoffEntries

end Matrix

/-- info: 'Matrix.mul_cutoffDiagonal_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_cutoffDiagonal_apply

/-- info: 'Matrix.lie_cutoffDiagonal_mul_cutoffDiagonal_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.lie_cutoffDiagonal_mul_cutoffDiagonal_apply

namespace Matrix

section BoundaryResolvent

variable {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

/-- **The boundary resolvent identity for a local inverse on a chart** (the change of domain of
Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.97)): for invertible `Δ` on `m` and `Δ'` on `m'`, a
chart `σ : m' ≃. m` with range projection `P = res ext`, and a set `S` of rows on which `Δ` read
along the chart agrees with `Δ'` (`(Δ res) v = (res Δ') v` for `v ∈ S`), the global inverse on the
range differs from the local inverse extended by zero only through the rows off `S`:
`Δ⁻¹ P - res Δ'⁻¹ ext = -Δ⁻¹ (1 - 1_S) (Δ res Δ'⁻¹ ext - P)`. -/
theorem ringInverse_mul_sub_chartInverse_eq (σ : m' ≃. m) {Δ : Matrix m m ℂ} (hΔ : IsUnit Δ)
    {Δ' : Matrix m' m' ℂ} (hΔ' : IsUnit Δ') (S : Finset m)
    (hS : ∀ v ∈ S, ∀ y, (Δ * σ.symm.toMatrix : Matrix m m' ℂ) v y =
      (σ.symm.toMatrix * Δ' : Matrix m m' ℂ) v y) :
    Ring.inverse Δ * (σ.symm.toMatrix * σ.toMatrix) - chartInverse σ Δ' =
      -(Ring.inverse Δ * cutoffDiagonal (fun v ↦ if v ∈ S then 0 else 1) *
        (Δ * chartInverse σ Δ' - σ.symm.toMatrix * σ.toMatrix)) := by
  have hrowS : ∀ v ∈ S, ∀ z, (Δ * chartInverse σ Δ') v z =
      (σ.symm.toMatrix * σ.toMatrix : Matrix m m ℂ) v z := by
    intro v hv z
    have e1 : Δ * chartInverse σ Δ' = (Δ * (σ.symm.toMatrix : Matrix m m' ℂ)) *
        (Ring.inverse Δ' * (σ.toMatrix : Matrix m' m ℂ)) := by
      simp only [chartInverse, Matrix.mul_assoc]
    have e2 : (σ.symm.toMatrix * σ.toMatrix : Matrix m m ℂ) =
        ((σ.symm.toMatrix : Matrix m m' ℂ) * Δ') *
          (Ring.inverse Δ' * (σ.toMatrix : Matrix m' m ℂ)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Δ', Ring.mul_inverse_cancel _ hΔ',
        Matrix.one_mul]
    rw [e1, e2, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hS v hv y]
  have hcut : cutoffDiagonal (fun v ↦ if v ∈ S then 0 else 1) *
      (Δ * chartInverse σ Δ' - σ.symm.toMatrix * σ.toMatrix) =
      Δ * chartInverse σ Δ' - σ.symm.toMatrix * σ.toMatrix := by
    ext v z
    rw [cutoffDiagonal, diagonal_mul]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Complex.ofReal_zero, zero_mul, Matrix.sub_apply, hrowS v hv z,
        sub_self]
    · simp only [hv, ↓reduceIte, Complex.ofReal_one, one_mul]
  rw [Matrix.mul_assoc, hcut, Matrix.mul_sub, ← Matrix.mul_assoc (Ring.inverse Δ) Δ,
    Ring.inverse_mul_cancel _ hΔ, Matrix.one_mul, neg_sub]

/-- **The square of the inverse on the range against the square of the local inverse**: if
`P Gₑ = Gₑ` (a total chart: `res ext` fixes the local inverse extended by zero), then
`G² P - Gₑ² = G D + D Gₑ` for `D = G P - Gₑ` (the decomposition behind the change of domain of
Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.97), `Q'(G'² - G'²_□)Q'*`). -/
theorem mul_mul_sub_mul_eq {n : Type*} [Fintype n] {G Ge P : Matrix n n ℂ}
    (hP : P * Ge = Ge) :
    G * G * P - Ge * Ge = G * (G * P - Ge) + (G * P - Ge) * Ge := by
  have h : G * (P * Ge) = G * Ge := by rw [hP]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc G P Ge, h, Matrix.mul_assoc]
  abel

end BoundaryResolvent

end Matrix

/-- info: 'Matrix.ringInverse_mul_sub_chartInverse_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.ringInverse_mul_sub_chartInverse_eq

/-- info: 'Matrix.mul_mul_sub_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_mul_sub_mul_eq

namespace Matrix

section CellPairing

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]

/-- **A pairing summed cell by cell** (Cauchy–Schwarz on every fibre of `cell : X → C`):
`‖∑_x conj (p x) q x‖ ≤ ∑_c (∑_{cell x = c} ‖p x‖²)^{1/2} (∑_{cell x = c} ‖q x‖²)^{1/2}`. -/
theorem norm_star_dotProduct_le_sum_sqrt_mul_sqrt (cell : X → C) (p q : X → ℂ) :
    ‖star p ⬝ᵥ q‖ ≤ ∑ c, Real.sqrt (∑ x ∈ univ.filter (fun x ↦ cell x = c), ‖p x‖ ^ 2) *
      Real.sqrt (∑ x ∈ univ.filter (fun x ↦ cell x = c), ‖q x‖ ^ 2) := by
  calc ‖star p ⬝ᵥ q‖ ≤ ∑ x, ‖p x‖ * ‖q x‖ := by
        rw [dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
    _ = ∑ c, ∑ x ∈ univ.filter (fun x ↦ cell x = c), ‖p x‖ * ‖q x‖ :=
        (Finset.sum_fiberwise univ cell _).symm
    _ ≤ _ := Finset.sum_le_sum fun c _ ↦ Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end CellPairing

end Matrix

/-- info: 'Matrix.norm_star_dotProduct_le_sum_sqrt_mul_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_star_dotProduct_le_sum_sqrt_mul_sqrt

namespace Matrix

section BoundaryResolventVec

variable {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

/-- **The boundary resolvent identity on fields supported in the agreement rows**: under the
hypotheses of `Matrix.ringInverse_mul_sub_chartInverse_eq`, with every row of `S` in the range of
the chart, a field `g` supported in `S` has `Δ⁻¹ g - Gₑ g = -Δ⁻¹ ((1 - 1_S) Δ Gₑ g)`,
`Gₑ = res Δ'⁻¹ ext`: the two inverses differ by the global inverse of a field carried by the rows
off `S` (Bałaban, Comm. Math. Phys. 99 (1985), 389, (3.97)). -/
theorem ringInverse_mulVec_sub_chartInverse_mulVec_eq (σ : m' ≃. m) {Δ : Matrix m m ℂ}
    (hΔ : IsUnit Δ) {Δ' : Matrix m' m' ℂ} (hΔ' : IsUnit Δ') (S : Finset m)
    (hS : ∀ v ∈ S, ∀ y, (Δ * σ.symm.toMatrix : Matrix m m' ℂ) v y =
      (σ.symm.toMatrix * Δ' : Matrix m m' ℂ) v y)
    (hSσ : ∀ v ∈ S, ∃ y, σ y = some v) {g : m → ℂ} (hg : ∀ v, g v ≠ 0 → v ∈ S) :
    Ring.inverse Δ *ᵥ g - chartInverse σ Δ' *ᵥ g =
      -(Ring.inverse Δ *ᵥ (cutoffDiagonal (fun v ↦ if v ∈ S then 0 else 1) *ᵥ
        (Δ *ᵥ (chartInverse σ Δ' *ᵥ g)))) := by
  have hgS : cutoffDiagonal (fun v ↦ if v ∈ S then (1 : ℝ) else 0) *ᵥ g = g := by
    funext v
    rw [cutoffDiagonal, mulVec_diagonal]
    by_cases hv : v ∈ S
    · simp [hv]
    · have : g v = 0 := by
        by_contra h
        exact hv (hg v h)
      simp [hv, this]
  have hPg : (σ.symm.toMatrix * σ.toMatrix : Matrix m m ℂ) *ᵥ g = g := by
    have h := toMatrix_symm_mul_toMatrix_mul_cutoffDiagonal σ
      (f := fun v ↦ if v ∈ S then (1 : ℝ) else 0) (fun v hv ↦ hSσ v (by
        by_contra h
        exact hv (by simp [h])))
    rw [← hgS, mulVec_mulVec, h]
  have hcg : cutoffDiagonal (fun v ↦ if v ∈ S then (0 : ℝ) else 1) *ᵥ g = 0 := by
    funext v
    rw [cutoffDiagonal, mulVec_diagonal]
    by_cases hv : v ∈ S
    · simp [hv]
    · have : g v = 0 := by
        by_contra h
        exact hv (hg v h)
      simp [this]
  have key := ringInverse_mul_sub_chartInverse_eq σ hΔ hΔ' S hS
  calc Ring.inverse Δ *ᵥ g - chartInverse σ Δ' *ᵥ g
      = (Ring.inverse Δ * (σ.symm.toMatrix * σ.toMatrix) - chartInverse σ Δ') *ᵥ g := by
        rw [sub_mulVec, ← mulVec_mulVec, hPg]
    _ = _ := by
        rw [key, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub, hPg,
          hcg, sub_zero, ← mulVec_mulVec]

end BoundaryResolventVec

end Matrix

/-- info: 'Matrix.ringInverse_mulVec_sub_chartInverse_mulVec_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.ringInverse_mulVec_sub_chartInverse_mulVec_eq

namespace Matrix

section OnePieceParametrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The global inverse against one local inverse, through the defect of the cutoff**: if
`h A S h = h²` (the local right identity of a local inverse `S`, e.g.
`cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal`) and `A` is invertible, then
`A⁻¹ h² - h S h = A⁻¹ ⁅h, A⁆ S h` (the one-piece form of the parametrix identity of Bałaban,
Comm. Math. Phys. 99 (1985), 389, (3.87), used for the change of domain (3.97)). -/
theorem ringInverse_mul_cutoffDiagonal_mul_self_sub_eq {A S : Matrix m m ℂ} (hA : IsUnit A)
    {f : m → ℝ}
    (hloc : cutoffDiagonal f * A * S * cutoffDiagonal f = cutoffDiagonal f * cutoffDiagonal f) :
    Ring.inverse A * (cutoffDiagonal f * cutoffDiagonal f) -
        cutoffDiagonal f * S * cutoffDiagonal f =
      Ring.inverse A * ⁅cutoffDiagonal f, A⁆ * S * cutoffDiagonal f := by
  set h := cutoffDiagonal f
  have h1 : A * (h * S * h) = h * h + ⁅A, h⁆ * S * h := by
    rw [Ring.lie_def, ← hloc]
    noncomm_ring
  have h2 : h * S * h = Ring.inverse A * (h * h) + Ring.inverse A * (⁅A, h⁆ * S * h) := by
    rw [← Matrix.mul_add, ← h1, ← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hA,
      Matrix.one_mul]
  rw [h2, Ring.lie_def, Ring.lie_def]
  noncomm_ring

end OnePieceParametrix

end Matrix

/-- info: 'Matrix.ringInverse_mul_cutoffDiagonal_mul_self_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.ringInverse_mul_cutoffDiagonal_mul_self_sub_eq

namespace Matrix

section SquareDifference

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The difference of the squares of two inverses through one piece of the parametrix**: for
`T = G χ² - χ Gₑ χ` (`Matrix.ringInverse_mul_cutoffDiagonal_mul_self_sub_eq`: `T = G ⁅χ, Δ⁆ Gₑ χ`),
a right factor `Y` with `χ Y = Y` and a left factor `Z` with `Z (1 - χ) = 0`,
`Z (G² - Gₑ²) Y = Z (T Gₑ + G (χ - χ²) Gₑ + G T - χ Gₑ (1 - χ) Gₑ) Y`: every term carries the
defect `T` or a factor `1 - χ` between two inverses (the change of domain (3.97) of Bałaban,
Comm. Math. Phys. 99 (1985), 389, by row-composable factors only). -/
theorem mul_mul_sub_mul_mul_eq_of_cutoff {G Ge Z Y χ : Matrix n n ℂ} (hY : χ * Y = Y)
    (hZ : Z * (1 - χ) = 0) :
    Z * (G * G - Ge * Ge) * Y =
      Z * ((G * (χ * χ) - χ * Ge * χ) * Ge + G * (χ - χ * χ) * Ge +
        G * (G * (χ * χ) - χ * Ge * χ) - χ * Ge * (1 - χ) * Ge) * Y := by
  have hD : (G * G - Ge * Ge) - ((G * (χ * χ) - χ * Ge * χ) * Ge + G * (χ - χ * χ) * Ge +
      G * (G * (χ * χ) - χ * Ge * χ) - χ * Ge * (1 - χ) * Ge) =
      G * G * (1 - χ * χ) - (1 - χ) * Ge * Ge - G * χ * Ge * (1 - χ) := by
    noncomm_ring
  have h1 : (1 - χ * χ) * Y = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hY, hY, sub_self]
  have h2 : (1 - χ) * Y = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hY, sub_self]
  have e1 : Z * (G * G * (1 - χ * χ)) * Y = 0 := by
    simp only [Matrix.mul_assoc, h1, Matrix.mul_zero]
  have e2 : Z * ((1 - χ) * Ge * Ge) * Y = 0 := by
    rw [show Z * ((1 - χ) * Ge * Ge) * Y = Z * (1 - χ) * Ge * Ge * Y by
      simp only [Matrix.mul_assoc], hZ]
    simp only [Matrix.zero_mul]
  have e3 : Z * (G * χ * Ge * (1 - χ)) * Y = 0 := by
    simp only [Matrix.mul_assoc, h2, Matrix.mul_zero]
  have key : Z * ((G * G - Ge * Ge) - ((G * (χ * χ) - χ * Ge * χ) * Ge +
      G * (χ - χ * χ) * Ge + G * (G * (χ * χ) - χ * Ge * χ) - χ * Ge * (1 - χ) * Ge)) * Y = 0 := by
    rw [hD, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, e1, e2, e3, sub_zero,
      sub_zero]
  rw [Matrix.mul_sub, Matrix.sub_mul] at key
  exact sub_eq_zero.1 key

end SquareDifference

end Matrix

/-- info: 'Matrix.mul_mul_sub_mul_mul_eq_of_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_mul_sub_mul_mul_eq_of_cutoff

namespace Matrix

section WeightShift

variable {m n : Type*} [Fintype m] [Fintype n] {R : Type*} [SeminormedAddCommGroup R]

/-- **Separated supports give exponential smallness in a weighted row norm**: if
`w x y e^{τ d(x, y)} ≤ w' x y` and `D ≤ d(x, y)` wherever `A x y ≠ 0`, `τ ≥ 0`, then
`‖A‖_w ≤ e^{-τ D} ‖A‖_{w'}` (part of a larger exponential weight pays for the distance between
the supports, as for the terms `1 - χ` of the change of domain (3.97) of Bałaban, Comm. Math.
Phys. 99 (1985), 389). -/
theorem weightedRowNorm_le_exp_neg_mul_of_apply_ne_zero {w w' : m → n → ℝ≥0} {d : m → n → ℝ}
    {τ D : ℝ} (hτ : 0 ≤ τ) (hw : ∀ x y, (w x y : ℝ) * Real.exp (τ * d x y) ≤ w' x y)
    {A : Matrix m n R} (hA : ∀ x y, A x y ≠ 0 → D ≤ d x y) :
    (weightedRowNorm w A : ℝ) ≤ Real.exp (-(τ * D)) * weightedRowNorm w' A := by
  have hE : 0 ≤ Real.exp (-(τ * D)) := (Real.exp_pos _).le
  rw [← Real.le_toNNReal_iff_coe_le (mul_nonneg hE (NNReal.coe_nonneg _))]
  refine weightedRowNorm_le_iff.2 fun x ↦
    (Real.le_toNNReal_iff_coe_le (mul_nonneg hE (NNReal.coe_nonneg _))).2 ?_
  push_cast
  calc ∑ y, (w x y : ℝ) * ‖A x y‖
      ≤ ∑ y, Real.exp (-(τ * D)) * ((w' x y : ℝ) * ‖A x y‖) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : A x y = 0
        · simp [hy]
        have hd := hA x y hy
        have h1 : (w x y : ℝ) ≤ Real.exp (-(τ * D)) * w' x y := by
          have h2 := hw x y
          have h3 : Real.exp (τ * D) ≤ Real.exp (τ * d x y) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hτ)
          have h4 : (w x y : ℝ) * Real.exp (τ * D) ≤ w' x y :=
            (mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg _)).trans h2
          rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
          exact h4
        calc (w x y : ℝ) * ‖A x y‖ ≤ Real.exp (-(τ * D)) * w' x y * ‖A x y‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = _ := by ring
    _ = Real.exp (-(τ * D)) * ∑ y, (w' x y : ℝ) * ‖A x y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(τ * D)) * (weightedRowNorm w' A : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hE
        have h := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := w') (A := A) x)
        push_cast at h
        exact h

end WeightShift

end Matrix

/-- info: 'Matrix.weightedRowNorm_le_exp_neg_mul_of_apply_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.weightedRowNorm_le_exp_neg_mul_of_apply_ne_zero

namespace Real

/-- **A linear factor against two exponentials** (the step from `ρ e^{-r ρ}` to an exponential
of half the rate, and from two consecutive distances to the distance of their ends): for
`0 ≤ q ≤ min (r / 2) b`, `r > 0`, `ρ₁, ρ₂ ≥ 0` and `ρ₃ ≤ ρ₁ + ρ₂`,
`ρ₁ e^{-r ρ₁} e^{-b ρ₂} ≤ 2 / r · e^{-(q / 2) ρ₃} e^{-(q / 2) ρ₁}`. -/
theorem mul_exp_neg_mul_exp_neg_le {r b q ρ₁ ρ₂ ρ₃ : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q)
    (hqr : q ≤ r / 2) (hqb : q ≤ b) (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (h₃ : ρ₃ ≤ ρ₁ + ρ₂) :
    ρ₁ * exp (-(r * ρ₁)) * exp (-(b * ρ₂)) ≤
      2 / r * exp (-(q / 2 * ρ₃)) * exp (-(q / 2 * ρ₁)) := by
  have hA : r / 2 * ρ₁ ≤ exp (r / 2 * ρ₁) := by
    linarith [add_one_le_exp (r / 2 * ρ₁)]
  have hB : ρ₁ ≤ 2 / r * exp (r / 2 * ρ₁) :=
    calc ρ₁ = 2 / r * (r / 2 * ρ₁) := by field_simp
      _ ≤ 2 / r * exp (r / 2 * ρ₁) := mul_le_mul_of_nonneg_left hA (by positivity)
  calc ρ₁ * exp (-(r * ρ₁)) * exp (-(b * ρ₂))
      ≤ 2 / r * exp (r / 2 * ρ₁) * exp (-(r * ρ₁)) * exp (-(b * ρ₂)) := by
        gcongr
    _ = 2 / r * exp (r / 2 * ρ₁ + -(r * ρ₁) + -(b * ρ₂)) := by
        rw [exp_add, exp_add]
        ring
    _ ≤ 2 / r * exp (-(q / 2 * ρ₃) + -(q / 2 * ρ₁)) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hqr h₁, mul_le_mul_of_nonneg_right hqb h₂,
          mul_le_mul_of_nonneg_left h₃ hq0]
    _ = 2 / r * exp (-(q / 2 * ρ₃)) * exp (-(q / 2 * ρ₁)) := by
        rw [exp_add]
        ring

end Real

/-- info: 'Real.mul_exp_neg_mul_exp_neg_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.mul_exp_neg_mul_exp_neg_le

namespace Matrix

section CommutatorEntry

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **One entry of a commutator piece of the parametrix** (the third sum of (3.95) of Bałaban,
Comm. Math. Phys. 99 (1985), 389, p. 412, on the local lattice of one cube): for a pseudo-distance
`ρ ≥ 0`, positive scales `s`, `‖K x v‖ ≤ c s(x) s(v) e^{-r ρ(x, v)}`,
`‖K⁻¹ v w‖ s(v) s(w) ≤ B e^{-b ρ(v, w)}`, cutoffs `|e|, |h| ≤ 1` with `|h(v) - h(x)| ≤ l ρ(x, v)`,
`0 ≤ q ≤ min (r / 2) b` and row sums `∑_v e^{-(q / 2) ρ(x, v)} ≤ S`:
`‖(⁅E K, H⁆ K⁻¹ H)(x, w)‖ ≤ c B l (2 / r) S (s(x) / s(w)) e^{-(q / 2) ρ(x, w)}` (the factor
`ρ e^{-r ρ}` of the cutoff difference absorbed by `Real.mul_exp_neg_mul_exp_neg_le`). -/
theorem norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le (K : Matrix n n ℂ) (e h : n → ℝ)
    {ρ : n → n → ℝ} (hρ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hρ0 : ∀ x y, 0 ≤ ρ x y)
    {s : n → ℝ} (hs : ∀ x, 0 < s x) {c r B b l q S : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (hq0 : 0 ≤ q) (hqr : q ≤ r / 2) (hqb : q ≤ b)
    (he : ∀ x, |e x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (hlip : ∀ x v, |h v - h x| ≤ l * ρ x v)
    (hK : ∀ x v, ‖K x v‖ ≤ c * (s x * s v) * Real.exp (-(r * ρ x v)))
    (hC : ∀ v w, ‖Ring.inverse K v w‖ * (s v * s w) ≤ B * Real.exp (-(b * ρ v w)))
    (hS : ∀ x, ∑ v, Real.exp (-(q / 2 * ρ x v)) ≤ S) (x w : n) :
    ‖(⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ * Ring.inverse K * cutoffDiagonal h) x w‖ ≤
      c * B * l * (2 / r) * S * (s x / s w) * Real.exp (-(q / 2 * ρ x w)) := by
  have hsx := hs x
  have hsw := hs w
  have hterm : ∀ v, ‖⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ x v * Ring.inverse K v w‖ ≤
      c * B * l * (2 / r) * (s x / s w) * Real.exp (-(q / 2 * ρ x w)) *
        Real.exp (-(q / 2 * ρ x v)) := by
    intro v
    have hsv := hs v
    have hρxv := hρ0 x v
    have hlie : ‖⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ x v‖ ≤ ‖K x v‖ * (l * ρ x v) := by
      rw [lie_cutoffDiagonal_mul_cutoffDiagonal_apply, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |e x| * ‖K x v‖ * |h v - h x| ≤ 1 * ‖K x v‖ * (l * ρ x v) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (he x) (norm_nonneg _)) (hlip x v)
              (abs_nonneg _) (by positivity)
        _ = ‖K x v‖ * (l * ρ x v) := by rw [one_mul]
    have hKinv : ‖Ring.inverse K v w‖ ≤ B * Real.exp (-(b * ρ v w)) / (s v * s w) := by
      rw [le_div_iff₀ (mul_pos hsv hsw)]
      exact hC v w
    have hmain := Real.mul_exp_neg_mul_exp_neg_le hr hq0 hqr hqb hρxv (hρ0 v w) (hρ x v w)
    rw [norm_mul]
    calc ‖⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ x v‖ * ‖Ring.inverse K v w‖
        ≤ (c * (s x * s v) * Real.exp (-(r * ρ x v)) * (l * ρ x v)) *
            (B * Real.exp (-(b * ρ v w)) / (s v * s w)) :=
          mul_le_mul (hlie.trans (mul_le_mul_of_nonneg_right (hK x v) (by positivity))) hKinv
            (norm_nonneg _) (by positivity)
      _ = c * B * l * (s x * (s w)⁻¹) *
            (ρ x v * Real.exp (-(r * ρ x v)) * Real.exp (-(b * ρ v w))) * (s v * (s v)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
          ring
      _ = c * B * l * (s x / s w) *
            (ρ x v * Real.exp (-(r * ρ x v)) * Real.exp (-(b * ρ v w))) := by
          rw [mul_inv_cancel₀ hsv.ne', mul_one, div_eq_mul_inv]
      _ ≤ c * B * l * (s x / s w) *
            (2 / r * Real.exp (-(q / 2 * ρ x w)) * Real.exp (-(q / 2 * ρ x v))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = _ := by ring
  rw [mul_cutoffDiagonal_apply, Matrix.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖∑ v, ⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ x v * Ring.inverse K v w‖ * |h w|
      ≤ (∑ v, ‖⁅cutoffDiagonal e * K, cutoffDiagonal h⁆ x v * Ring.inverse K v w‖) * 1 :=
        mul_le_mul (norm_sum_le _ _) (hh w) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ ≤ ∑ v, c * B * l * (2 / r) * (s x / s w) * Real.exp (-(q / 2 * ρ x w)) *
          Real.exp (-(q / 2 * ρ x v)) := by
        rw [mul_one]
        exact Finset.sum_le_sum fun v _ ↦ hterm v
    _ = c * B * l * (2 / r) * (s x / s w) * Real.exp (-(q / 2 * ρ x w)) *
          ∑ v, Real.exp (-(q / 2 * ρ x v)) := (Finset.mul_sum _ _ _).symm
    _ ≤ c * B * l * (2 / r) * (s x / s w) * Real.exp (-(q / 2 * ρ x w)) * S :=
        mul_le_mul_of_nonneg_left (hS x) (by positivity)
    _ = _ := by ring

end CommutatorEntry

end Matrix

/-- info: 'Matrix.norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le
