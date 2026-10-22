/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernelInverse
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.LatticeSum

/-!
# The interior estimate for the free chamber operator

FBM1 Proposition 3.1, proof, (interior-dirac-estimate): on the covering lattice `ℤ^(n+1)`, a
chamber field `u` with `(D₀ + m) u = h` on the cube `‖c - c₀‖ < r` is bounded on the quarter
cube by

  `|u(x)| ≤ C (r ‖h‖_∞ + r^{-(n+1)/2} ‖u‖₂)`,

the `L²` norm over the cube of radius `r + 2`, uniformly in `0 ≤ m ≤ 1` and `r ≥ 8`. With a
cutoff `χ` equal to one on the half cube, zero outside the cube and of Lipschitz constant `2/r`,
`χ u = G(χ h) + G([D₀, χ] u)` (`finsum_freeKernelBlock_mul_finsum_chamberDirac`); the free kernel
`|G(c)| ≤ C_G (1 + |c|)^{-n}` sums to `O(r)` over the cube (`LatticeSum`), and the commutator lives
on the external bonds at distance at least `r/8` from the quarter cube.

## Main results

* `chamberBox`: the chamber indices over a box of photon sites.
* `exists_norm_freeKernelBlock_apply_le`: the entries of the free kernel, without the exponential
  factor.
* `exists_sum_norm_freeKernelBlock_apply_le`: their sum over a box, `O(R + R₀ + 1)`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, proof of Proposition 3.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### Boxes of chamber indices -/

variable (s) in
/-- **The chamber indices over the box** `‖c - c₀‖ ≤ R` of photon sites of `ℤ^(n+1)`. -/
def chamberBox (c₀ : Fin (n + 1) → ℤ) (R : ℕ) :
    Finset (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :=
  ((LatticeSum.box (n + 1) R).map (addLeftEmbedding c₀) ×ˢ univ) ×ˢ univ

omit [DecidableEq s] in
theorem mem_chamberBox {c₀ : Fin (n + 1) → ℤ} {R : ℕ}
    {y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s} :
    y ∈ chamberBox s c₀ R ↔ ‖y.1.1 - c₀‖ ≤ R := by
  simp only [chamberBox, mem_product, mem_map, mem_univ, and_true, addLeftEmbedding_apply]
  constructor
  · rintro ⟨c, hc, hy⟩
    rw [← hy, add_sub_cancel_left]
    exact LatticeSum.mem_box_iff_norm_le.1 hc
  · intro h
    exact ⟨y.1.1 - c₀, LatticeSum.mem_box_iff_norm_le.2 h, add_sub_cancel _ _⟩

omit [DecidableEq s] in
theorem card_chamberBox (c₀ : Fin (n + 1) → ℤ) (R : ℕ) :
    #(chamberBox s c₀ R) =
      (2 * R + 1) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s := by
  rw [chamberBox, card_product, card_product, card_map, LatticeSum.card_box_eq, card_univ,
    card_univ]

/-! ### The free kernel without the exponential factor -/

/-- **The entries of the free kernel** are at most `C (1 + |c - c'|)^{-n}`, `0 ≤ m ≤ 1`. -/
theorem exists_norm_freeKernelBlock_apply_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ x y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
        ‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖ ≤ C * (1 + ‖x.1.1 - y.1.1‖) ^ (-(n : ℝ)) := by
  obtain ⟨κ, hκ, C, hC⟩ := exists_norm_freeChamberKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  have hC0 : 0 ≤ 2 * C := by
    have h := (norm_nonneg _).trans (hC 0 le_rfl zero_le_one 0)
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, norm_zero, add_zero,
      Real.one_rpow] at h
    exact h
  refine ⟨2 * C, hC0, fun m hm0 hm1 x y ↦ ?_⟩
  have hk := le_mul_of_le_mul_exp_neg (hC m hm0 hm1 (x.1.1 - y.1.1)) (norm_nonneg _) hκ.le hm0
    (norm_nonneg _) (by positivity)
  refine (norm_apply_le_l2_opNorm _ _ _).trans (le_trans ?_ hk)
  exact l2_opNorm_submatrix_le _ (fun a b h ↦ by simpa using h) (fun a b h ↦ by simpa using h)

omit [DecidableEq s] [Fintype s] in
/-- `∑_{c ∈ c₀ + box R} F(x - c) ≤ ∑_{box (R + R₀)} F` for `‖x - c₀‖ ≤ R₀` and `F ≥ 0`. -/
theorem sum_map_box_le (c₀ x : Fin (n + 1) → ℤ) {R R₀ : ℕ} (hx : ‖x - c₀‖ ≤ R₀)
    {F : (Fin (n + 1) → ℤ) → ℝ} (hF : ∀ c, 0 ≤ F c) :
    ∑ c ∈ (LatticeSum.box (n + 1) R).map (addLeftEmbedding c₀), F (x - c) ≤
      ∑ c ∈ LatticeSum.box (n + 1) (R + R₀), F c := by
  rw [← sum_image (s := (LatticeSum.box (n + 1) R).map (addLeftEmbedding c₀)) (g := (x - ·))
    fun a _ b _ h ↦ by simpa using h]
  refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ hF c
  obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
  obtain ⟨c'', hc'', rfl⟩ := mem_map.1 hc'
  rw [LatticeSum.mem_box_iff_norm_le] at hc'' ⊢
  rw [addLeftEmbedding_apply, show x - (c₀ + c'') = (x - c₀) - c'' by abel]
  refine (norm_sub_le _ _).trans ?_
  push_cast
  linarith

/-- **The free kernel sums to `O(R + R₀ + 1)` over a box** `‖c - c₀‖ ≤ R` seen from `x` with
`‖x - c₀‖ ≤ R₀`. -/
theorem exists_sum_norm_freeKernelBlock_apply_le (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (c₀ : Fin (n + 1) → ℤ) (R R₀ : ℕ)
      (x : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s), ‖x.1.1 - c₀‖ ≤ R₀ →
        ∑ y ∈ chamberBox s c₀ R, ‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖ ≤
          C * (R + R₀ + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_freeKernelBlock_apply_le γ w ρ hn hγ hγγ hw hρ hw0
  set K : ℝ := C * Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s
  refine ⟨K * ((n + 1 : ℕ) * 2 ^ (n + 1)), by positivity, fun m hm0 hm1 c₀ R R₀ x hx ↦ ?_⟩
  have hF : ∀ c : Fin (n + 1) → ℤ, 0 ≤ (1 + ‖c‖) ^ (-(n : ℝ)) := fun c ↦ by positivity
  calc ∑ y ∈ chamberBox s c₀ R, ‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖
      ≤ ∑ y ∈ chamberBox s c₀ R, C * (1 + ‖x.1.1 - y.1.1‖) ^ (-(n : ℝ)) :=
        sum_le_sum fun y _ ↦ hC m hm0 hm1 x y
    _ = K * ∑ c ∈ (LatticeSum.box (n + 1) R).map (addLeftEmbedding c₀),
          (1 + ‖x.1.1 - c‖) ^ (-(n : ℝ)) := by
        simp only [chamberBox, sum_product, sum_const, card_univ, nsmul_eq_mul, K, mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        ring
    _ ≤ K * ∑ c ∈ LatticeSum.box (n + 1) (R + R₀), (1 + ‖c‖) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_map_box_le c₀ x.1.1 hx hF) (by positivity)
    _ ≤ K * ((n + 1 : ℕ) * 2 ^ (n + 1) * ((R + R₀ : ℕ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := LatticeSum.sum_one_add_norm_rpow_neg_le (d := n + 1) (by omega) (R + R₀)
        rwa [show ((n + 1 : ℕ) : ℝ) - 1 = n by push_cast; ring] at h
    _ = K * ((n + 1 : ℕ) * 2 ^ (n + 1)) * (R + R₀ + 1) := by
        push_cast
        ring

/-! ### The cutoff -/

/-- **The cutoff of the interior estimate**: `1` on `‖c - c₀‖ ≤ r/2`, `0` on `‖c - c₀‖ ≥ r`,
linear in `‖c - c₀‖` in between: `χ = max 0 (min 1 (2 - 2 ‖c - c₀‖ / r))`. -/
def interiorCutoff (c₀ : Fin (n + 1) → ℤ) (r : ℝ) (c : Fin (n + 1) → ℤ) : ℝ :=
  max 0 (min 1 (2 - 2 * ‖c - c₀‖ / r))

theorem interiorCutoff_nonneg (c₀ : Fin (n + 1) → ℤ) (r : ℝ) (c : Fin (n + 1) → ℤ) :
    0 ≤ interiorCutoff c₀ r c :=
  le_max_left _ _

theorem interiorCutoff_le_one (c₀ : Fin (n + 1) → ℤ) (r : ℝ) (c : Fin (n + 1) → ℤ) :
    interiorCutoff c₀ r c ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem interiorCutoff_eq_one {c₀ : Fin (n + 1) → ℤ} {r : ℝ} (hr : 0 < r)
    {c : Fin (n + 1) → ℤ} (hc : ‖c - c₀‖ ≤ r / 2) : interiorCutoff c₀ r c = 1 := by
  have : 1 ≤ 2 - 2 * ‖c - c₀‖ / r := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hr]
    linarith
  rw [interiorCutoff, min_eq_left this, max_eq_right zero_le_one]

theorem interiorCutoff_eq_zero {c₀ : Fin (n + 1) → ℤ} {r : ℝ} (hr : 0 < r)
    {c : Fin (n + 1) → ℤ} (hc : r ≤ ‖c - c₀‖) : interiorCutoff c₀ r c = 0 := by
  have : 2 - 2 * ‖c - c₀‖ / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]
    linarith
  rw [interiorCutoff, max_eq_left ((min_le_right _ _).trans this)]

theorem abs_interiorCutoff_sub_le (c₀ : Fin (n + 1) → ℤ) {r : ℝ} (hr : 0 < r)
    (c c' : Fin (n + 1) → ℤ) :
    |interiorCutoff c₀ r c - interiorCutoff c₀ r c'| ≤ 2 / r * ‖c - c'‖ := by
  have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦
    (abs_max_sub_max_le_abs _ _ _).trans' (by rw [max_comm 0, max_comm 0]) |>.trans
      (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))
  refine (hclamp _ _).trans ?_
  rw [show (2 - 2 * ‖c - c₀‖ / r) - (2 - 2 * ‖c' - c₀‖ / r) =
    2 / r * (‖c' - c₀‖ - ‖c - c₀‖) by field_simp; ring, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / r)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := abs_norm_sub_norm_le (c' - c₀) (c - c₀)
  rw [show c' - c₀ - (c - c₀) = -(c - c') by abel, norm_neg] at this
  exact this

/-! ### The commutator with the cutoff -/

/-- **The commutator of the chamber Dirac matrix with a function of the photon sites** lives on
the external bonds: `𝒟(χ u)(y) = χ(y) (𝒟 u)(y) - ∑_β w(y, y⁽ⁿ⁺¹⁾)_{y β} (χ(y⁽ⁿ⁺¹⁾) - χ(y))
u(y⁽ⁿ⁺¹⁾, β)`. -/
theorem finsum_chamberDirac_mul_ofReal_mul (χ : (Fin (n + 1) → ℤ) → ℝ) (M : ℝ)
    (u : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ M (fun _ ↦ 1) y z * ((χ z.1.1 : ℂ) * u z) =
      (χ y.1.1 : ℂ) * ∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ M (fun _ ↦ 1) y z * u z -
        ∑ β, bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β *
          (((χ (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last (n + 1))).1 - χ y.1.1 : ℝ) :
            ℂ) * u (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last (n + 1)), β)) := by
  rw [finsum_chamberDirac_mul, finsum_chamberDirac_mul]
  simp only [Fin.sum_univ_castSucc (n := n + 1), bondPhase_one, Circle.coe_one, one_mul]
  set N := chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ))
  have hint : ∀ j : Fin (n + 1), χ (N y.1 j.castSucc).1 = χ y.1.1 :=
    fun j ↦ by rw [chamberNeighbor_fst_of_ne _ _ (Fin.castSucc_lt_last j).ne]
  have h1 : ∑ j : Fin (n + 1), ∑ β, bondHopping γ w ρ y.1.2 j.castSucc y.2 β *
      ((χ (N y.1 j.castSucc).1 : ℂ) * u (N y.1 j.castSucc, β)) =
      (χ y.1.1 : ℂ) * ∑ j : Fin (n + 1), ∑ β, bondHopping γ w ρ y.1.2 j.castSucc y.2 β *
        u (N y.1 j.castSucc, β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, hint]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have h2 : ∑ β, bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β *
      ((χ (N y.1 (Fin.last (n + 1))).1 : ℂ) * u (N y.1 (Fin.last (n + 1)), β)) =
      (χ y.1.1 : ℂ) * ∑ β, bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β *
        u (N y.1 (Fin.last (n + 1)), β) +
      ∑ β, bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β *
        (((χ (N y.1 (Fin.last (n + 1))).1 - χ y.1.1 : ℝ) : ℂ) * u (N y.1 (Fin.last (n + 1)), β))
      := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    push_cast
    ring
  linear_combination -h1 - h2

end AffineSignedPerm
