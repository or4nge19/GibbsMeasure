/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ConstantGauge
public import GibbsMeasure.Model.ChamberDirac.FreeKernelInverse
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.LatticeSum
public import Mathlib.Algebra.Order.Chebyshev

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
* `interiorCutoff`, `finsum_chamberDirac_mul_ofReal_mul`: the cutoff and the commutator
  `𝒟(χ u) = χ 𝒟u - (external bonds)`.
* `exists_norm_le_interior`: the interior estimate.

## Not proved here

The Hölder half of (interior-dirac-estimate).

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

omit [DecidableEq s] [Fintype s] in
/-- An external bond moves the photon site by one step. -/
theorem norm_chamberNeighbor_last_sub_le (v : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :
    ‖(chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) v (Fin.last (n + 1))).1 - v.1‖ ≤ 1 := by
  have hN := chamberNeighbor_last_fst (AddMonoidHom.id (Fin (n + 1) → ℤ)) v
  simp only [AddMonoidHom.id_apply] at hN
  rw [hN, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one]
  rcases Int.units_eq_one_or (v.2.left (v.2.right 0)) with h | h <;> simp [h]

omit [DecidableEq s] in
/-- **Summing over the far ends of the external bonds** of a box stays in the box enlarged by
one: `∑_{y ∈ box R} ∑_β |u(y⁽ⁿ⁺¹⁾, β)| ≤ |s| ∑_{z ∈ box (R + 1)} |u z|`. -/
theorem sum_sum_norm_chamberNeighbor_le (c₀ : Fin (n + 1) → ℤ) (R : ℕ)
    (u : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ y ∈ chamberBox s c₀ R, ∑ β, ‖u (chamberNeighbor (AddMonoidHom.id _) y.1
        (Fin.last (n + 1)), β)‖ ≤
      Fintype.card s * ∑ z ∈ chamberBox s c₀ (R + 1), ‖u z‖ := by
  classical
  set N := fun v : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦
    chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) v (Fin.last (n + 1))
  set V := (LatticeSum.box (n + 1) R).map (addLeftEmbedding c₀) ×ˢ
    (univ : Finset (SignedPerm (Fin (n + 1))))
  have h1 : ∑ y ∈ chamberBox s c₀ R, ∑ β, ‖u (N y.1, β)‖ =
      Fintype.card s * ∑ q ∈ V ×ˢ (univ : Finset s), ‖u (N q.1, q.2)‖ := by
    simp only [chamberBox, V, sum_product, sum_const, card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun q : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s ↦
      (N q.1, q.2)) ↑(V ×ˢ (univ : Finset s)) := fun a _ b _ hab ↦ by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext ((chamberNeighbor_involutive _ _).injective hab.1) hab.2
  rw [← sum_image (f := fun z ↦ ‖u z‖) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦ norm_nonneg _
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
  simp only [V, mem_product, mem_map, mem_univ, and_true, addLeftEmbedding_apply] at hq
  obtain ⟨c, hc, hqc⟩ := hq
  rw [mem_chamberBox]
  have hN : (N q.1).1 = q.1.1 + ((q.1.2.left (q.1.2.right 0) : ℤ) •
      Pi.single (q.1.2.right 0) 1) := by
    simpa using chamberNeighbor_last_fst (AddMonoidHom.id (Fin (n + 1) → ℤ)) q.1
  simp only
  rw [hN, ← hqc, show c₀ + c + ((q.1.2.left (q.1.2.right 0) : ℤ) •
    Pi.single (q.1.2.right 0) 1 : Fin (n + 1) → ℤ) - c₀ = c + ((q.1.2.left (q.1.2.right 0) : ℤ) •
    Pi.single (q.1.2.right 0) 1 : Fin (n + 1) → ℤ) by abel]
  refine (norm_add_le _ _).trans ?_
  have h1 := LatticeSum.mem_box_iff_norm_le.1 hc
  have h2 : ‖((q.1.2.left (q.1.2.right 0) : ℤ) • Pi.single (q.1.2.right 0) 1 :
      Fin (n + 1) → ℤ)‖ ≤ 1 := by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one]
    rcases Int.units_eq_one_or (q.1.2.left (q.1.2.right 0)) with h | h <;> simp [h]
  push_cast
  linarith

/-! ### The interior estimate -/

/-- **FBM1 (interior-dirac-estimate), the sup bound**: on `ℤ^(n+1)`, `n ≥ 1`, for `0 ≤ m ≤ 1`,
`r ≥ 8`, a chamber field `u` with `|(D₀ + m) u| ≤ H` on the cube `‖c - c₀‖ < r` satisfies, on
the quarter cube,
`|u(x)| ≤ C (r H + r^{-(n+1)/2} ‖u‖_{2, ‖c - c₀‖ ≤ r + 2})`,
with `C` independent of `m`, `r`, `c₀` and `u`. -/
theorem exists_norm_le_interior (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (c₀ : Fin (n + 1) → ℤ) (r : ℕ), 8 ≤ r →
      ∀ (u : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ) (H : ℝ),
      (∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖y.1.1 - c₀‖ < r →
        ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z *
          u z‖ ≤ H) →
      ∀ x : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖x.1.1 - c₀‖ ≤ r / 4 →
        ‖u x‖ ≤ C * (r * H + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
          √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_norm_freeKernelBlock_apply_le (s := s) γ w ρ hn hγ hγγ hw hρ hw0
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_sum_norm_freeKernelBlock_apply_le (s := s) γ w ρ hn hγ hγγ hw hρ hw0
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1)
  have hcw : 0 ≤ cw := by positivity
  set O := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  set S := (Fintype.card s : ℝ)
  set K₂ := C₀ * 8 ^ n * cw * 2 * S * √(3 ^ (n + 1) * O * S)
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨3 * C₁ + K₂, by positivity, fun m hm0 hm1 c₀ r hr u H hH x hx ↦ ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr8 : (8 : ℝ) ≤ r := by exact_mod_cast hr
  set D := chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
    (fun _ ↦ 1)
  set N := fun v : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦
    chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) v (Fin.last (n + 1))
  set χ := interiorCutoff c₀ (r : ℝ)
  set f := fun z : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s ↦ (χ z.1.1 : ℂ) * u z
  set h := fun y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s ↦ ∑ᶠ z, D y z * u z
  set comm := fun y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s ↦
    ∑ β, bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β *
      (((χ (N y.1).1 - χ y.1.1 : ℝ) : ℂ) * u (N y.1, β))
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH ((c₀, x.1.2), x.2) (by simpa using hr0))
  -- the cut-off field
  have hfsupp : support f ⊆ ↑(chamberBox s c₀ r) := fun z hz ↦ by
    rw [mem_coe, mem_chamberBox]
    by_contra hz'
    have hz0 : χ z.1.1 = 0 := interiorCutoff_eq_zero hr0 (not_le.1 hz').le
    exact hz (by simp only [f, hz0, Complex.ofReal_zero, zero_mul])
  have hf : (support f).Finite := (chamberBox s c₀ r).finite_toSet.subset hfsupp
  have hχx : χ x.1.1 = 1 := interiorCutoff_eq_one hr0 (by linarith)
  have hrep : ∑ᶠ y, freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2 * ∑ᶠ z, D y z * f z = f x :=
    finsum_freeKernelBlock_mul_finsum_chamberDirac γ w ρ hn hγ hγγ hw hρ hw0 hm0 hm1 hf x
  have hinner : ∀ y, ∑ᶠ z, D y z * f z = (χ y.1.1 : ℂ) * h y - comm y := fun y ↦
    finsum_chamberDirac_mul_ofReal_mul γ w ρ χ _ u y
  simp only [hinner] at hrep
  have hfx : f x = u x := by simp [f, hχx]
  rw [hfx] at hrep
  -- the commutator vanishes away from the transition region
  have hcomm0 : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      χ (N y.1).1 = χ y.1.1 → comm y = 0 := fun y hy ↦ by
    simp only [comm, hy, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, sum_const_zero]
  have hNy : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖(N y.1).1 - y.1.1‖ ≤ 1 := fun y ↦ norm_chamberNeighbor_last_sub_le y.1
  have hsupp : (support fun y ↦ freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2 *
      ((χ y.1.1 : ℂ) * h y - comm y)) ⊆ ↑(chamberBox s c₀ (r + 1)) := fun y hy ↦ by
    rw [mem_coe, mem_chamberBox]
    by_contra hy'
    replace hy' := not_le.1 hy'
    push_cast at hy'
    have h1 : χ y.1.1 = 0 := interiorCutoff_eq_zero hr0 (by linarith)
    have h2 : χ (N y.1).1 = 0 := interiorCutoff_eq_zero hr0 (by
      have := norm_sub_norm_le (y.1.1 - c₀) (y.1.1 - (N y.1).1)
      rw [show y.1.1 - c₀ - (y.1.1 - (N y.1).1) = (N y.1).1 - c₀ by abel,
        norm_sub_rev y.1.1 (N y.1).1] at this
      linarith [hNy y])
    exact hy (by simp only [h1, Complex.ofReal_zero, zero_mul, zero_sub,
      hcomm0 y (h2.trans h1.symm), neg_zero, mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hrep
  -- the two pointwise bounds
  have hb1 : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖(χ y.1.1 : ℂ) * h y‖ ≤ H := fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interiorCutoff_nonneg _ _ _)]
    by_cases hy : ‖y.1.1 - c₀‖ < r
    · exact (mul_le_of_le_one_left (norm_nonneg _) (interiorCutoff_le_one _ _ _)).trans (hH y hy)
    · rw [interiorCutoff_eq_zero hr0 (not_lt.1 hy), zero_mul]
      exact hH0
  have hcommle : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖comm y‖ ≤ cw * (2 / r) * ∑ β, ‖u (N y.1, β)‖ := fun y ↦ by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw' : ‖bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β‖ ≤ cw :=
      (norm_apply_le_l2_opNorm _ _ _).trans (l2_opNorm_bondHopping_le hγ hγγ w ρ _ _)
    have hχ' : |χ (N y.1).1 - χ y.1.1| ≤ 2 / r :=
      (abs_interiorCutoff_sub_le c₀ hr0 _ _).trans
        ((mul_le_of_le_one_right (by positivity) (hNy y)))
    calc ‖bondHopping γ w ρ y.1.2 (Fin.last (n + 1)) y.2 β‖ *
          (|χ (N y.1).1 - χ y.1.1| * ‖u (N y.1, β)‖)
        ≤ cw * (2 / r * ‖u (N y.1, β)‖) :=
          mul_le_mul hw' (mul_le_mul_of_nonneg_right hχ' (norm_nonneg _)) (by positivity) hcw
      _ = cw * (2 / r) * ‖u (N y.1, β)‖ := by ring
  have hb2 : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖ * ‖comm y‖ ≤
        C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * ‖comm y‖ := fun y ↦ by
    by_cases hy : χ (N y.1).1 = χ y.1.1
    · rw [hcomm0 y hy, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ((hC₀ m hm0 hm1 x y).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hC₀0
    -- the transition region is far from the quarter cube
    have hfar : (r : ℝ) / 2 - 1 < ‖y.1.1 - c₀‖ := by
      by_contra hc
      replace hc := not_lt.1 hc
      have e1 : χ y.1.1 = 1 := interiorCutoff_eq_one hr0 (by linarith)
      have e2 : χ (N y.1).1 = 1 := interiorCutoff_eq_one hr0 (by
        have := norm_add_le ((N y.1).1 - y.1.1) (y.1.1 - c₀)
        rw [sub_add_sub_cancel] at this
        linarith [hNy y])
      exact hy (e2.trans e1.symm)
    have hdist : (r : ℝ) / 8 ≤ 1 + ‖x.1.1 - y.1.1‖ := by
      have := norm_sub_norm_le (y.1.1 - c₀) (x.1.1 - c₀)
      rw [show y.1.1 - c₀ - (x.1.1 - c₀) = -(x.1.1 - y.1.1) by abel, norm_neg] at this
      linarith
    calc (1 + ‖x.1.1 - y.1.1‖) ^ (-(n : ℝ)) ≤ ((r : ℝ) / 8) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by simp)
      _ = 8 ^ n * (r : ℝ) ^ (-(n : ℝ)) := by
          rw [Real.div_rpow hr0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
            Real.rpow_natCast, div_eq_mul_inv, inv_inv, mul_comm]
  -- assemble
  set L := √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hx' : ‖x.1.1 - c₀‖ ≤ (r : ℕ) := by linarith
  have hA := hC₁ m hm0 hm1 c₀ (r + 1) r x hx'
  have hcard : (#(chamberBox s c₀ (r + 2)) : ℝ) ≤ (3 * r) ^ (n + 1) * O * S := by
    rw [card_chamberBox]
    push_cast
    have : (2 * ((r : ℝ) + 2) + 1) ^ (n + 1) ≤ (3 * r) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hO : 0 ≤ O := by positivity
    have hS : 0 ≤ S := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hO hS)]
  have hCS : ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ≤
      √(3 ^ (n + 1) * O * S) * √((r : ℝ) ^ (n + 1)) * L := by
    have h := sq_sum_le_card_mul_sum_sq (s := chamberBox s c₀ (r + 2)) (f := fun z ↦ ‖u z‖)
    have h' : ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ≤
        √(#(chamberBox s c₀ (r + 2)) * ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2) :=
      Real.le_sqrt_of_sq_le h
    refine h'.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity :
      (0 : ℝ) ≤ 3 ^ (n + 1) * O * S)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hL0
    rw [mul_pow] at hcard
    nlinarith [hcard]
  have hpow : (r : ℝ) ^ (-(n : ℝ)) * (r : ℝ)⁻¹ * √((r : ℝ) ^ (n + 1)) =
      (r : ℝ) ^ (-((n : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one,
      ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  have hB : ∑ y ∈ chamberBox s c₀ (r + 1), C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * ‖comm y‖ ≤
      K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := by
    calc ∑ y ∈ chamberBox s c₀ (r + 1), C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * ‖comm y‖
        ≤ ∑ y ∈ chamberBox s c₀ (r + 1), C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) *
            (cw * (2 / r) * ∑ β, ‖u (N y.1, β)‖) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hcommle y) (by positivity)
      _ = C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * (cw * (2 / r)) *
            ∑ y ∈ chamberBox s c₀ (r + 1), ∑ β, ‖u (N y.1, β)‖ := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          ring
      _ ≤ C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * (cw * (2 / r)) *
            (S * (√(3 ^ (n + 1) * O * S) * √((r : ℝ) ^ (n + 1)) * L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (sum_sum_norm_chamberNeighbor_le c₀ (r + 1) u).trans
            (mul_le_mul_of_nonneg_left hCS (by positivity))
      _ = K₂ * (((r : ℝ) ^ (-(n : ℝ)) * (r : ℝ)⁻¹ * √((r : ℝ) ^ (n + 1))) * L) := by
          simp only [K₂, div_eq_mul_inv]
          ring
      _ = K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := by rw [hpow]
  have hmain : ‖u x‖ ≤ 3 * C₁ * r * H + K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := by
    rw [← hrep]
    calc ‖∑ y ∈ chamberBox s c₀ (r + 1), freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2 *
          ((χ y.1.1 : ℂ) * h y - comm y)‖
        ≤ ∑ y ∈ chamberBox s c₀ (r + 1), (‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖ * H +
            C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * ‖comm y‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb1 y) (norm_nonneg _)) (hb2 y)
      _ = (∑ y ∈ chamberBox s c₀ (r + 1), ‖freeKernelBlock γ w ρ m x.1 y.1 x.2 y.2‖) * H +
            ∑ y ∈ chamberBox s c₀ (r + 1), C₀ * (8 ^ n * (r : ℝ) ^ (-(n : ℝ))) * ‖comm y‖ := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ C₁ * (((r + 1 : ℕ) : ℝ) + (r : ℕ) + 1) * H +
            K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hA hH0) hB
      _ ≤ 3 * C₁ * r * H + K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := by
          have : C₁ * (((r + 1 : ℕ) : ℝ) + (r : ℕ) + 1) ≤ 3 * C₁ * r := by
            push_cast
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this hH0]
  have hp0 : 0 ≤ (r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L := by positivity
  calc ‖u x‖ ≤ 3 * C₁ * r * H + K₂ * ((r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := hmain
    _ ≤ (3 * C₁ + K₂) * (r * H + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) * L) := by
        nlinarith [mul_nonneg hK₂ (mul_nonneg hr0.le hH0), mul_nonneg hC₁0 hp0]

/-- Pure gauges preserve the interior estimate, with the same constant for every gauge. -/
theorem exists_norm_le_interior_gauge (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (c₀ : Fin (n + 1) → ℤ) (r : ℕ), 8 ≤ r →
      ∀ (g : (Fin (n + 1) → ℤ) → Circle)
      (u : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ) (H : ℝ),
      (∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖y.1.1 - c₀‖ < r →
        ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (gaugeLinkField (AddMonoidHom.id _) g) y z * u z‖ ≤ H) →
      ∀ x : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖x.1.1 - c₀‖ ≤ r / 4 →
        ‖u x‖ ≤ C * (r * H + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
          √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)) := by
  obtain ⟨C, hC, hI⟩ := exists_norm_le_interior γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨C, hC, fun m hm0 hm1 c₀ r hr g u H hH x hx ↦ ?_⟩
  have hD : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z *
          ((g z.1.1 : ℂ) * u z)‖ =
        ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (gaugeLinkField (AddMonoidHom.id _) g) y z * u z‖ := by
    intro y
    rw [finsum_chamberDirac_mul_gauge]
    simp only [show (fun _ ↦ (1 : Circle)) = 1 from rfl, one_mul, norm_mul,
      Circle.norm_coe, one_mul]
  have h := hI m hm0 hm1 c₀ r hr (fun z ↦ (g z.1.1 : ℂ) * u z) H
    (fun y hy ↦ (hD y).le.trans (hH y hy)) x hx
  simpa only [norm_mul, Circle.norm_coe, one_mul] using h

/-- Interior smoothing for a constant connection on any finite quotient. The bound uses a box
in the covering lattice and is uniform in the connection, including its boundary holonomy. -/
theorem exists_norm_le_interior_constant_mul_comp (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, 0 ≤ C ∧ ∀ {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
      (p : (Fin (n + 1) → ℤ) →+ X) (φ : Fin (n + 1) → ℝ)
      (m : ℝ), 0 ≤ m → m ≤ 1 → ∀ (c₀ : Fin (n + 1) → ℤ) (r : ℕ), 8 ≤ r →
      ∀ (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) (H : ℝ),
      (∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖y.1.1 - c₀‖ < r →
        ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink φ) *ᵥ v)
          ((p y.1.1, y.1.2), y.2)‖ ≤ H) →
      ∀ x : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖x.1.1 - c₀‖ ≤ r / 4 →
        ‖v ((p x.1.1, x.1.2), x.2)‖ ≤
          C * (r * H + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
            √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2)) := by
  obtain ⟨C, hC, hI⟩ := exists_norm_le_interior_gauge γ w ρ hn hγ hγγ hw hρ hw0
  refine ⟨C, hC, fun {X} _ _ _ p φ m hm0 hm1 c₀ r hr v H hH ↦ ?_⟩
  apply hI m hm0 hm1 c₀ r hr (fun z ↦ Circle.exp (∑ μ, φ μ * z μ))
    (fun z ↦ v ((p z.1.1, z.1.2), z.2)) H
  intro y hy
  rw [gaugeLinkField_exp_sum, finsum_chamberDirac_constant_mul_comp]
  exact hH y hy

end AffineSignedPerm
