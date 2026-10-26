/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.InteriorEstimate
public import GibbsMeasure.Model.ChamberDirac.FreeKernelHolder

/-!
# The interior Dirac estimate, the Hölder bound

FBM1 (interior-dirac-estimate), the second line, in three dimensions and lattice units: a chamber
field `u` of `ℤ³` with `|(D₀ + m) u| ≤ H` on the cube `‖c - c₀‖ < r`, `0 ≤ m ≤ 1`, `r ≥ 8`,
satisfies for two chamber sites `x, x̃` of the quarter cube and every spin component

  `|u(x) - u(x̃)| ≤ C (d_X/r)^α (r H + r^{-3/2} ‖u‖_{2, ‖c - c₀‖ ≤ r + 2})`,

`d_X = max(|c - c̃|, 1)`, `0 ≤ α < 1` (`exists_norm_sub_le_interior_holder`). The proof is the
proof of the sup bound (`exists_norm_le_interior`) with the free kernel replaced by its
difference at the two points (`exists_norm_freeKernelBlock_sub_le_holder`): the source term sums
`(1 + |·|)^{-2-α}` over the cube, which is `O(r^{1-α}/(1 - α))`
(`LatticeSum.sum_one_add_norm_rpow_neg_add_le`), and the commutator lives at distance at least
`r/8` from both points.

## Main results

* `interiorComm`, `eq_sum_freeKernelBlock_interior`: the commutator term and the representation
  `u = G(χ D₀ u) - G(comm)` on the half cube; `norm_interiorComm_le`,
  `lt_norm_sub_of_interiorComm_ne_zero`, `sum_norm_interiorComm_le`: its bounds and support.
* `sum_mul_add_rpow_neg_le`, `rpow_mul_rpow_le_three_mul`: the source sum `O(r (d/r)^α)`.
* `exists_norm_sub_le_interior_holder`: the Hölder bound.
* `exists_norm_sub_le_holder_gauge_of_bounded`: the global covariant bound from sup bounds on
  the field and source, at any integer scale.
* `exists_norm_sub_le_holder_constant_mul_comp_of_bounded`: descent to finite quotients, with
  the phase between integer lifts retaining arbitrary real holonomy.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, (interior-dirac-estimate).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- `d^α (2r + 2)^{1-α} ≤ 3 r (d/r)^α` for `r ≥ 2`, `0 ≤ α ≤ 1`. -/
theorem rpow_mul_rpow_le_three_mul {d r α : ℝ} (hd : 0 ≤ d) (hr : 2 ≤ r) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : d ^ α * (2 * r + 2) ^ (1 - α) ≤ 3 * r * (d / r) ^ α := by
  have hr0 : 0 < r := by linarith
  have h1 : (2 * r + 2) ^ (1 - α) ≤ (3 * r) ^ (1 - α) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h2 : (3 * r) ^ (1 - α) ≤ 3 * r ^ (1 - α) := by
    rw [Real.mul_rpow (by norm_num) hr0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (3 : ℝ) ^ (1 - α) ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have h3 : r ^ (1 - α) = r * r ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one]
  calc d ^ α * (2 * r + 2) ^ (1 - α) ≤ d ^ α * (3 * r ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 3 * r * (d ^ α * r ^ (-α)) := by rw [h3]; ring
    _ = 3 * r * (d / r) ^ α := by
        rw [Real.div_rpow hd hr0.le, Real.rpow_neg hr0.le, div_eq_mul_inv]

/-! ### The representation of a field by its source and the commutator -/

/-- **The commutator term** of the interior estimate: `∑_β w(y, y⁽ⁿ⁺¹⁾)_{y β} (χ(y⁽ⁿ⁺¹⁾) - χ(y))
u(y⁽ⁿ⁺¹⁾, β)`, `χ` the cutoff of the cube of radius `r` at `c₀`. -/
def interiorComm (c₀ : Fin 3 → ℤ) (r : ℝ) (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ)
    (y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s) : ℂ :=
  ∑ β, bondHopping γ w ρ y.1.2 (Fin.last 3) y.2 β *
    (((interiorCutoff c₀ r (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3)).1 -
      interiorCutoff c₀ r y.1.1 : ℝ) : ℂ) * u (chamberNeighbor (AddMonoidHom.id _) y.1
        (Fin.last 3), β))

/-- **The representation of a field in the half cube** (FBM1, proof of
(interior-dirac-estimate): `χ u = G(χ h) + G([D₀, χ] u)`): for `‖z - c₀‖ ≤ r/2`,
`u(z) = ∑_{y ∈ cube (r + 1)} G_m(z, y) (χ(y) (D₀ u)(y) - comm(y))`. -/
theorem eq_sum_freeKernelBlock_interior (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (c₀ : Fin 3 → ℤ) {r : ℕ} (hr : 0 < r)
    (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ) (z : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)
    (hz : ‖z.1.1 - c₀‖ ≤ r / 2) :
    u z = ∑ y ∈ chamberBox s c₀ (r + 1), freeKernelBlock γ w ρ m z.1 y.1 z.2 y.2 *
      ((interiorCutoff c₀ r y.1.1 : ℂ) * ∑ᶠ z', chamberDirac (AddMonoidHom.id _) γ w ρ
        (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z' * u z' - interiorComm γ w ρ c₀ r u y) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set D := chamberDirac (AddMonoidHom.id (Fin 3 → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
  set N := fun v : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
    chamberNeighbor (AddMonoidHom.id (Fin 3 → ℤ)) v (Fin.last 3)
  set χ := interiorCutoff c₀ (r : ℝ)
  set f := fun z : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s ↦ (χ z.1.1 : ℂ) * u z
  have hfsupp : support f ⊆ ↑(chamberBox s c₀ r) := fun z hz ↦ by
    rw [mem_coe, mem_chamberBox]
    by_contra hz'
    have hz0 : χ z.1.1 = 0 := interiorCutoff_eq_zero hr0 (not_le.1 hz').le
    exact hz (by simp only [f, hz0, Complex.ofReal_zero, zero_mul])
  have hf : (support f).Finite := (chamberBox s c₀ r).finite_toSet.subset hfsupp
  have hinner : ∀ y, ∑ᶠ z, D y z * f z =
      (χ y.1.1 : ℂ) * ∑ᶠ z, D y z * u z - interiorComm γ w ρ c₀ r u y := fun y ↦
    finsum_chamberDirac_mul_ofReal_mul γ w ρ χ _ u y
  have hcomm0 : ∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s,
      χ (N y.1).1 = χ y.1.1 → interiorComm γ w ρ c₀ r u y = 0 := fun y hy ↦ by
    simp only [interiorComm]
    simp only [N, χ] at hy
    simp only [hy, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, sum_const_zero]
  have hNy : ∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s, ‖(N y.1).1 - y.1.1‖ ≤ 1 :=
    fun y ↦ norm_chamberNeighbor_last_sub_le y.1
  have hχz : χ z.1.1 = 1 := interiorCutoff_eq_one hr0 hz
  have hr' : ∑ᶠ y, freeKernelBlock γ w ρ m z.1 y.1 z.2 y.2 * ∑ᶠ b', D y b' * f b' = f z :=
    finsum_freeKernelBlock_mul_finsum_chamberDirac γ w ρ (by norm_num) hγ hγγ hw hρ hw0 hm0 hm1
      hf z
  simp only [hinner] at hr'
  have hfz : f z = u z := by simp [f, hχz]
  rw [hfz] at hr'
  have hsupp : (support fun y ↦ freeKernelBlock γ w ρ m z.1 y.1 z.2 y.2 *
      ((χ y.1.1 : ℂ) * ∑ᶠ z, D y z * u z - interiorComm γ w ρ c₀ r u y)) ⊆
        ↑(chamberBox s c₀ (r + 1)) := fun y hy ↦ by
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
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hr'
  exact hr'.symm

/-- The commutator term is bounded by the external hops: `|comm(y)| ≤ c_w (2/r) ∑_β |u(y⁽ⁿ⁺¹⁾, β)|`.
-/
theorem norm_interiorComm_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (c₀ : Fin 3 → ℤ) {r : ℝ}
    (hr0 : 0 < r) (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ)
    (y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s) :
    ‖interiorComm γ w ρ c₀ r u y‖ ≤ |w (Fin.last 3)| / 2 * (|ρ| + 1) * (2 / r) *
      ∑ β, ‖u (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3), β)‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw' : ‖bondHopping γ w ρ y.1.2 (Fin.last 3) y.2 β‖ ≤ |w (Fin.last 3)| / 2 * (|ρ| + 1) :=
    (norm_apply_le_l2_opNorm _ _ _).trans (l2_opNorm_bondHopping_le hγ hγγ w ρ _ _)
  have hχ' : |interiorCutoff c₀ r (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3)).1 -
      interiorCutoff c₀ r y.1.1| ≤ 2 / r :=
    (abs_interiorCutoff_sub_le c₀ hr0 _ _).trans
      ((mul_le_of_le_one_right (by positivity) (norm_chamberNeighbor_last_sub_le y.1)))
  calc _ ≤ |w (Fin.last 3)| / 2 * (|ρ| + 1) * (2 / r *
        ‖u (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3), β)‖) :=
        mul_le_mul hw' (mul_le_mul_of_nonneg_right hχ' (norm_nonneg _)) (by positivity)
          (by positivity)
    _ = _ := by ring

/-- The commutator term vanishes on the half cube. -/
theorem lt_norm_sub_of_interiorComm_ne_zero {c₀ : Fin 3 → ℤ} {r : ℝ} (hr0 : 0 < r)
    {u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ}
    {y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s} (hy : interiorComm γ w ρ c₀ r u y ≠ 0) :
    r / 2 - 1 < ‖y.1.1 - c₀‖ := by
  by_contra hc
  replace hc := not_lt.1 hc
  have hN := norm_chamberNeighbor_last_sub_le y.1
  have e1 : interiorCutoff c₀ r y.1.1 = 1 := interiorCutoff_eq_one hr0 (by linarith)
  have e2 : interiorCutoff c₀ r (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3)).1 = 1 :=
    interiorCutoff_eq_one hr0 (by
      have := norm_add_le ((chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3)).1 - y.1.1)
        (y.1.1 - c₀)
      rw [sub_add_sub_cancel] at this
      linarith)
  exact hy (by simp only [interiorComm, e1, e2, sub_self, Complex.ofReal_zero, zero_mul,
    mul_zero, sum_const_zero])

/-! ### The two sums -/

omit [DecidableEq s] in
/-- **The source sum of the kernel difference**: for `x, x̃` in the quarter cube,
`∑_{y ∈ cube (r + 1)} d^α ((1 + |x - y|)^{-2-α} + (1 + |x̃ - y|)^{-2-α}) ≤
|O| |s| · 2 · (24/(1 - α)) · 3 r (d/r)^α`. -/
theorem sum_mul_add_rpow_neg_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c₀ : Fin 3 → ℤ) {r : ℕ}
    (hr : 2 ≤ r) {x x' : Fin 3 → ℤ} (hx : ‖x - c₀‖ ≤ r / 4) (hx' : ‖x' - c₀‖ ≤ r / 4) {d : ℝ}
    (hd0 : 0 ≤ d) :
    ∑ y ∈ chamberBox s c₀ (r + 1), d ^ α *
        ((1 + ‖x - y.1.1‖) ^ (-(2 + α)) + (1 + ‖x' - y.1.1‖) ^ (-(2 + α))) ≤
      (Fintype.card (SignedPerm (Fin 3)) * Fintype.card s : ℝ) * 2 * (3 * 2 ^ 3 / (1 - α)) *
        (3 * r * (d / r) ^ α) := by
  set F : (Fin 3 → ℤ) → ℝ := fun c ↦ (1 + ‖c‖) ^ (-(2 + α)) with hFdef
  have hF0 : ∀ c, 0 ≤ F c := fun c ↦ by positivity
  have hα1' : 0 < 1 - α := by linarith
  have hboxsum : ∀ (g : (Fin 3 → ℤ) → ℝ) (R : ℕ), ∑ y ∈ chamberBox s c₀ R, g y.1.1 =
      (Fintype.card (SignedPerm (Fin 3)) * Fintype.card s : ℝ) *
        ∑ c ∈ (LatticeSum.box 3 R).map (addLeftEmbedding c₀), g c := by
    intro g R
    simp only [chamberBox, sum_product, sum_const, card_univ, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    ring
  have hFsum : ∀ z : Fin 3 → ℤ, ‖z - c₀‖ ≤ r / 4 →
      ∑ c ∈ (LatticeSum.box 3 (r + 1)).map (addLeftEmbedding c₀), F (z - c) ≤
        3 * 2 ^ 3 * ((2 * (r : ℝ) + 2) ^ (1 - α) / (1 - α)) := by
    intro z hz
    have hz' : ‖z - c₀‖ ≤ ((r : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    refine (sum_map_box_le c₀ z hz' hF0).trans ?_
    have h := LatticeSum.sum_one_add_norm_rpow_neg_add_le (d := 3) (by norm_num) (r + 1 + r) hα0
      hα1
    have e1 : -(((3 : ℕ) : ℝ) - 1 + α) = -(2 + α) := by push_cast; ring
    have e2 : (((r + 1 + r : ℕ) : ℝ) + 1) = 2 * (r : ℝ) + 2 := by push_cast; ring
    rw [e1, e2] at h
    simpa only [hFdef, Nat.cast_ofNat] using h
  have hsplit : ∑ y ∈ chamberBox s c₀ (r + 1), d ^ α *
      ((1 + ‖x - y.1.1‖) ^ (-(2 + α)) + (1 + ‖x' - y.1.1‖) ^ (-(2 + α))) =
      d ^ α * ((Fintype.card (SignedPerm (Fin 3)) * Fintype.card s : ℝ) *
        ∑ c ∈ (LatticeSum.box 3 (r + 1)).map (addLeftEmbedding c₀), F (x - c) +
        (Fintype.card (SignedPerm (Fin 3)) * Fintype.card s : ℝ) *
        ∑ c ∈ (LatticeSum.box 3 (r + 1)).map (addLeftEmbedding c₀), F (x' - c)) := by
    rw [← hboxsum (fun c ↦ F (x - c)), ← hboxsum (fun c ↦ F (x' - c)), ← sum_add_distrib,
      mul_sum]
  rw [hsplit]
  have hdr := rpow_mul_rpow_le_three_mul hd0 (by exact_mod_cast hr : (2 : ℝ) ≤ r) hα0 hα1.le
  set Q := (Fintype.card (SignedPerm (Fin 3)) * Fintype.card s : ℝ)
  have hQ : 0 ≤ Q := by positivity
  calc d ^ α * (Q * ∑ c ∈ (LatticeSum.box 3 (r + 1)).map (addLeftEmbedding c₀), F (x - c) +
        Q * ∑ c ∈ (LatticeSum.box 3 (r + 1)).map (addLeftEmbedding c₀), F (x' - c))
      ≤ d ^ α * (Q * (3 * 2 ^ 3 * ((2 * (r : ℝ) + 2) ^ (1 - α) / (1 - α))) +
          Q * (3 * 2 ^ 3 * ((2 * (r : ℝ) + 2) ^ (1 - α) / (1 - α)))) := by
        gcongr
        · exact hFsum x hx
        · exact hFsum x' hx'
    _ = Q * 2 * (3 * 2 ^ 3 / (1 - α)) * (d ^ α * (2 * r + 2) ^ (1 - α)) := by ring
    _ ≤ Q * 2 * (3 * 2 ^ 3 / (1 - α)) * (3 * r * (d / r) ^ α) :=
        mul_le_mul_of_nonneg_left hdr (by positivity)

/-- **The commutator sum**: `∑_{y ∈ cube (r + 1)} |comm(y)| ≤ c_w (2/r) |s| (27 |O| |s|)^{1/2}
r^{3/2} ‖u‖_{2, cube (r + 2)}`. -/
theorem sum_norm_interiorComm_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (c₀ : Fin 3 → ℤ) {r : ℕ}
    (hr : 8 ≤ r) (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ) :
    ∑ y ∈ chamberBox s c₀ (r + 1), ‖interiorComm γ w ρ c₀ r u y‖ ≤
      |w (Fin.last 3)| / 2 * (|ρ| + 1) * (2 / r) * (Fintype.card s *
        (√(3 ^ 3 * (Fintype.card (SignedPerm (Fin 3)) : ℝ) * Fintype.card s) * √((r : ℝ) ^ 3) *
          √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr8 : (8 : ℝ) ≤ r := by exact_mod_cast hr
  set O := (Fintype.card (SignedPerm (Fin 3)) : ℝ)
  set S := (Fintype.card s : ℝ)
  have hO : 0 ≤ O := by positivity
  have hS : 0 ≤ S := by positivity
  set L := √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hcard : (#(chamberBox s c₀ (r + 2)) : ℝ) ≤ (3 * r) ^ 3 * O * S := by
    rw [card_chamberBox]
    push_cast
    have : (2 * ((r : ℝ) + 2) + 1) ^ 3 ≤ (3 * r) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hO hS)]
  have hCS : ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ≤ √(3 ^ 3 * O * S) * √((r : ℝ) ^ 3) * L := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := chamberBox s c₀ (r + 2)) (f := fun z ↦ ‖u z‖)
    have h' : ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ≤
        √(#(chamberBox s c₀ (r + 2)) * ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    refine h'.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity :
      (0 : ℝ) ≤ 3 ^ 3 * O * S)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hL0
    rw [mul_pow] at hcard
    nlinarith [hcard]
  calc ∑ y ∈ chamberBox s c₀ (r + 1), ‖interiorComm γ w ρ c₀ r u y‖
      ≤ ∑ y ∈ chamberBox s c₀ (r + 1), |w (Fin.last 3)| / 2 * (|ρ| + 1) * (2 / r) *
          ∑ β, ‖u (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3), β)‖ :=
        sum_le_sum fun y _ ↦ norm_interiorComm_le γ w ρ hγ hγγ c₀ hr0 u y
    _ = |w (Fin.last 3)| / 2 * (|ρ| + 1) * (2 / r) * ∑ y ∈ chamberBox s c₀ (r + 1),
          ∑ β, ‖u (chamberNeighbor (AddMonoidHom.id _) y.1 (Fin.last 3), β)‖ := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (sum_sum_norm_chamberNeighbor_le c₀ (r + 1) u).trans
          (mul_le_mul_of_nonneg_left hCS (by positivity))

/-! ### The Hölder bound -/

/-- `d^α r^{-(2+α)} r⁻¹ r^{3/2} = (d/r)^α r^{-3/2}`. -/
theorem rpow_mul_rpow_mul_inv_mul_sqrt_eq {d r α : ℝ} (hd0 : 0 ≤ d) (hr0 : 0 < r) :
    d ^ α * r ^ (-(2 + α)) * r⁻¹ * √(r ^ 3) = (d / r) ^ α * r ^ (-((2 : ℝ) + 1) / 2) := by
  have hr3 : √(r ^ 3) = r ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hinv : r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
  have hdr : (d / r) ^ α = d ^ α * r ^ (-α) := by
    rw [Real.div_rpow hd0 hr0.le, Real.rpow_neg hr0.le, div_eq_mul_inv]
  calc d ^ α * r ^ (-(2 + α)) * r⁻¹ * √(r ^ 3)
      = d ^ α * (r ^ (-(2 + α)) * r ^ (-1 : ℝ) * r ^ ((3 : ℝ) / 2)) := by
        rw [hr3, hinv]
        ring
    _ = d ^ α * (r ^ (-α) * r ^ (-((2 : ℝ) + 1) / 2)) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 2
        ring
    _ = (d / r) ^ α * r ^ (-((2 : ℝ) + 1) / 2) := by
        rw [hdr]
        ring

/-- **FBM1 (interior-dirac-estimate), the Hölder bound**: on `ℤ³`, for `0 ≤ m ≤ 1`, `r ≥ 8`,
`0 ≤ α < 1`, a chamber field `u` with `|(D₀ + m) u| ≤ H` on the cube `‖c - c₀‖ < r` satisfies,
for chamber sites `x, x̃` of the quarter cube and every spin `σ`,
`|u(x, σ) - u(x̃, σ)| ≤ C (d_X/r)^α (r H + r^{-3/2} ‖u‖_{2, ‖c - c₀‖ ≤ r + 2})`,
`d_X = max(|c - c̃|, 1)`, with `C` independent of `m`, `r`, `c₀` and `u`. -/
theorem exists_norm_sub_le_interior_holder (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (c₀ : Fin 3 → ℤ) (r : ℕ), 8 ≤ r →
      ∀ (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ) (H : ℝ),
      (∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s, ‖y.1.1 - c₀‖ < r →
        ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z *
          u z‖ ≤ H) →
      ∀ (x x' : (Fin 3 → ℤ) × SignedPerm (Fin 3)) (σ : s), ‖x.1 - c₀‖ ≤ r / 4 →
        ‖x'.1 - c₀‖ ≤ r / 4 →
        ‖u (x, σ) - u (x', σ)‖ ≤ C * (max ‖x.1 - x'.1‖ 1 / r) ^ α * (r * H +
          (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)) := by
  obtain ⟨CH, hCH⟩ := exists_norm_freeKernelBlock_sub_le_holder γ w ρ hγ hγγ hw hρ hw0
  have hCH0 : 0 ≤ CH := by
    have h := (norm_nonneg _).trans (hCH 0 le_rfl zero_le_one 0 le_rfl zero_le_one (0, 1) (0, 1)
      (0, 1))
    simp only [sub_self, norm_zero, add_zero, Real.one_rpow, mul_one, Real.rpow_zero] at h
    linarith
  set cw := |w (Fin.last 3)| / 2 * (|ρ| + 1)
  have hcw : 0 ≤ cw := by positivity
  set O := (Fintype.card (SignedPerm (Fin 3)) : ℝ)
  set S := (Fintype.card s : ℝ)
  have hO : 0 ≤ O := by positivity
  have hS : 0 ≤ S := by positivity
  have hα1' : 0 < 1 - α := by linarith
  set A₁ := 3120 * CH * ((O * S) * 2 * (3 * 2 ^ 3 / (1 - α)) * 3) with hA₁def
  set A₂ := 3120 * CH * (2 * 8 ^ (2 + α)) * (cw * 2 * (S * √(3 ^ 3 * O * S))) with hA₂def
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, by positivity, fun m hm0 hm1 c₀ r hr u H hH x x' σ hx hx' ↦ ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr8 : (8 : ℝ) ≤ r := by exact_mod_cast hr
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH ((c₀, x.2), σ) (by simpa using hr0))
  set T := fun y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s ↦
    (interiorCutoff c₀ r y.1.1 : ℂ) * ∑ᶠ z', chamberDirac (AddMonoidHom.id _) γ w ρ
      (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z' * u z' - interiorComm γ w ρ c₀ r u y with hTdef
  have hrx := eq_sum_freeKernelBlock_interior γ w ρ hγ hγγ hw hρ hw0 hm0 hm1 c₀ (r := r)
    (by omega) u (x, σ) (by simp only; linarith)
  have hrx' := eq_sum_freeKernelBlock_interior γ w ρ hγ hγγ hw hρ hw0 hm0 hm1 c₀ (r := r)
    (by omega) u (x', σ) (by simp only; linarith)
  set d := max ‖x.1 - x'.1‖ 1 with hddef
  have hd0 : 0 ≤ d := le_trans zero_le_one (le_max_right _ _)
  have hdα : 0 ≤ d ^ α := by positivity
  set K : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℝ := fun y ↦
    3120 * CH * (d ^ α * ((1 + ‖x.1 - y.1.1‖) ^ (-(2 + α)) + (1 + ‖x'.1 - y.1.1‖) ^ (-(2 + α))))
    with hKdef
  have hK0 : ∀ y, 0 ≤ K y := fun y ↦ by positivity
  have hK : ∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s,
      ‖freeKernelBlock γ w ρ m x y.1 σ y.2 - freeKernelBlock γ w ρ m x' y.1 σ y.2‖ ≤ K y :=
    fun y ↦ by
      refine le_trans ?_ ((hCH m hm0 hm1 α hα0 hα1.le x x' y.1).trans (le_of_eq (by ring)))
      rw [← Matrix.sub_apply]
      exact norm_apply_le_l2_opNorm _ _ _
  have hb1 : ∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s,
      ‖(interiorCutoff c₀ r y.1.1 : ℂ) * ∑ᶠ z', chamberDirac (AddMonoidHom.id _) γ w ρ
        (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z' * u z'‖ ≤ H := fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interiorCutoff_nonneg _ _ _)]
    by_cases hy : ‖y.1.1 - c₀‖ < r
    · exact (mul_le_of_le_one_left (norm_nonneg _) (interiorCutoff_le_one _ _ _)).trans (hH y hy)
    · rw [interiorCutoff_eq_zero hr0 (not_lt.1 hy), zero_mul]
      exact hH0
  set Kfar := 3120 * CH * (d ^ α * (2 * (8 ^ (2 + α) * (r : ℝ) ^ (-(2 + α))))) with hKfardef
  have hKfar : ∀ y : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s,
      interiorComm γ w ρ c₀ r u y ≠ 0 → K y ≤ Kfar := by
    intro y hy
    have hfar := lt_norm_sub_of_interiorComm_ne_zero γ w ρ hr0 hy
    have hdist : ∀ z : Fin 3 → ℤ, ‖z - c₀‖ ≤ r / 4 → (1 + ‖z - y.1.1‖) ^ (-(2 + α)) ≤
        8 ^ (2 + α) * (r : ℝ) ^ (-(2 + α)) := fun z hz ↦ by
      have h1 : (r : ℝ) / 8 ≤ 1 + ‖z - y.1.1‖ := by
        have := norm_sub_norm_le (y.1.1 - c₀) (z - c₀)
        rw [show y.1.1 - c₀ - (z - c₀) = -(z - y.1.1) by abel, norm_neg] at this
        linarith
      calc (1 + ‖z - y.1.1‖) ^ (-(2 + α)) ≤ ((r : ℝ) / 8) ^ (-(2 + α)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        _ = 8 ^ (2 + α) * (r : ℝ) ^ (-(2 + α)) := by
            rw [Real.div_rpow hr0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
              div_eq_mul_inv, inv_inv, mul_comm]
    have h2 := add_le_add (hdist x.1 hx) (hdist x'.1 hx')
    simp only [hKdef, hKfardef]
    gcongr
    linarith
  -- the two sums
  have hT1 : ∑ y ∈ chamberBox s c₀ (r + 1), K y ≤ A₁ * ((d / r) ^ α * r) := by
    have h := sum_mul_add_rpow_neg_le (s := s) hα0 hα1 c₀ (by omega : 2 ≤ r) hx hx' hd0
    calc ∑ y ∈ chamberBox s c₀ (r + 1), K y = 3120 * CH * ∑ y ∈ chamberBox s c₀ (r + 1),
          d ^ α * ((1 + ‖x.1 - y.1.1‖) ^ (-(2 + α)) + (1 + ‖x'.1 - y.1.1‖) ^ (-(2 + α))) := by
          rw [mul_sum]
      _ ≤ 3120 * CH * ((O * S) * 2 * (3 * 2 ^ 3 / (1 - α)) * (3 * r * (d / r) ^ α)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = A₁ * ((d / r) ^ α * r) := by rw [hA₁def]; ring
  set L := √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2)
  have hT2 : ∑ y ∈ chamberBox s c₀ (r + 1), K y * ‖interiorComm γ w ρ c₀ r u y‖ ≤
      A₂ * ((d / r) ^ α * (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) := by
    have hKc : ∀ y ∈ chamberBox s c₀ (r + 1), K y * ‖interiorComm γ w ρ c₀ r u y‖ ≤
        Kfar * ‖interiorComm γ w ρ c₀ r u y‖ := fun y _ ↦ by
      by_cases hy : interiorComm γ w ρ c₀ r u y = 0
      · rw [hy, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hKfar y hy) (norm_nonneg _)
    have hsum := sum_norm_interiorComm_le γ w ρ hγ hγγ c₀ hr u
    calc ∑ y ∈ chamberBox s c₀ (r + 1), K y * ‖interiorComm γ w ρ c₀ r u y‖
        ≤ Kfar * ∑ y ∈ chamberBox s c₀ (r + 1), ‖interiorComm γ w ρ c₀ r u y‖ := by
          rw [mul_sum]
          exact sum_le_sum hKc
      _ ≤ Kfar * (cw * (2 / r) * (S * (√(3 ^ 3 * O * S) * √((r : ℝ) ^ 3) * L))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = A₂ * ((d ^ α * (r : ℝ) ^ (-(2 + α)) * (r : ℝ)⁻¹ * √((r : ℝ) ^ 3)) * L) := by
          rw [hKfardef, hA₂def]
          ring
      _ = A₂ * ((d / r) ^ α * (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) := by
          rw [rpow_mul_rpow_mul_inv_mul_sqrt_eq hd0 hr0]
  -- assemble
  have hmain : ‖u (x, σ) - u (x', σ)‖ ≤ A₁ * ((d / r) ^ α * r) * H +
      A₂ * ((d / r) ^ α * (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) := by
    rw [hrx, hrx', ← sum_sub_distrib]
    calc ‖∑ y ∈ chamberBox s c₀ (r + 1), (freeKernelBlock γ w ρ m (x, σ).1 y.1 (x, σ).2 y.2 *
          T y - freeKernelBlock γ w ρ m (x', σ).1 y.1 (x', σ).2 y.2 * T y)‖
        ≤ ∑ y ∈ chamberBox s c₀ (r + 1), (K y * H + K y * ‖interiorComm γ w ρ c₀ r u y‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
          rw [← sub_mul, norm_mul]
          refine (mul_le_mul (hK y) (norm_sub_le _ _) (norm_nonneg _) (hK0 y)).trans ?_
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb1 y) (hK0 y)) le_rfl
      _ = (∑ y ∈ chamberBox s c₀ (r + 1), K y) * H +
            ∑ y ∈ chamberBox s c₀ (r + 1), K y * ‖interiorComm γ w ρ c₀ r u y‖ := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ A₁ * ((d / r) ^ α * r) * H + A₂ * ((d / r) ^ α * (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hT1 hH0) hT2
  have hdr0 : 0 ≤ (d / r) ^ α := by positivity
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hp0 : 0 ≤ (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L := by positivity
  calc ‖u (x, σ) - u (x', σ)‖ ≤ A₁ * ((d / r) ^ α * r) * H +
        A₂ * ((d / r) ^ α * (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) := hmain
    _ ≤ (A₁ + A₂) * (d / r) ^ α * (r * H + (r : ℝ) ^ (-((2 : ℝ) + 1) / 2) * L) := by
        nlinarith [mul_nonneg (mul_nonneg hA₂ hdr0) (mul_nonneg hr0.le hH0),
          mul_nonneg (mul_nonneg hA₁ hdr0) hp0]

omit [DecidableEq s] in
/-- A component sup bound controls the scale-normalized local `L²` term in the interior
estimate. The volume factor cancels the negative power of the radius in every dimension. -/
theorem rpow_mul_sqrt_sum_norm_sq_chamberBox_le {n : ℕ}
    (c₀ : Fin (n + 1) → ℤ) {r : ℕ} (hr : 5 ≤ r)
    (u : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ)
    {S : ℝ} (hS : 0 ≤ S) (hu : ∀ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ≤ S) :
    (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
        √(∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2) ≤
      √(3 ^ (n + 1) * (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) *
        Fintype.card s) * S := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  let C : ℝ := 3 ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s
  have hcard : (#(chamberBox s c₀ (r + 2)) : ℝ) ≤ (r : ℝ) ^ (n + 1) * C := by
    rw [card_chamberBox]
    push_cast
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (r + 2) + 1)
      (by linarith : 2 * ((r : ℝ) + 2) + 1 ≤ 3 * r) (n + 1)
    dsimp [C]
    rw [mul_pow] at hp
    nlinarith [mul_le_mul_of_nonneg_right hp (show
      0 ≤ (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) * Fintype.card s by positivity)]
  have hsum : ∑ z ∈ chamberBox s c₀ (r + 2), ‖u z‖ ^ 2 ≤
      (r : ℝ) ^ (n + 1) * C * S ^ 2 := by
    calc _ ≤ ∑ _z ∈ chamberBox s c₀ (r + 2), S ^ 2 :=
          sum_le_sum fun z hz ↦ pow_le_pow_left₀ (norm_nonneg _) (hu z hz) 2
      _ = #(chamberBox s c₀ (r + 2)) * S ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsqrt : √((r : ℝ) ^ (n + 1)) = (r : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  calc _ ≤ (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
        √((r : ℝ) ^ (n + 1) * C * S ^ 2) := by gcongr
    _ = (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
        ((r : ℝ) ^ (((n : ℝ) + 1) / 2) * √C * S) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hS, hsqrt]
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hr0]
      simp only [neg_div, neg_add_cancel, Real.rpow_zero, one_mul, C]

/-- Bounded fields with bounded Dirac source have a global covariant Hölder bound at any
integer scale. The gauge is arbitrary, and pairs in one photon cluster are included. -/
theorem exists_norm_sub_le_holder_gauge_of_bounded
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C ≥ 0, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (ℓ : ℕ), 0 < ℓ →
      ∀ (g : (Fin 3 → ℤ) → Circle)
      (u : ((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s → ℂ) (H S : ℝ), 0 ≤ H → 0 ≤ S →
      (∀ z, ‖u z‖ ≤ S) →
      (∀ y, ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ
        (m + ρ / 2 * ∑ i, w i) (gaugeLinkField (AddMonoidHom.id _) g) y z * u z‖ ≤ H) →
      ∀ (x x' : (Fin 3 → ℤ) × SignedPerm (Fin 3)) (σ : s),
        ‖(g x'.1 : ℂ) * u (x', σ) - (g x.1 : ℂ) * u (x, σ)‖ ≤
          C * (max ‖x.1 - x'.1‖ 1 / ℓ) ^ α * (ℓ * H + S) := by
  obtain ⟨C₀, hC₀, hint⟩ := exists_norm_sub_le_interior_holder γ w ρ
    hγ hγγ hw hρ hw0 hα0 hα1
  let B : ℝ := √(3 ^ 3 * (Fintype.card (SignedPerm (Fin 3)) : ℝ) * Fintype.card s)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨2 * (8 : ℝ) ^ α + C₀ * (1 + B), by positivity, ?_⟩
  intro m hm hm1 ℓ hℓ g u H S hH0 hS0 hu hH x x' σ
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  let d : ℝ := max ‖x.1 - x'.1‖ 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsup : ∀ z, ‖(g z.1.1 : ℂ) * u z‖ ≤ S := fun z ↦ by
    simpa only [norm_mul, Circle.norm_coe, one_mul] using hu z
  by_cases hnear : 8 ≤ ℓ ∧ ‖x.1 - x'.1‖ ≤ (ℓ : ℝ) / 4
  · have hsource : ∀ y, ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ
        (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z * ((g z.1.1 : ℂ) * u z)‖ ≤ H := by
      intro y
      rw [finsum_chamberDirac_mul_gauge]
      simpa only [show (fun _ ↦ (1 : Circle)) = 1 from rfl, one_mul, norm_mul,
        Circle.norm_coe] using hH y
    have hi := hint m hm hm1 x.1 ℓ hnear.1 (fun z ↦ (g z.1.1 : ℂ) * u z) H
      (fun y _ ↦ hsource y) x x' σ (by simp only [sub_self, norm_zero]; positivity)
      (by simpa only [norm_sub_rev] using hnear.2)
    rw [norm_sub_rev] at hi
    have hlocal := rpow_mul_sqrt_sum_norm_sq_chamberBox_le x.1 (by omega : 5 ≤ ℓ)
      (fun z ↦ (g z.1.1 : ℂ) * u z) hS0 (fun z _ ↦ hsup z)
    have htotal : (ℓ : ℝ) * H + B * S ≤ (1 + B) * (ℓ * H + S) := by
      nlinarith [mul_nonneg hB (mul_nonneg hℓ0.le hH0)]
    calc _ ≤ C₀ * (d / ℓ) ^ α * ((ℓ : ℝ) * H + B * S) := by
          exact hi.trans (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl hlocal) (by positivity))
      _ ≤ C₀ * (d / ℓ) ^ α * ((1 + B) * (ℓ * H + S)) := by gcongr
      _ ≤ _ := by
        have hnonneg : 0 ≤ 2 * (8 : ℝ) ^ α * (d / ℓ) ^ α * (ℓ * H + S) := by positivity
        nlinarith only [hnonneg]
  · have hℓd : (ℓ : ℝ) ≤ 8 * d := by
      by_cases h8 : 8 ≤ ℓ
      · have hfar : (ℓ : ℝ) / 4 < ‖x.1 - x'.1‖ := lt_of_not_ge (fun h ↦ hnear ⟨h8, h⟩)
        have := le_max_left ‖x.1 - x'.1‖ (1 : ℝ)
        dsimp [d]
        linarith
      · have hsmall : (ℓ : ℝ) ≤ 8 := by exact_mod_cast (by omega : ℓ ≤ 8)
        have := le_max_right ‖x.1 - x'.1‖ (1 : ℝ)
        dsimp [d]
        linarith
    have hpow : 1 ≤ (8 : ℝ) ^ α * (d / ℓ) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (div_nonneg hd.le hℓ0.le)]
      apply Real.one_le_rpow (by rw [← mul_div_assoc, le_div_iff₀ hℓ0]; linarith) hα0
    have hdiff := (norm_sub_le ((g x'.1 : ℂ) * u (x', σ))
      ((g x.1 : ℂ) * u (x, σ))).trans (add_le_add (hsup (x', σ)) (hsup (x, σ)))
    have hSH : S ≤ (ℓ : ℝ) * H + S := le_add_of_nonneg_left (by positivity)
    calc _ ≤ 2 * S := by linarith only [hdiff]
      _ ≤ (2 * ((8 : ℝ) ^ α * (d / ℓ) ^ α)) * (ℓ * H + S) := by
        gcongr
        linarith only [hpow]
      _ ≤ _ := by
        have hnonneg : 0 ≤ C₀ * (1 + B) * (d / ℓ) ^ α * (ℓ * H + S) := by positivity
        nlinarith only [hnonneg]

/-- The global covariant Hölder estimate descends to every finite quotient. Integer lifts
retain winding, so its constant is independent of the real connection and its holonomy. -/
theorem exists_norm_sub_le_holder_constant_mul_comp_of_bounded
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C ≥ 0, ∀ {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
      (p : (Fin 3 → ℤ) →+ X) (φ : Fin 3 → ℝ) (m : ℝ), 0 ≤ m → m ≤ 1 →
      ∀ (ℓ : ℕ), 0 < ℓ → ∀ (v : (X × SignedPerm (Fin 3)) × s → ℂ)
      (H S : ℝ), 0 ≤ H → 0 ≤ S → (∀ z, ‖v z‖ ≤ S) →
      (∀ z, ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i)
        (constantLink φ) *ᵥ v) z‖ ≤ H) →
      ∀ (x x' : (Fin 3 → ℤ) × SignedPerm (Fin 3)) (σ : s),
        ‖(Circle.exp (∑ ν, φ ν * (x'.1 ν - x.1 ν)) : ℂ) *
          v ((p x'.1, x'.2), σ) - v ((p x.1, x.2), σ)‖ ≤
            C * (max ‖x.1 - x'.1‖ 1 / ℓ) ^ α * (ℓ * H + S) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_sub_le_holder_gauge_of_bounded γ w ρ
    hγ hγγ hw hρ hw0 hα0 hα1
  refine ⟨C, hC, fun {X} _ _ _ p φ m hm hm1 ℓ hℓ v H S hH hS hv hD x x' σ ↦ ?_⟩
  have h := hbound m hm hm1 ℓ hℓ (fun z ↦ Circle.exp (∑ ν, φ ν * z ν))
    (fun z ↦ v ((p z.1.1, z.1.2), z.2)) H S hH hS (fun z ↦ hv _)
    (fun y ↦ by rw [gaugeLinkField_exp_sum, finsum_chamberDirac_constant_mul_comp]; exact hD _)
    x x' σ
  have hphase : Circle.exp (∑ ν, φ ν * (x'.1 ν - x.1 ν)) =
      (Circle.exp (∑ ν, φ ν * x.1 ν))⁻¹ * Circle.exp (∑ ν, φ ν * x'.1 ν) := by
    simp only [mul_sub, sum_sub_distrib, Circle.exp_sub, div_eq_mul_inv, mul_comm]
  rw [hphase, Circle.coe_mul]
  have hc := congrArg (fun a : Circle ↦ (a : ℂ))
    (inv_mul_cancel (Circle.exp (∑ ν, φ ν * x.1 ν)))
  simp only [Circle.coe_mul, Circle.coe_one] at hc
  have heq : (↑((Circle.exp (∑ ν, φ ν * x.1 ν))⁻¹) : ℂ) *
      ((Circle.exp (∑ ν, φ ν * x'.1 ν) : ℂ) * v ((p x'.1, x'.2), σ) -
        (Circle.exp (∑ ν, φ ν * x.1 ν) : ℂ) * v ((p x.1, x.2), σ)) =
      ↑((Circle.exp (∑ ν, φ ν * x.1 ν))⁻¹) * ↑(Circle.exp (∑ ν, φ ν * x'.1 ν)) *
        v ((p x'.1, x'.2), σ) - v ((p x.1, x.2), σ) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hc, one_mul]
  rw [← heq, norm_mul, Circle.norm_coe, one_mul]
  exact h

end AffineSignedPerm
