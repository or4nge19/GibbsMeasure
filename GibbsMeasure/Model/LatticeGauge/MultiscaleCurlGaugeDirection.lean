/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchSlice

/-!
# The curvature of a gauge direction on the squares of a domain, the background asked there only

NO PRINTED COUNTERPART: an internal step toward the lower bound of the operator of T. Bałaban,
CMP 99 (1985), 389, (3.26), p. 395, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), whose
regularity conditions (3.35)–(3.36) "do not impose any constraints on `U` outside the domain
`Ω₀`" (p. 396). The torus bound of the curl of a gauge direction
(`sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`, the input `hCX` of the
gauge-fixed coercivity `sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum`) asks the plaquette
bound on every plaquette of the torus; its rows read one square each. Here the rows of the squares
with all four corners in a set `S` of sites, with the plaquette bound asked on those squares only.

* `norm_coe_mul_sub_coe_mul_le_of_square`: the commutator of the transports around the square at
  `x` spanned by `μ` and `ν` under the bound of the plaquette of that square only;
* `norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_square`: the
  row `(x, μ, ν)` of `C(U) D_U w` under the bound of that plaquette only;
* `sum_filter_norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`: the
  sum over the squares of `S` of the squared rows is at most `d² L⁸ κ₀² ∑_x ℓ(x)⁻⁴ ‖w(x)‖²`,
  the background asked on the plaquettes of `S` only.

AGAINST THE PRINT'S SETTING, FIRST: the background hypothesis is the plaquettes only, weaker than
(3.35); the colour field is any unitary field on `𝔼` (the adjoint action is one).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- **The commutator of the transports around a square, under the bound of its own plaquette**:
if the plaquette of the square at `x` spanned by `μ` and `ν` (in the order of the directions) has
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(x)⁻²` (`0 ≤ κ₀`), then
`‖U(x, μ) U(x + e_μ, ν) - U(x, ν) U(x + e_ν, μ)‖ ≤ κ₀ ℓ(x)⁻²`; no other plaquette is asked
(`norm_coe_mul_sub_coe_mul_le_of_plaquette` asks every plaquette). -/
theorem norm_coe_mul_sub_coe_mul_le_of_square {A : Type*} [CStarAlgebra A]
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (x : ι → ZMod n)
    (μ ν : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = x →
      (p.dir1 = μ ∧ p.dir2 = ν ∨ p.dir1 = ν ∧ p.dir2 = μ) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ‖((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary A) : A) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A)‖ ≤
      κ₀ / layerScale L k Ω x ^ 2 := by
  rcases lt_trichotomy μ ν with h | h | h
  · rw [norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one]
    exact hU ⟨x, μ, ν, h⟩ rfl (Or.inl ⟨rfl, rfl⟩)
  · subst h
    rw [sub_self, norm_zero]
    exact div_nonneg hκ₀ (sq_nonneg _)
  · rw [norm_sub_rev, norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one]
    exact hU ⟨x, ν, μ, h⟩ rfl (Or.inr ⟨rfl, rfl⟩)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The squared covariant curl of a gauge direction at a site, under the bound of the plaquette
of that square only**: if the plaquette of the square at `x` spanned by `μ` and `ν` has
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(x)⁻²` and the layers jump by at most one along a bond, then
`‖C(U) D_U w (x, μ, ν)‖² ≤ L⁸ κ₀² ℓ(x + e_μ + e_ν)⁻⁴ ‖w(x + e_μ + e_ν)‖²`
(`norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le` asks every
plaquette). -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_square
    (hL : 1 ≤ L) (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) (μ ν : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = x →
      (p.dir1 = μ ∧ p.dir2 = ν ∨ p.dir1 = ν ∧ p.dir2 = μ) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ^ 2 ≤
      (L : ℝ) ^ 8 * κ₀ ^ 2 * ((layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4)⁻¹ *
        ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ ^ 2) := by
  have hfac : (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single μ 1, ν⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) -
      (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single ν 1, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) =
      (((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼))
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)) := rfl
  have hD := norm_coe_mul_sub_coe_mul_le_of_square hκ₀ x μ ν hU
  have hle : ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
      (x, (μ, ν))‖ ≤
        κ₀ / layerScale L k Ω x ^ 2 *
          ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ := by
    rw [euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec, hfac]
    exact ((((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
      ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)).le_opNorm
        _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hs := inv_layerScale_pow_four_le hL hadj x μ ν
  have e : (κ₀ / layerScale L k Ω x ^ 2 *
      ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖) ^ 2 =
      κ₀ ^ 2 * ((layerScale L k Ω x ^ 4)⁻¹ *
        ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ ^ 2) := by ring
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
    (sq_nonneg ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖)) (sq_nonneg κ₀)
  rw [e] at hsq
  refine hsq.trans (h2.trans (le_of_eq ?_))
  ring

/-- **The curvature of a gauge direction on the squares of a set of sites, the background asked
on those squares only** (NO PRINTED COUNTERPART: the input `hCX` of the gauge-fixed coercivity,
here toward the print's operator on `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985),
389, p. 417, whose conditions (3.35)–(3.36) constrain `U` on `Ω₀` only, p. 396): if every
plaquette with its four corners in `S` has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and the layers jump by at
most one along a bond, then for every gauge function `w` the sum over the orientations `(μ, ν)`
and the sites `x` whose square has its four corners in `S` of `‖C(U) D_U w (x, μ, ν)‖²` is at most
`d² L⁸ κ₀² ∑_x ℓ(x)⁻⁴ ‖w(x)‖²`. No plaquette with a corner off `S` is asked. -/
theorem sum_filter_norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le
    (hL : 1 ≤ L) (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (S : Finset (ι → ZMod n))
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site ∈ S → p.site + Pi.single p.dir1 1 ∈ S →
      p.site + Pi.single p.dir2 1 ∈ S → p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ S →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (w : (ι → ZMod n) × κ → ℂ) :
    ∑ μ, ∑ ν, ∑ x ∈ univ.filter (fun x ↦ x ∈ S ∧ x + Pi.single μ 1 ∈ S ∧
        x + Pi.single ν 1 ∈ S ∧ x + Pi.single μ 1 + Pi.single ν 1 ∈ S),
        ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
          (x, (μ, ν))‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ‖euclideanField w y‖ ^ 2 := by
  have hpt : ∀ μ ν : ι, ∑ x ∈ univ.filter (fun x ↦ x ∈ S ∧ x + Pi.single μ 1 ∈ S ∧
      x + Pi.single ν 1 ∈ S ∧ x + Pi.single μ 1 + Pi.single ν 1 ∈ S),
      ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ^ 2 ≤ (L : ℝ) ^ 8 * κ₀ ^ 2 *
          ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ‖euclideanField w y‖ ^ 2 := fun μ ν ↦ by
    rw [← sum_inv_layerScale_pow_four_mul_norm_sq_add_add (euclideanField w) (Pi.single μ 1)
      (Pi.single ν 1), mul_sum]
    refine (sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x ↦ by positivity)
    rw [Finset.mem_filter] at hx
    obtain ⟨-, h1, h2, h3, h4⟩ := hx
    refine norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_square
      hL hadj hκ₀ w x μ ν fun p hp hd ↦ ?_
    rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · refine hU p ?_ ?_ ?_ ?_
      · rw [hp]
        exact h1
      · rw [hp, hd1]
        exact h2
      · rw [hp, hd2]
        exact h3
      · rw [hp, hd1, hd2]
        exact h4
    · refine hU p ?_ ?_ ?_ ?_
      · rw [hp]
        exact h1
      · rw [hp, hd1]
        exact h3
      · rw [hp, hd2]
        exact h2
      · rw [hp, hd1, hd2, add_right_comm]
        exact h4
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt μ ν).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

end LatticeGauge.Multiscale
