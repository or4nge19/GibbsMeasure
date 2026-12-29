/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorDecay

/-!
# Hilbert endpoints of the `1`-form Green operator at a background

AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states
(3.42)–(3.47) for `G = Δ_a⁻¹` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the domain
is the torus, the background enters through its plaquettes only
(`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, in the place of (3.35)), and the operator is `T = Δ₁(U) + M` on the
bonds of the torus with `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ` and ANY matrix `M` (the operator of
record `multiscaleOneFormOperator univ L k Ω U Q' Q a + E` is the instance
`M = Qᴴ W Q - X (1 - R) Xᴴ + E`, `submatrix_oneFormLaplacian_add_oneFormMass_eq`, for every
averaging `Q'` and EVERY matrix `Q` of `1`-form averages). The flat counterparts are in
`MultiscaleOneFormEndpoint` (rs17 (25.15)–(25.17), at `U = 1`).

* `abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale`: the form of a matrix on the bonds of
  the torus is at most `𝒩_ν(S M S) ∑ ℓ⁻² ‖w‖²` (all bonds; the `BondOn univ` form is
  `abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm`).
* `abs_re_star_dotProduct_curvature_mulVec_le`: the curvature term `𝒦(U) = Δ₁(U) - Δ_c(U)` of the
  Weitzenböck formula has form at most `d L² κ₀ ∑ ℓ⁻² ‖u‖²` (its conjugated cost is
  `abs_re_dotProduct_exp_conj_curvature_sub_le`).
* `sum_norm_componentwise_torusDiff_sq_le_of_plaquette`: the background form of rs17 (25.15),
  `∑_μ ‖D(U) w_μ‖² ≤ (1 + (m₀ + d L² κ₀)/γ) Re ⟨w, T w⟩` from the lower bound `γ` of `T` and the
  lower bound `-m₀ ‖S⁻¹ w‖²` of the form of `M`;
  `sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette` its normalised form.
* `sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le`: the commutator of the
  normalised componentwise covariant difference `∇_U` with the weights, at every field (the error
  term of rs17 (25.16)); `re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le`: the conjugation of `T`
  costs at most a quarter of the lower bound under the budget of the plaquettes and of `M`.
* **The weighted `L²` endpoints of `T⁻¹` at a background** (REDUCTIONS on the lower bound
  `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩`, `T` read on `BondOn univ κ`; reductions BY SETTING ONLY of entries
  2, 3, 5 of CMP 99b (3.46), printed in `L²` norms (p. 398; Theorem 3.3, p. 399), weight
  `e^{-t D}`):
  `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le` (`∇_U T⁻¹`),
  `norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le` (`T⁻¹ ∇_U*`, `T` Hermitian),
  `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le` (`∇_U T⁻¹ ∇_U*`), with
  `b_t = √(1 + (m₀ + d L² κ₀)/γ) + √d e t/√γ`. The first estimate (`T⁻¹` itself) is
  `norm_star_dotProduct_inv_oneFormLaplacian_add_le`.

The flat commutator `sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le`
(`MultiscaleOneFormEndpoint`) is the instance at `U = 1` of the commutator here; it keeps its own
proof there (that file has 261 reverse dependents).
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The form of a matrix on the bonds of the torus is bounded by its block Schur norm**:
`|Re ⟨w, M w⟩| ≤ 𝒩_ν(S M S) ∑_b ‖w b‖² / ℓ(b)²`, `S` the scale of the base site
(`abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm` read on all bonds, which are the
`1`-form coordinates of `univ`). -/
theorem abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale (hgeom : IsMultiscaleGeometry L k Ω)
    {ν : ℝ} (hν : 0 ≤ ν) (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star w ⬝ᵥ (M *ᵥ w))| ≤
      (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) *
        ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have h := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν M
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ w i.1)
  rw [star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ] at h
  refine h.trans_eq (congrArg _ ?_)
  exact Fintype.sum_bijective Subtype.val
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩ _ _
    fun i ↦ by rw [div_eq_inv_mul]

/-- **The form of the curvature term of the Weitzenböck formula is of order zero** in the bond
index, `𝒦(U) = Δ₁(U) - Δ_c(U)`, `(𝒦(U) A)_ν = ∑_μ [S_ν, S_μᴴ] A_μ`
(`half_curl_add_diff_mulVec_apply`): if every plaquette has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at its base
site, `κ₀ ≥ 0`, and the layers jump by at most one along a bond, then `|Re ⟨u, 𝒦(U) u⟩| ≤ d L² κ₀
∑_b ‖u b‖² / ℓ(b)²`. The term of `𝒦(U)` from the component `μ` at `y = x + e_ν - e_μ` to the
component `ν` at `x` is the plaquette defect at `x - e_μ` (`norm_euclideanField_curvatureTerm_le`;
for `μ = ν` the square holonomy is `1`), and `ℓ(x), ℓ(y) ≤ L ℓ(x - e_μ)`. The conjugated form of
this bound is `abs_re_dotProduct_exp_conj_curvature_sub_le`. -/
theorem abs_re_star_dotProduct_curvature_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u))| ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hc0 : 0 ≤ (L : ℝ) ^ 2 * κ₀ / 2 := by positivity
  -- the scales of neighbouring sites
  have hscale (z : ι → ZMod n) (μ : ι) :
      layerScale L k Ω (z + Pi.single μ 1) ≤ L * layerScale L k Ω z := by
    rw [layerScale, layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (hadj z μ)
  -- the norm of a field at a site, and Cauchy–Schwarz on the colours
  have hnorm (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
      ‖euclideanField v x‖ = √(∑ i, ‖v (x, i)‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    rfl
  have hcs (v w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
      ‖∑ i, star (v (x, i)) * w (x, i)‖ ≤ ‖euclideanField v x‖ * ‖euclideanField w x‖ := by
    rw [hnorm, hnorm]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  -- one term of the curvature form
  have key {a b h lx ly ls : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : h ≤ κ₀ / ls ^ 2)
      (hls : 0 < ls) (hlx : 0 < lx) (hly : 0 < ly) (hx : lx ≤ L * ls) (hy : ly ≤ L * ls) :
      a * (h * b) ≤ (L : ℝ) ^ 2 * κ₀ / 2 * (a ^ 2 / lx ^ 2 + b ^ 2 / ly ^ 2) := by
    have hxy : lx * ly ≤ (L : ℝ) ^ 2 * ls ^ 2 :=
      (mul_le_mul hx hy hly.le (mul_nonneg (by positivity) hls.le)).trans_eq (by ring)
    have hdiv : κ₀ / ls ^ 2 ≤ κ₀ * L ^ 2 / (lx * ly) := by
      rw [div_le_div_iff₀ (pow_pos hls 2) (mul_pos hlx hly)]
      calc κ₀ * (lx * ly) ≤ κ₀ * (L ^ 2 * ls ^ 2) := mul_le_mul_of_nonneg_left hxy hκ₀
        _ = κ₀ * L ^ 2 * ls ^ 2 := by ring
    have h1 : a * (h * b) ≤ a * (κ₀ * L ^ 2 / (lx * ly) * b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh.trans hdiv) hb) ha
    have h2 := two_mul_le_add_sq (a / lx) (b / ly)
    calc a * (h * b) ≤ a * (κ₀ * L ^ 2 / (lx * ly) * b) := h1
      _ = (L : ℝ) ^ 2 * κ₀ / 2 * (2 * (a / lx) * (b / ly)) := by ring
      _ ≤ (L : ℝ) ^ 2 * κ₀ / 2 * ((a / lx) ^ 2 + (b / ly) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hc0
      _ = (L : ℝ) ^ 2 * κ₀ / 2 * (a ^ 2 / lx ^ 2 + b ^ 2 / ly ^ 2) := by
          rw [div_pow, div_pow]
  -- the curvature term as a matrix on the bond index
  have hK (x : ι → ZMod n) (ν : ι) (i : κ) :
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
          u) ((x, ν), i) =
        curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν (x, i) := by
    have hc : ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u)
          ((x, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ u ((r.1, ν), r.2)) (x, i) := by
      rw [← sum_ite_component_mul]
      simp only [mulVec, dotProduct, of_apply]
      refine sum_congr rfl fun b' _ ↦ ?_
      simp only [@eq_comm _ ν]
    rw [sub_mulVec, Pi.sub_apply, half_curl_add_diff_mulVec_apply, hc]
    exact add_sub_cancel_left _ _
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod n) → ι → ℝ, g = fun x μ ↦
      ‖euclideanField (fun r ↦ u ((r.1, μ), r.2)) x‖ ^ 2 / layerScale L k Ω x ^ 2 := ⟨_, rfl⟩
  -- the form as a sum over sites, components and colours
  have hform : star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) =
      ∑ x, ∑ ν, ∑ i, star (u ((x, ν), i)) *
        curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν (x, i) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [hK]
  -- the bound at one site and one component
  have hxν (x : ι → ZMod n) (ν : ι) :
      ‖∑ i, star (u ((x, ν), i)) *
          curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν (x, i)‖ ≤
        ∑ μ, (L : ℝ) ^ 2 * κ₀ / 2 * (g x ν + g (x + Pi.single ν 1 - Pi.single μ 1) μ) := by
    refine (hcs (fun r ↦ u ((r.1, ν), r.2))
      (curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_euclideanField_curvatureTerm_le (Pi.single · 1) U
      (fun μ r ↦ u ((r.1, μ), r.2)) ν x) (norm_nonneg _)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [hg]
    have hh : ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by
      by_cases hμν : μ = ν
      · subst hμν
        have h0 : squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ μ = 1 := by
          simp [squareHolonomy]
        rw [h0]
        simpa using div_nonneg hκ₀ (sq_nonneg (layerScale L k Ω (x - Pi.single μ 1)))
      · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν
    have hs : x - Pi.single μ 1 + Pi.single μ 1 = x := sub_add_cancel x _
    have hy : x - Pi.single μ 1 + Pi.single ν 1 = x + Pi.single ν 1 - Pi.single μ 1 := by abel
    have hx' := hscale (x - Pi.single μ 1) μ
    have hy' := hscale (x - Pi.single μ 1) ν
    rw [hs] at hx'
    rw [hy] at hy'
    exact key (norm_nonneg _) (norm_nonneg _) hh
      (layerScale_pos hL0 _) (layerScale_pos hL0 _) (layerScale_pos hL0 _) hx' hy'
  -- the sums
  have hN : ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 = ∑ x, ∑ ν, g x ν := by
    rw [hg]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ν _ ↦ ?_
    rw [← sum_div, EuclideanSpace.norm_sq_eq]
    rfl
  have h1 : ∑ x, ∑ ν, ∑ _μ : ι, g x ν = Fintype.card ι * ∑ x, ∑ ν, g x ν := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have h2 : ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, g (x + Pi.single ν 1 - Pi.single μ 1) μ =
      Fintype.card ι * ∑ x, ∑ ν, g x ν := by
    have hinner (ν μ : ι) :
        ∑ x : ι → ZMod n, g (x + Pi.single ν 1 - Pi.single μ 1) μ = ∑ x, g x μ := by
      simp only [add_sub_assoc]
      exact Equiv.sum_comp (Equiv.addRight (Pi.single ν 1 - Pi.single μ 1)) (fun x ↦ g x μ)
    calc ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, g (x + Pi.single ν 1 - Pi.single μ 1) μ
        = ∑ ν : ι, ∑ μ : ι, ∑ x : ι → ZMod n, g (x + Pi.single ν 1 - Pi.single μ 1) μ :=
          Finset.sum_comm.trans (sum_congr rfl fun ν _ ↦ Finset.sum_comm)
      _ = ∑ _ν : ι, ∑ μ, ∑ x, g x μ :=
          sum_congr rfl fun ν _ ↦ sum_congr rfl fun μ _ ↦ hinner ν μ
      _ = Fintype.card ι * ∑ x, ∑ ν, g x ν := by
          rw [sum_const, card_univ, nsmul_eq_mul, Finset.sum_comm]
  rw [hform]
  refine (RCLike.abs_re_le_norm _).trans ?_
  calc ‖∑ x, ∑ ν, ∑ i, star (u ((x, ν), i)) *
        curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν (x, i)‖
      ≤ ∑ x, ∑ ν, ‖∑ i, star (u ((x, ν), i)) *
          curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν (x, i)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ norm_sum_le _ _)
    _ ≤ ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, (L : ℝ) ^ 2 * κ₀ / 2 *
          (g x ν + g (x + Pi.single ν 1 - Pi.single μ 1) μ) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun ν _ ↦ hxν x ν
    _ = (L : ℝ) ^ 2 * κ₀ / 2 * (∑ x, ∑ ν, ∑ _μ : ι, g x ν +
          ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, g (x + Pi.single ν 1 - Pi.single μ 1) μ) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
    _ = Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
        rw [h1, h2, hN]
        ring

/-- **The componentwise covariant gradient of a `1`-form is bounded by the energy at a background**
(the background form of rs17 (25.15); an internal step toward the `L²` inequalities (3.46),
p. 398, of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399): for
`T = Δ₁(U) + M` on the bonds of the torus with the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩`, the
form of `M` at least `-m₀ ‖S⁻¹ w‖²`, `m₀ ≥ 0`, and the plaquette bound `κ₀`,
`∑_μ ‖D(U) w_μ‖² ≤ (1 + (m₀ + d L² κ₀)/γ) Re ⟨w, T w⟩`, `w_μ` the component `μ`: by the Weitzenböck
formula `Δ₁(U) = Δ_c(U) + 𝒦(U)` (`half_curl_add_diff_mulVec_apply`), `∑_μ ‖D(U) w_μ‖² =
Re ⟨w, Δ_c(U) w⟩` (`star_dotProduct_componentwise_mulVec`), and the curvature form is at most
`d L² κ₀ ‖S⁻¹ w‖²` (`abs_re_star_dotProduct_curvature_mulVec_le`). At `U = 1` and `M` the flat mass
part this is `sum_norm_torusDiff_component_sq_le` with another constant. -/
theorem sum_norm_componentwise_torusDiff_sq_le_of_plaquette (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hM : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ μ, ∑ r, ‖(torusDiffMatrix U *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2 ≤
      (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := by
  set A := ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
    covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ with hA
  set C := (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
    ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 :
      Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) with hC
  set N := ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 with hNdef
  have hN : 0 ≤ N := sum_nonneg fun b _ ↦ by positivity
  -- the gradient is the componentwise covariant Laplacian
  have hgrad : ∑ μ, ∑ r,
      ‖(torusDiffMatrix U *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2 =
        RCLike.re (star w ⬝ᵥ (C *ᵥ w)) := by
    rw [hC, star_dotProduct_componentwise_mulVec, map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
      re_star_dotProduct_self]
  -- the three parts of the form
  have hsplit : RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) = RCLike.re (star w ⬝ᵥ ((A - C) *ᵥ w)) +
      RCLike.re (star w ⬝ᵥ (C *ᵥ w)) + RCLike.re (star w ⬝ᵥ (M *ᵥ w)) := by
    rw [show A + M = (A - C) + C + M by abel, add_mulVec, add_mulVec, dotProduct_add,
      dotProduct_add, map_add, map_add]
  have hcurv : |RCLike.re (star w ⬝ᵥ ((A - C) *ᵥ w))| ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * N :=
    abs_re_star_dotProduct_curvature_mulVec_le hgeom hadj hκ₀ hU w
  have hc1 := (abs_le.1 hcurv).1
  have hmw : -(m₀ * N) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) := hM w
  have hlow : γ * N ≤ RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) := hB w
  rw [hgrad]
  have hmc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hγN : (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) * N ≤
      (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ * RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    calc (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) * N * γ =
        (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) * (γ * N) := by ring
      _ ≤ (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) * RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) :=
        mul_le_mul_of_nonneg_left hlow hmc
  have hexp : (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) * N =
      m₀ * N + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * N := by ring
  have e : (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
      RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) = RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) +
        (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ * RCLike.re (star w ⬝ᵥ ((A + M) *ᵥ w)) := by
    ring
  rw [e]
  linarith

/-- **The commutator of the normalised componentwise covariant difference with the weights, at
every gauge field** (the background form of the error term of rs17 (25.16)): for a weight `φ`
that is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1`, read at the base sites, and `b > 0`,
`‖(e^φ b⁻¹ ∇_U e^{-φ} - b⁻¹ ∇_U) w‖² ≤ η² ∑ γ ℓ⁻² ‖w‖²`, `η = 2 √d t / (b √γ)`, `∇_U` the
componentwise covariant difference (rows `(ν, (x, μ), i)` read the component `ν`): the scalar
commutator `sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_four` on each component, at the field
`U`. At `U = 1` this is `sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le`. -/
theorem sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖((diagonal (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ (Real.exp (φ r.2.1.1) : ℂ)) *
        (b⁻¹ • (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ x.1.1) : ℂ)) -
        b⁻¹ • (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *ᵥ
        w) r‖ ^ 2 ≤
      (2 * √(Fintype.card ι) * t / (b * √γ)) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  -- the commutator of the componentwise difference itself
  have h : ∑ r, ‖((diagonal (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ (Real.exp (φ r.2.1.1) : ℂ)) *
        (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ)) -
        of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0) *ᵥ w) r‖ ^ 2 ≤
      4 * Fintype.card ι * t ^ 2 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
    obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht hφ
    rw [diagonal_mul_componentwise_mul_diagonal' (torusDiffMatrix U)
        (fun ρ : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ ρ.1.1) : ℂ))
        (fun x ↦ (Real.exp (-φ x) : ℂ)), componentwise_sub,
      componentwise_mulVec, Fintype.sum_prod_type]
    refine (sum_le_sum fun ν _ ↦ sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_four hgeom.one_le U
      ht1 (fun z μ ↦ (hbond z μ).2) (fun y ↦ w ((y.1, ν), y.2))).trans (le_of_eq ?_)
    rw [← mul_sum, ← Fintype.sum_prod_type']
    congr 1
    exact Fintype.sum_equiv ⟨fun p ↦ ((p.2.1, p.1), p.2.2), fun b ↦ (b.1.2, (b.1.1, b.2)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_mulVec]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), mul_pow,
    ← mul_sum]
  have e : (2 * √(Fintype.card ι) * t / (b * √γ)) ^ 2 *
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 = b⁻¹ ^ 2 *
        (4 * Fintype.card ι * t ^ 2 * ∑ x, ‖w x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hγ.le, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have := layerScale_pos (k := k) (Ω := Ω) hL x.1.1
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The normalised componentwise covariant gradient is bounded by the energy at a background**:
under the hypotheses of `sum_norm_componentwise_torusDiff_sq_le_of_plaquette`,
`‖b⁻¹ ∇_U w‖² ≤ Re ⟨w, T w⟩`, `b = √(1 + (m₀ + d L² κ₀)/γ)`, `T = Δ₁(U) + M`. -/
theorem sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hM : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)))
    {γ : ℝ} (hγ : 0 < γ)
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖(((√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ))⁻¹ •
        (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *ᵥ
        w) r‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)) := by
  have h := sum_norm_componentwise_torusDiff_sq_le_of_plaquette hgeom hadj hκ₀ hU hm₀ hM hγ hB w
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hpγ : 0 < 1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ := by
    have := div_nonneg hc hγ.le
    linarith
  have hb := Real.sqrt_pos.2 hpγ
  have hb2 : √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) ^ 2 =
      1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ := Real.sq_sqrt hpγ.le
  rw [smul_mulVec, componentwise_mulVec]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), mul_pow,
    ← mul_sum]
  rw [Fintype.sum_prod_type]
  calc (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ))⁻¹ ^ 2 *
        ∑ μ, ∑ r, ‖(torusDiffMatrix U *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2
      ≤ (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ))⁻¹ ^ 2 *
          ((1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) *
          RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [inv_pow, hb2, ← mul_assoc, inv_mul_cancel₀ hpγ.ne', one_mul]

/-- **The conjugation of `Δ₁(U) + M` by a slowly varying weight costs at most a quarter of the
lower bound**: under the plaquette bound `κ₀`, layers jumping by at most one, `𝒩_ν(S M S) ≤ m₀`
and the budget `2 d e t² + 4 d L² κ₀ t + t c_ν m₀ ≤ γ/4`, for every weight `φ` that is
`t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1/2`, `t ≤ ν/2`,
`Re ⟨w, T w⟩ - ¼ ∑ γ ℓ⁻² ‖w‖² ≤ Re ⟨w, e^φ T e^{-φ} w⟩` (the hypothesis of the weighted
Combes–Thomas lemmas; from `abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le`). -/
theorem re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2) {γ : ℝ}
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
        M) *ᵥ w)) - 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ ((diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ x.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ x.1.1) : ℂ))) *ᵥ w)) := by
  have h := abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le hgeom hadj hκ₀ hU M hν hM
    ht ht1 htν hφ w
  have hN : 0 ≤ ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
    sum_nonneg fun b _ ↦ by positivity
  have e : 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 =
      γ / 4 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [e]
  linarith [(abs_le.1 h).1, mul_le_mul_of_nonneg_right hbud hN]

/-- **Weighted decay of the covariant gradient of the inverse of the `1`-form operator at a
background** (REDUCTION; the premise named first is the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of
`T = Δ₁(U) + M` on the bonds of the torus; a reduction BY SETTING ONLY of entry 2 of (3.46), printed
in `L²` norms, p. 398, of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399: the torus, the
plaquettes, `M` a binder; the weight `e^{-t D}`, the scale read at the source as p. 398's remark
allows): under the hypotheses of
`norm_star_dotProduct_inv_oneFormLaplacian_add_le`, for `f` supported (at the base sites) in `F`
and `t · dist(·, F) ≥ D₀` on the support (at the base sites) of `J`,
`|⟨J, ∇_U T⁻¹ f⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖J‖ ‖S f‖`, `∇_U` the componentwise covariant difference,
`T` read on `BondOn univ κ`, `b_t = √(1 + (m₀ + d L² κ₀)/γ) + √d e t/√γ`
(`Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled` with
`sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette` and
`sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le`). The flat counterpart is
`norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_le`. -/
theorem norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        f))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled Subtype.val_injective hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ)
    (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hJ

/-- **Weighted decay of the inverse of the `1`-form operator applied to the adjoint covariant
gradient at a background** (REDUCTION; the premise named first is the lower bound
`γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M`; a reduction BY SETTING ONLY of entry 3 of (3.46),
printed in `L²` norms, p. 398, of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399):
under the hypotheses of `norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le` and `T`
Hermitian on `BondOn univ κ`, for `J` supported (at the base sites) in `F` and
`t · dist(·, F) ≥ D₀` on the support of `g`, `|⟨g, T⁻¹ ∇_U* J⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖S g‖ ‖J‖`
(the weight centred at the support of `g`;
`Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled`). The flat counterpart is
`norm_star_dotProduct_inv_multiscaleOneFormOperator_componentwise_le`. -/
theorem norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    (hH : (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).IsHermitian)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → r.2.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  by_cases hg0 : g = 0
  · subst hg0
    simp only [star_zero, zero_dotProduct, norm_zero]
    have : 0 ≤ √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
        √(Fintype.card ι) * Real.exp 1 * t / √γ :=
      add_nonneg hb.le (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.exp_pos _).le) ht) (Real.sqrt_nonneg _))
    positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (funext hcon)
  set E := (univ.filter fun i ↦ g i ≠ 0).image
    fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ i.1.1.1 with hEdef
  have hE : E.Nonempty := ⟨i₀.1.1.1, mem_image.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  have hgE : ∀ z, g z ≠ 0 → t * infLayerDist L k Ω E hE z.1.1.1 = 0 := fun z hz ↦ by
    rw [infLayerDist_eq_zero hE (mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩), mul_zero]
  have hJE : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := fun r hr ↦ by
    obtain ⟨z, hz, hzr⟩ := exists_mem_eq_inf' hE fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z r.2.1.1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have hEr : infLayerDist L k Ω E hE r.2.1.1 = layerDist 𝕋 (L : ℝ) k Ω i.1.1.1 r.2.1.1 := hzr
    calc D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1 := hg i (mem_filter.1 hi).2
      _ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        rw [hEr]
        exact (inf'_le (fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z i.1.1.1) (hJ r hr)).trans_eq
          (layerDist_comm (Nat.cast_nonneg L) _ _)
  have hL : 0 < L := hgeom.one_le
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  exact Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled Subtype.val_injective
    hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) hH hgE hJE

/-- **Weighted decay of `∇_U T⁻¹ ∇_U*` at a background** (REDUCTION; the premise named first is
the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, T w⟩` of `T = Δ₁(U) + M`; a reduction BY SETTING ONLY of
entry 5 of (3.46), printed in `L²` norms, p. 398, of T. Bałaban, CMP 99 (1985), 389,
Theorem 3.3, p. 399): under the hypotheses of
`norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le`, for `J₂` supported (at the base
sites) in `F` and `t · dist(·, F) ≥ D₀` on the support of `J₁`,
`|⟨J₁, ∇_U T⁻¹ ∇_U* J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`
(`Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled`). The flat
counterpart is
`norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_componentwise_le`. -/
theorem norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {γ : ℝ}
    (hB : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ w)))
    (hγ : 0 < γ) (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤ γ / 4)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {J₁ J₂ : ι × (((ι → ZMod n) × ι) × κ) → ℂ} (hJ₂ : ∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ F)
    (hJ₁ : ∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J₁ ⬝ᵥ ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ
          J₂)))‖ ≤
      2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) +
          √(Fintype.card ι) * Real.exp 1 * t / √γ) ^ 2 * Real.exp (-D₀) *
        (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hM
  have hc : 0 ≤ m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ := by positivity
  have hb : 0 < √(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) :=
    Real.sqrt_pos.2 (by have := div_nonneg hc hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t /
      (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hM' : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(m₀ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2) ≤ RCLike.re (star w ⬝ᵥ (M *ᵥ w)) :=
    fun w ↦ (neg_le_neg (mul_le_mul_of_nonneg_right hM (sum_nonneg fun b _ ↦ by positivity))).trans
      (abs_le.1 (abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale hgeom hν.le M w)).1
  have hc' := sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le (κ := κ) hgeom
    U ht (ht1.trans (by norm_num)) (φ := fun x ↦ -(t * infLayerDist L k Ω F hF x)) (fun x y ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF x y) hγ hb
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled
    Subtype.val_injective hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hB w))
    (re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette hgeom hadj hκ₀ hU
      hm₀ hM' hγ hB) hη
    (sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le hgeom U ht
      (ht1.trans (by norm_num)) (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) (fun _ ↦ rfl) (fun _ ↦ rfl) hc'
    (fun r hr ↦ by rw [infLayerDist_eq_zero hF (hJ₂ r hr), mul_zero]) hJ₁

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.abs_re_star_dotProduct_mulVec_le_blockSchurNorm_scale

/-- info:
'LatticeGauge.Multiscale.abs_re_star_dotProduct_curvature_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.abs_re_star_dotProduct_curvature_mulVec_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_componentwise_torusDiff_sq_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_componentwise_torusDiff_sq_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_smul_componentwise_torusDiffMatrix_exp_conj_sub_mulVec_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_smul_componentwise_torusDiffMatrix_mulVec_sq_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_sub_le_re_exp_conj_oneFormLaplacian_add_of_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le
