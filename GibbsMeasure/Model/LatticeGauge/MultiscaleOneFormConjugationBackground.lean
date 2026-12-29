/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Model.LatticeGauge.SmallField

/-!
# The exponential conjugation of the `1`-form Laplacian at a background

NO PRINTED COUNTERPART: an internal step toward the bounds of the propagators of the `1`-forms
at an external field (T. Bałaban, CMP 99 (1985), 389, Theorem 3.12, p. 423, and (3.133), p. 422),
which the
print obtains through the random walk expansions of its Sect. C; here the route is the
conjugation of the quadratic form by an exponential weight, as at the trivial field
(`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`, a statement at `U = 1` only). AGAINST THE
PRINT'S SETTING, FIRST: the background enters through its plaquettes only,
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at the base site of `p`, not through the hypotheses (3.35)–(3.36) of
Theorem 3.12, and the layers jump by at most one along a bond (`layer_add_single_le` gives this
at a separation `ϱ ≥ 1`); the cost of the curvature is of FIRST order in the rate `t`.

On the torus `(ℤ/n)^ι` with a multiscale geometry and a unitary field `U`, the Hodge Laplacian of
the `1`-forms in the bond index is `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ`; the Weitzenböck formula
(`half_curl_add_diff_mulVec_apply`) writes it as the componentwise covariant Laplacian
`Δ_c(U)((x, μ), i; (y, ν), j) = [μ = ν] (D(U)ᴴ D(U))((x, i), (y, j))` plus the curvature term
`𝒦(U)`, `(𝒦(U) A)_ν = ∑_μ [S_ν, S_μᴴ] A_μ`, of order zero with the plaquette defects as
coefficients (`norm_euclideanField_curvatureTerm_le`). For a weight `φ` that is `t`-Lipschitz in
the layer distance, read at the base site of a bond:

* `abs_re_dotProduct_exp_conj_componentwiseLaplacian_sub_le`: at every unitary field and
  `0 ≤ t ≤ 1`, `|Re ⟨u, (e^φ Δ_c(U) e^{-φ} - Δ_c(U)) u⟩| ≤ 2 d e t² ∑_b ‖u b‖² / ℓ(b)²`;
* `abs_re_dotProduct_exp_conj_curvature_sub_le`: under the plaquette bound and `0 ≤ t ≤ 1/2`,
  `|Re ⟨u, (e^φ 𝒦(U) e^{-φ} - 𝒦(U)) u⟩| ≤ 4 d L² κ₀ t ∑_b ‖u b‖² / ℓ(b)²`;
* `abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le_of_plaquette`: their sum, the cost
  `(2 d e t² + 4 d L² κ₀ t) ∑_b ‖u b‖² / ℓ(b)²` of `Δ₁(U)`;
* `abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le`: for a matrix `M` with
  `𝒩_ν(S M S) ≤ m₀` (`S` the scale of the base site, `t ≤ ν/2`), the cost of `Δ₁(U) + M` is at
  most `(2 d e t² + 4 d L² κ₀ t + t c_ν m₀) ∑_b ‖u b‖² / ℓ(b)²`, `c_ν = e^{2 d ν} (2 d + 2/ν)`;
* `re_dotProduct_exp_conj_oneFormLaplacian_add_ge`: the REDUCTION of the accretivity of the
  conjugated operator, `Re ⟨u, e^φ (Δ₁(U) + M) e^{-φ} u⟩ ≥ ½ Re ⟨u, (Δ₁(U) + M) u⟩`, to its lower
  bound `γ ‖S⁻¹ u‖² ≤ Re ⟨u, (Δ₁(U) + M) u⟩` (the premise named first), when the cost
  coefficient is at most `γ/4`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.133), p. 422, Theorem 3.12, p. 423.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Componentwise

variable [DecidableEq ι]

/-- **The conjugation cost of the componentwise covariant Laplacian in the bond index**, at every
unitary field: `Δ_c(U)((x, μ), i; (y, ν), j) = [μ = ν] (D(U)ᴴ D(U))((x, i), (y, j))` and, for a
weight `φ` that is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1`, read at the base site,
`|Re ⟨u, (e^φ Δ_c(U) e^{-φ} - Δ_c(U)) u⟩| ≤ 2 d e t² ∑_b ‖u b‖² / ℓ(b)²`: the scalar cost
`abs_re_dotProduct_exp_conj_torusLaplacian_oneForm_sub_le` on each component. At `U = 1` the
matrix is `Δ₁(1)` (`half_curl_add_diff_one`), and the statement is
`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`. -/
theorem abs_re_dotProduct_exp_conj_componentwiseLaplacian_sub_le
    (hgeom : IsMultiscaleGeometry L k Ω) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) * (of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if b.1.2 = b'.1.2 then ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2)
            (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if b.1.2 = b'.1.2 then ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2)
            (b'.1.1, b'.2) else 0) *ᵥ u))| ≤
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 *
        ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  rw [diagonal_mul_componentwise_mul_diagonal
    (f := fun x ↦ (Real.exp (φ x) : ℂ)) (g := fun x ↦ (Real.exp (-φ x) : ℂ)),
    star_dotProduct_componentwise_mulVec, star_dotProduct_componentwise_mulVec, map_sum, map_sum,
    ← sum_sub_distrib]
  refine (abs_re_dotProduct_exp_conj_torusLaplacian_oneForm_sub_le hgeom U ht ht1 hφ
    (fun ν r ↦ u ((r.1, ν), r.2))).trans_eq ?_
  congr 1
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

end Componentwise

section Curvature

variable [LinearOrder ι]

/-- **The conjugation cost of the curvature term of the Weitzenböck formula** in the bond index,
`𝒦(U) = Δ₁(U) - Δ_c(U)`, `(𝒦(U) A)_ν = ∑_μ [S_ν, S_μᴴ] A_μ` (`half_curl_add_diff_mulVec_apply`):
if every plaquette has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at its base site, `κ₀ ≥ 0`, the layers jump by
at most one along a bond, and `φ` is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1/2`, read at
the base site, then `|Re ⟨u, (e^φ 𝒦(U) e^{-φ} - 𝒦(U)) u⟩| ≤ 4 d L² κ₀ t ∑_b ‖u b‖² / ℓ(b)²`. The
term of `𝒦(U)` from the component `μ` at `y = x + e_ν - e_μ` to the component `ν` at `x` is the
plaquette defect at `x - e_μ` (`norm_euclideanField_curvatureTerm_le`); across it the weight
moves by `|φ x - φ y| ≤ 2 t`, and `ℓ(x), ℓ(y) ≤ L ℓ(x - e_μ)`. The cost is of FIRST order in
`t`. -/
theorem abs_re_dotProduct_exp_conj_curvature_sub_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u))| ≤
      4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t *
        ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht hφ
  have hc0 : 0 ≤ 2 * (L : ℝ) ^ 2 * κ₀ * t := mul_nonneg (mul_nonneg (by positivity) hκ₀) ht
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
  have key {a b h q lx ly ls : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q)
      (hh : h ≤ κ₀ / ls ^ 2) (hq : q ≤ 4 * t) (hls : 0 < ls) (hlx : 0 < lx) (hly : 0 < ly)
      (hx : lx ≤ L * ls) (hy : ly ≤ L * ls) :
      a * (h * (q * b)) ≤ 2 * (L : ℝ) ^ 2 * κ₀ * t * (a ^ 2 / lx ^ 2 + b ^ 2 / ly ^ 2) := by
    have hxy : lx * ly ≤ (L : ℝ) ^ 2 * ls ^ 2 :=
      (mul_le_mul hx hy hly.le (mul_nonneg (by positivity) hls.le)).trans_eq (by ring)
    have hdiv : κ₀ / ls ^ 2 ≤ κ₀ * L ^ 2 / (lx * ly) := by
      rw [div_le_div_iff₀ (pow_pos hls 2) (mul_pos hlx hly)]
      calc κ₀ * (lx * ly) ≤ κ₀ * (L ^ 2 * ls ^ 2) := mul_le_mul_of_nonneg_left hxy hκ₀
        _ = κ₀ * L ^ 2 * ls ^ 2 := by ring
    have h1 : a * (h * (q * b)) ≤ a * (κ₀ * L ^ 2 / (lx * ly) * (4 * t * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hh.trans hdiv) (mul_le_mul_of_nonneg_right hq hb)
        (mul_nonneg hq0 hb) (div_nonneg (mul_nonneg hκ₀ (sq_nonneg _)) (mul_pos hlx hly).le)) ha
    have h2 := two_mul_le_add_sq (a / lx) (b / ly)
    calc a * (h * (q * b)) ≤ a * (κ₀ * L ^ 2 / (lx * ly) * (4 * t * b)) := h1
      _ = 2 * (L : ℝ) ^ 2 * κ₀ * t * (2 * (a / lx) * (b / ly)) := by ring
      _ ≤ 2 * (L : ℝ) ^ 2 * κ₀ * t * ((a / lx) ^ 2 + (b / ly) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hc0
      _ = 2 * (L : ℝ) ^ 2 * κ₀ * t * (a ^ 2 / lx ^ 2 + b ^ 2 / ly ^ 2) := by
          rw [div_pow, div_pow]
  -- the curvature term as a matrix on the bond index
  have hK (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
          w) ((x, ν), i) =
        curvatureTerm (Pi.single · 1) U (fun μ r ↦ w ((r.1, μ), r.2)) ν (x, i) := by
    have hc : ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w)
          ((x, ν), i) =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ w ((r.1, ν), r.2)) (x, i) := by
      rw [← sum_ite_component_mul]
      simp only [mulVec, dotProduct, of_apply]
      refine sum_congr rfl fun b' _ ↦ ?_
      simp only [@eq_comm _ ν]
    rw [sub_mulVec, Pi.sub_apply, half_curl_add_diff_mulVec_apply, hc]
    exact add_sub_cancel_left _ _
  suffices H : ∀ K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ),
        (K *ᵥ w) ((x, ν), i) =
          curvatureTerm (Pi.single · 1) U (fun μ r ↦ w ((r.1, μ), r.2)) ν (x, i)) →
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * K *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ (K *ᵥ u))| ≤
        4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t *
          ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 from H _ hK
  intro K hK'
  obtain ⟨A, hAdef⟩ : ∃ A : (ι → ZMod n) → ι → (ι → ZMod n) × κ → ℂ,
      A = fun x μ r ↦ ((Real.exp (φ x) : ℂ) * (Real.exp (-φ r.1) : ℂ) - 1) * u ((r.1, μ), r.2) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod n) → ι → ℝ, g = fun x μ ↦
      ‖euclideanField (fun r ↦ u ((r.1, μ), r.2)) x‖ ^ 2 / layerScale L k Ω x ^ 2 := ⟨_, rfl⟩
  -- the conjugated curvature form at a site is the curvature term of a damped field
  have hpt (x : ι → ZMod n) (ν : ι) (i : κ) :
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) *ᵥ
          (K *ᵥ (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ)) *ᵥ u)))
          ((x, ν), i) - (K *ᵥ u) ((x, ν), i) =
        curvatureTerm (Pi.single · 1) U (A x) ν (x, i) := by
    rw [mulVec_diagonal, hK', hK', hAdef]
    simp only [mulVec_diagonal]
    simp only [curvatureTerm, Finset.sum_apply, mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun s _ ↦ ?_
    ring
  have hform : star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) * K *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u) -
      star u ⬝ᵥ (K *ᵥ u) =
      ∑ x, ∑ ν, ∑ i, star (u ((x, ν), i)) * curvatureTerm (Pi.single · 1) U (A x) ν (x, i) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_sub]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, hpt]
  -- the damped field: its norm at `y` is `|e^{φ x - φ y} - 1|` times that of the component
  have hA (x y : ι → ZMod n) (μ : ι) : ‖euclideanField (A x μ) y‖ =
      |Real.exp (φ x - φ y) - 1| * ‖euclideanField (fun r ↦ u ((r.1, μ), r.2)) y‖ := by
    have hc : (Real.exp (φ x) : ℂ) * (Real.exp (-φ y) : ℂ) - 1 =
        ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) := by
      rw [sub_eq_add_neg (φ x), Real.exp_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one]
    rw [hAdef, hnorm, hnorm]
    simp only [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  -- the bound at one site and one component
  have hxν (x : ι → ZMod n) (ν : ι) :
      ‖∑ i, star (u ((x, ν), i)) * curvatureTerm (Pi.single · 1) U (A x) ν (x, i)‖ ≤
        ∑ μ, 2 * (L : ℝ) ^ 2 * κ₀ * t * (g x ν + g (x + Pi.single ν 1 - Pi.single μ 1) μ) := by
    refine (hcs (fun r ↦ u ((r.1, ν), r.2)) (curvatureTerm (Pi.single · 1) U (A x) ν) x).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_euclideanField_curvatureTerm_le (Pi.single · 1) U
      (A x) ν x) (norm_nonneg _)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [hA, hg]
    by_cases hμν : μ = ν
    · subst hμν
      simp only [add_sub_cancel_right, sub_self, Real.exp_zero, abs_zero, zero_mul, mul_zero]
      exact mul_nonneg hc0 (by positivity)
    · have hs : x - Pi.single μ 1 + Pi.single μ 1 = x := sub_add_cancel x _
      have hy : x - Pi.single μ 1 + Pi.single ν 1 = x + Pi.single ν 1 - Pi.single μ 1 := by abel
      have hh : ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 :=
        norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν
      have hb1 := (hbond (x - Pi.single μ 1) μ).1
      have hb2 := (hbond (x - Pi.single μ 1) ν).1
      rw [hs] at hb1
      rw [hy] at hb2
      have hts : t / layerScale L k Ω (x - Pi.single μ 1) ≤ t :=
        div_le_self ht (one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le _)
      have hq0 : |φ x - φ (x + Pi.single ν 1 - Pi.single μ 1)| ≤ 2 * t := by
        have h3 := abs_sub_le (φ x) (φ (x - Pi.single μ 1))
          (φ (x + Pi.single ν 1 - Pi.single μ 1))
        rw [abs_sub_comm (φ x) (φ (x - Pi.single μ 1))] at h3
        linarith
      have hq : |Real.exp (φ x - φ (x + Pi.single ν 1 - Pi.single μ 1)) - 1| ≤ 4 * t :=
        (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)
      have hx' := hscale (x - Pi.single μ 1) μ
      have hy' := hscale (x - Pi.single μ 1) ν
      rw [hs] at hx'
      rw [hy] at hy'
      exact key (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) hh hq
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
  rw [← map_sub, hform]
  refine (RCLike.abs_re_le_norm _).trans ?_
  calc ‖∑ x, ∑ ν, ∑ i, star (u ((x, ν), i)) * curvatureTerm (Pi.single · 1) U (A x) ν (x, i)‖
      ≤ ∑ x, ∑ ν,
          ‖∑ i, star (u ((x, ν), i)) * curvatureTerm (Pi.single · 1) U (A x) ν (x, i)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ norm_sum_le _ _)
    _ ≤ ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, 2 * (L : ℝ) ^ 2 * κ₀ * t *
          (g x ν + g (x + Pi.single ν 1 - Pi.single μ 1) μ) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun ν _ ↦ hxν x ν
    _ = 2 * (L : ℝ) ^ 2 * κ₀ * t * (∑ x, ∑ ν, ∑ _μ : ι, g x ν +
          ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, g (x + Pi.single ν 1 - Pi.single μ 1) μ) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
    _ = 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t *
          ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
        rw [h1, h2, hN]
        ring

/-- **The conjugation cost of the Hodge Laplacian of the `1`-forms at a background** in the bond
index, `Δ₁(U) = ½ C(U)ᴴ C(U) + D(U) D(U)ᴴ`, the weight read at the base site: under the
hypotheses of `abs_re_dotProduct_exp_conj_curvature_sub_le`,
`|Re ⟨u, (e^φ Δ₁(U) e^{-φ} - Δ₁(U)) u⟩| ≤ (2 d e t² + 4 d L² κ₀ t) ∑_b ‖u b‖² / ℓ(b)²`, the
componentwise cost (`abs_re_dotProduct_exp_conj_componentwiseLaplacian_sub_le`) plus the cost of
the curvature term, `Δ₁(U) = Δ_c(U) + 𝒦(U)`. -/
theorem abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u))| ≤
      (2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t) *
        ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  suffices H : ∀ (P Q : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (c₁ c₂ : ℝ),
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * P *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ (P *ᵥ u))| ≤ c₁ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 →
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * Q *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ (Q *ᵥ u))| ≤ c₂ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 →
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * (P + Q) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ ((P + Q) *ᵥ u))| ≤
        (c₁ + c₂) * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 by
    have h := H _ _ _ _
      (abs_re_dotProduct_exp_conj_componentwiseLaplacian_sub_le hgeom U ht (by linarith) hφ u)
      (abs_re_dotProduct_exp_conj_curvature_sub_le hgeom hadj hκ₀ hU ht ht1 hφ u)
    rwa [add_sub_cancel] at h
  intro P Q c₁ c₂ hP hQ
  rw [Matrix.mul_add, Matrix.add_mul, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    map_add, map_add, add_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hP hQ))
  congr 1
  ring

end Curvature

/-! ### The conjugated form bound at a background -/

section FormBound

open scoped NNReal Matrix.Norms.L2Operator

variable [LinearOrder ι]

/-- **The form error of the exponential conjugation of `Δ₁(U) + M` at a background**: under the
hypotheses of `abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le_of_plaquette`, for every matrix
`M` on the bond index whose rescaling `S M S` (`S` the scale `ℓ` of the base site) has block Schur
norm at most `m₀` at the rate `ν > 0` (the bonds grouped by the cells of their base sites, the
layer distance of the corners) and `t ≤ ν/2`,
`|Re ⟨u, (e^φ (Δ₁(U) + M) e^{-φ} - (Δ₁(U) + M)) u⟩| ≤ (2 d e t² + 4 d L² κ₀ t + t c_ν m₀) ‖S⁻¹ u‖²`,
`c_ν = e^{2 d ν} (2 d + 2/ν)`: the cost of `Δ₁(U)` and the block cost of `M`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm`). -/
theorem abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          M) *ᵥ u))| ≤
      (2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀) *
        ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hN : 0 ≤ ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := sum_nonneg fun b _ ↦ by positivity
  have hcorner : ∀ b : ((ι → ZMod n) × ι) × κ,
      |φ b.1.1 - φ (layerCorner L k Ω b.1.1)| ≤ t * Fintype.card ι := by
    intro b
    refine (hφ _ _).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [layerDist_comm (Nat.cast_nonneg L)]
    exact layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block b.1.1
  have hcν : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg zero_le_two hν.le))
  have hMc : |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ (M *ᵥ u))| ≤
      t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ *
        ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
    (abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm
      (p := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun y y' ↦ layerDist_nonneg (Nat.cast_nonneg L) y y') ht htν hν (Nat.cast_nonneg _) hφ
      hcorner M (σ := fun b ↦ layerScale L k Ω b.1.1) (fun b ↦ layerScale_pos hL0 _) u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (mul_nonneg ht hcν)) hN)
  suffices H : ∀ (P Q : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (c₁ c₂ : ℝ),
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * P *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ (P *ᵥ u))| ≤ c₁ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 →
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * Q *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ (Q *ᵥ u))| ≤ c₂ * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 →
      |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (φ b.1.1) : ℂ)) * (P + Q) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
        RCLike.re (star u ⬝ᵥ ((P + Q) *ᵥ u))| ≤
        (c₁ + c₂) * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 by
    exact (H _ _ _ _ (abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le_of_plaquette hgeom hadj
      hκ₀ hU ht ht1 hφ u) hMc).trans_eq (by ring)
  intro P Q c₁ c₂ hP hQ
  rw [Matrix.mul_add, Matrix.add_mul, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    map_add, map_add, add_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hP hQ))
  congr 1
  ring

/-- **The exponential conjugation of `Δ₁(U) + M` is accretive at a background** (REDUCTION; the
premise named first is the lower bound `γ ‖S⁻¹ w‖² ≤ Re ⟨w, (Δ₁(U) + M) w⟩`; NO PRINTED
COUNTERPART: the form-bound route toward the bounds of T. Bałaban, CMP 99 (1985), 389,
Theorem 3.12, p. 423): under the hypotheses of
`abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le` and the budget
`2 d e t² + 4 d L² κ₀ t + t c_ν m₀ ≤ γ/4`, `c_ν = e^{2 d ν} (2 d + 2/ν)`,
`Re ⟨u, e^φ (Δ₁(U) + M) e^{-φ} u⟩ ≥ ½ Re ⟨u, (Δ₁(U) + M) u⟩ ≥ (γ/2) ‖S⁻¹ u‖²`. The flat
counterpart, at `U = 1` with `M` the line mass minus the projection term and four bounds on `t`
in place of the budget, is `re_dotProduct_exp_conj_flatOneForm_ge`. -/
theorem re_dotProduct_exp_conj_oneFormLaplacian_add_ge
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
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    1 / 2 * RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ u)) ≤
      RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) ∧
    γ / 2 * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
      1 / 2 * RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M) *ᵥ u)) := by
  have habs := abs_re_dotProduct_exp_conj_oneFormLaplacian_add_sub_le hgeom hadj hκ₀ hU M hν hM
    ht ht1 htν hφ u
  have hN : 0 ≤ ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := sum_nonneg fun b _ ↦ by positivity
  have hlow := hB u
  have hab := (abs_le.1 habs).1
  have hbN := mul_le_mul_of_nonneg_right hbud hN
  have hγN := mul_nonneg hγ.le hN
  exact ⟨by linarith, by linarith⟩

end FormBound

end LatticeGauge.Multiscale
