/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenSecondDifference
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenGradientHolder

/-!
# The Laplacian of the Green function of the `1`-forms of a domain from its value bound

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 4 (p. 397), `|(Δ_U G λ)(x)| ≤ B₀ e^{-δ₀ d(y, y')} |λ|`
with no scale factor, at one geometry: for `T = Δ₁(U) + M + E` read on the bonds of a domain `S` and
a solution `T u = J`, on the bonds of `S` the equation gives `Δ₁ û = J - (M - M_c) û - M_c û - E û`;
off them `û = 0` and `Δ₁ û` is the part of `Δ₁` across the boundary, at layer `0`. The covariant
Laplacian `Dᴴ D` of each component differs from `Δ₁` by the curvature term.

* `norm_euclideanField_mulVec_le_of_rowCell_of_decay`: (27.7) from a pointwise value bound;
* `norm_euclideanField_componentwise_cellMass_mulVec_le_of_decay_two`: the cell mass at weight two;
* `norm_euclideanField_oneFormLaplacian_extend_le_of_rowCell`: the Laplacian `Δ₁(U) = ½ Cᴴ C + D Dᴴ`
  of the extension of the solution;
* `norm_euclideanField_laplacian_le_of_oneFormLaplacian_le`: the covariant Laplacian of each
  component.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Generic

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **(27.7) from a pointwise bound of the solution**: if `S V S` obeys the row-to-cell bound
(27.5) with constant `v` at rate `μ` and `‖u(z, μ')‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}`, then under
`(d/2 + 1) θ + r ≤ μ` (`θ = log L / (ϱ - 1)`) and the counting condition at `r / 2`,
`‖(V u)(x, ν)‖ ≤ √d v L^{(d+2)/2} κ_{r/2} N e^{-(r/2) D(r(x), c)}`: the cells of `S⁻¹ u` have
`ℓ²` norm at most `√(d ℓ(z)^d) N ℓ(z) e^{-r D(z, c)}` (`sqrt_sum_norm_sq_le_of_layerCorner_eq`),
and `ℓ(z) ≤ L ℓ(x) e^{θ D(r(x), z)}`. -/
theorem norm_euclideanField_mulVec_le_of_rowCell_of_decay (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {v μ : ℝ} (hv : 0 ≤ v)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          V * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {r : ℝ} (hr : 0 < r)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) + r ≤ μ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 / 2 * (ϱ - 1))
    {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ} (hN : 0 ≤ N)
    (hu : ∀ z μ', ‖euclideanField u (z, μ')‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (V *ᵥ u) (x, ν)‖ ≤
      √(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L (r / 2) * N *
        Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hL0
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set T := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c with hT
  set θ := Real.log L / (ϱ - 1) with hθdef
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ, w = diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (((layerScale L k Ω b.1.1)⁻¹ : ℝ) : ℂ)) *ᵥ u := ⟨_, rfl⟩
  have hSw : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *ᵥ w =
      u := by
    rw [hw, mulVec_mulVec, diagonal_mul_diagonal]
    convert one_mulVec u
    rw [← diagonal_one]
    congr 1
    funext b
    rw [Complex.ofReal_inv]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hℓ b.1.1).ne')
  have hrow := hV w x ν
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hSw,
    euclideanField_diagonal_mulVec (fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (hℓ x).le] at hrow
  have hD0 : ∀ p q, 0 ≤ D p q := fun p q ↦ layerDist_nonneg hL0' p q
  have hDt : ∀ p q s, D p s ≤ D p q + D q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  -- the cells of `w = S⁻¹ u`
  have hNw0 : ∀ z, z ∉ T → √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
      layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) = 0 := fun z hz ↦ by
    have : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z := fun b h ↦
      hz (mem_filter.2 ⟨mem_univ _, h ▸ layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩)
    simp only [filter_false_of_mem fun b _ ↦ this b, sum_empty, Real.sqrt_zero]
  have hNwle : ∀ z ∈ T, √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
      layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) ≤
        √(Fintype.card ι * layerScale L k Ω z ^ Fintype.card ι) *
          (N * layerScale L k Ω z * Real.exp (-(r * D z c))) := by
    intro z hz
    have hzc : layerCorner L k Ω z = z := (mem_filter.1 hz).2
    have hH0 : 0 ≤ N * layerScale L k Ω z * Real.exp (-(r * D z c)) :=
      mul_nonneg (mul_nonneg hN (hℓ z).le) (Real.exp_pos _).le
    obtain ⟨J, hJ⟩ : ∃ J : ((ι → ZMod n) × ι) × κ → ℂ,
        J = fun b ↦ if layerCorner L k Ω b.1.1 = z then w b else 0 := ⟨_, rfl⟩
    have hJc : ∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = z := fun b hb ↦ by
      by_contra h
      exact hb (by simp [hJ, h])
    have hJH : ∀ e : (ι → ZMod n) × ι, ‖euclideanField J e‖ ≤
        N * layerScale L k Ω z * Real.exp (-(r * D z c)) := by
      rintro ⟨e₁, e₂⟩
      by_cases he : layerCorner L k Ω e₁ = z
      · have hJe : euclideanField J (e₁, e₂) = euclideanField w (e₁, e₂) := by
          ext i
          simp [euclideanField, hJ, he]
        have hwe : euclideanField w (e₁, e₂) =
            (((layerScale L k Ω e₁)⁻¹ : ℝ) : ℂ) • euclideanField u (e₁, e₂) := by
          rw [hw]
          exact euclideanField_diagonal_mulVec (fun p : (ι → ZMod n) × ι ↦
            (layerScale L k Ω p.1)⁻¹) u (e₁, e₂)
        have hu' := hu e₁ e₂
        rw [he] at hu'
        have hℓe : layerScale L k Ω e₁ = layerScale L k Ω z := by
          rw [← layerScale_layerCorner hgeom e₁, he]
        rw [hJe, hwe, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.2 (hℓ e₁).le)]
        calc (layerScale L k Ω e₁)⁻¹ * ‖euclideanField u (e₁, e₂)‖
            ≤ (layerScale L k Ω e₁)⁻¹ * (N * layerScale L k Ω e₁ ^ 2 *
                Real.exp (-(r * D z c))) :=
              mul_le_mul_of_nonneg_left hu' (inv_nonneg.2 (hℓ e₁).le)
          _ = N * layerScale L k Ω z * Real.exp (-(r * D z c)) := by
              rw [hℓe]
              field_simp
      · have hJe : euclideanField J (e₁, e₂) = 0 := by
          ext i
          simp [euclideanField, hJ, he]
        rw [hJe, norm_zero]
        exact hH0
    have h := sqrt_sum_norm_sq_le_of_layerCorner_eq hgeom hzc hJc hH0 hJH
    have e : ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2 = ∑ b, ‖J b‖ ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [hJ]
      dsimp only
      split_ifs <;> simp
    rw [e]
    exact h
  -- the scales of the cells against the scale of `x`
  have hratio : ∀ z, layerScale L k Ω z * √(layerScale L k Ω z ^ Fintype.card ι) ≤
      √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (((Fintype.card ι + 2 : ℕ) : ℝ) / 2 * (θ * D y z)) *
          (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) := by
    intro z
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y z
    rw [layerScale_layerCorner hgeom x] at h
    have h' : layerScale L k Ω z ≤ (L * Real.exp (θ * D y z)) * layerScale L k Ω x := by
      calc _ ≤ _ := h
        _ = _ := by ring
    have h2 := mul_sqrt_pow_le_of_le (hℓ x).le (hℓ z).le (by positivity) h' (Fintype.card ι)
    rwa [sqrt_mul_exp_pow hL0'] at h2
  -- the sum over the cells
  have ha₁ : r ≤ μ - ((Fintype.card ι : ℝ) / 2 + 1) * θ := by linarith only [hθ]
  have hκ : ∑ z ∈ T, Real.exp (-(r / 2 * D y z)) ≤ layerSumConst (Fintype.card ι) L (r / 2) :=
    sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hr) le_rfl hcond y
  have hX0 : 0 ≤ √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
      (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN) (Real.sqrt_nonneg _))
      (mul_nonneg (hℓ x).le (Real.sqrt_nonneg _))
  have hterm : ∀ z ∈ T, Real.exp (-(μ * D y z)) *
      √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2) ≤
      √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
        (Real.exp (-((μ - ((Fintype.card ι : ℝ) / 2 + 1) * θ) * D y z)) *
          Real.exp (-(r * D z c))) := by
    intro z hz
    have hc0 : 0 ≤ √(Fintype.card ι) * N * Real.exp (-(r * D z c)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN) (Real.exp_pos _).le
    have e1 : √(Fintype.card ι * layerScale L k Ω z ^ Fintype.card ι) *
        (N * layerScale L k Ω z * Real.exp (-(r * D z c))) =
        √(Fintype.card ι) * N * Real.exp (-(r * D z c)) *
          (layerScale L k Ω z * √(layerScale L k Ω z ^ Fintype.card ι)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    have hexp : Real.exp (-(μ * D y z)) *
        Real.exp (((Fintype.card ι + 2 : ℕ) : ℝ) / 2 * (θ * D y z)) =
        Real.exp (-((μ - ((Fintype.card ι : ℝ) / 2 + 1) * θ) * D y z)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc Real.exp (-(μ * D y z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2)
        ≤ Real.exp (-(μ * D y z)) * (√(Fintype.card ι) * N * Real.exp (-(r * D z c)) *
            (layerScale L k Ω z * √(layerScale L k Ω z ^ Fintype.card ι))) := by
          rw [← e1]
          exact mul_le_mul_of_nonneg_left (hNwle z hz) (Real.exp_pos _).le
      _ ≤ Real.exp (-(μ * D y z)) * (√(Fintype.card ι) * N * Real.exp (-(r * D z c)) *
            (√((L : ℝ) ^ (Fintype.card ι + 2)) *
              Real.exp (((Fintype.card ι + 2 : ℕ) : ℝ) / 2 * (θ * D y z)) *
                (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hratio z) hc0)
            (Real.exp_pos _).le
      _ = √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
            (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
            ((Real.exp (-(μ * D y z)) *
              Real.exp (((Fintype.card ι + 2 : ℕ) : ℝ) / 2 * (θ * D y z))) *
              Real.exp (-(r * D z c))) := by ring
      _ = _ := by rw [hexp]
  have hsum : ∑ z, Real.exp (-(μ * D y z)) *
      √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
        ‖w b‖ ^ 2) ≤
      √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
        (layerSumConst (Fintype.card ι) L (r / 2) * Real.exp (-(r / 2 * D y c))) := by
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z) fun z _ h ↦ by
      by_contra hz
      exact h (by rw [hNw0 z (by simpa [hT] using hz), mul_zero])]
    calc ∑ z ∈ T, Real.exp (-(μ * D y z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2)
        ≤ ∑ z ∈ T, √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
            (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
            (Real.exp (-((μ - ((Fintype.card ι : ℝ) / 2 + 1) * θ) * D y z)) *
              Real.exp (-(r * D z c))) := sum_le_sum hterm
      _ = √(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
            (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
            ∑ z ∈ T, Real.exp (-((μ - ((Fintype.card ι : ℝ) / 2 + 1) * θ) * D y z)) *
              Real.exp (-(r * D z c)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_exp_neg_mul_exp_neg_le hD0 hDt T hr.le ha₁ le_rfl y c hκ) hX0
  -- assembly
  have hQ : 0 < √(layerScale L k Ω x ^ Fintype.card ι) := Real.sqrt_pos.2 (pow_pos (hℓ x) _)
  have hrow' : layerScale L k Ω x * ‖euclideanField (V *ᵥ u) (x, ν)‖ ≤
      v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ * ∑ z, Real.exp (-(μ * D y z)) *
        √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
          ‖w b‖ ^ 2) := hrow
  have hmain : layerScale L k Ω x * ‖euclideanField (V *ᵥ u) (x, ν)‖ ≤
      layerScale L k Ω x * (√(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L (r / 2) * N * Real.exp (-(r / 2 * D y c))) := by
    calc layerScale L k Ω x * ‖euclideanField (V *ᵥ u) (x, ν)‖
        ≤ v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
            (√(Fintype.card ι) * N * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              (layerScale L k Ω x * √(layerScale L k Ω x ^ Fintype.card ι)) *
              (layerSumConst (Fintype.card ι) L (r / 2) * Real.exp (-(r / 2 * D y c)))) :=
          hrow'.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hv (inv_nonneg.2 hQ.le)))
      _ = layerScale L k Ω x * (√(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
            layerSumConst (Fintype.card ι) L (r / 2) * N * Real.exp (-(r / 2 * D y c))) *
            (√(layerScale L k Ω x ^ Fintype.card ι) *
              (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hQ.ne', mul_one]
  exact le_of_mul_le_mul_left hmain (hℓ x)

/-- **The componentwise cell mass at weight two**: for a cell kernel of contractions and `a ≥ 0`,
a `1`-form with `‖u(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` has
`‖((Qᴴ W_a Q ⊗ 1) u)(x, ν)‖ ≤ a N e^{-r D(r(x), c)}`, `Q = cellKernelMatrix`, `W_a = cellWeight a`
(`norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two` on each component). -/
theorem norm_euclideanField_componentwise_cellMass_mulVec_le_of_decay_two
    (hgeom : IsMultiscaleGeometry L k Ω) {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼}
    (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) {r : ℝ} {c : ι → ZMod n} {N : ℝ}
    (hN : 0 ≤ N) {u : ((ι → ZMod n) × ι) × κ → ℂ}
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((of fun q q' : ((ι → ZMod n) × ι) × κ ↦ if q.1.2 = q'.1.2 then
      ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
        ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk :
          Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (q.1.1, q.2) (q'.1.1, q'.2)
      else 0) *ᵥ u) (x, ν)‖ ≤
      a * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have e : euclideanField ((of fun q q' : ((ι → ZMod n) × ι) × κ ↦ if q.1.2 = q'.1.2 then
      ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
        ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk :
          Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (q.1.1, q.2) (q'.1.1, q'.2)
      else 0) *ᵥ u) (x, ν) =
      euclideanField (((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
        ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk) *ᵥ
          fun q ↦ u ((q.1, ν), q.2)) x := by
    ext i
    exact of_ite_component_mulVec_apply _ u ν x i
  rw [e]
  exact norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le_of_decay_two hgeom hMk ha hN
    (v := fun q ↦ u ((q.1, ν), q.2)) (fun z ↦ hu z ν) x

/-- **Reduction of the fourth inequality of CMP 99 (3.42), Hodge form, for the compression of a
`1`-form operator to a domain to the value bound** (one geometry; the premises named are the
row-to-cell bound (27.5) of `S (M - M_c) S` at rate `μ`, `M_c` the componentwise cell mass of a
cell kernel of contractions at coupling `a ≥ 0`, the sup form of `E` at radius `2 ℓ`, and the value
bound of the solution): for `T = Δ₁(U) + M + E` read on the bonds of `S`, `Sᶜ` more than `2` from
`Ω 1`, `ϱ ≥ 4 L`, a solution `T u = J` with `J` on the cell of a corner `c` and colour vectors at
most `M₀`, whose extension `û` by `0` has `‖û(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}`, has
`‖(Δ₁(U) û)(x, ν)‖ ≤ (M₀ + K N) e^{-(r/2) D(r(x), c)}`, with no scale factor. On a bond of `S`,
`Δ₁ û = J - (M - M_c) û - M_c û - E û`; off it, `û` vanishes and `Δ₁ û` is the part of `Δ₁` across
the boundary, which lives at layer `0`. -/
theorem norm_euclideanField_oneFormLaplacian_extend_le_of_rowCell
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {S : Finset (ι → ZMod n)} (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, 2 < torusDist z y)
    {M E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {Mk : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hMk : ∀ c x, ‖Mk c x‖ ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) {v μ : ℝ} (hv : 0 ≤ v)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - of fun q q' : ((ι → ZMod n) × ι) × κ ↦ if q.1.2 = q'.1.2 then
            ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
              ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk :
                Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (q.1.1, q.2) (q'.1.1, q'.2)
            else 0) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    {eE : ℝ} (heE : 0 ≤ eE)
    (hE : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (E *ᵥ w) x‖ ≤ eE / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1},
          ‖euclideanField w y.1‖)
    {r : ℝ} (hr : 0 < r)
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) + r ≤ μ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 / 2 * (ϱ - 1)) {K : ℝ}
    (hK : √(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L (r / 2) + a +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
        Real.exp (r * (2 * L + 2 * Fintype.card ι)) +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
        (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
          (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
        Real.exp (r * (2 * L + 2 * Fintype.card ι)) ≤ K)
    {c : ι → ZMod n} {J u : BondOn S κ → ℂ} (hJ : ∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c)
    {M₀ : ℝ} (hM : ∀ p, ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0) p‖ ≤ M₀)
    (hTu : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ u = J)
    {N : ℝ} (hN : 0 ≤ N)
    (hu : ∀ z μ', ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) u 0) (z, μ')‖ ≤
        N * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) u 0) (x, ν)‖ ≤
      (M₀ + K * N) * Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hϱ1 : 1 < ϱ := by linarith only [hϱ, hL1]
  have hϱ2 : 2 * 2 * (L : ℝ) ≤ ϱ := by linarith only [hϱ]
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (x, ν))
  obtain ⟨û, hû⟩ : ∃ û : ((ι → ZMod n) × ι) × κ → ℂ,
      û = Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) u 0 := ⟨_, rfl⟩
  obtain ⟨Ĵ, hĴ⟩ : ∃ Ĵ : ((ι → ZMod n) × ι) × κ → ℂ,
      Ĵ = Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 := ⟨_, rfl⟩
  rw [← hû] at hu ⊢
  rw [← hĴ] at hM
  -- the rates
  have hD0 : 0 ≤ layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c := layerDist_nonneg hL0' _ _
  have he12 : Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
      Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hr]) hD0))
  have he₂0 : 0 < Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
    Real.exp_pos _
  -- the source
  have hJb : ‖euclideanField Ĵ (x, ν)‖ ≤
      M₀ * Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
    by_cases hx : layerCorner L k Ω x = c
    · rw [hx, layerDist_self hL0', mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hM _
    · have h0 : euclideanField Ĵ (x, ν) = 0 := by
        ext i
        simp only [euclideanField, PiLp.toLp_apply, PiLp.zero_apply, hĴ]
        by_cases hb : ∃ j : BondOn S κ, j.1 = ((x, ν), i)
        · obtain ⟨j, hj⟩ := hb
          rw [← hj, Subtype.val_injective.extend_apply]
          by_contra hJ0
          exact hx (by rw [← hJ j hJ0, hj])
        · exact Function.extend_apply' _ _ _ hb
      rw [h0, norm_zero]
      exact mul_nonneg hM0 (Real.exp_pos _).le
  -- the averaged part
  have hVb := norm_euclideanField_mulVec_le_of_rowCell_of_decay hgeom hϱ1 hsep hv hV hr hθ hcond
    hN hu x ν
  -- the cell mass, componentwise
  have hMcb := norm_euclideanField_componentwise_cellMass_mulVec_le_of_decay_two hgeom hMk ha hN hu
    x ν
  -- the local part `E`
  have hEb := norm_euclideanField_mulVec_le_of_decay_of_local
    (layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup hgeom hsep zero_le_two hϱ2 E
      hE)
    (sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup hgeom.one_le
      hgeom.nested hsep zero_le_two hϱ2 heE E hE) hr.le hN hu x ν
  -- the part of `Δ₁` across the boundary of `S`
  have hc₁ : (0 : ℝ) ≤ 8 * Fintype.card ι + 2 * (Fintype.card κ + 1) := by positivity
  have hXs := norm_euclideanField_of_iff_mulVec_le_iSup_of_local L hgeom.one_le hgeom.nested hS
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) hc₁
    (fun b₁ b₂ h ↦ torusDist_le_two_of_half_smul_curl_add_diff_apply_ne_zero U h)
    (norm_half_smul_curl_add_diff_apply_le U)
  have hX0 : (0 : ℝ) ≤ Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) * (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)) := by positivity
  have hXb := norm_euclideanField_mulVec_le_of_decay_of_local
    (layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup hgeom hsep zero_le_two hϱ2 _
      hXs)
    (sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup hgeom.one_le
      hgeom.nested hsep zero_le_two hϱ2 hX0 _ hXs) hr.le hN hu x ν
  -- the equation on the bonds of `S`
  have hT' := hTu
  rw [submatrix_mulVec_eq_mulVec_extend Subtype.val_injective Subtype.val, ← hû] at hT'
  have hon : ∀ i : κ, (x ∈ S ∨ x + Pi.single ν 1 ∈ S) →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        û) ((x, ν), i) = Ĵ ((x, ν), i) - (M *ᵥ û) ((x, ν), i) - (E *ᵥ û) ((x, ν), i) := by
    intro i hp
    have h := congrFun hT' ⟨((x, ν), i), hp⟩
    dsimp only at h
    have hJi : J ⟨((x, ν), i), hp⟩ = Ĵ ((x, ν), i) := by
      rw [hĴ]
      exact (Subtype.val_injective.extend_apply J 0 ⟨((x, ν), i), hp⟩).symm
    rw [hJi, add_mulVec _ (M + E), add_mulVec M E, Pi.add_apply, Pi.add_apply] at h
    linear_combination h
  have hoff : ∀ i : κ, ¬(x ∈ S ∨ x + Pi.single ν 1 ∈ S) →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        û) ((x, ν), i) = ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
            (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else
            (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
                Matrix _ _ ℂ) b b') *ᵥ û) ((x, ν), i) := by
    intro i hp
    simp only [mulVec, dotProduct, of_apply]
    refine sum_congr rfl fun b' _ ↦ ?_
    by_cases hb' : b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S
    · split_ifs with hc
      · exact absurd (hc.2 hb') hp
      · rfl
    · have h0 : û b' = 0 := by
        rw [hû]
        exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hb' (hj ▸ j.2)
      rw [h0, mul_zero, mul_zero]
  -- the two rates as atoms
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ,
      e = Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
    ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ,
      e = Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
    ⟨_, rfl⟩
  rw [← he₁] at hMcb hEb hXb he12
  rw [← he₂] at hJb hVb he12 he₂0 ⊢
  -- the combination
  have he₁0 : 0 ≤ e₁ := by
    rw [he₁]
    exact (Real.exp_pos _).le
  have hcX : 0 ≤ Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) := by positivity
  have hcE : 0 ≤ Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) heE))
      (Real.exp_pos _).le
  have hcV : 0 ≤ √(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
      layerSumConst (Fintype.card ι) L (r / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hv) (Real.sqrt_nonneg _))
      (layerSumConst_nonneg _ _ _)
  have hKN := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hN) he₂0.le
  have haN : a * N * e₁ ≤ a * N * e₂ := mul_le_mul_of_nonneg_left he12 (mul_nonneg ha hN)
  have hEN : Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₁ ≤
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₂ :=
    mul_le_mul_of_nonneg_left he12 (mul_nonneg hcE hN)
  have hXN : Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₁ ≤
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₂ :=
    mul_le_mul_of_nonneg_left he12 (mul_nonneg hcX hN)
  have hK0 : 0 ≤ Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (Fintype.card κ *
      (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * 2 ^ Fintype.card ι)) *
        (8 * Fintype.card ι + 2 * (Fintype.card κ + 1)))) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₁ :=
    mul_nonneg (mul_nonneg hcX hN) he₁0
  have hV0 : 0 ≤ √(Fintype.card ι) * v * √((L : ℝ) ^ (Fintype.card ι + 2)) *
      layerSumConst (Fintype.card ι) L (r / 2) * N * e₂ :=
    mul_nonneg (mul_nonneg hcV hN) he₂0.le
  have hE0 : 0 ≤ Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * eE) *
      Real.exp (r * (2 * L + 2 * Fintype.card ι)) * N * e₂ :=
    mul_nonneg (mul_nonneg hcE hN) he₂0.le
  have haN0 : 0 ≤ a * N * e₂ := mul_nonneg (mul_nonneg ha hN) he₂0.le
  have hM0e : 0 ≤ M₀ * e₂ := mul_nonneg hM0 he₂0.le
  by_cases hp : x ∈ S ∨ x + Pi.single ν 1 ∈ S
  · have e : euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        û) (x, ν) = euclideanField Ĵ (x, ν) - euclideanField ((M - of fun q q' :
          ((ι → ZMod n) × ι) × κ ↦ if q.1.2 = q'.1.2 then
            ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
              ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk :
                Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (q.1.1, q.2) (q'.1.1, q'.2)
            else 0) *ᵥ û) (x, ν) -
          euclideanField ((of fun q q' : ((ι → ZMod n) × ι) × κ ↦ if q.1.2 = q'.1.2 then
            ((cellKernelMatrix L k Ω Mk)ᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦
              ((cellWeight L k Ω a r.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω Mk :
                Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (q.1.1, q.2) (q'.1.1, q'.2)
            else 0) *ᵥ û) (x, ν) - euclideanField (E *ᵥ û) (x, ν) := by
      ext i
      simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply]
      rw [hon i hp, sub_mulVec, Pi.sub_apply]
      ring
    rw [e]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith only [hJb, hVb, hMcb, hEb, hKN, haN, hEN, hXN, hK0, hV0, hE0, haN0]
  · have e : euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        û) (x, ν) = euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦
          if ((b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) ↔
            (b'.1.1 ∈ S ∨ b'.1.1 + Pi.single b'.1.2 1 ∈ S)) then 0 else
            (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ :
                Matrix _ _ ℂ) b b') *ᵥ û) (x, ν) := by
      ext i
      simp only [euclideanField, PiLp.toLp_apply]
      exact hoff i hp
    rw [e]
    refine hXb.trans ?_
    linarith only [hXN, hKN, hV0, hE0, haN0, hM0e]

/-- **The covariant Laplacian of each component from the Laplacian of the `1`-forms** (the
curvature term of the Weitzenböck formula at a decaying field): if the plaquettes of `U` are within
`κ₀ ℓ(p)⁻²` of `1`, `‖u(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` and
`‖(Δ₁(U) u)(x, ν)‖ ≤ (M₀ + K N) e^{-(r/2) D(r(x), c)}`, then `Δ₁(U) u` and the covariant
Laplacian `Dᴴ D u_ν` at `x` are both at most
`(M₀ + (K + d L² κ₀ e^{r (2 d + 2)}) N) e^{-(r/2) D(r(x), c)}`
(`norm_euclideanField_curvature_mulVec_le_of_decay`). -/
theorem norm_euclideanField_laplacian_le_of_oneFormLaplacian_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N M₀ K : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι)
    (hΔ : ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u) (x, ν)‖ ≤
      (M₀ + K * N) * Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
        u) (x, ν)‖ ≤
      (M₀ + (K + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
        Real.exp (r * (2 * Fintype.card ι + 2))) * N) *
        Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun s ↦ u ((s.1, ν), s.2))
        x‖ ≤
      (M₀ + (K + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
        Real.exp (r * (2 * Fintype.card ι + 2))) * N) *
        Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hD0 : 0 ≤ layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c := layerDist_nonneg hL0' _ _
  have hcurv := norm_euclideanField_curvature_mulVec_le_of_decay hgeom hadj hκ₀ hU hr hN hu x ν
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ,
      e = Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ,
      e = Real.exp (-(r / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := ⟨_, rfl⟩
  have he12 : e₁ ≤ e₂ := by
    rw [he₁, he₂]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hr]) hD0))
  have he₂0 : 0 ≤ e₂ := by
    rw [he₂]
    exact (Real.exp_pos _).le
  rw [← he₁] at hcurv
  rw [← he₂] at hΔ ⊢
  have hX0 : 0 ≤ Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) :=
    mul_nonneg (mul_nonneg (by positivity) hκ₀) (Real.exp_pos _).le
  have hXN : Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N * e₁ ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N * e₂ :=
    mul_le_mul_of_nonneg_left he12 (mul_nonneg hX0 hN)
  have hXN0 : 0 ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N * e₂ :=
    mul_nonneg (mul_nonneg hX0 hN) he₂0
  have e : euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
      fun s ↦ u ((s.1, ν), s.2)) x = euclideanField ((((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ u) (x, ν) -
      euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν) := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply, sub_mulVec, Pi.sub_apply]
    rw [of_ite_component_mulVec_apply]
    ring
  refine ⟨hΔ.trans ?_, ?_⟩
  · linarith only [hXN0]
  · rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hΔ, hcurv, hXN]

end Generic

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_rowCell_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_rowCell_of_decay

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_extend_le_of_rowCell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_oneFormLaplacian_extend_le_of_rowCell

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_laplacian_le_of_oneFormLaplacian_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_laplacian_le_of_oneFormLaplacian_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_componentwise_cellMass_mulVec_le_of_decay_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_componentwise_cellMass_mulVec_le_of_decay_two
