/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoerciveWeak
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineRightInverse
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchSum

/-!
# The covariant multiscale slice at a background with small plaquettes

NO PRINTED COUNTERPART: an internal step of the lane's route to CMP 99b Theorems 3.1–3.3, which
the print proves by the random walk expansions of its Sect. C (T. Bałaban, CMP 99 (1985), 389).
AGAINST THE PRINT'S SETTING, FIRST: the averages are ANOTHER OBJECT than the print's `Q_j(U)`,
`Q'_j(U)` ((3.19)–(3.21), compositions through the averaged fields with the contours of CMP 98;
the model here is the main term (125) of CMP 98 (124) only), not a weaker one; the first domain is
the whole torus (no Dirichlet condition on the complement of `Ω₀`); the fields take values in a
general space on which `U` acts, in place of the Lie algebra with the adjoint action; the volume
hypothesis `4 L^k ≤ n` (at the sizes of the tower `n = L^k N` it is `N ≥ 4`; the cube
`nearBase + [0, 4 L^j)^d` of the patch gauge wraps on the coarse tori of side `2` and `3`, which
lie outside the tori of CMP 109 (1987), 249, (0.1), whose coarse side is at least `2 L`); the
separation `ϱ ≥ max (sliceSeparation d L, 2 (d + 3) L)` in place of the print's `M ≥ M₁`; the
hypothesis on the background is the plaquettes only, `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` with `κ₀` small
(`c(d, L) κ₀² ≤ 1/2`), a WEAKER hypothesis than (3.35) (a stronger statement in that respect).

* `norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one`,
  `norm_coe_mul_sub_coe_mul_le_of_plaquette`: the two transports around a plaquette differ by its
  curvature;
* `sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`: the colour commutator bound
  `hCX`, `‖C(U) D_U w‖² ≤ d² L⁸ κ₀² ∑ ℓ⁻⁴ ‖w‖²` (`C(U) D_U w (x, μ, ν) =
  (U(x, μ) U(x + e_μ, ν) - U(x, ν) U(x + e_ν, μ)) w(x + e_μ + e_ν)`, the layers jumping by at most
  one along a bond);
* `exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette`: the
  slice `hP` at `U` in the colour form (the text of the flat
  `exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale` with
  `1 ↦ U`), from the weak slice
  (`exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak`), the
  Poincaré inequality on `N(Q'(U))` (`sum_div_norm_sq_le_of_sum_layerTransport_eq_zero`), the
  defect `hQX` (`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`)
  and `hCX` by the absorption `Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`;
* `exists_plaquetteHolonomy_const_univ_and_ne_one`, `exists_four_le_and_mul_div_sq_sq_le`: a joint
  instance of the hypotheses at every depth `k` on the tori of side `L^k N` with a non-flat
  (central `U(1)`) background, for the constant domains `Ω j = univ` (one layer: degenerate in the
  layers; hsep holds vacuously).

Every constant depends on `d` and `L` only (not on the colour space).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The commutator of the transports around a plaquette -/

omit [Fintype ι] [NeZero n] in
/-- **The two transports around a plaquette differ by its curvature**: in a `C*`-algebra,
`‖U(x, μ) U(x + e_μ, ν) - U(x, ν) U(x + e_ν, μ)‖ = ‖U(∂□_{x, μ, ν}) - 1‖`, the holonomy
`squareHolonomy` of the square at `x` spanned by `μ` then `ν`. -/
theorem norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one {A : Type*} [CStarAlgebra A]
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (x : ι → ZMod n) (μ ν : ι) :
    ‖((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary A) : A) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A)‖ =
      ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary A) : A) - 1‖ := by
  have h : (U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary A) =
      squareHolonomy (Pi.single · 1) U x μ ν * (U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩) := by
    simp only [squareHolonomy]
    group
  have e : ((squareHolonomy (Pi.single · 1) U x μ ν * (U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩) :
      unitary A) : A) - ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A) =
      (((squareHolonomy (Pi.single · 1) U x μ ν : unitary A) : A) - 1) *
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A) := by
    rw [sub_mul, one_mul]
    rfl
  rw [h, e, CStarRing.norm_mul_coe_unitary]

omit [NeZero n] in
/-- `norm_coe_mul_sub_coe_mul_le_of_plaquette` from the plaquettes based at `x` only. -/
theorem norm_coe_mul_sub_coe_mul_le_of_plaquette_site {A : Type*} [CStarAlgebra A]
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (x : ι → ZMod n) (μ ν : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = x →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ‖((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary A) : A) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A)‖ ≤
      κ₀ / layerScale L k Ω x ^ 2 := by
  rcases lt_trichotomy μ ν with h | h | h
  · rw [norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one]
    exact hU ⟨x, μ, ν, h⟩ rfl
  · subst h
    rw [sub_self, norm_zero]
    exact div_nonneg hκ₀ (sq_nonneg _)
  · rw [norm_sub_rev, norm_coe_mul_sub_coe_mul_eq_norm_squareHolonomy_sub_one]
    exact hU ⟨x, ν, μ, h⟩ rfl

omit [NeZero n] in
/-- **The commutator of the transports around a plaquette is small at a regular background**: if
every plaquette has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (`0 ≤ κ₀`), then for every site `x` and directions
`μ`, `ν` (in either order, or equal), `‖U(x, μ) U(x + e_μ, ν) - U(x, ν) U(x + e_ν, μ)‖ ≤ κ₀ ℓ(x)⁻²`.
-/
theorem norm_coe_mul_sub_coe_mul_le_of_plaquette {A : Type*} [CStarAlgebra A]
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) (x : ι → ZMod n) (μ ν : ι) :
    ‖((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary A) : A) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary A) : A)‖ ≤
      κ₀ / layerScale L k Ω x ^ 2 :=
  norm_coe_mul_sub_coe_mul_le_of_plaquette_site hκ₀ x μ ν fun p _ ↦ hU p

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The colour commutator bound `hCX` -/

/-- **The covariant curl of a gauge direction**: `C(U) D_U w (x, μ, ν) =
U(x, μ) U(x + e_μ, ν) w(x + e_μ + e_ν) - U(x, ν) U(x + e_ν, μ) w(x + e_μ + e_ν)`. -/
theorem euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (ι → ZMod n) × κ → ℂ)
    (x : ι → ZMod n) (μ ν : ι) :
    euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν)) =
      (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single μ 1, ν⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) -
        (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single ν 1, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) := by
  rw [euclideanField_covariantCurlMatrix_mulVec, euclideanField_torusDiffMatrix_mulVec,
    euclideanField_torusDiffMatrix_mulVec, euclideanField_torusDiffMatrix_mulVec,
    euclideanField_torusDiffMatrix_mulVec, add_right_comm x (Pi.single ν 1) (Pi.single μ 1)]
  simp only [map_sub]
  abel

/-- `norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_le`
from the plaquettes based at `x` only. -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_le_of_site
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) (μ ν : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = x →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ≤
      κ₀ / layerScale L k Ω x ^ 2 * ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ := by
  have hfac : (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single μ 1, ν⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) -
      (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + Pi.single ν 1, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1))) =
      (((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
        ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼))
        (euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)) := rfl
  have hD := norm_coe_mul_sub_coe_mul_le_of_plaquette_site hκ₀ x μ ν hU
  rw [euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec, hfac]
  exact ((((U ⟨x, μ⟩ * U ⟨x + Pi.single μ 1, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) -
    ((U ⟨x, ν⟩ * U ⟨x + Pi.single ν 1, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)).le_opNorm
      _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

/-- **The covariant curl of a gauge direction at a site, at a regular background**: if every
plaquette has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, then
`‖C(U) D_U w (x, μ, ν)‖ ≤ κ₀ ℓ(x)⁻² ‖w(x + e_μ + e_ν)‖`. -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    (μ ν : ι) :
    ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ≤
      κ₀ / layerScale L k Ω x ^ 2 * ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ :=
  norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_le_of_site hκ₀ w x μ ν
    fun p _ ↦ hU p

omit [NeZero n] in
/-- **The scale grows by at most `L²` along two steps** when the layers jump by at most one along a
bond: `ℓ(x)⁻⁴ ≤ L⁸ ℓ(x + e_μ + e_ν)⁻⁴`. -/
theorem inv_layerScale_pow_four_le (hL : 1 ≤ L)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) (x : ι → ZMod n)
    (μ ν : ι) :
    (layerScale L k Ω x ^ 4)⁻¹ ≤
      (L : ℝ) ^ 8 * (layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : ∀ y, 0 < layerScale L k Ω y := fun y ↦ layerScale_pos hL y
  have h1 := hadj x μ
  have h2 := hadj (x + Pi.single μ 1) ν
  have hle : layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ≤
      (L : ℝ) ^ 2 * layerScale L k Ω x := by
    unfold layerScale
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hL) (by omega)
  have h4 : layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4 ≤
      (L : ℝ) ^ 8 * layerScale L k Ω x ^ 4 := by
    calc layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4
        ≤ ((L : ℝ) ^ 2 * layerScale L k Ω x) ^ 4 := pow_le_pow_left₀ (hpos _).le hle 4
      _ = (L : ℝ) ^ 8 * layerScale L k Ω x ^ 4 := by ring
  have e : (L : ℝ) ^ 8 * ((L : ℝ) ^ 8 * layerScale L k Ω x ^ 4)⁻¹ =
      (layerScale L k Ω x ^ 4)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 8 hL0.ne'), one_mul]
  rw [← e]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (hpos _) 4) h4) (by positivity)

/-- `norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`
from the plaquettes based at `x` only. -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_site
    (hL : 1 ≤ L) (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) (μ ν : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.site = x →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ^ 2 ≤
      (L : ℝ) ^ 8 * κ₀ ^ 2 * ((layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4)⁻¹ *
        ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_le_of_site hκ₀ w x μ ν
      hU) 2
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

/-- **The squared covariant curl of a gauge direction at a site, at a regular background**:
`‖C(U) D_U w (x, μ, ν)‖² ≤ L⁸ κ₀² ℓ(x + e_μ + e_ν)⁻⁴ ‖w(x + e_μ + e_ν)‖²` when the layers jump by at
most one along a bond. -/
theorem norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le
    (hL : 1 ≤ L) (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n)
    (μ ν : ι) :
    ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w))
        (x, (μ, ν))‖ ^ 2 ≤
      (L : ℝ) ^ 8 * κ₀ ^ 2 * ((layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) ^ 4)⁻¹ *
        ‖euclideanField w (x + Pi.single μ 1 + Pi.single ν 1)‖ ^ 2) :=
  norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_site
    hL hadj hκ₀ w x μ ν fun p _ ↦ hU p

omit [DecidableEq κ] in
/-- **A double shift of the weighted sum of a field**: `∑_x ℓ(x + a + b)⁻⁴ ‖f(x + a + b)‖² =
∑_y ℓ(y)⁻⁴ ‖f(y)‖²`. -/
theorem sum_inv_layerScale_pow_four_mul_norm_sq_add_add (f : (ι → ZMod n) → 𝔼)
    (a b : ι → ZMod n) :
    ∑ x, (layerScale L k Ω (x + a + b) ^ 4)⁻¹ * ‖f (x + a + b)‖ ^ 2 =
      ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ‖f y‖ ^ 2 := by
  have h1 := Equiv.sum_comp (Equiv.addRight a)
    (fun y ↦ (layerScale L k Ω (y + b) ^ 4)⁻¹ * ‖f (y + b)‖ ^ 2)
  have h2 := Equiv.sum_comp (Equiv.addRight b) (fun y ↦ (layerScale L k Ω y ^ 4)⁻¹ * ‖f y‖ ^ 2)
  simp only [Equiv.coe_addRight] at h1 h2
  rw [h1, h2]

/-- **The covariant curl of a gauge direction vanishing on the sites of layer `0`**, from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2`: the bound of
`sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le` (the curl of `D_U w` on a
plaquette reads `w` at its far corner only). -/
theorem sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_near (hL : 1 ≤ L)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) (w : (ι → ZMod n) × κ → ℂ)
    (hw : ∀ y, layer k Ω y = 0 → euclideanField w y = 0) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w)) p‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_plaquette_sq,
    sum_mul_norm_sq_eq_sum_euclideanField (fun y ↦ (layerScale L k Ω y ^ 4)⁻¹) w]
  have hpt : ∀ μ ν : ι, ∑ x, ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ
      (torusDiffMatrix U *ᵥ w)) (x, (μ, ν))‖ ^ 2 ≤ (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ‖euclideanField w y‖ ^ 2 := fun μ ν ↦ by
    rw [← sum_inv_layerScale_pow_four_mul_norm_sq_add_add (euclideanField w) (Pi.single μ 1)
      (Pi.single ν 1), mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hz : euclideanField w (x + Pi.single μ 1 + Pi.single ν 1) = 0
    · rw [euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec, hz]
      simp
    refine norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_site hL
      hadj hκ₀ w x μ ν fun p hp ↦ hU p ⟨x + Pi.single μ 1 + Pi.single ν 1, ?_, ?_⟩
    · by_contra h0
      exact hz (hw _ (by omega))
    · have h1 := Abelian.torusDist_add_nsmul_single_le x 1 μ
      have h2 := Abelian.torusDist_add_nsmul_single_le (x + Pi.single μ 1) 1 ν
      have t := torusDist_triangle x (x + Pi.single μ 1) (x + Pi.single μ 1 + Pi.single ν 1)
      rw [one_smul] at h1 h2
      push_cast at h1 h2
      rw [torusDist_comm] at h1 h2
      have hℓ : (1 : ℝ) ≤ layerScale L k Ω (x + Pi.single μ 1 + Pi.single ν 1) :=
        one_le_pow₀ (by exact_mod_cast hL)
      rw [hp]
      nlinarith [mul_le_mul hrP hℓ zero_le_one (by linarith : (0 : ℝ) ≤ rP)]
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt μ ν).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The covariant curl of a gauge direction at a regular background** (the bound `hCX` of
`Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak`): if every plaquette has
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and the layers jump by at most one along a bond, then for every gauge
function `w`, `‖C(U) D_U w‖² ≤ d² L⁸ κ₀² ∑_x ℓ(x)⁻⁴ ‖w(x)‖²`
(`norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le`). The hypothesis on
the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le (hL : 1 ≤ L)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) (w : (ι → ZMod n) × κ → ℂ) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ (torusDiffMatrix U *ᵥ w)) p‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_plaquette_sq,
    sum_mul_norm_sq_eq_sum_euclideanField (fun y ↦ (layerScale L k Ω y ^ 4)⁻¹) w]
  have hpt : ∀ μ ν : ι, ∑ x, ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ
      (torusDiffMatrix U *ᵥ w)) (x, (μ, ν))‖ ^ 2 ≤ (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ y, (layerScale L k Ω y ^ 4)⁻¹ * ‖euclideanField w y‖ ^ 2 := fun μ ν ↦ by
    rw [← sum_inv_layerScale_pow_four_mul_norm_sq_add_add (euclideanField w) (Pi.single μ 1)
      (Pi.single ν 1), mul_sum]
    exact sum_le_sum fun x _ ↦
      norm_euclideanField_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le hL hadj hκ₀
        hU w x μ ν
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt μ ν).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### The slice at a background with small plaquettes -/

/-- `exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette`
from the plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 4 d L + 3`. -/
theorem exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 4 * (Fintype.card ι : ℝ) * L + 3 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        4 * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
              (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w)) := by
  have hL : 0 < L := by omega
  have h1L := Nat.one_le_pow k L hL
  have hn : L ^ k < n := by omega
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdL : (Fintype.card ι : ℝ) * 2 ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hL2) hd0
  have hϱ4 : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ := by
    refine le_trans ?_ hϱ
    unfold sliceSeparation
    linarith
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    linarith
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := fun x μ ↦
    layer_add_single_le hgeom hsep hϱ1 x μ
  -- the gauge directions `N(Q'(U))`
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℂ ((ι → ZMod n) × κ → ℂ), ∀ w, w ∈ N ↔
      ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0 := by
    refine ⟨{ carrier := {w | ∀ c, layerCorner L k Ω c = c →
                ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
                  ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
                    (euclideanField w x) = 0}
              add_mem' := fun {u u'} hu hu' c hc ↦ ?_
              zero_mem' := fun c hc ↦ ?_
              smul_mem' := fun z u hu c hc ↦ ?_ }, fun w ↦ Iff.rfl⟩
    · have e : ∀ x, euclideanField (u + u') x = euclideanField u x + euclideanField u' x :=
        fun x ↦ by ext; rfl
      simp only [e, map_add, sum_add_distrib]
      rw [hu c hc, hu' c hc, add_zero]
    · have e : ∀ x, euclideanField (0 : (ι → ZMod n) × κ → ℂ) x = 0 := fun x ↦ by ext; rfl
      simp only [e, map_zero, sum_const_zero]
    · have e : ∀ x, euclideanField (z • u) x = z • euclideanField u x := fun x ↦ by ext; rfl
      simp only [e, map_smul, ← smul_sum]
      rw [hu c hc, smul_zero]
  -- the constants
  have hKg := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  have hKp := patchConst_nonneg (Fintype.card ι) L
  have hā0 : (0 : ℝ) ≤ 4 + 32 * (L : ℝ) ^ 2 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) := by positivity
  have hK : 0 ≤ 72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hKg) hā0) (by positivity)) hKp
  have hδ : 0 ≤ 12 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
          (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
            192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
        256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
          (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) * κ₀ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hKg) (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hā0 (by positivity)) hKp) (by positivity))
      (by positivity))) (sq_nonneg κ₀)
  have hcN : (0 : ℝ) ≤ 4 * Fintype.card ι := by positivity
  have he : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 := by positivity
  have he' : (0 : ℝ) ≤
      24 * Fintype.card ι * 1 * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2 := by
    positivity
  -- the weak slice in the colour form
  have hweak : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ, ∃ w ∈ N,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(A - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        72 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
            ∑ b, levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 *
              ‖(levelLineSumMatrix univ o L k Ω U *ᵥ A) b‖ ^ 2) +
        12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
                (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
                (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
                  192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
              256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
                (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) * κ₀ ^ 2 *
          ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 := by
    intro A
    obtain ⟨Λ, hΛ, hbd⟩ :=
      exists_sum_layerTransport_eq_zero_and_sum_div_norm_sub_covariantGrad_sq_le_weak_of_near hgeom
        hL2 h4 ho ho' hsep hϱ hκ₀ (le_trans (le_add_of_nonneg_right (by norm_num)) hrP) hU
        hsmall A
    have hw : ∀ x, euclideanField (fun q : (ι → ZMod n) × κ ↦ Λ q.1 q.2) x = Λ x :=
      fun x ↦ by ext; rfl
    refine ⟨fun q ↦ Λ q.1 q.2, (hN _).2 fun c hc ↦ by simp only [hw]; exact hΛ c hc, ?_⟩
    have hd : ∀ μ x, euclideanField (A - torusDiffMatrix U *ᵥ fun q : (ι → ZMod n) × κ ↦ Λ q.1 q.2)
        (x, μ) = euclideanField A (x, μ) - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x) :=
      fun μ x ↦ by rw [euclideanField_sub, euclideanField_torusDiffMatrix_mulVec, hw, hw]
    have e1 : ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
        ‖(A - torusDiffMatrix U *ᵥ fun q : (ι → ZMod n) × κ ↦ Λ q.1 q.2) b‖ ^ 2 =
        ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (Λ (x + Pi.single μ 1)) - Λ x)‖ ^ 2 := by
      rw [sum_mul_norm_sq_eq_sum_euclideanField (fun b : (ι → ZMod n) × ι ↦
        (layerScale L k Ω b.1 ^ 2)⁻¹), Fintype.sum_prod_type, sum_comm]
      simp only [hd]
    have e2 : ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 = ∑ μ, ∑ ν, ∑ x,
        ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
            euclideanField A (x, ν)) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
            euclideanField A (x, μ))‖ ^ 2 := by
      rw [sum_norm_sq_eq_sum_norm_plaquette_sq]
      exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ by
        rw [euclideanField_covariantCurlMatrix_mulVec]
    have e4 : ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 =
        ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 := by
      rw [sum_mul_norm_sq_eq_sum_euclideanField (fun b : (ι → ZMod n) × ι ↦
        (layerScale L k Ω b.1 ^ 2)⁻¹), Fintype.sum_prod_type, sum_comm]
    rw [e1, e2, sum_mul_norm_levelLineSumMatrix_mulVec_sq univ o L k Ω U 1 A, e4]
    exact hbd
  -- the Poincaré inequality on `N(Q'(U))`
  have hpoinc : ∀ w ∈ N, ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 ≤
      4 * Fintype.card ι * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ *
        ‖(torusDiffMatrix U *ᵥ w) b‖ ^ 2 := by
    intro w hw
    have h := sum_div_norm_sq_le_of_sum_layerTransport_eq_zero_of_near hgeom hn ho ho' hsep hϱ4 hκ₀
      (le_trans (by linarith only [hdL, hd0]) hrP) hU hsmall (euclideanField w) ((hN w).1 hw)
    rw [sum_mul_norm_sq_eq_sum_euclideanField (fun y : ι → ZMod n ↦ (layerScale L k Ω y ^ 4)⁻¹)
      w, sum_mul_norm_sq_eq_sum_euclideanField (fun b : (ι → ZMod n) × ι ↦
        (layerScale L k Ω b.1 ^ 2)⁻¹), Fintype.sum_prod_type, sum_comm]
    simp only [euclideanField_torusDiffMatrix_mulVec]
    exact h
  -- the averages and the curvature of the gauge directions
  have hQX : ∀ w ∈ N, ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 *
        ‖(levelLineSumMatrix univ o L k Ω U *ᵥ (torusDiffMatrix U *ᵥ w)) b‖ ^ 2 ≤
      24 * Fintype.card ι * 1 * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := fun w hw ↦
    sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le_of_near hgeom hL2
      ho ho' hsep hϱ' hκ₀ (le_trans (by linarith only [hdL, hd0]) hrP) hU zero_le_one
      ((hN w).1 hw)
  have hCX : ∀ w ∈ N, ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
      (torusDiffMatrix U *ᵥ w)) p‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := fun w hw ↦
    sum_norm_covariantCurlMatrix_mulVec_torusDiffMatrix_mulVec_sq_le_of_near hgeom.one_le hadj hκ₀
      (le_trans (by linarith only [hdL, hd0]) hrP) hU w fun y hy ↦
        euclideanField_eq_zero_of_layer_eq_zero hgeom ((hN w).1 hw) hy
  have habs' : 8 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * (4 * Fintype.card ι) *
      ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2 +
        24 * Fintype.card ι * 1 * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) * κ₀ ^ 2 ≤ 1 / 2 :=
    (le_of_eq (by ring)).trans habs
  obtain ⟨w, hwN, hw⟩ := Matrix.exists_mem_sum_mul_norm_sub_mulVec_sq_le_of_weak
    (torusDiffMatrix U) (covariantCurlMatrix (Pi.single · 1) U)
    (levelLineSumMatrix univ o L k Ω U) (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 1)
    (fun b ↦ by unfold levelBondWeight; positivity) (fun b ↦ (layerScale L k Ω b.1.1 ^ 2)⁻¹)
    (fun b ↦ by positivity) (fun x ↦ (layerScale L k Ω x.1 ^ 4)⁻¹) N hK hδ hcN he he' hweak
    hpoinc hQX hCX habs' v
  refine ⟨w, (hN w).1 hwN, hw.trans ?_⟩
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq univ o L k Ω U 1]
  have hscale : ∀ z, lineAverageEnergy univ o L k Ω U a z =
      a * lineAverageEnergy univ o L k Ω U 1 z := fun z ↦ by
    simp only [lineAverageEnergy, mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ ?_
    split_ifs
    · simp only [levelBondWeight]
      ring
    · ring
  have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
  have hm2 : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
  have hC0 : 0 ≤ ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
      (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 := by positivity
  have hE0 : 0 ≤ lineAverageEnergy univ o L k Ω U 1 (v - torusDiffMatrix U *ᵥ w) := by
    unfold lineAverageEnergy levelBondWeight
    positivity
  have hE : lineAverageEnergy univ o L k Ω U 1 (v - torusDiffMatrix U *ᵥ w) ≤
      max 1 a⁻¹ * lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w) := by
    rw [hscale, ← mul_assoc]
    have : 1 ≤ max 1 a⁻¹ * a := by
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ max 1 a⁻¹ * a := mul_le_mul_of_nonneg_right hm2 ha.le
    nlinarith
  have h4K := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hK
  have := mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hC0 hm1) hE) h4K
  linarith

/-- **The covariant multiscale slice `hP` at a background with small plaquettes** (NO PRINTED
COUNTERPART: an internal step of the lane's route to CMP 99b Theorems 3.1–3.3, which the print
proves by the random walk expansions of its Sect. C. AGAINST THE PRINT'S SETTING, FIRST: the
averages are ANOTHER OBJECT than CMP 99 (3.19)–(3.21), not a weaker one; the first domain is the
whole torus; a general space with an action in place of the Lie algebra with the adjoint action;
the volume hypothesis `4 L^k ≤ n` (at `n = L^k N` it is `N ≥ 4`; it holds on the tori of
CMP 109 (0.1):
`exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize`);
the separation `ϱ ≥ max (sliceSeparation d L, 2 (d + 3) L)` in place of the print's `M ≥ M₁`; the
hypothesis on the background is the plaquettes only, `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` with
`2 d⁴ L⁴ κ₀² ≤ 1/2` and `c(d, L) κ₀² ≤ 1/2`, `c` explicit, a WEAKER hypothesis than (3.35)). The
text of the flat
`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale` with
`1 ↦ U`: for every `1`-form `v` there is a gauge function `w` with vanishing covariant cell sums
(`N(Q'(U))`) and
`∑ ℓ⁻² ‖v - D_U w‖² ≤ 4 K max(1, a⁻¹) (‖C(U) (v - D_U w)‖² + lineAverageEnergy U a (v - D_U w))`,
`K = 72 · 3^d K_g ā L² K_p` of the weak slice, a constant of `d` and `L` only. The hypothesis on
the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`; a joint instance of all the
hypotheses at every depth is `exists_plaquetteHolonomy_const_univ_and_ne_one` with
`exists_four_le_and_mul_div_sq_sq_le` (constant domains, one layer); a two-layer instance with
the conclusion assembled is
`exists_twoLayer_forall_exists_sum_div_norm_sub_torusDiffMatrix_sq_le`. -/
theorem exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        4 * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
              (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w)) :=
  exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_near
    hgeom hL2 h4 ho ho' hsep hϱ hϱ' hκ₀ le_rfl (fun p _ ↦ hU p) hsmall habs ha v

/-! ### A joint instance of the hypotheses -/

omit [DecidableEq κ] in
/-- **A joint instance of the hypotheses of the slice at every depth** (the constant domains
`Ω j = univ`: one layer, degenerate in the layers; hsep holds vacuously, no site lies outside
`univ`; a non-flat central background): on the torus
`(ℤ/L^k N)^ι`, `N ≥ 4`, with directions `μ₀ < ν₀`, the constant domains form a multiscale geometry
separated at every `ϱ`, `4 L^k ≤ L^k N`, and the constant curvature field of one flux quantum in
the plane `(μ₀, ν₀)` (a central `U(1)` background) has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at
`κ₀ = 4π / N²`, its plaquette at the origin not `1`. The two smallness hypotheses of
`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette` are
`c κ₀² ≤ 1/2` for constants `c` of `d` and `L`: they hold for `N` large
(`exists_four_le_and_mul_div_sq_sq_le`); `o` is any complete list without repetitions. -/
theorem exists_plaquetteHolonomy_const_univ_and_ne_one [Nonempty κ] {L k N : ℕ} (hL : 1 ≤ L)
    (hN : 4 ≤ N) [NeZero (L ^ k * N)] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (ϱ : ℝ) :
    ∃ U : LatticeLink (ι → ZMod (L ^ k * N)) ι → unitary (𝔼 →L[ℂ] 𝔼),
      IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k * N)))) ∧
      4 * L ^ k ≤ L ^ k * N ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ (univ : Finset (ι → ZMod (L ^ k * N))),
        ∀ y ∈ (univ : Finset (ι → ZMod (L ^ k * N))), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (L ^ k * N)))).dist x y : ℝ)) ∧
      (∀ p : LatticePlaquette (ι → ZMod (L ^ k * N)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Real.pi / (N : ℝ) ^ 2 /
            layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k * N)))) p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι)
    (n := L ^ k * N) hL (dvd_mul_right (L ^ k) N) ϱ
  have h1 := Nat.one_le_pow k L hL
  have hM : 3 ≤ L ^ k * N := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact this.ne'
  have e : 4 * Real.pi / (N : ℝ) ^ 2 * ((L ^ k * N : ℕ) : ℝ) ^ 2 =
      4 * Real.pi * ((L : ℝ) ^ k) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hN0)]
    ring
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) hM hμν hL (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k * N))))
    (κ₀ := 4 * Real.pi / (N : ℝ) ^ 2) e.ge
  refine ⟨U, hgeom, ?_, hsep, hU, hne⟩
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hN

omit [Fintype ι] [LinearOrder ι] in
/-- **The smallness hypotheses hold on the large tori**: for every constant `c` some `N ≥ 4` has
`c (4π / N²)² ≤ 1/2` (the smallness hypotheses of the slice at `κ₀ = 4π / N²`). -/
theorem exists_four_le_and_mul_div_sq_sq_le (c : ℝ) :
    ∃ N : ℕ, 4 ≤ N ∧ c * (4 * Real.pi / (N : ℝ) ^ 2) ^ 2 ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2 * |c| * (4 * Real.pi) ^ 2))
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨N, by exact_mod_cast hN4, ?_⟩
  have hNN : (N : ℝ) ≤ ((N : ℝ) ^ 2) ^ 2 := by
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    calc (N : ℝ) = N * 1 := (mul_one _).symm
      _ ≤ N * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 hNpos.le
      _ = ((N : ℝ) ^ 2) ^ 2 := by ring
  have hq : (4 * Real.pi / (N : ℝ) ^ 2) ^ 2 ≤ (4 * Real.pi) ^ 2 / N := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hNpos]
    exact mul_le_mul_of_nonneg_left hNN (by positivity)
  have hc : c * (4 * Real.pi / (N : ℝ) ^ 2) ^ 2 ≤ |c| * ((4 * Real.pi) ^ 2 / N) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hq (abs_nonneg c))
  have h2 : 2 * |c| * (4 * Real.pi) ^ 2 ≤ N := (le_max_right _ _).trans hN.le
  have h3 : |c| * ((4 * Real.pi) ^ 2 / N) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hNpos]
    linarith
  linarith

end LatticeGauge.Multiscale
